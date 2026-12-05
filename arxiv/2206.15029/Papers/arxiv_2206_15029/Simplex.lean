module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, Balazs Szendroi, "Refined
   Ehrhart series and bigraded rings", arXiv:2206.15029, https://arxiv.org/abs/2206.15029.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2206_15029.RefinedEhrhart

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-!
# Classical and Refined Ehrhart Theory and Toric Geometry of the Standard $d$-Simplex

Classical Ehrhart polynomial and series (`Example 1.1`), polynomial toric coordinate ring
isomorphism $R_{\Delta_d} \cong k[x_0, \dots, x_d]$ and projective scheme isomorphism
$\mathrm{Proj}\, R_{\Delta_d} \cong \mathbb{P}^d_k$ (`Example 1.4`), symmetric and staircase
refined Ehrhart series, and the Gaussian $q$-binomial theorem (`Proposition 2.1`,
`\label{eq:gauss}`) for the standard $d$-simplex $\Delta_d$ from Adeyemo and Szendrői,
*Refined Ehrhart series and bigraded rings* (`arXiv:2206.15029v1`), formalized under standard
Lean axioms.

## Main declarations

- Standard $d$-simplex $\Delta_d$ — classical Ehrhart and toric geometry:
  - `Papers.«arxiv-2206.15029».ehrCount_stdSimplex`,
    `Papers.«arxiv-2206.15029».simplexEhrhartPoly`,
    `Papers.«arxiv-2206.15029».eval_simplexEhrhartPoly`,
    `Papers.«arxiv-2206.15029».natDegree_simplexEhrhartPoly`: Ehrhart count $\binom{r + d}{d}$ and
    degree-$d$ Ehrhart polynomial $\binom{X + d}{d} \in \mathbb{Q}[X]$.
  - `Papers.«arxiv-2206.15029».affineDim_stdSimplex`,
    `Papers.«arxiv-2206.15029».interior_stdSimplex_inter_intCast_eq_empty`,
    `Papers.«arxiv-2206.15029».one_sub_X_pow_mul_ehrhartSeries_stdSimplex`,
    `Papers.«arxiv-2206.15029».ehrhartSeries_stdSimplex_eq_inv`,
    `Papers.«arxiv-2206.15029».hasEhrhartRationalSeries_stdSimplex`,
    `Papers.«arxiv-2206.15029».hStarPoly_stdSimplex`: affine dimension, absence of interior lattice
    points for $d \ge 1$, rational Ehrhart series $(1 - t)^{-(d + 1)}$, and $h^*_{\Delta_d} = 1$.
  - `Papers.«arxiv-2206.15029».latticeSetStdSimplexOneEquiv`,
    `Papers.«arxiv-2206.15029».stdSimplexEvalAlgEquiv`,
    `Papers.«arxiv-2206.15029».stdSimplexPolyAlgEquiv`,
    `Papers.«arxiv-2206.15029».isIso_toricProjEmbedding_stdSimplex`,
    `Papers.«arxiv-2206.15029».stdSimplexProjIsoProjectiveSpace`: isomorphism
    $R_{\Delta_d} \cong k[x_0, \dots, x_d]$ and projective scheme isomorphism
    $\mathrm{Proj}\, R_{\Delta_d} \cong \mathbb{P}^d_k$.
- Standard $d$-simplex $\Delta_d$ — refined Ehrhart series and $q$-binomials:
  - `Papers.«arxiv-2206.15029».onesWeight`, `Papers.«arxiv-2206.15029».staircaseWeight`: symmetric
    weight $(1, \dots, 1)$ and generic staircase weight $(1, 2, \dots, d)$.
  - `Papers.«arxiv-2206.15029».sliceCount_stdSimplex_ones`,
    `Papers.«arxiv-2206.15029».sliceLaurentPoly_stdSimplex_ones`,
    `Papers.«arxiv-2206.15029».one_sub_mul_refinedEhrhartSeries_stdSimplex_ones`,
    `Papers.«arxiv-2206.15029».map_refinedEhrhartSeries_stdSimplex_ones`: hyperplane-slice counts,
    Laurent polynomials, Pascal specialization, and rational series $(1 - t)^{-1}(1 - q t)^{-d}$.
  - `Papers.«arxiv-2206.15029».sliceLaurentPoly_stdSimplex_staircase`,
    `Papers.«arxiv-2206.15029».evalOneLaurent_qBinom_staircase`: Gaussian $q$-binomial identity
    $L^{(1, 2, \dots, d)}_{\Delta_d, r}(q) = \binom{r + d}{d}_q$ and $q = 1$ specialization.
  - `Papers.«arxiv-2206.15029».one_sub_mul_prod_mul_refinedEhrhartSeries_stdSimplex`,
    `Papers.«arxiv-2206.15029».map_refinedEhrhartSeries_stdSimplex`: general refined Ehrhart
    rational series $(1 - t)^{-1} \prod_{j = 1}^d (1 - q^{a_j} t)^{-1}$ for arbitrary weights.
  - `Papers.«arxiv-2206.15029».prod_one_sub_mul_refinedEhrhartSeries_stdSimplex_staircase`,
    `Papers.«arxiv-2206.15029».refinedEhrhartSeries_stdSimplex_staircase`,
    `Papers.«arxiv-2206.15029».prod_one_sub_mul_qBinom_series_staircase`,
    `Papers.«arxiv-2206.15029».map_prod_inv_eq_qBinom_series`,
    `Papers.«arxiv-2206.15029».erratum_staircase_qBinom_index_shift`: $q$-binomial theorem
    specialization and concrete counterexample to the shifted index printed on line 287.

## Source correspondence

- `main.tex` (`arXiv:2206.15029v1`):
  - §1.1, Example 1.1 (`\label{ex_simplex}`, lines 118–125): `ehrCount_stdSimplex`,
    `simplexEhrhartPoly`, `eval_simplexEhrhartPoly`, `one_sub_X_pow_mul_ehrhartSeries_stdSimplex`,
    `ehrhartSeries_stdSimplex_eq_inv`, `hasEhrhartRationalSeries_stdSimplex`,
    `hStarPoly_stdSimplex`.
  - §1.2, Example 1.4 (lines 183–187): `interior_stdSimplex_inter_intCast_eq_empty`,
    `stdSimplexEvalAlgEquiv`, `stdSimplexPolyAlgEquiv`, `isIso_toricProjEmbedding_stdSimplex`,
    `stdSimplexProjIsoProjectiveSpace`.
  - §2.2 (lines 256–290, `\label{eq:gauss}`, Proposition 2.1 `\label{prop_simplex}`):
    `onesWeight`, `staircaseWeight`, `sliceCount_stdSimplex_ones`,
    `sliceLaurentPoly_stdSimplex_ones`, `sum_choose_ones_eq_choose`,
    `one_sub_mul_refinedEhrhartSeries_stdSimplex_ones`, `map_refinedEhrhartSeries_stdSimplex_ones`,
    `sliceLaurentPoly_stdSimplex_staircase`, `evalOneLaurent_qBinom_staircase`,
    `one_sub_mul_prod_mul_refinedEhrhartSeries_stdSimplex`,
    `map_refinedEhrhartSeries_stdSimplex`,
    `prod_one_sub_mul_refinedEhrhartSeries_stdSimplex_staircase`,
    `refinedEhrhartSeries_stdSimplex_staircase`, `prod_one_sub_mul_qBinom_series_staircase`,
    `map_prod_inv_eq_qBinom_series`.

## Formalization notes

- In `main.tex` (`arXiv:2206.15029v1`, §2.2, line 287), the
  displayed specialization of Proposition 2.1 to the staircase weight $a = (1, 2, \dots, d)$ writes
  $$
    E^{(1, 2, \dots, d)}_{\Delta_d}(t, q) = \prod_{j = 0}^d (1 - q^j t)^{-1} =
      \sum_{r = 0}^\infty \begin{bmatrix} k + d - 1 \\ d - 1 \end{bmatrix}_q t^r,
  $$
  where the right-hand summand prints an unbound index $k$ and shifted parameters
  $(k + d - 1, d - 1)$ instead of $\begin{bmatrix} r + d \\ d \end{bmatrix}_q$ (compare equation
  `(2.1)` `\label{eq:gauss}` on line 268, which states the polynomial identity
  $L^{(1, 2, \dots, d)}_{\Delta_d, r}(q) = \begin{bmatrix} r + d \\ d \end{bmatrix}_q$ alongside a
  stray `\mbox{ for } 0 \leq k \leq r` carried over from line 257). For $d = 2$ and $r = 1$,
  $L^{(1, 2)}_{\Delta_2, 1}(q) = 1 + q + q^2 = \begin{bmatrix} 3 \\ 2 \end{bmatrix}_q$, whereas
  $\begin{bmatrix} 1 + 2 - 1 \\ 2 - 1 \end{bmatrix}_q = \begin{bmatrix} 2 \\ 1 \end{bmatrix}_q =
  1 + q$ (`erratum_staircase_qBinom_index_shift`). The repaired generating-series identities with
  $\begin{bmatrix} r + d \\ d \end{bmatrix}_q$ are proved in
  `refinedEhrhartSeries_stdSimplex_staircase`, `prod_one_sub_mul_qBinom_series_staircase`, and
  `map_prod_inv_eq_qBinom_series`.
-/

@[expose] public section

open scoped Pointwise Polynomial PowerSeries LaurentPolynomial LaurentSeries

namespace Papers.arxiv_2206_15029

/-! ### 1. Standard $d$-Simplex $\Delta_d$: Classical Ehrhart and Toric Geometry -/

section SimplexClassicalAndToric

private lemma sum_range_add_choose (r m : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (k + m).choose m = (r + m + 1).choose (m + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, show r + 1 + m = r + m + 1 by omega,
      add_comm ((r + m + 1).choose (m + 1)), ← Nat.choose_succ_succ (r + m + 1) m,
      Nat.succ_eq_add_one, show r + m + 1 + 1 = r + 1 + m + 1 by omega]

/-- Equivalence peeling the first coordinate $z_0 \in \{0, \dots, r\}$ of a lattice point in the
$r$-th dilation of `stdSimplex (d + 1)`. -/
private def latticeSetStdSimplexSuccEquiv (d r : ℕ) :
    LatticePolytope.latticeSet (stdSimplex (d + 1)) r ≃
      Σ k : Fin (r + 1), LatticePolytope.latticeSet (stdSimplex d) (r - k.1) where
  toFun z :=
    let hz := mem_latticeSet_stdSimplex.mp z.2
    have hz0_nonneg : 0 ≤ z.1 0 := hz.1 0
    have hz0_le : z.1 0 ≤ (r : ℤ) :=
      (Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ 0)).trans hz.2
    ⟨⟨(z.1 0).toNat, by omega⟩, ⟨Fin.tail z.1, mem_latticeSet_stdSimplex.mpr ⟨fun i ↦ hz.1 i.succ,
      by
        have hsum := hz.2
        rw [Fin.sum_univ_succ] at hsum
        change ∑ i : Fin d, z.1 i.succ ≤ ((r - (z.1 0).toNat : ℕ) : ℤ)
        omega⟩⟩⟩
  invFun p :=
    ⟨Fin.cons (p.1.1 : ℤ) p.2.1, mem_latticeSet_stdSimplex.mpr ⟨fun j ↦ by
      refine Fin.cases ?_ (fun i ↦ (mem_latticeSet_stdSimplex.mp p.2.2).1 i) j
      exact Nat.cast_nonneg p.1.1, by
      have hp := (mem_latticeSet_stdSimplex.mp p.2.2).2
      have hk : p.1.1 ≤ r := Nat.le_of_lt_succ p.1.isLt
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      omega⟩⟩
  left_inv z := by
    have hz0 : 0 ≤ z.1 0 := (mem_latticeSet_stdSimplex.mp z.2).1 0
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun _ ↦ rfl) j
    exact Int.toNat_of_nonneg hz0
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨w, hw⟩⟩
    apply Sigma.ext (by simp)
    refine (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr ?_
    exact funext fun _ ↦ rfl

/-- Classical Ehrhart count of the standard $d$-simplex:
$|r \Delta_d \cap \mathbb{Z}^d| = \binom{r + d}{d}$ for all $d, r \in \mathbb{N}$. -/
@[simp, grind =]
theorem ehrCount_stdSimplex (d r : ℕ) :
    LatticePolytope.ehrCount (stdSimplex d) r = (r + d).choose d := by
  induction d generalizing r with
  | zero =>
    have hset : LatticePolytope.latticeSet (stdSimplex 0) r = {0} := by
      ext z
      simp only [mem_latticeSet_stdSimplex, IsEmpty.forall_iff, Finset.univ_eq_empty,
        Finset.sum_empty, Nat.cast_nonneg, and_self, true_iff, Set.mem_singleton_iff]
      exact Subsingleton.elim z 0
    rw [LatticePolytope.ehrCount_def, hset, Set.ncard_singleton, Nat.choose_zero_right]
  | succ d ih =>
    have : ∀ k : Fin (r + 1),
        Finite (LatticePolytope.latticeSet (stdSimplex d) (r - k.1)) :=
      fun k ↦ LatticePolytope.finite_latticeSet_of_isBounded (isBounded_stdSimplex d) (r - k.1)
    rw [LatticePolytope.ehrCount_def, ← Nat.card_coe_set_eq,
      Nat.card_congr (latticeSetStdSimplexSuccEquiv d r), Nat.card_sigma,
      Fin.sum_univ_eq_sum_range (fun k ↦
        Nat.card (LatticePolytope.latticeSet (stdSimplex d) (r - k)))]
    have hcongr :
        (∑ x ∈ Finset.range (r + 1),
          Nat.card (LatticePolytope.latticeSet (stdSimplex d) (r - x))) =
        ∑ x ∈ Finset.range (r + 1), (r - x + d).choose d :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Nat.card_coe_set_eq, ← LatticePolytope.ehrCount_def, ih (r - x)]
    rw [hcongr]
    have href :
        (∑ x ∈ Finset.range (r + 1), (r - x + d).choose d) =
        ∑ j ∈ Finset.range (r + 1), (j + d).choose d := by
      rw [← Finset.sum_range_reflect (fun x ↦ (r - x + d).choose d) (r + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show r - (r + 1 - 1 - j) + d = j + d by omega]
    rw [href, sum_range_add_choose r d, Nat.add_assoc]

/-- The Ehrhart polynomial $\binom{X + d}{d} = \frac{1}{d!}(X + 1)(X + 2)\cdots(X + d) \in
\mathbb{Q}[X]$ of the standard $d$-simplex. -/
noncomputable def simplexEhrhartPoly (d : ℕ) : Polynomial ℚ :=
  (d.factorial : ℚ)⁻¹ • (ascPochhammer ℚ d).comp (Polynomial.X + 1)

/-- Definitional unfolding of `simplexEhrhartPoly`. -/
theorem simplexEhrhartPoly_def (d : ℕ) :
    simplexEhrhartPoly d =
      (d.factorial : ℚ)⁻¹ • (ascPochhammer ℚ d).comp (Polynomial.X + 1) := rfl

private lemma simplexEhrhartPoly_eq_preHilbertPoly (d : ℕ) :
    simplexEhrhartPoly d = Polynomial.preHilbertPoly ℚ d 0 := by
  simp [simplexEhrhartPoly_def, Polynomial.preHilbertPoly]

/-- Evaluating `simplexEhrhartPoly d` at any $r \in \mathbb{N}$ gives the Ehrhart count of
`stdSimplex d` at dilation $r$. -/
@[simp, grind =]
theorem eval_simplexEhrhartPoly (d r : ℕ) :
    (simplexEhrhartPoly d).eval (r : ℚ) =
      (LatticePolytope.ehrCount (stdSimplex d) r : ℚ) := by
  rw [simplexEhrhartPoly_eq_preHilbertPoly,
    Polynomial.preHilbertPoly_eq_choose_add_sub ℚ d (Nat.zero_le (r + d)), Nat.sub_zero,
    ehrCount_stdSimplex]

/-- `simplexEhrhartPoly d` has natural degree $d$. -/
@[simp, grind =]
theorem natDegree_simplexEhrhartPoly (d : ℕ) :
    (simplexEhrhartPoly d).natDegree = d := by
  rw [simplexEhrhartPoly_eq_preHilbertPoly, Polynomial.natDegree_preHilbertPoly]

/-- The standard $d$-simplex is full-dimensional: $\dim_{\mathrm{aff}}(\Delta_d) = d$. -/
@[simp, grind =]
theorem affineDim_stdSimplex (d : ℕ) :
    LatticePolytope.affineDim (stdSimplex d) = d := by
  rw [stdSimplex_def, LatticePolytope.affineDim_eq_card_of_nonempty_interior
    (TauCeti.nonempty_interior_coordinateSimplex (Fin d)), Fintype.card_fin]

/-- For $d \ge 1$, the standard $d$-simplex contains no interior integer lattice points. -/
theorem interior_stdSimplex_inter_intCast_eq_empty {d : ℕ} (hd : 1 ≤ d) :
    interior (stdSimplex d) ∩ Set.range LatticePolytope.intCast = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx_int, z, rfl⟩
  rw [stdSimplex_def, TauCeti.interior_coordinateSimplex, Set.mem_ofPred_eq] at hx_int
  let j₀ : Fin d := ⟨0, hd⟩
  have hz0_pos : (0 : ℝ) < (z j₀ : ℝ) := hx_int.1 j₀
  have hz0_ge_one : (1 : ℤ) ≤ z j₀ := by
    have : (0 : ℤ) < z j₀ := by exact_mod_cast hz0_pos
    omega
  have hz_nonneg : ∀ j : Fin d, (0 : ℝ) ≤ (z j : ℝ) := fun j ↦ (hx_int.1 j).le
  have hle : (1 : ℝ) ≤ ∑ j : Fin d, (z j : ℝ) :=
    (show (1 : ℝ) ≤ (z j₀ : ℝ) by exact_mod_cast hz0_ge_one).trans
      (Finset.single_le_sum (fun j _ ↦ hz_nonneg j) (Finset.mem_univ j₀))
  have hlt : ∑ j : Fin d, (z j : ℝ) < 1 := by simpa [LatticePolytope.intCast_apply] using hx_int.2
  linarith

/-- Denominator-cleared Ehrhart series identity $(1 - X)^{d + 1} E_{\Delta_d}(X) = 1$ in
$\mathbb{R}⟦X⟧$. -/
theorem one_sub_X_pow_mul_ehrhartSeries_stdSimplex (d : ℕ) :
    (1 - PowerSeries.X) ^ (d + 1) * LatticePolytope.ehrhartSeries (stdSimplex d) = 1 := by
  have heq : LatticePolytope.ehrhartSeries (stdSimplex d) =
      PowerSeries.mk fun r ↦ ((d + r).choose d : ℝ) := by
    ext r
    rw [LatticePolytope.coeff_ehrhartSeries, PowerSeries.coeff_mk, ehrCount_stdSimplex,
      Nat.add_comm]
  rw [heq, mul_comm]
  exact PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℝ d

/-- Rational inverse formula $E_{\Delta_d}(X) = ((1 - X)^{d + 1})^{-1}$ in $\mathbb{R}⟦X⟧$. -/
theorem ehrhartSeries_stdSimplex_eq_inv (d : ℕ) :
    LatticePolytope.ehrhartSeries (stdSimplex d) =
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1))⁻¹ := by
  have hconst : PowerSeries.constantCoeff ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) ≠ 0 := by
    simp
  rw [PowerSeries.eq_inv_iff_mul_eq_one hconst, mul_comm]
  exact one_sub_X_pow_mul_ehrhartSeries_stdSimplex d

/-- The standard $d$-simplex has a rational Ehrhart series in the sense of
`LatticePolytope.HasEhrhartRationalSeries`. -/
theorem hasEhrhartRationalSeries_stdSimplex (d : ℕ) :
    LatticePolytope.HasEhrhartRationalSeries (stdSimplex d) :=
  LatticePolytope.hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_stdSimplex d) (h := 1) (by simp)
    (by simpa using one_sub_X_pow_mul_ehrhartSeries_stdSimplex d)

/-- The $h^*$-polynomial of the standard $d$-simplex equals $1$. -/
@[simp, grind =]
theorem hStarPoly_stdSimplex (d : ℕ) :
    LatticePolytope.hStarPoly (stdSimplex d) = 1 :=
  LatticePolytope.hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries
    (affineDim_stdSimplex d) (h := 1) (by simp)
    (by simpa using one_sub_X_pow_mul_ehrhartSeries_stdSimplex d)

/-! #### Toric coordinate algebra and `Proj` isomorphism for $\Delta_d$ -/

/-- Canonical bijection between `Fin (d + 1)` and the degree-$1$ lattice points of `stdSimplex d`,
sending $0$ to the origin and `j.succ` to the $j$-th standard basis vector $e_j$. -/
noncomputable def latticeSetStdSimplexOneEquiv (d : ℕ) :
    Fin (d + 1) ≃ LatticePolytope.latticeSet (stdSimplex d) 1 where
  toFun :=
    Fin.cases
      ⟨0, by rw [latticeSet_stdSimplex_one]; exact Set.mem_insert _ _⟩
      (fun j ↦ ⟨Pi.single j (1 : ℤ), by
        rw [latticeSet_stdSimplex_one]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩⟩)
  invFun z := by
    classical
    exact if h : ∃ j : Fin d, z.1 j = 1 then Fin.succ (Classical.choose h) else 0
  left_inv a := by
    classical
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · have hnot : ¬ ∃ k : Fin d, (0 : Fin d → ℤ) k = 1 := by
        rintro ⟨k, hk⟩; simp at hk
      change (if h : ∃ k : Fin d, (0 : Fin d → ℤ) k = 1 then
        Fin.succ (Classical.choose h) else 0) = 0
      exact dite_eq_right hnot
    · have hex : ∃ k : Fin d, (Pi.single j (1 : ℤ) : Fin d → ℤ) k = 1 := ⟨j, by simp⟩
      change (if h : ∃ k : Fin d, (Pi.single j (1 : ℤ) : Fin d → ℤ) k = 1 then
        Fin.succ (Classical.choose h) else 0) = j.succ
      rw [dite_eq_left hex]
      congr 1
      have hspec : (Pi.single j (1 : ℤ) : Fin d → ℤ) (Classical.choose hex) = 1 :=
        Classical.choose_spec hex
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at hspec
  right_inv z := by
    classical
    apply Subtype.ext
    have hz := z.2
    simp only [latticeSet_stdSimplex_one, Set.mem_insert_iff, Set.mem_range] at hz
    rcases hz with h0 | ⟨j, hj⟩
    · have hnot : ¬ ∃ k : Fin d, z.1 k = 1 := by
        rintro ⟨k, hk⟩; rw [h0] at hk; simp at hk
      have hinv : (if h : ∃ k : Fin d, z.1 k = 1 then Fin.succ (Classical.choose h) else 0) = 0 :=
        dite_eq_right hnot
      dsimp only
      rw [hinv, Fin.cases_zero, h0]
    · have hex : ∃ k : Fin d, z.1 k = 1 := ⟨j, by rw [← hj]; simp⟩
      have hinv : (if h : ∃ k : Fin d, z.1 k = 1 then Fin.succ (Classical.choose h) else 0) =
          Fin.succ (Classical.choose hex) :=
        dite_eq_left hex
      dsimp only
      rw [hinv, Fin.cases_succ]
      have hspec : (Pi.single j (1 : ℤ) : Fin d → ℤ) (Classical.choose hex) = 1 := by
        simpa [← hj] using Classical.choose_spec hex
      have hchoose : Classical.choose hex = j := by
        by_contra hne
        rw [Pi.single_eq_of_ne hne] at hspec
        norm_num at hspec
      rw [hchoose]
      exact hj

/-- `latticeSetStdSimplexOneEquiv d 0` is the origin $0 \in \mathbb{Z}^d$. -/
@[simp, grind =]
theorem coe_latticeSetStdSimplexOneEquiv_zero (d : ℕ) :
    (latticeSetStdSimplexOneEquiv d 0).1 = 0 := rfl

/-- `latticeSetStdSimplexOneEquiv d j.succ` is `Pi.single j 1`. -/
@[simp, grind =]
theorem coe_latticeSetStdSimplexOneEquiv_succ (d : ℕ) (j : Fin d) :
    (latticeSetStdSimplexOneEquiv d j.succ).1 = Pi.single j 1 := rfl

private noncomputable def stdSimplexFinsuppAddEquivCone (d : ℕ) :
    (Fin (d + 1) →₀ ℕ) ≃+
      polytopeConeMonoid (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d) where
  toFun s :=
    ⟨(∑ i : Fin (d + 1), s i, fun j : Fin d ↦ (s j.succ : ℤ)),
      mem_latticeSet_stdSimplex.mpr ⟨fun j ↦ Nat.cast_nonneg _, by
        change (∑ j : Fin d, (s j.succ : ℤ)) ≤ ((∑ i : Fin (d + 1), s i : ℕ) : ℤ)
        rw [Fin.sum_univ_succ, Nat.cast_add, Nat.cast_sum]
        have h0 : (0 : ℤ) ≤ (s 0 : ℤ) := Nat.cast_nonneg _
        omega⟩⟩
  invFun m :=
    Finsupp.equivFunOnFinite.symm <|
      Fin.cases (m.1.1 - ∑ j : Fin d, (m.1.2 j).toNat) (fun j ↦ (m.1.2 j).toNat)
  left_inv s := by
    ext i
    rw [Finsupp.coe_equivFunOnFinite_symm]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cases_zero, Int.toNat_natCast, Fin.sum_univ_succ, add_tsub_cancel_right]
    · simp only [Fin.cases_succ, Int.toNat_natCast]
  right_inv m := by
    rcases m with ⟨⟨r, v⟩, hv⟩
    rw [mem_polytopeConeMonoid, mem_latticeSet_stdSimplex] at hv
    have hsum_le : ∑ j : Fin d, (v j).toNat ≤ r := by
      have hcast : ((∑ j : Fin d, (v j).toNat : ℕ) : ℤ) = ∑ j : Fin d, v j := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hv.1 j)
      have h2 := hv.2
      change ∑ j : Fin d, v j ≤ (r : ℤ) at h2
      omega
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_succ, Fin.cases_zero,
        Fin.cases_succ]
      exact Nat.sub_add_cancel hsum_le
    · simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.cases_succ]
      exact Int.toNat_of_nonneg (hv.1 j)
  map_add' s t := by
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp [Finset.sum_add_distrib]
    · simp

private noncomputable def stdSimplexFreeMonoidAddEquivCone (d : ℕ) :
    (LatticePolytope.latticeSet (stdSimplex d) 1 →₀ ℕ) ≃+
      polytopeConeMonoid (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d) :=
  (Finsupp.domCongr (latticeSetStdSimplexOneEquiv d).symm).trans
    (stdSimplexFinsuppAddEquivCone d)

private lemma domCongr_stdSimplex_eq_polytopeEvalHom (k : Type*) [CommSemiring k] (d : ℕ) :
    (AddMonoidAlgebra.domCongr k k (stdSimplexFreeMonoidAddEquivCone d)).toAlgHom =
      polytopeEvalHom k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d) := by
  apply MvPolynomial.algHom_ext
  intro z
  obtain ⟨i, rfl⟩ := (latticeSetStdSimplexOneEquiv d).surjective z
  change (AddMonoidAlgebra.domCongr k k (stdSimplexFreeMonoidAddEquivCone d))
      (MvPolynomial.X (latticeSetStdSimplexOneEquiv d i)) =
    polytopeEvalHom k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d)
      (MvPolynomial.X (latticeSetStdSimplexOneEquiv d i))
  rw [polytopeEvalHom_X, MvPolynomial.X, MvPolynomial.monomial, AddMonoidAlgebra.lsingle_apply,
    AddMonoidAlgebra.domCongr_single, coneMonomial_def]
  congr 1
  change stdSimplexFinsuppAddEquivCone d
      (Finsupp.equivMapDomain (latticeSetStdSimplexOneEquiv d).symm
        (Finsupp.single (latticeSetStdSimplexOneEquiv d i) 1)) =
    ⟨(1, (latticeSetStdSimplexOneEquiv d i).1), (latticeSetStdSimplexOneEquiv d i).2⟩
  rw [Finsupp.equivMapDomain_single, Equiv.symm_apply_apply]
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · change (∑ a : Fin (d + 1), Finsupp.single i 1 a) = 1
    rw [Finset.sum_eq_single i] <;> simp +contextual
  · refine Fin.cases ?_ (fun a ↦ ?_) i
    · change ((Finsupp.single (0 : Fin (d + 1)) 1 j.succ : ℕ) : ℤ) =
        (latticeSetStdSimplexOneEquiv d 0).1 j
      rw [coe_latticeSetStdSimplexOneEquiv_zero, Pi.zero_apply]
      simp
    · change ((Finsupp.single a.succ 1 j.succ : ℕ) : ℤ) =
        (latticeSetStdSimplexOneEquiv d a.succ).1 j
      rw [coe_latticeSetStdSimplexOneEquiv_succ]
      by_cases hja : j = a
      · subst hja; simp
      · have hne : a.succ ≠ j.succ := fun h ↦ hja (Fin.succ_inj.mp h.symm)
        rw [Finsupp.single_eq_of_ne (Ne.symm hne), Nat.cast_zero, Pi.single_eq_of_ne hja]

/-- For every commutative semiring $k$ and $d \in \mathbb{N}$, the evaluation homomorphism
`polytopeEvalHom : S_{\Delta_d} → R_{\Delta_d}` is bijective. -/
theorem polytopeEvalHom_bijective_stdSimplex (k : Type*) [CommSemiring k] (d : ℕ) :
    Function.Bijective
      (polytopeEvalHom k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d)) := by
  rw [← domCongr_stdSimplex_eq_polytopeEvalHom k d]
  exact (AddMonoidAlgebra.domCongr k k (stdSimplexFreeMonoidAddEquivCone d)).bijective

/-- Canonical $k$-algebra isomorphism $S_{\Delta_d} \simeq_{\mathrm{alg}} R_{\Delta_d}$ whose
underlying algebra homomorphism is `polytopeEvalHom`. -/
noncomputable def stdSimplexEvalAlgEquiv (k : Type*) [CommSemiring k] (d : ℕ) :
    FreePolytopeAlgebra k (stdSimplex d) ≃ₐ[k]
      PolytopeRing k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d) :=
  AlgEquiv.ofBijective
    (polytopeEvalHom k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d))
    (polytopeEvalHom_bijective_stdSimplex k d)

/-- `stdSimplexEvalAlgEquiv` agrees pointwise with `polytopeEvalHom`. -/
@[simp, grind =]
theorem stdSimplexEvalAlgEquiv_apply (k : Type*) [CommSemiring k] (d : ℕ)
    (f : FreePolytopeAlgebra k (stdSimplex d)) :
    stdSimplexEvalAlgEquiv k d f =
      polytopeEvalHom k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d) f := rfl

/-- Canonical $k$-algebra isomorphism $R_{\Delta_d} \simeq_{\mathrm{alg}} k[X_0, \dots, X_d]$
identifying the toric coordinate ring of the standard $d$-simplex with the polynomial algebra in
$d + 1$ variables. -/
noncomputable def stdSimplexPolyAlgEquiv (k : Type*) [CommSemiring k] (d : ℕ) :
    PolytopeRing k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d) ≃ₐ[k]
      MvPolynomial (Fin (d + 1)) k :=
  (stdSimplexEvalAlgEquiv k d).symm.trans
    (MvPolynomial.renameEquiv k (latticeSetStdSimplexOneEquiv d).symm)

/-- Pointwise characterization of `(stdSimplexPolyAlgEquiv k d).symm` on generators $X_0$ and
$X_{j + 1}$. -/
@[simp, grind =]
theorem stdSimplexPolyAlgEquiv_symm_X (k : Type*) [CommSemiring k] (d : ℕ) (i : Fin (d + 1)) :
    (stdSimplexPolyAlgEquiv k d).symm (MvPolynomial.X i) =
      coneMonomial k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d) 1
        (latticeSetStdSimplexOneEquiv d i).1 (latticeSetStdSimplexOneEquiv d i).2 := by
  simp [stdSimplexPolyAlgEquiv]

private lemma inv_stdSimplexEvalAlgEquiv_mem_homogeneous (k : Type*) [CommSemiring k] (d : ℕ)
    {n : ℕ} {x : PolytopeRing k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d)}
    (hx : x ∈ polytopeGrading k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d) n) :
    (stdSimplexEvalAlgEquiv k d).symm x ∈
      MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (stdSimplex d) 1) k n := by
  have heq : ⇑(stdSimplexEvalAlgEquiv k d).symm =
      ⇑(AddMonoidAlgebra.domCongr k k (stdSimplexFreeMonoidAddEquivCone d).symm) := by
    have h1 : (stdSimplexEvalAlgEquiv k d).toAlgHom =
        (AddMonoidAlgebra.domCongr k k (stdSimplexFreeMonoidAddEquivCone d)).toAlgHom :=
      (domCongr_stdSimplex_eq_polytopeEvalHom k d).symm
    have h2 : stdSimplexEvalAlgEquiv k d =
        AddMonoidAlgebra.domCongr k k (stdSimplexFreeMonoidAddEquivCone d) :=
      AlgEquiv.ext fun p ↦ AlgHom.congr_fun h1 p
    rw [h2]
    rfl
  rw [heq, MvPolynomial.mem_homogeneousSubmodule]
  intro s hs
  have hs' : s ∈ (AddMonoidAlgebra.domCongr k k
      (stdSimplexFreeMonoidAddEquivCone d).symm x).coeff.support :=
    Finsupp.mem_support_iff.mpr hs
  let m := stdSimplexFreeMonoidAddEquivCone d s
  have hm_supp : m ∈ x.coeff.support := by
    rw [Finsupp.mem_support_iff] at hs' ⊢
    simpa [m, AddMonoidAlgebra.coeff_domCongr] using hs'
  have hdeg : m.1.1 = n := hx m hm_supp
  rw [← hdeg]
  change s.weight (fun _ ↦ 1) =
    ∑ i : Fin (d + 1), Finsupp.equivMapDomain (latticeSetStdSimplexOneEquiv d).symm s i
  rw [Finsupp.weight_apply]
  simp only [nsmul_eq_mul, mul_one]
  let t : Fin (d + 1) →₀ ℕ := Finsupp.equivMapDomain (latticeSetStdSimplexOneEquiv d).symm s
  have ht : ∑ i : Fin (d + 1), t i = t.sum (fun _ e ↦ e) :=
    (Finsupp.sum_fintype t (fun _ e ↦ e) (fun _ ↦ rfl)).symm
  rw [ht]
  simpa [t, Finsupp.equivMapDomain_eq_mapDomain] using
    (Finsupp.sum_mapDomain_index_addMonoidHom (f := (latticeSetStdSimplexOneEquiv d).symm)
      (h := fun _ ↦ AddMonoidHom.id ℕ) (s := s)).symm

private noncomputable def stdSimplexInvGradedHom (k : Type*) [CommRing k] (d : ℕ) :
    let _ : GradedAlgebra
        (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (stdSimplex d) 1) k) :=
      MvPolynomial.gradedAlgebra
    polytopeGrading k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (stdSimplex d) 1) k :=
  let _ : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (stdSimplex d) 1) k) :=
    MvPolynomial.gradedAlgebra
  { toRingHom := (stdSimplexEvalAlgEquiv k d).symm.toRingHom
    map_mem := fun hx ↦ inv_stdSimplexEvalAlgEquiv_mem_homogeneous k d hx }

/-- Over any commutative ring $k$, the projective toric embedding
$\nu_{\Delta_d} : \mathrm{Proj}\, R_{\Delta_d} \to \mathrm{Proj}\, S_{\Delta_d}$ of the standard
$d$-simplex is an isomorphism of schemes. -/
theorem isIso_toricProjEmbedding_stdSimplex (k : Type*) [CommRing k] (d : ℕ) :
    let _ : GradedAlgebra
        (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (stdSimplex d) 1) k) :=
      MvPolynomial.gradedAlgebra
    CategoryTheory.IsIso
      (toricProjEmbedding k (stdSimplex_nonempty d) (convex_stdSimplex d)
        (isNormalLatticePolytope_stdSimplex d)) := by
  let _ : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (stdSimplex d) 1) k) :=
    MvPolynomial.gradedAlgebra
  let f := (polytopeEvalGradedHom k (stdSimplex d) (stdSimplex_nonempty d)
    (convex_stdSimplex d)).toGradedRingHom
  let g := stdSimplexInvGradedHom k d
  have hfg : Function.RightInverse g f := (stdSimplexEvalAlgEquiv k d).apply_symm_apply
  have hgf : Function.LeftInverse g f := (stdSimplexEvalAlgEquiv k d).symm_apply_apply
  let iso := AlgebraicGeometry.Proj.mapIso f g hfg hgf
  have heq : toricProjEmbedding k (stdSimplex_nonempty d) (convex_stdSimplex d)
      (isNormalLatticePolytope_stdSimplex d) = iso.hom := by
    rw [AlgebraicGeometry.Proj.mapIso_hom]
    exact AlgebraicGeometry.Proj.map_congr rfl _ _
  rw [heq]
  infer_instance

/-- Scheme isomorphism $\mathrm{Proj}\, R_{\Delta_d} \cong \mathbb{P}^d_k$ over any commutative
ring $k$. -/
@[no_expose]
noncomputable def stdSimplexProjIsoProjectiveSpace (k : Type*) [CommRing k] (d : ℕ) :
    AlgebraicGeometry.Proj
        (polytopeGrading k (stdSimplex d) (stdSimplex_nonempty d) (convex_stdSimplex d)) ≅
      AlgebraicGeometry.projectiveSpace k d :=
  let _ : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (stdSimplex d) 1) k) :=
    MvPolynomial.gradedAlgebra
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k) :=
    MvPolynomial.gradedAlgebra
  let f₁ := (polytopeEvalGradedHom k (stdSimplex d) (stdSimplex_nonempty d)
    (convex_stdSimplex d)).toGradedRingHom
  let g₁ := stdSimplexInvGradedHom k d
  let iso₁ := AlgebraicGeometry.Proj.mapIso f₁ g₁
    (stdSimplexEvalAlgEquiv k d).apply_symm_apply
    (stdSimplexEvalAlgEquiv k d).symm_apply_apply
  let f₂ : MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k →+*ᵍ
      MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (stdSimplex d) 1) k :=
    { toRingHom := (MvPolynomial.renameEquiv k (latticeSetStdSimplexOneEquiv d)).toRingHom
      map_mem := fun hx ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous }
  let g₂ : MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (stdSimplex d) 1) k →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (d + 1)) k :=
    { toRingHom := (MvPolynomial.renameEquiv k (latticeSetStdSimplexOneEquiv d).symm).toRingHom
      map_mem := fun hx ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous }
  let iso₂ := AlgebraicGeometry.Proj.mapIso f₂ g₂
    (MvPolynomial.renameEquiv k (latticeSetStdSimplexOneEquiv d)).apply_symm_apply
    (MvPolynomial.renameEquiv k (latticeSetStdSimplexOneEquiv d)).symm_apply_apply
  iso₁ ≪≫ iso₂ ≪≫ AlgebraicGeometry.coordProjectiveSpaceFinIsoProjectiveSpace k d

end SimplexClassicalAndToric

/-! ### 2. Standard $d$-Simplex $\Delta_d$: Refined Ehrhart Series and $q$-Binomials -/

section SimplexRefinedEhrhart

/-- The symmetric all-ones weight vector $(1, \dots, 1) \in \mathbb{Z}^d$. -/
def onesWeight (d : ℕ) : Fin d → ℤ := fun _ ↦ 1

/-- Definitional unfolding of `onesWeight`. -/
theorem onesWeight_def (d : ℕ) : onesWeight d = fun _ ↦ 1 := rfl

/-- Coordinate evaluation of `onesWeight`. -/
@[simp, grind =]
theorem onesWeight_apply (d : ℕ) (j : Fin d) : onesWeight d j = 1 := rfl

/-- The dot product with `onesWeight d` sums all coordinates. -/
@[simp, grind =]
theorem intDot_onesWeight {d : ℕ} (v : Fin d → ℤ) :
    intDot v (onesWeight d) = ∑ j : Fin d, v j := by
  simp [intDot_def]

/-- The generic staircase weight vector $(1, 2, \dots, d) \in \mathbb{Z}^d$, given in $0$-based
indexing by $j \mapsto j + 1$. -/
def staircaseWeight (d : ℕ) : Fin d → ℤ := fun j ↦ (j.1 : ℤ) + 1

/-- Definitional unfolding of `staircaseWeight`. -/
theorem staircaseWeight_def (d : ℕ) : staircaseWeight d = fun j ↦ (j.1 : ℤ) + 1 := rfl

/-- Coordinate evaluation of `staircaseWeight`. -/
@[simp, grind =]
theorem staircaseWeight_apply {d : ℕ} (j : Fin d) : staircaseWeight d j = (j.1 : ℤ) + 1 := rfl

/-! #### General refined Ehrhart series of $\Delta_d$ -/

private noncomputable def geomLaurentSeries (m : ℤ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun k : ℕ ↦ LaurentPolynomial.T ((k : ℤ) * m)

private lemma one_sub_C_T_mul_geomLaurentSeries (m : ℤ) :
    (1 - PowerSeries.C (LaurentPolynomial.T m) * PowerSeries.X) * geomLaurentSeries m = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc]
  cases n with
  | zero => simp [geomLaurentSeries]
  | succ n =>
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      geomLaurentSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), ← LaurentPolynomial.T_add]
    have hexp : ((n + 1 : ℕ) : ℤ) * m = m + (n : ℤ) * m := by push_cast; ring
    rw [hexp, sub_self]

private lemma refinedEhrhartSeries_stdSimplex_succ (d : ℕ) (a : Fin (d + 1) → ℤ) :
    refinedEhrhartSeries (stdSimplex (d + 1)) a =
      geomLaurentSeries (a 0) * refinedEhrhartSeries (stdSimplex d) (Fin.tail a) := by
  classical
  ext r
  rw [coeff_refinedEhrhartSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k (geomLaurentSeries (a 0)) *
        PowerSeries.coeff l (refinedEhrhartSeries (stdSimplex d) (Fin.tail a)))]
  have hf_succ : (LatticePolytope.latticeSet (stdSimplex (d + 1)) r).Finite :=
    LatticePolytope.finite_latticeSet_of_isBounded (isBounded_stdSimplex (d + 1)) r
  have hf_d : ∀ k : ℕ, (LatticePolytope.latticeSet (stdSimplex d) (r - k)).Finite :=
    fun k ↦ LatticePolytope.finite_latticeSet_of_isBounded (isBounded_stdSimplex d) (r - k)
  have hpoly :
      sliceLaurentPoly (stdSimplex (d + 1)) a r =
        ∑ k ∈ Finset.range (r + 1),
          PowerSeries.coeff k (geomLaurentSeries (a 0)) *
            PowerSeries.coeff (r - k) (refinedEhrhartSeries (stdSimplex d) (Fin.tail a)) := by
    rw [sliceLaurentPoly_eq_sum_of_finite hf_succ]
    have hsigma :
        (∑ v ∈ hf_succ.toFinset, (LaurentPolynomial.T (intDot v a) : LaurentPolynomial ℤ)) =
          ∑ k ∈ Finset.range (r + 1),
            ∑ w ∈ (hf_d k).toFinset,
              (LaurentPolynomial.T ((k : ℤ) * a 0 + intDot w (Fin.tail a)) :
                LaurentPolynomial ℤ) := by
      have hS := Finset.sum_sigma (Finset.range (r + 1)) (fun k ↦ (hf_d k).toFinset)
        (fun p ↦ (LaurentPolynomial.T ((p.1 : ℤ) * a 0 + intDot p.2 (Fin.tail a)) :
          LaurentPolynomial ℤ))
      rw [← hS]
      refine Finset.sum_bij'
        (fun (v : Fin (d + 1) → ℤ) _ ↦ (⟨(v 0).toNat, Fin.tail v⟩ : Σ _ : ℕ, Fin d → ℤ))
        (fun (p : Σ _ : ℕ, Fin d → ℤ) _ ↦ Fin.cons (p.1 : ℤ) p.2)
        (fun v hv ↦ by
          rw [Set.Finite.mem_toFinset, mem_latticeSet_stdSimplex] at hv
          have hv0 : 0 ≤ v 0 := hv.1 0
          have hv0_le : v 0 ≤ (r : ℤ) :=
            (Finset.single_le_sum (fun j _ ↦ hv.1 j) (Finset.mem_univ 0)).trans hv.2
          have hklt : (v 0).toNat < r + 1 := by omega
          rw [Finset.mem_sigma, Finset.mem_range, Set.Finite.mem_toFinset,
            mem_latticeSet_stdSimplex]
          refine ⟨hklt, fun i ↦ hv.1 i.succ, ?_⟩
          have hsum := hv.2
          rw [Fin.sum_univ_succ] at hsum
          change ∑ i : Fin d, v i.succ ≤ ((r - (v 0).toNat : ℕ) : ℤ)
          omega)
        (fun p hp ↦ by
          rw [Finset.mem_sigma, Finset.mem_range, Set.Finite.mem_toFinset,
            mem_latticeSet_stdSimplex] at hp
          rw [Set.Finite.mem_toFinset, mem_latticeSet_stdSimplex]
          refine ⟨fun j ↦ ?_, ?_⟩
          · refine Fin.cases ?_ (fun i ↦ ?_) j
            · exact Nat.cast_nonneg p.1
            · exact hp.2.1 i
          · rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            have := hp.2.2
            omega)
        (fun v hv ↦ by
          rw [Set.Finite.mem_toFinset, mem_latticeSet_stdSimplex] at hv
          funext j
          refine Fin.cases ?_ (fun _ ↦ rfl) j
          change ((v 0).toNat : ℤ) = v 0
          exact Int.toNat_of_nonneg (hv.1 0))
        (fun p _ ↦ by
          rcases p with ⟨k, w⟩
          simp)
        (fun v hv ↦ by
          rw [Set.Finite.mem_toFinset, mem_latticeSet_stdSimplex] at hv
          have hv0 : (v 0) = ((v 0).toNat : ℤ) := (Int.toNat_of_nonneg (hv.1 0)).symm
          have hdot : intDot v a =
              ((v 0).toNat : ℤ) * a 0 + intDot (Fin.tail v) (Fin.tail a) := by
            rw [intDot_def, Fin.sum_univ_succ, ← hv0]
            rfl
          rw [hdot])
    rw [hsigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [geomLaurentSeries, PowerSeries.coeff_mk, coeff_refinedEhrhartSeries,
      sliceLaurentPoly_eq_sum_of_finite (hf_d k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← LaurentPolynomial.T_add]
  exact congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff _) hpoly

/-- Denominator-cleared refined Ehrhart series identity for the standard $d$-simplex and an
arbitrary integer weight vector $a \in \mathbb{Z}^d$:
$$
  (1 - X) \left(\prod_{j = 1}^d (1 - T(a_j) X)\right) E^a_{\Delta_d}(X) = 1
$$
in $(\mathbb{Z}[T; T^{-1}])⟦X⟧$. -/
theorem one_sub_mul_prod_mul_refinedEhrhartSeries_stdSimplex (d : ℕ) (a : Fin d → ℤ) :
    (1 - PowerSeries.X) *
        (∏ j : Fin d, (1 - PowerSeries.C (LaurentPolynomial.T (a j)) * PowerSeries.X)) *
        refinedEhrhartSeries (stdSimplex d) a = 1 := by
  induction d with
  | zero =>
    have h0 : refinedEhrhartSeries (stdSimplex 0) a = PowerSeries.mk 1 := by
      ext r
      rw [coeff_refinedEhrhartSeries, PowerSeries.coeff_mk, Pi.one_apply]
      have hf : (LatticePolytope.latticeSet (stdSimplex 0) r).Finite :=
        LatticePolytope.finite_latticeSet_of_isBounded (isBounded_stdSimplex 0) r
      rw [sliceLaurentPoly_eq_sum_of_finite hf]
      have hfin : hf.toFinset = {0} := by
        ext z
        simp only [Set.Finite.mem_toFinset, mem_latticeSet_stdSimplex, IsEmpty.forall_iff,
          Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_nonneg, and_self,
          Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim z 0, fun _ ↦ trivial⟩
      rw [hfin, Finset.sum_singleton, intDot_zero_left, LaurentPolynomial.T_zero]
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, h0, mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one (LaurentPolynomial ℤ)
  | succ d ih =>
    rw [Fin.prod_univ_succ, refinedEhrhartSeries_stdSimplex_succ]
    calc
      (1 - PowerSeries.X) *
          ((1 - PowerSeries.C (LaurentPolynomial.T (a 0)) * PowerSeries.X) *
            ∏ i : Fin d,
              (1 - PowerSeries.C (LaurentPolynomial.T (a i.succ)) * PowerSeries.X)) *
          (geomLaurentSeries (a 0) * refinedEhrhartSeries (stdSimplex d) (Fin.tail a))
        = ((1 - PowerSeries.C (LaurentPolynomial.T (a 0)) * PowerSeries.X) *
            geomLaurentSeries (a 0)) *
          ((1 - PowerSeries.X) *
            (∏ i : Fin d,
              (1 - PowerSeries.C (LaurentPolynomial.T (Fin.tail a i)) * PowerSeries.X)) *
            refinedEhrhartSeries (stdSimplex d) (Fin.tail a)) := by
          simp only [Fin.tail]; ring
      _ = 1 * 1 := by rw [one_sub_C_T_mul_geomLaurentSeries, ih (Fin.tail a)]
      _ = 1 := mul_one 1

private lemma powerSeries_prod_inv {K ι : Type*} [Field K] (s : Finset ι) (f : ι → PowerSeries K) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.mul_inv_rev, ih, mul_comm]

/-- Rational inverse-product formula for the refined Ehrhart series of the standard $d$-simplex
over the fraction field $\mathrm{Frac}(\mathbb{Z}[T; T^{-1}])$ for any $a \in \mathbb{Z}^d$:
$$
  E^a_{\Delta_d}(X) = (1 - X)^{-1} \prod_{j = 1}^d (1 - T(a_j) X)^{-1}.
$$ -/
theorem map_refinedEhrhartSeries_stdSimplex (d : ℕ) (a : Fin d → ℤ) :
    (refinedEhrhartSeries (stdSimplex d) a).map
        (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))) =
      (1 - PowerSeries.X)⁻¹ *
        ∏ j : Fin d,
          (1 - PowerSeries.C
            (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
              (LaurentPolynomial.T (a j))) * PowerSeries.X)⁻¹ := by
  let K := FractionRing (LaurentPolynomial ℤ)
  let φ := algebraMap (LaurentPolynomial ℤ) K
  have hmul := congrArg (PowerSeries.map φ)
    (one_sub_mul_prod_mul_refinedEhrhartSeries_stdSimplex d a)
  simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_prod, PowerSeries.map_C] at hmul
  let D : PowerSeries K :=
    (1 - PowerSeries.X) *
      ∏ j : Fin d, (1 - PowerSeries.C (φ (LaurentPolynomial.T (a j))) * PowerSeries.X)
  have hD : PowerSeries.constantCoeff D ≠ 0 := by simp [D]
  have hinv : (refinedEhrhartSeries (stdSimplex d) a).map φ = D⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hD, mul_comm]
    exact hmul
  rw [hinv]
  dsimp only [D]
  rw [PowerSeries.mul_inv_rev, mul_comm, powerSeries_prod_inv]

/-! #### Symmetric weight $a = (1, \dots, 1)$ -/

/-- For $d \ge 1$ and $0 \le k \le r$, the hyperplane slice of $r \Delta_d$ with coordinate sum $k$
contains $\binom{k + d - 1}{d - 1}$ lattice points. -/
theorem sliceCount_stdSimplex_ones {d : ℕ} (hd : 1 ≤ d) (r : ℕ) {k : ℤ}
    (hk0 : 0 ≤ k) (hkr : k ≤ (r : ℤ)) :
    sliceCount (stdSimplex d) (onesWeight d) r k = (k.toNat + d - 1).choose (d - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hbij : sliceSet (stdSimplex (m + 1)) (onesWeight (m + 1)) r k ≃
      LatticePolytope.latticeSet (stdSimplex m) k.toNat :=
    { toFun := fun v ↦
        ⟨Fin.tail v.1, mem_latticeSet_stdSimplex.mpr ⟨fun i ↦
          (mem_latticeSet_stdSimplex.mp v.2.1).1 i.succ, by
          have hv0 := (mem_latticeSet_stdSimplex.mp v.2.1).1 0
          have hsum : ∑ j : Fin (m + 1), v.1 j = k := by
            simpa [intDot_onesWeight] using v.2.2
          rw [Fin.sum_univ_succ] at hsum
          change ∑ i : Fin m, v.1 i.succ ≤ (k.toNat : ℤ)
          omega⟩⟩
      invFun := fun w ↦
        ⟨Fin.cons (k - ∑ i : Fin m, w.1 i) w.1,
          ⟨mem_latticeSet_stdSimplex.mpr ⟨fun j ↦ by
            refine Fin.cases ?_ (fun i ↦ (mem_latticeSet_stdSimplex.mp w.2).1 i) j
            have hw := (mem_latticeSet_stdSimplex.mp w.2).2
            change 0 ≤ k - ∑ i : Fin m, w.1 i
            omega, by
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            omega⟩, by
            rw [intDot_onesWeight, Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            omega⟩⟩
      left_inv := fun v ↦ by
        have hsum : ∑ j : Fin (m + 1), v.1 j = k := by
          simpa [intDot_onesWeight] using v.2.2
        rw [Fin.sum_univ_succ] at hsum
        apply Subtype.ext
        funext j
        refine Fin.cases ?_ (fun _ ↦ rfl) j
        change k - ∑ i : Fin m, v.1 i.succ = v.1 0
        omega
      right_inv := fun w ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [sliceCount_def, ← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_coe_set_eq,
    ← LatticePolytope.ehrCount_def, ehrCount_stdSimplex,
    show m + 1 - 1 = m by omega, show k.toNat + (m + 1) - 1 = k.toNat + m by omega]

/-- Outside the range $0 \le k \le r$, `sliceCount (stdSimplex d) (onesWeight d) r k` vanishes. -/
theorem sliceCount_stdSimplex_ones_eq_zero_of_out {d r : ℕ} {k : ℤ}
    (hk : k < 0 ∨ (r : ℤ) < k) :
    sliceCount (stdSimplex d) (onesWeight d) r k = 0 := by
  have hempty : sliceSet (stdSimplex d) (onesWeight d) r k = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro v ⟨hv, hdot⟩
    rw [mem_latticeSet_stdSimplex] at hv
    rw [intDot_onesWeight] at hdot
    have h0 : 0 ≤ ∑ j : Fin d, v j := Finset.sum_nonneg fun j _ ↦ hv.1 j
    have hr := hv.2
    omega
  rw [sliceCount_def, hempty, Set.ncard_empty]

/-- Explicit expansion of `sliceLaurentPoly (stdSimplex d) (onesWeight d) r` for $d \ge 1$:
$$
  L^{(1, \dots, 1)}_{\Delta_d, r}(q) = \sum_{k = 0}^r \binom{k + d - 1}{d - 1} q^k.
$$ -/
theorem sliceLaurentPoly_stdSimplex_ones {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    sliceLaurentPoly (stdSimplex d) (onesWeight d) r =
      ∑ k ∈ Finset.range (r + 1),
        LaurentPolynomial.C (((k + d - 1).choose (d - 1) : ℕ) : ℤ) *
          LaurentPolynomial.T (k : ℤ) := by
  ext m
  rw [coeff_sliceLaurentPoly (isBounded_stdSimplex d), AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply']
  simp_rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hm : 0 ≤ m ∧ m ≤ (r : ℤ)
  · rw [sliceCount_stdSimplex_ones hd r hm.1 hm.2, Finset.sum_eq_single m.toNat]
    · have hcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm.1
      rw [ite_eq_left hcast]
    · intro k _ hkm
      rw [ite_eq_right]
      omega
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [sliceCount_stdSimplex_ones_eq_zero_of_out (by omega), Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [ite_eq_right]
    have := Finset.mem_range.mp hk
    omega

/-- Hockey-stick / Pascal identity specializing $L^{(1, \dots, 1)}_{\Delta_d, r}(1)$ to
$\binom{r + d}{d}$ for $d \ge 1$. -/
theorem sum_choose_ones_eq_choose {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (k + d - 1).choose (d - 1) = (r + d).choose d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simpa [Nat.add_assoc] using sum_range_add_choose r m

/-- Denominator-cleared refined Ehrhart series for `onesWeight d`:
$(1 - X)(1 - T(1) X)^d E^{(1, \dots, 1)}_{\Delta_d}(X) = 1$ in $(\mathbb{Z}[T; T^{-1}])⟦X⟧$. -/
theorem one_sub_mul_refinedEhrhartSeries_stdSimplex_ones (d : ℕ) :
    (1 - PowerSeries.X) *
        (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) ^ d *
        refinedEhrhartSeries (stdSimplex d) (onesWeight d) = 1 := by
  simpa [onesWeight_def] using
    one_sub_mul_prod_mul_refinedEhrhartSeries_stdSimplex d (onesWeight d)

/-- Fraction-field formula for the refined Ehrhart series of $\Delta_d$ with weight
$(1, \dots, 1)$:
$$
  E^{(1, \dots, 1)}_{\Delta_d}(X) = ((1 - X)(1 - T(1) X)^d)^{-1}.
$$ -/
theorem map_refinedEhrhartSeries_stdSimplex_ones (d : ℕ) :
    (refinedEhrhartSeries (stdSimplex d) (onesWeight d)).map
        (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))) =
      ((1 - PowerSeries.X) *
        (1 - PowerSeries.C
          (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
            (LaurentPolynomial.T 1)) * PowerSeries.X) ^ d)⁻¹ := by
  let K := FractionRing (LaurentPolynomial ℤ)
  let φ := algebraMap (LaurentPolynomial ℤ) K
  have hmul := congrArg (PowerSeries.map φ) (one_sub_mul_refinedEhrhartSeries_stdSimplex_ones d)
  simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_pow, PowerSeries.map_C] at hmul
  have hconst : PowerSeries.constantCoeff
      ((1 - PowerSeries.X : PowerSeries K) *
        (1 - PowerSeries.C (φ (LaurentPolynomial.T 1)) * PowerSeries.X) ^ d) ≠ 0 := by simp
  rw [PowerSeries.eq_inv_iff_mul_eq_one hconst, mul_comm]
  exact hmul

/-- Laurent-series division formula for $E^{(1, \dots, 1)}_{\Delta_d}(X)$ over
$\mathrm{Frac}(\mathbb{Z}[T; T^{-1}])$. -/
theorem coe_map_refinedEhrhartSeries_stdSimplex_ones (d : ℕ) :
    (((refinedEhrhartSeries (stdSimplex d) (onesWeight d)).map
        (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))) :
        PowerSeries (FractionRing (LaurentPolynomial ℤ))) :
        LaurentSeries (FractionRing (LaurentPolynomial ℤ))) =
      1 / (((1 - PowerSeries.X : PowerSeries (FractionRing (LaurentPolynomial ℤ))) *
        (1 - PowerSeries.C
          (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
            (LaurentPolynomial.T 1)) * PowerSeries.X) ^ d :
        PowerSeries (FractionRing (LaurentPolynomial ℤ))) :
        LaurentSeries (FractionRing (LaurentPolynomial ℤ))) := by
  let K := FractionRing (LaurentPolynomial ℤ)
  let φ := algebraMap (LaurentPolynomial ℤ) K
  let D : PowerSeries K :=
    (1 - PowerSeries.X) * (1 - PowerSeries.C (φ (LaurentPolynomial.T 1)) * PowerSeries.X) ^ d
  have hmul : D * (refinedEhrhartSeries (stdSimplex d) (onesWeight d)).map φ = 1 := by
    simpa [D] using congrArg (PowerSeries.map φ)
      (one_sub_mul_refinedEhrhartSeries_stdSimplex_ones d)
  have hD0 : D ≠ 0 := fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    simp [D] at hc
  have hDl0 : (D : LaurentSeries K) ≠ 0 := fun h ↦
    hD0 (HahnSeries.ofPowerSeries_injective (h.trans PowerSeries.coe_zero.symm))
  rw [eq_div_iff hDl0, mul_comm, ← PowerSeries.coe_mul, hmul, PowerSeries.coe_one]

/-! #### Staircase weight $a = (1, 2, \dots, d)$ and the $q$-binomial theorem -/

/-- For the staircase weight $a = (1, 2, \dots, d)$, the slice Laurent polynomial of `stdSimplex d`
at dilation $r$ equals the Gaussian $q$-binomial coefficient $\binom{r + d}{d}_q$ in
$\mathbb{Z}[T; T^{-1}]$ with $q = T(1)$ for all $d, r \in \mathbb{N}$. -/
theorem sliceLaurentPoly_stdSimplex_staircase (d r : ℕ) :
    sliceLaurentPoly (stdSimplex d) (staircaseWeight d) r =
      QAnalogue.qBinom (LaurentPolynomial.T 1) (r + d) d := by
  classical
  induction d generalizing r with
  | zero =>
    rw [QAnalogue.qBinom_zero_right]
    have hf : (LatticePolytope.latticeSet (stdSimplex 0) r).Finite :=
      LatticePolytope.finite_latticeSet_of_isBounded (isBounded_stdSimplex 0) r
    rw [sliceLaurentPoly_eq_sum_of_finite hf]
    have hfin : hf.toFinset = {0} := by
      ext z
      simp only [Set.Finite.mem_toFinset, mem_latticeSet_stdSimplex, IsEmpty.forall_iff,
        Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_nonneg, and_self,
        Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim z 0, fun _ ↦ trivial⟩
    rw [hfin, Finset.sum_singleton, intDot_zero_left, LaurentPolynomial.T_zero]
  | succ d ih_d =>
    induction r with
    | zero =>
      rw [Nat.zero_add, sliceLaurentPoly_zero_of_nonempty (stdSimplex_nonempty (d + 1)),
        QAnalogue.qBinom_self]
    | succ r ih_r =>
      let hf_succ := LatticePolytope.finite_latticeSet_of_isBounded
        (isBounded_stdSimplex (d + 1)) (r + 1)
      let hf_r := LatticePolytope.finite_latticeSet_of_isBounded
        (isBounded_stdSimplex (d + 1)) r
      let hf_d := LatticePolytope.finite_latticeSet_of_isBounded
        (isBounded_stdSimplex d) (r + 1)
      rw [sliceLaurentPoly_eq_sum_of_finite hf_succ,
        ← Finset.sum_filter_add_sum_filter_not hf_succ.toFinset
          (fun v : Fin (d + 1) → ℤ ↦ ∑ j : Fin (d + 1), v j ≤ (r : ℤ))
          (fun v : Fin (d + 1) → ℤ ↦
            (LaurentPolynomial.T (intDot v (staircaseWeight (d + 1))) : LaurentPolynomial ℤ))]
      have hfilt_le :
          hf_succ.toFinset.filter (fun v : Fin (d + 1) → ℤ ↦ ∑ j, v j ≤ (r : ℤ)) =
            hf_r.toFinset := by
        ext v
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_latticeSet_stdSimplex]
        exact ⟨fun ⟨⟨h0, _⟩, hle⟩ ↦ ⟨h0, hle⟩,
          fun ⟨h0, hle⟩ ↦ ⟨⟨h0, hle.trans (by push_cast; omega)⟩, hle⟩⟩
      have hpart1 :
          (∑ v ∈ hf_succ.toFinset.filter (fun v : Fin (d + 1) → ℤ ↦ ∑ j, v j ≤ (r : ℤ)),
            (LaurentPolynomial.T (intDot v (staircaseWeight (d + 1))) :
              LaurentPolynomial ℤ)) =
          QAnalogue.qBinom (LaurentPolynomial.T 1) (r + (d + 1)) (d + 1) := by
        rw [hfilt_le, ← sliceLaurentPoly_eq_sum_of_finite hf_r, ih_r]
      have hpart2 :
          (∑ v ∈ hf_succ.toFinset.filter (fun v : Fin (d + 1) → ℤ ↦ ¬ ∑ j, v j ≤ (r : ℤ)),
            (LaurentPolynomial.T (intDot v (staircaseWeight (d + 1))) :
              LaurentPolynomial ℤ)) =
          LaurentPolynomial.T 1 ^ (r + 1) *
            QAnalogue.qBinom (LaurentPolynomial.T 1) (r + 1 + d) d := by
        rw [← ih_d (r + 1), sliceLaurentPoly_eq_sum_of_finite hf_d,
          Finset.mul_sum (s := hf_d.toFinset)
            (f := fun w : Fin d → ℤ ↦
              (LaurentPolynomial.T (intDot w (staircaseWeight d)) : LaurentPolynomial ℤ))
            (a := (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ (r + 1))]
        refine Finset.sum_bij'
          (fun (v : Fin (d + 1) → ℤ) _ ↦ Fin.tail v)
          (fun (w : Fin d → ℤ) _ ↦ Fin.cons (((r + 1 : ℕ) : ℤ) - ∑ i : Fin d, w i) w)
          (fun v hv ↦ by
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset,
              mem_latticeSet_stdSimplex] at hv ⊢
            refine ⟨fun i ↦ hv.1.1 i.succ, ?_⟩
            have hv0 := hv.1.1 0
            have hsum := hv.1.2
            rw [Fin.sum_univ_succ] at hsum
            change ∑ i : Fin d, v i.succ ≤ ((r + 1 : ℕ) : ℤ)
            omega)
          (fun w hw ↦ by
            simp only [Set.Finite.mem_toFinset, mem_latticeSet_stdSimplex] at hw
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_latticeSet_stdSimplex]
            have hsum_cons : ∑ j : Fin (d + 1),
                Fin.cons (((r + 1 : ℕ) : ℤ) - ∑ i : Fin d, w i) w j = ((r + 1 : ℕ) : ℤ) := by
              rw [Fin.sum_univ_succ, Fin.cons_zero]
              simp only [Fin.cons_succ]
              omega
            refine ⟨⟨fun j ↦ ?_, hsum_cons.le⟩, ?_⟩
            · refine Fin.cases ?_ (fun i ↦ hw.1 i) j
              have hle := hw.2
              simp only [Fin.cons_zero]
              omega
            · rw [hsum_cons]
              omega)
          (fun v hv ↦ by
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset,
              mem_latticeSet_stdSimplex] at hv
            have hsum_eq : ∑ j : Fin (d + 1), v j = ((r + 1 : ℕ) : ℤ) := by
              have := hv.1.2; have := hv.2; push_cast at *; omega
            rw [Fin.sum_univ_succ] at hsum_eq
            funext j
            refine Fin.cases ?_ (fun _ ↦ rfl) j
            change ((r + 1 : ℕ) : ℤ) - ∑ i : Fin d, v i.succ = v 0
            omega)
          (fun _ _ ↦ funext fun _ ↦ rfl)
          (fun v hv ↦ ?_)
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_latticeSet_stdSimplex] at hv
        have hsum_eq : ∑ j : Fin (d + 1), v j = ((r + 1 : ℕ) : ℤ) := by
          have := hv.1.2; have := hv.2; push_cast at *; omega
        have hdot : intDot v (staircaseWeight (d + 1)) =
            ((r + 1 : ℕ) : ℤ) + intDot (Fin.tail v) (staircaseWeight d) := by
          rw [← hsum_eq, intDot_def, intDot_def, Fin.sum_univ_succ, Fin.sum_univ_succ,
            staircaseWeight_apply, Fin.val_zero, Int.ofNat_zero, zero_add, mul_one]
          simp_rw [staircaseWeight_apply, Fin.val_succ, Fin.tail]
          push_cast
          rw [add_assoc, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hdot, LaurentPolynomial.T_add, LaurentPolynomial.T_pow, mul_one]
      have hidx1 : r + 1 + (d + 1) = (r + d + 1) + 1 := by omega
      have hidx2 : r + (d + 1) = r + d + 1 := by omega
      have hidx3 : r + 1 + d = r + d + 1 := by omega
      have hsub : r + d + 1 - d = r + 1 := by omega
      rw [hpart1, hpart2, hidx1, hidx2, hidx3,
        QAnalogue.qBinom_succ_succ' (LaurentPolynomial.T 1) (r + d + 1) d, hsub]

/-- Specializing $\binom{r + d}{d}_q$ at $q = 1$ via `evalOneLaurent` recovers the classical
binomial coefficient $\binom{r + d}{d}$. -/
@[simp, grind =]
theorem evalOneLaurent_qBinom_staircase (d r : ℕ) :
    evalOneLaurent (QAnalogue.qBinom (LaurentPolynomial.T 1) (r + d) d) =
      ((r + d).choose d : ℤ) := by
  rw [QAnalogue.map_qBinom, evalOneLaurent_T, QAnalogue.qBinom_one_left]

private lemma prod_range_one_sub_staircase (d : ℕ) :
    (∏ j ∈ Finset.range (d + 1),
      ((1 : PowerSeries (LaurentPolynomial ℤ)) -
        PowerSeries.C (LaurentPolynomial.T (j : ℤ)) * PowerSeries.X)) =
      (1 - PowerSeries.X) *
        ∏ j : Fin d,
          ((1 : PowerSeries (LaurentPolynomial ℤ)) -
            PowerSeries.C (LaurentPolynomial.T (staircaseWeight d j)) * PowerSeries.X) := by
  rw [Finset.prod_range_succ' (fun j ↦ (1 : PowerSeries (LaurentPolynomial ℤ)) -
      PowerSeries.C (LaurentPolynomial.T (j : ℤ)) * PowerSeries.X) d,
    Nat.cast_zero, LaurentPolynomial.T_zero, map_one, one_mul, mul_comm]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun k ↦ (1 : PowerSeries (LaurentPolynomial ℤ)) -
    PowerSeries.C (LaurentPolynomial.T ((k + 1 : ℕ) : ℤ)) * PowerSeries.X)]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [staircaseWeight_apply]

/-- Denominator-cleared refined Ehrhart series identity for `staircaseWeight d`:
$$
  \left(\prod_{j = 0}^d (1 - T(j) X)\right) E^{(1, 2, \dots, d)}_{\Delta_d}(X) = 1.
$$ -/
theorem prod_one_sub_mul_refinedEhrhartSeries_stdSimplex_staircase (d : ℕ) :
    (∏ j ∈ Finset.range (d + 1),
        ((1 : PowerSeries (LaurentPolynomial ℤ)) -
          PowerSeries.C (LaurentPolynomial.T (j : ℤ)) * PowerSeries.X)) *
      refinedEhrhartSeries (stdSimplex d) (staircaseWeight d) = 1 := by
  rw [prod_range_one_sub_staircase]
  exact one_sub_mul_prod_mul_refinedEhrhartSeries_stdSimplex d (staircaseWeight d)

/-- Exact power-series expansion of `refinedEhrhartSeries (stdSimplex d) (staircaseWeight d)` in
terms of Gaussian $q$-binomial coefficients $\binom{r + d}{d}_q$. -/
theorem refinedEhrhartSeries_stdSimplex_staircase (d : ℕ) :
    refinedEhrhartSeries (stdSimplex d) (staircaseWeight d) =
      PowerSeries.mk fun r ↦ QAnalogue.qBinom (LaurentPolynomial.T 1) (r + d) d := by
  ext r
  rw [coeff_refinedEhrhartSeries, PowerSeries.coeff_mk, sliceLaurentPoly_stdSimplex_staircase]

/-- Denominator-cleared $q$-binomial theorem in $(\mathbb{Z}[T; T^{-1}])⟦X⟧$:
$$
  \left(\prod_{j = 0}^d (1 - T(j) X)\right)
  \sum_{r = 0}^\infty \binom{r + d}{d}_q X^r = 1.
$$ -/
theorem prod_one_sub_mul_qBinom_series_staircase (d : ℕ) :
    (∏ j ∈ Finset.range (d + 1),
        ((1 : PowerSeries (LaurentPolynomial ℤ)) -
          PowerSeries.C (LaurentPolynomial.T (j : ℤ)) * PowerSeries.X)) *
      PowerSeries.mk (fun r ↦ QAnalogue.qBinom (LaurentPolynomial.T 1) (r + d) d) = 1 := by
  rw [← refinedEhrhartSeries_stdSimplex_staircase d]
  exact prod_one_sub_mul_refinedEhrhartSeries_stdSimplex_staircase d

/-- Fraction-field $q$-binomial theorem in $\mathrm{Frac}(\mathbb{Z}[T; T^{-1}])⟦X⟧$:
$$
  \prod_{j = 0}^d (1 - T(j) X)^{-1} = \sum_{r = 0}^\infty \binom{r + d}{d}_q X^r.
$$ -/
theorem map_prod_inv_eq_qBinom_series (d : ℕ) :
    (∏ j ∈ Finset.range (d + 1),
      (1 - PowerSeries.C
        (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
          (LaurentPolynomial.T (j : ℤ))) * PowerSeries.X)⁻¹) =
      (PowerSeries.mk fun r ↦ QAnalogue.qBinom (LaurentPolynomial.T 1) (r + d) d).map
        (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))) := by
  let K := FractionRing (LaurentPolynomial ℤ)
  let φ := algebraMap (LaurentPolynomial ℤ) K
  rw [← powerSeries_prod_inv]
  have hmul := congrArg (PowerSeries.map φ) (prod_one_sub_mul_qBinom_series_staircase d)
  simp only [map_mul, map_prod, map_sub, map_one, PowerSeries.map_X, PowerSeries.map_C] at hmul
  have hconst : PowerSeries.constantCoeff
      (∏ j ∈ Finset.range (d + 1),
        (1 - PowerSeries.C (φ (LaurentPolynomial.T (j : ℤ))) * PowerSeries.X)) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by simp
  exact (PowerSeries.inv_eq_iff_mul_eq_one hconst).mpr (mul_comm _ _ |>.trans hmul)

/-- Concrete witness on the $2$-simplex $\Delta_2$ showing that the shifted $q$-binomial parameters
$(r + d - 1, d - 1)$ (as well as any constant index $k$) disagree with
`refinedEhrhartSeries (stdSimplex 2) (staircaseWeight 2)`. -/
theorem erratum_staircase_qBinom_index_shift :
    PowerSeries.coeff 1 (refinedEhrhartSeries (stdSimplex 2) (staircaseWeight 2)) ≠
        QAnalogue.qBinom (LaurentPolynomial.T 1) (1 + 2 - 1) (2 - 1) ∧
      ∀ k : ℕ,
        refinedEhrhartSeries (stdSimplex 2) (staircaseWeight 2) ≠
          PowerSeries.mk fun _r ↦
            QAnalogue.qBinom (LaurentPolynomial.T 1) (k + 2 - 1) (2 - 1) := by
  constructor
  · intro h
    have h1 := congrArg evalOneLaurent h
    rw [coeff_refinedEhrhartSeries, sliceLaurentPoly_stdSimplex_staircase,
      evalOneLaurent_qBinom_staircase, QAnalogue.map_qBinom, evalOneLaurent_T,
      QAnalogue.qBinom_one_left] at h1
    revert h1; decide
  · intro k hk
    have hc0 := congrArg (fun s ↦ evalOneLaurent (PowerSeries.coeff 0 s)) hk
    have hc1 := congrArg (fun s ↦ evalOneLaurent (PowerSeries.coeff 1 s)) hk
    simp only [coeff_refinedEhrhartSeries, sliceLaurentPoly_stdSimplex_staircase,
      PowerSeries.coeff_mk, QAnalogue.map_qBinom, evalOneLaurent_T,
      QAnalogue.qBinom_one_left] at hc0 hc1
    have hneq : ((0 + 2).choose 2 : ℤ) ≠ ((1 + 2).choose 2 : ℤ) := by decide
    exact hneq (hc0.trans hc1.symm)

end SimplexRefinedEhrhart

end Papers.arxiv_2206_15029
