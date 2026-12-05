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

public import Papers.arxiv_2206_15029.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Chapoton's Refined Ehrhart Series, Bigraded Coordinate Rings, and Eulerian Polynomials

Chapoton's hyperplane-slice refinement of Ehrhart series, the $(\mathbb{N} \times
\mathbb{Z})$-bigrading on $R_\Sigma$, equality of bigraded Hilbert series with refined Ehrhart
series, $q = 1$ specialization, and classical and MacMahon–Carlitz refined Eulerian polynomials
for Adeyemo and Szendrői, *Refined Ehrhart series and bigraded rings* (`arXiv:2206.15029v1`),
formalized under standard Lean axioms.

## Main declarations

- Chapoton's refined Ehrhart series and bigraded coordinate ring:
  - `Papers.arxiv_2206_15029.sliceSet`, `Papers.arxiv_2206_15029.sliceCount`,
    `Papers.arxiv_2206_15029.sliceLaurentPoly`, `Papers.arxiv_2206_15029.refinedEhrhartSeries`,
    `Papers.arxiv_2206_15029.evalOneLaurent`: hyperplane slice sets, slice counts
    $L^a_\Sigma(r, k)$, slice Laurent polynomials $L^a_{\Sigma, r}(q)$, refined Ehrhart series
    $E^a_\Sigma(t, q)$, and $q = 1$ specialization to the classical Ehrhart count and series.
  - `Papers.arxiv_2206_15029.polytopeBigrading`,
    `Papers.arxiv_2206_15029.polytopeBigradingBasis`,
    `Papers.arxiv_2206_15029.bigradedHilbertLaurent`,
    `Papers.arxiv_2206_15029.bigradedHilbertSeries`,
    `Papers.arxiv_2206_15029.bigradedHilbertSeries_polytopeBigrading`: the $(\mathbb{N} \times
    \mathbb{Z})$-bigrading on $R_\Sigma$ assigning degree $(r, v \cdot a)$ to $x_{v, r}$, its
    monomial basis, and equality between its bigraded Hilbert series and $E^a_\Sigma(t, q)$.
- Classical and refined Eulerian polynomials:
  - `Papers.arxiv_2206_15029.eulerianPoly`, `Papers.arxiv_2206_15029.refinedEulerianPoly`:
    the descent Eulerian polynomial $A_d(t) = \sum_{\sigma \in S_d} t^{\mathrm{desc}(\sigma)}$ and
    the two-variable MacMahon–Carlitz refined Eulerian polynomial
    $\tilde{A}_d(t, q) = \sum_{\sigma \in S_d} q^{\mathrm{maj}(\sigma)} t^{\mathrm{desc}(\sigma)}$,
    positivity of coefficients, explicit evaluations for $d \le 5$ (and $d \le 4$ for
    $\tilde{A}_d$), and $q = 1$ specialization $\tilde{A}_d(t, 1) = A_d(t)$.

## Source correspondence

- `main.tex`:
  - §1.1 (Examples 1.1–1.3): `eulerianPoly`, `eulerianPoly_two`, `eulerianPoly_three`,
    `eulerianPoly_four`, `eulerianPoly_five`, `coeff_eulerianPoly_pos`.
  - §2.1 (Chapoton's refinement and bigrading): `sliceSet`, `sliceCount`, `sliceLaurentPoly`,
    `refinedEhrhartSeries`, `evalOneLaurent`, `evalOneLaurent_sliceLaurentPoly`,
    `map_evalOneLaurent_refinedEhrhartSeries`, `polytopeBigrading`, `finrank_polytopeBigrading`,
    `bigradedHilbertSeries_polytopeBigrading`.
  - §2.4 (refined Eulerian polynomials): `refinedEulerianPoly`, `refinedEulerianPoly_two`,
    `refinedEulerianPoly_three`, `refinedEulerianPoly_four`,
    `map_evalOneLaurent_refinedEulerianPoly`.
-/

@[expose] public section

open scoped Pointwise Polynomial PowerSeries LaurentPolynomial

namespace Papers.arxiv_2206_15029

/-! ### 1. Chapoton's Refined Ehrhart Theory and Bigraded Coordinate Ring -/

section RefinedEhrhartAndBigrading

/-- The hyperplane slice $\{v \in r P \cap \mathbb{Z}^d \mid v \cdot a = m\}$ of the $r$-th dilation
of $P \subseteq \mathbb{R}^d$ orthogonal to the integer weight vector $a \in \mathbb{Z}^d$. -/
def sliceSet {d : ℕ} (P : Set (Fin d → ℝ)) (a : Fin d → ℤ) (r : ℕ) (m : ℤ) : Set (Fin d → ℤ) :=
  {v ∈ LatticePolytope.latticeSet P r | intDot v a = m}

/-- Definitional unfolding of `sliceSet`. -/
theorem sliceSet_def {d : ℕ} (P : Set (Fin d → ℝ)) (a : Fin d → ℤ) (r : ℕ) (m : ℤ) :
    sliceSet P a r m = {v ∈ LatticePolytope.latticeSet P r | intDot v a = m} := rfl

/-- Membership characterization for `sliceSet`. -/
@[simp, grind =]
theorem mem_sliceSet {d : ℕ} {P : Set (Fin d → ℝ)} {a : Fin d → ℤ} {r : ℕ} {m : ℤ}
    {v : Fin d → ℤ} :
    v ∈ sliceSet P a r m ↔ v ∈ LatticePolytope.latticeSet P r ∧ intDot v a = m := Iff.rfl

/-- Chapoton's slice lattice-point count $L^a_P(r, m) = |\{v \in r P \cap \mathbb{Z}^d \mid
v \cdot a = m\}|$. -/
noncomputable def sliceCount {d : ℕ} (P : Set (Fin d → ℝ)) (a : Fin d → ℤ) (r : ℕ) (m : ℤ) : ℕ :=
  Set.ncard (sliceSet P a r m)

/-- Definitional unfolding of `sliceCount`. -/
theorem sliceCount_def {d : ℕ} (P : Set (Fin d → ℝ)) (a : Fin d → ℤ) (r : ℕ) (m : ℤ) :
    sliceCount P a r m = Set.ncard (sliceSet P a r m) := rfl

/-- For a bounded subset $P \subseteq \mathbb{R}^d$, every slice `sliceSet P a r m` is finite. -/
theorem finite_sliceSet_of_isBounded {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : Bornology.IsBounded P) (a : Fin d → ℤ) (r : ℕ) (m : ℤ) :
    (sliceSet P a r m).Finite :=
  (LatticePolytope.finite_latticeSet_of_isBounded hP r).subset fun _ hv ↦ hv.1

/-- For a bounded subset $P \subseteq \mathbb{R}^d$ and fixed dilation $r$, `sliceCount P a r m` is
nonzero for only finitely many $m \in \mathbb{Z}$. -/
theorem finite_support_sliceCount_of_isBounded {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : Bornology.IsBounded P) (a : Fin d → ℤ) (r : ℕ) :
    {m : ℤ | sliceCount P a r m ≠ 0}.Finite := by
  refine ((LatticePolytope.finite_latticeSet_of_isBounded hP r).image
    (fun v ↦ intDot v a)).subset fun m hm ↦ ?_
  rcases Set.nonempty_of_ncard_ne_zero hm with ⟨v, hvP, hvm⟩
  exact ⟨v, hvP, hvm⟩

/-- Summing `sliceCount P a r m` over the image of $v \mapsto v \cdot a$ on $r P \cap \mathbb{Z}^d$
recovers `LatticePolytope.ehrCount P r`. -/
theorem sum_sliceCount_eq_ehrCount {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : Bornology.IsBounded P) (a : Fin d → ℤ) (r : ℕ) :
    ∑ m ∈ (LatticePolytope.finite_latticeSet_of_isBounded hP r).toFinset.image
        (fun v ↦ intDot v a),
      sliceCount P a r m = LatticePolytope.ehrCount P r := by
  classical
  let hf := LatticePolytope.finite_latticeSet_of_isBounded hP r
  have hslice_card : ∀ m : ℤ,
      sliceCount P a r m = (hf.toFinset.filter fun v ↦ intDot v a = m).card := fun m ↦ by
    have hset : ((hf.toFinset.filter fun v ↦ intDot v a = m) : Set (Fin d → ℤ)) =
        sliceSet P a r m := by ext v; simp [sliceSet]
    rw [sliceCount_def, ← hset, Set.ncard_coe_finset]
  simp_rw [hslice_card]
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    hne (h1.symm.trans h2))]
  have hbi : (hf.toFinset.image (fun v ↦ intDot v a)).biUnion
      (fun m ↦ hf.toFinset.filter fun v ↦ intDot v a = m) = hf.toFinset := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, _, ⟨hv, _⟩⟩ ↦ hv, fun hv ↦ ⟨intDot v a, ⟨v, hv, rfl⟩, hv, rfl⟩⟩
  rw [hbi, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← LatticePolytope.ehrCount_def]

/-- Finite-support sum $\sum_{m \in \mathbb{Z}} L^a_P(r, m) = \mathrm{ehr}_P(r)$ for bounded $P$. -/
theorem finsum_sliceCount_eq_ehrCount {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : Bornology.IsBounded P) (a : Fin d → ℤ) (r : ℕ) :
    (∑ᶠ m : ℤ, sliceCount P a r m) = LatticePolytope.ehrCount P r := by
  classical
  let S := (LatticePolytope.finite_latticeSet_of_isBounded hP r).toFinset.image
    (fun v ↦ intDot v a)
  have hsub : Function.support (fun m : ℤ ↦ sliceCount P a r m) ⊆ (S : Set ℤ) := fun m hm ↦ by
    rcases Set.nonempty_of_ncard_ne_zero (Function.mem_support.mp hm) with ⟨v, hv, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, (Set.Finite.mem_toFinset _).mpr hv, rfl⟩)
  rw [finsum_eq_sum_of_support_subset (fun m : ℤ ↦ sliceCount P a r m) hsub]
  exact sum_sliceCount_eq_ehrCount hP a r

/-- Chapoton's slice Laurent polynomial $L^a_{P, r}(q) = \sum_{v \in r P \cap \mathbb{Z}^d}
q^{v \cdot a} \in \mathbb{Z}[T; T^{-1}]$. -/
noncomputable def sliceLaurentPoly {d : ℕ} (P : Set (Fin d → ℝ)) (a : Fin d → ℤ) (r : ℕ) :
    LaurentPolynomial ℤ :=
  @dite _ (LatticePolytope.latticeSet P r).Finite (Classical.propDecidable _)
    (fun h ↦ ∑ v ∈ h.toFinset, LaurentPolynomial.T (intDot v a))
    (fun _ ↦ 0)

/-- Definitional unfolding of `sliceLaurentPoly`. -/
theorem sliceLaurentPoly_def {d : ℕ} (P : Set (Fin d → ℝ)) (a : Fin d → ℤ) (r : ℕ) :
    sliceLaurentPoly P a r =
      @dite _ (LatticePolytope.latticeSet P r).Finite (Classical.propDecidable _)
        (fun h ↦ ∑ v ∈ h.toFinset, LaurentPolynomial.T (intDot v a))
        (fun _ ↦ 0) := rfl

/-- When `latticeSet P r` is finite, `sliceLaurentPoly P a r` sums `T (intDot v a)` over
`hf.toFinset`. -/
theorem sliceLaurentPoly_eq_sum_of_finite {d r : ℕ} {P : Set (Fin d → ℝ)}
    (hf : (LatticePolytope.latticeSet P r).Finite) (a : Fin d → ℤ) :
    sliceLaurentPoly P a r = ∑ v ∈ hf.toFinset, LaurentPolynomial.T (intDot v a) := by
  rw [sliceLaurentPoly_def]
  split_ifs
  refine Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl

/-- Reindexing formula for `sliceLaurentPoly` along any equivalence with `latticeSet P r`. -/
theorem sliceLaurentPoly_eq_sum_equiv {α : Type*} [Fintype α] {d r : ℕ} {P : Set (Fin d → ℝ)}
    (e : α ≃ LatticePolytope.latticeSet P r) (a : Fin d → ℤ) :
    sliceLaurentPoly P a r = ∑ x : α, LaurentPolynomial.T (intDot (e x).1 a) := by
  classical
  have : Finite (LatticePolytope.latticeSet P r) := Finite.of_equiv α e
  have hf : (LatticePolytope.latticeSet P r).Finite := Set.toFinite _
  rw [sliceLaurentPoly_eq_sum_of_finite hf]
  exact (Finset.sum_bij'
    (fun x _ ↦ (e x).1)
    (fun v hv ↦ e.symm ⟨v, (Set.Finite.mem_toFinset hf).mp hv⟩)
    (fun x _ ↦ (Set.Finite.mem_toFinset hf).mpr (e x).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ ↦ by simp)
    (fun v hv ↦ congrArg Subtype.val (e.apply_symm_apply ⟨v, (Set.Finite.mem_toFinset hf).mp hv⟩))
    (fun _ _ ↦ rfl)).symm

/-- At dilation $r = 0$, any nonempty subset $P \subseteq \mathbb{R}^d$ has
`sliceLaurentPoly P a 0 = 1`. -/
@[simp, grind =]
theorem sliceLaurentPoly_zero_of_nonempty {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Nonempty)
    (a : Fin d → ℤ) :
    sliceLaurentPoly P a 0 = 1 := by
  have hf : (LatticePolytope.latticeSet P 0).Finite := by
    rw [LatticePolytope.latticeSet_zero_of_nonempty hP]; exact Set.finite_singleton 0
  rw [sliceLaurentPoly_eq_sum_of_finite hf]
  have hfin : hf.toFinset = {0} := by
    ext v; simp [LatticePolytope.latticeSet_zero_of_nonempty hP]
  rw [hfin, Finset.sum_singleton, intDot_zero_left, LaurentPolynomial.T_zero]

/-- For bounded $P \subseteq \mathbb{R}^d$, the $m$-th Laurent coefficient of
`sliceLaurentPoly P a r` equals `(sliceCount P a r m : ℤ)` for all $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem coeff_sliceLaurentPoly {d : ℕ} {P : Set (Fin d → ℝ)} (hP : Bornology.IsBounded P)
    (a : Fin d → ℤ) (r : ℕ) (m : ℤ) :
    (sliceLaurentPoly P a r).coeff m = (sliceCount P a r m : ℤ) := by
  classical
  let hf := LatticePolytope.finite_latticeSet_of_isBounded hP r
  rw [sliceLaurentPoly_eq_sum_of_finite hf, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [LaurentPolynomial.T_apply]
  rw [Finset.sum_boole]
  congr 1
  have hset : ((hf.toFinset.filter fun v ↦ intDot v a = m) : Set (Fin d → ℤ)) =
      sliceSet P a r m := by ext v; simp [sliceSet]
  rw [sliceCount_def, ← hset, Set.ncard_coe_finset]

/-- Chapoton's refined Ehrhart series
$E^a_P(t, q) = \sum_{r = 0}^\infty L^a_{P, r}(q)\, t^r \in (\mathbb{Z}[T; T^{-1}])⟦X⟧$. -/
noncomputable def refinedEhrhartSeries {d : ℕ} (P : Set (Fin d → ℝ)) (a : Fin d → ℤ) :
    PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun r ↦ sliceLaurentPoly P a r

/-- Definitional unfolding of `refinedEhrhartSeries`. -/
theorem refinedEhrhartSeries_def {d : ℕ} (P : Set (Fin d → ℝ)) (a : Fin d → ℤ) :
    refinedEhrhartSeries P a = PowerSeries.mk fun r ↦ sliceLaurentPoly P a r := rfl

/-- Coefficient extraction for `refinedEhrhartSeries`. -/
@[simp, grind =]
theorem coeff_refinedEhrhartSeries {d : ℕ} (P : Set (Fin d → ℝ)) (a : Fin d → ℤ) (r : ℕ) :
    PowerSeries.coeff r (refinedEhrhartSeries P a) = sliceLaurentPoly P a r :=
  PowerSeries.coeff_mk r _

/-! #### Specialization at $q = 1$ -/

/-- Ring homomorphism $\mathbb{Z}[T; T^{-1}] \to \mathbb{Z}$ specializing the Laurent indeterminate
$q = T(1)$ to $1$. -/
noncomputable def evalOneLaurent : LaurentPolynomial ℤ →+* ℤ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : Multiplicative ℤ →* ℤ)
    (fun _ _ ↦ Commute.all _ _)

/-- Definitional unfolding of `evalOneLaurent`. -/
theorem evalOneLaurent_def :
    evalOneLaurent =
      AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : Multiplicative ℤ →* ℤ)
        (fun _ _ ↦ Commute.all _ _) := rfl

/-- `evalOneLaurent` sends every Laurent monomial `T m` to `1`. -/
@[simp, grind =]
theorem evalOneLaurent_T (m : ℤ) : evalOneLaurent (LaurentPolynomial.T m) = 1 := by
  change AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : Multiplicative ℤ →* ℤ)
    (fun _ _ ↦ Commute.all _ _) (AddMonoidAlgebra.single m 1) = 1
  rw [AddMonoidAlgebra.liftNCRingHom_single]; simp

/-- `evalOneLaurent` acts as the identity on constant Laurent polynomials `C c`. -/
@[grind =]
theorem evalOneLaurent_C (c : ℤ) : evalOneLaurent (LaurentPolynomial.C c) = c := by
  change AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : Multiplicative ℤ →* ℤ)
    (fun _ _ ↦ Commute.all _ _) (AddMonoidAlgebra.single 0 c) = c
  rw [AddMonoidAlgebra.liftNCRingHom_single]; simp

/-- On embedded ordinary polynomials, `evalOneLaurent` agrees with evaluation at $1$. -/
@[simp, grind =]
theorem evalOneLaurent_toLaurent (p : Polynomial ℤ) :
    evalOneLaurent p.toLaurent = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n c => simp

/-- Specializing `sliceLaurentPoly P a r` at $q = 1$ recovers `(ehrCount P r : ℤ)` when $P$ is
bounded. -/
@[simp, grind =]
theorem evalOneLaurent_sliceLaurentPoly {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : Bornology.IsBounded P) (a : Fin d → ℤ) (r : ℕ) :
    evalOneLaurent (sliceLaurentPoly P a r) = (LatticePolytope.ehrCount P r : ℤ) := by
  let hf := LatticePolytope.finite_latticeSet_of_isBounded hP r
  rw [sliceLaurentPoly_eq_sum_of_finite hf, map_sum]
  simp only [evalOneLaurent_T, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← LatticePolytope.ehrCount_def]

/-- Specializing `refinedEhrhartSeries P a` at $q = 1$ recovers the integer Ehrhart series of $P$
when $P$ is bounded. -/
theorem map_evalOneLaurent_refinedEhrhartSeries {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : Bornology.IsBounded P) (a : Fin d → ℤ) :
    (refinedEhrhartSeries P a).map evalOneLaurent =
      PowerSeries.mk fun r ↦ (LatticePolytope.ehrCount P r : ℤ) := by
  ext r; simp [evalOneLaurent_sliceLaurentPoly hP]

/-- Specializing `refinedEhrhartSeries P a` at $q = 1$ and casting to $\mathbb{R}⟦X⟧$ recovers
`LatticePolytope.ehrhartSeries P`. -/
theorem map_real_evalOneLaurent_refinedEhrhartSeries {d : ℕ} {P : Set (Fin d → ℝ)}
    (hP : Bornology.IsBounded P) (a : Fin d → ℤ) :
    ((refinedEhrhartSeries P a).map evalOneLaurent).map (Int.castRingHom ℝ) =
      LatticePolytope.ehrhartSeries P := by
  ext r; simp [map_evalOneLaurent_refinedEhrhartSeries hP]

/-! #### $(\mathbb{N} \times \mathbb{Z})$-Bigrading and Bigraded Hilbert Series -/

/-- Bidegree additive homomorphism $(r, v) \mapsto (r, v \cdot a)$ on `polytopeConeMonoid`. -/
def coneBidegHom {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P)
    (a : Fin d → ℤ) : polytopeConeMonoid P hP hconv →+ ℕ × ℤ where
  toFun m := (m.1.1, intDot m.1.2 a)
  map_zero' := by simp
  map_add' x y := Prod.ext rfl (intDot_add_left x.1.2 y.1.2 a)

/-- Definitional unfolding of `coneBidegHom`. -/
theorem coneBidegHom_def {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P)
    (a : Fin d → ℤ) :
    (coneBidegHom P hP hconv a : polytopeConeMonoid P hP hconv → ℕ × ℤ) =
      fun m ↦ (m.1.1, intDot m.1.2 a) := rfl

/-- Pointwise evaluation of `coneBidegHom`. -/
@[simp, grind =]
theorem coneBidegHom_apply {d : ℕ} {P : Set (Fin d → ℝ)} {hP : P.Nonempty} {hconv : Convex ℝ P}
    (a : Fin d → ℤ) (m : polytopeConeMonoid P hP hconv) :
    coneBidegHom P hP hconv a m = (m.1.1, intDot m.1.2 a) := rfl

/-- The $(\mathbb{N} \times \mathbb{Z})$-bigrading on `PolytopeRing k P hP hconv` determined by an
integer weight vector $a \in \mathbb{Z}^d$, where $x_{v, r}$ has bidegree $(r, v \cdot a)$. -/
noncomputable def polytopeBigrading (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) (a : Fin d → ℤ) :
    ℕ × ℤ → Submodule k (PolytopeRing k P hP hconv) :=
  AddMonoidAlgebra.gradeBy k (coneBidegHom P hP hconv a)

/-- Definitional unfolding of `polytopeBigrading`. -/
theorem polytopeBigrading_def (k : Type*) [CommSemiring k] {d : ℕ} (P : Set (Fin d → ℝ))
    (hP : P.Nonempty) (hconv : Convex ℝ P) (a : Fin d → ℤ) :
    polytopeBigrading k P hP hconv a = AddMonoidAlgebra.gradeBy k (coneBidegHom P hP hconv a) :=
  rfl

/-- Multiplicative graded-monoid instance for `polytopeBigrading`. -/
instance instSetLikeGradedMonoidPolytopeBigrading (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) (a : Fin d → ℤ) :
    SetLike.GradedMonoid (polytopeBigrading k P hP hconv a) :=
  inferInstanceAs
    (SetLike.GradedMonoid (AddMonoidAlgebra.gradeBy k (coneBidegHom P hP hconv a)))

/-- Direct-sum decomposition instance for `polytopeBigrading`. -/
noncomputable instance instDirectSumDecompositionPolytopeBigrading (k : Type*) [CommSemiring k]
    {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) (a : Fin d → ℤ) :
    DirectSum.Decomposition (polytopeBigrading k P hP hconv a) :=
  inferInstanceAs
    (DirectSum.Decomposition (AddMonoidAlgebra.gradeBy k (coneBidegHom P hP hconv a)))

/-- Internal `GradedAlgebra` instance on `PolytopeRing` with respect to `polytopeBigrading`. -/
noncomputable instance instGradedAlgebraPolytopeBigrading (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) (a : Fin d → ℤ) :
    GradedAlgebra (polytopeBigrading k P hP hconv a) :=
  inferInstanceAs (GradedAlgebra (AddMonoidAlgebra.gradeBy k (coneBidegHom P hP hconv a)))

/-- Support characterization of `polytopeBigrading k P hP hconv a p`. -/
@[simp, grind =]
theorem mem_polytopeBigrading_iff {k : Type*} [CommSemiring k] {d : ℕ} {P : Set (Fin d → ℝ)}
    {hP : P.Nonempty} {hconv : Convex ℝ P} {a : Fin d → ℤ} {p : ℕ × ℤ}
    {x : PolytopeRing k P hP hconv} :
    x ∈ polytopeBigrading k P hP hconv a p ↔
      ∀ m ∈ x.coeff.support, (m.1.1, intDot m.1.2 a) = p := Iff.rfl

/-- `coneMonomial k P hP hconv r v hv` has bidegree `(r, intDot v a)`. -/
theorem coneMonomial_mem_polytopeBigrading (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) (a : Fin d → ℤ)
    (r : ℕ) (v : Fin d → ℤ) (hv : v ∈ LatticePolytope.latticeSet P r) :
    coneMonomial k P hP hconv r v hv ∈ polytopeBigrading k P hP hconv a (r, intDot v a) :=
  AddMonoidAlgebra.single_mem_gradeBy (coneBidegHom P hP hconv a) ⟨(r, v), hv⟩ 1

/-- Inclusion of slice lattice points `sliceSet P a r m` into `polytopeConeMonoid P hP hconv`. -/
def coneEmbedBideg {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P)
    (a : Fin d → ℤ) (r : ℕ) (m : ℤ) (z : sliceSet P a r m) : polytopeConeMonoid P hP hconv :=
  ⟨(r, z.1), z.2.1⟩

/-- `coneEmbedBideg` is injective. -/
theorem coneEmbedBideg_injective {d : ℕ} (P : Set (Fin d → ℝ)) (hP : P.Nonempty)
    (hconv : Convex ℝ P) (a : Fin d → ℤ) (r : ℕ) (m : ℤ) :
    Function.Injective (coneEmbedBideg P hP hconv a r m) :=
  fun _ _ h ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).2

/-- Monomial $k$-basis of the $(r, m)$-graded piece `polytopeBigrading k P hP hconv a (r, m)`
indexed by `sliceSet P a r m`. -/
noncomputable def polytopeBigradingBasis (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) (a : Fin d → ℤ)
    (r : ℕ) (m : ℤ) :
    Module.Basis (sliceSet P a r m) k (polytopeBigrading k P hP hconv a (r, m)) :=
  Module.Basis.ofRepr
    { toFun := fun x ↦
        x.1.coeff.comapDomain (coneEmbedBideg P hP hconv a r m)
          (coneEmbedBideg_injective P hP hconv a r m).injOn
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro c x; ext z; simp
      invFun := fun f ↦
        ⟨⟨f.mapDomain (coneEmbedBideg P hP hconv a r m)⟩, by
          classical
          intro q hq
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
          exact Prod.ext rfl z.2.2⟩
      left_inv := by
        intro x; apply Subtype.ext; apply AddMonoidAlgebra.coeff_injective
        refine Finsupp.mapDomain_comapDomain (coneEmbedBideg P hP hconv a r m)
          (coneEmbedBideg_injective P hP hconv a r m) x.1.coeff fun q hq ↦ ?_
        rcases Prod.mk.inj (x.2 q hq) with ⟨hqr, hqm⟩
        exact ⟨⟨q.1.2, ⟨hqr ▸ q.2, hqm⟩⟩, Subtype.ext (Prod.ext hqr.symm rfl)⟩
      right_inv := by
        intro f
        exact Finsupp.comapDomain_mapDomain (coneEmbedBideg P hP hconv a r m)
          (coneEmbedBideg_injective P hP hconv a r m) f }

/-- The `z`-th basis vector of `polytopeBigradingBasis` is `coneMonomial k P hP hconv r z.1 z.2.1`.
-/
@[simp, grind =]
theorem coe_polytopeBigradingBasis_apply (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) (a : Fin d → ℤ)
    (r : ℕ) (m : ℤ) (z : sliceSet P a r m) :
    ((polytopeBigradingBasis k P hP hconv a r m z :
      polytopeBigrading k P hP hconv a (r, m)) : PolytopeRing k P hP hconv) =
      coneMonomial k P hP hconv r z.1 z.2.1 := by
  rw [polytopeBigradingBasis, Module.Basis.coe_ofRepr]
  apply AddMonoidAlgebra.coeff_injective
  change (Finsupp.single z (1 : k)).mapDomain (coneEmbedBideg P hP hconv a r m) = _
  rw [Finsupp.mapDomain_single]; rfl

/-- Explicit span presentation of `polytopeBigrading k P hP hconv a (r, m)` by `coneMonomial`s with
$v \cdot a = m$. -/
theorem polytopeBigrading_eq_span (k : Type*) [CommSemiring k] {d : ℕ}
    (P : Set (Fin d → ℝ)) (hP : P.Nonempty) (hconv : Convex ℝ P) (a : Fin d → ℤ)
    (r : ℕ) (m : ℤ) :
    polytopeBigrading k P hP hconv a (r, m) =
      Submodule.span k (Set.range fun z : sliceSet P a r m ↦
        coneMonomial k P hP hconv r z.1 z.2.1) := by
  have himg := congrArg (Submodule.map (polytopeBigrading k P hP hconv a (r, m)).subtype)
    (polytopeBigradingBasis k P hP hconv a r m).span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at himg
  exact himg.symm.trans (by congr 1; ext x; simp [Function.comp_def])

/-- For a bounded convex subset $P \subseteq \mathbb{R}^d$, the $k$-rank of the $(r, m)$-bigraded
piece of $R_P$ equals `sliceCount P a r m`. -/
theorem finrank_polytopeBigrading (k : Type*) [CommRing k] [StrongRankCondition k] {d : ℕ}
    {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hbdd : Bornology.IsBounded P) (a : Fin d → ℤ) (r : ℕ) (m : ℤ) :
    Module.finrank k (polytopeBigrading k P hP hconv a (r, m)) = sliceCount P a r m := by
  have : Finite (sliceSet P a r m) := finite_sliceSet_of_isBounded hbdd a r m
  rw [Module.finrank_eq_nat_card_basis (polytopeBigradingBasis k P hP hconv a r m),
    Nat.card_coe_set_eq, sliceCount_def]

/-- Degree-$r$ Laurent Hilbert polynomial $\sum_{m \in \mathbb{Z}} \dim_k(\mathcal{B}_{r, m}) q^m$
of an $(\mathbb{N} \times \mathbb{Z})$-indexed family of $k$-submodules $\mathcal{B}$. -/
noncomputable def bigradedHilbertLaurent (k : Type*) [CommSemiring k] {A : Type*}
    [AddCommMonoid A] [Module k A] (ℬ : ℕ × ℤ → Submodule k A) (r : ℕ) : LaurentPolynomial ℤ :=
  ∑ᶠ m : ℤ, LaurentPolynomial.C (Module.finrank k (ℬ (r, m)) : ℤ) * LaurentPolynomial.T m

/-- Definitional unfolding of `bigradedHilbertLaurent`. -/
theorem bigradedHilbertLaurent_def (k : Type*) [CommSemiring k] {A : Type*}
    [AddCommMonoid A] [Module k A] (ℬ : ℕ × ℤ → Submodule k A) (r : ℕ) :
    bigradedHilbertLaurent k ℬ r =
      ∑ᶠ m : ℤ, LaurentPolynomial.C (Module.finrank k (ℬ (r, m)) : ℤ) * LaurentPolynomial.T m :=
  rfl

/-- When `{m : ℤ | Module.finrank k (ℬ (r, m)) ≠ 0}` is finite, the $m$-th Laurent coefficient of
`bigradedHilbertLaurent k ℬ r` equals `(Module.finrank k (ℬ (r, m)) : ℤ)`. -/
theorem coeff_bigradedHilbertLaurent (k : Type*) [CommSemiring k] {A : Type*}
    [AddCommMonoid A] [Module k A] {ℬ : ℕ × ℤ → Submodule k A} {r : ℕ}
    (hfin : {m : ℤ | Module.finrank k (ℬ (r, m)) ≠ 0}.Finite) (m : ℤ) :
    (bigradedHilbertLaurent k ℬ r).coeff m = (Module.finrank k (ℬ (r, m)) : ℤ) := by
  classical
  let S : Finset ℤ := insert m hfin.toFinset
  let term : ℤ → LaurentPolynomial ℤ := fun n ↦
    LaurentPolynomial.C (Module.finrank k (ℬ (r, n)) : ℤ) * LaurentPolynomial.T n
  have hsub : Function.support term ⊆ (S : Set ℤ) := fun n hn ↦ by
    refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hfin).mpr ?_))
    intro h0; exact Function.mem_support.mp hn (by simp [term, h0])
  rw [bigradedHilbertLaurent_def, show (∑ᶠ n : ℤ, term n) = ∑ n ∈ S, term n from
    finsum_eq_sum_of_support_subset term hsub, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [term, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ hnm; exact ite_eq_right hnm
  · intro hmS; exact (hmS (Finset.mem_insert_self m _)).elim

/-- Bigraded Hilbert series $\sum_{r = 0}^\infty \left(\sum_{m \in \mathbb{Z}}
\dim_k(\mathcal{B}_{r, m}) q^m\right) t^r \in (\mathbb{Z}[T; T^{-1}])⟦X⟧$ of an
$(\mathbb{N} \times \mathbb{Z})$-indexed family of $k$-submodules. -/
noncomputable def bigradedHilbertSeries (k : Type*) [CommSemiring k] {A : Type*}
    [AddCommMonoid A] [Module k A] (ℬ : ℕ × ℤ → Submodule k A) :
    PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun r ↦ bigradedHilbertLaurent k ℬ r

/-- Definitional unfolding of `bigradedHilbertSeries`. -/
theorem bigradedHilbertSeries_def (k : Type*) [CommSemiring k] {A : Type*}
    [AddCommMonoid A] [Module k A] (ℬ : ℕ × ℤ → Submodule k A) :
    bigradedHilbertSeries k ℬ = PowerSeries.mk fun r ↦ bigradedHilbertLaurent k ℬ r := rfl

/-- Coefficient extraction for `bigradedHilbertSeries`. -/
@[simp, grind =]
theorem coeff_bigradedHilbertSeries (k : Type*) [CommSemiring k] {A : Type*}
    [AddCommMonoid A] [Module k A] (ℬ : ℕ × ℤ → Submodule k A) (r : ℕ) :
    PowerSeries.coeff r (bigradedHilbertSeries k ℬ) = bigradedHilbertLaurent k ℬ r :=
  PowerSeries.coeff_mk r _

/-- For a bounded nonempty convex subset $P \subseteq \mathbb{R}^d$, the $r$-th Laurent piece of the
bigraded Hilbert series of `polytopeBigrading` equals `sliceLaurentPoly P a r`. -/
theorem bigradedHilbertLaurent_polytopeBigrading (k : Type*) [CommRing k] [StrongRankCondition k]
    {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hbdd : Bornology.IsBounded P) (a : Fin d → ℤ) (r : ℕ) :
    bigradedHilbertLaurent k (polytopeBigrading k P hP hconv a) r = sliceLaurentPoly P a r := by
  have hfin : {m : ℤ | Module.finrank k (polytopeBigrading k P hP hconv a (r, m)) ≠ 0}.Finite := by
    simp_rw [finrank_polytopeBigrading k hP hconv hbdd a r]
    exact finite_support_sliceCount_of_isBounded hbdd a r
  ext m
  rw [coeff_bigradedHilbertLaurent k hfin m, finrank_polytopeBigrading k hP hconv hbdd a r m,
    coeff_sliceLaurentPoly hbdd a r m]

/-- For a bounded nonempty convex subset $P \subseteq \mathbb{R}^d$, the bigraded Hilbert series of
`polytopeBigrading` equals Chapoton's refined Ehrhart series `refinedEhrhartSeries P a`. -/
theorem bigradedHilbertSeries_polytopeBigrading (k : Type*) [CommRing k] [StrongRankCondition k]
    {d : ℕ} {P : Set (Fin d → ℝ)} (hP : P.Nonempty) (hconv : Convex ℝ P)
    (hbdd : Bornology.IsBounded P) (a : Fin d → ℤ) :
    bigradedHilbertSeries k (polytopeBigrading k P hP hconv a) = refinedEhrhartSeries P a := by
  ext r; simp [bigradedHilbertLaurent_polytopeBigrading k hP hconv hbdd a r]

end RefinedEhrhartAndBigrading

/-! ### 2. Classical and Refined Eulerian Polynomials -/

section EulerianPolynomials

/-- The classical descent Eulerian polynomial
$A_d(t) = \sum_{\sigma \in S_d} t^{\mathrm{desc}(\sigma)} \in \mathbb{Z}[X]$. -/
noncomputable def eulerianPoly (d : ℕ) : Polynomial ℤ :=
  ∑ σ : Equiv.Perm (Fin d), Polynomial.X ^ σ.descentCount

/-- Definitional unfolding of `eulerianPoly`. -/
theorem eulerianPoly_def (d : ℕ) :
    eulerianPoly d = ∑ σ : Equiv.Perm (Fin d), Polynomial.X ^ σ.descentCount := rfl

/-- For $d \ge 1$, `eulerianPoly d` coincides with `Polynomial.hirzebruchEulerianPoly ℤ d`. -/
theorem eulerianPoly_eq_hirzebruchEulerianPoly {d : ℕ} (hd : 1 ≤ d) :
    eulerianPoly d = Polynomial.hirzebruchEulerianPoly ℤ d := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))),
      σ.descentCount ∈ Finset.range d := fun σ _ ↦ by
    have hle := σ.descentCount_le_pred; exact Finset.mem_range.mpr (by omega)
  rw [eulerianPoly_def, ← Finset.sum_fiberwise_of_maps_to hmaps,
    Polynomial.hirzebruchEulerianPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ (Polynomial.X : Polynomial ℤ) ^ k)
    (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const,
    Equiv.Perm.card_filter_descentCount_eq_eulerianNumber, nsmul_eq_mul, Polynomial.C_eq_natCast]

/-- For $d \ge 1$, the $k$-th coefficient of `eulerianPoly d` equals `(d.eulerianNumber k : ℤ)`. -/
theorem coeff_eulerianPoly_of_pos {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (eulerianPoly d).coeff k = (d.eulerianNumber k : ℤ) := by
  rw [eulerianPoly_eq_hirzebruchEulerianPoly hd,
    Polynomial.coeff_hirzebruchEulerianPoly_of_pos ℤ hd k]

/-- All nontrivial coefficients ($0 \le k < d$, $d \ge 1$) of `eulerianPoly d` are strictly
positive integers. -/
theorem coeff_eulerianPoly_pos {d k : ℕ} (hd : 1 ≤ d) (hk : k < d) :
    0 < (eulerianPoly d).coeff k := by
  rw [coeff_eulerianPoly_of_pos hd k]; exact Nat.cast_pos.mpr (Nat.eulerianNumber_pos hk)

/-- Explicit evaluation $A_0(t) = 1$. -/
@[simp, grind =]
theorem eulerianPoly_zero : eulerianPoly 0 = 1 := by simp [eulerianPoly_def, Finset.univ_unique]

/-- Explicit evaluation $A_1(t) = 1$. -/
@[simp, grind =]
theorem eulerianPoly_one : eulerianPoly 1 = 1 := by
  rw [eulerianPoly_eq_hirzebruchEulerianPoly le_rfl, Polynomial.hirzebruchEulerianPoly_one]

/-- Explicit evaluation $A_2(t) = 1 + t$. -/
theorem eulerianPoly_two : eulerianPoly 2 = 1 + Polynomial.X := by
  rw [eulerianPoly_eq_hirzebruchEulerianPoly (by omega), Polynomial.hirzebruchEulerianPoly_two]
  ring

/-- Explicit evaluation $A_3(t) = 1 + 4 t + t^2$. -/
theorem eulerianPoly_three :
    eulerianPoly 3 = 1 + 4 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [eulerianPoly_eq_hirzebruchEulerianPoly (by omega), Polynomial.hirzebruchEulerianPoly_three]
  ring

/-- Explicit evaluation $A_4(t) = 1 + 11 t + 11 t^2 + t^3$. -/
theorem eulerianPoly_four :
    eulerianPoly 4 = 1 + 11 * Polynomial.X + 11 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [eulerianPoly_eq_hirzebruchEulerianPoly (by omega), Polynomial.hirzebruchEulerianPoly_four]
  ring

/-- Explicit evaluation $A_5(t) = 1 + 26 t + 66 t^2 + 26 t^3 + t^4$. -/
theorem eulerianPoly_five :
    eulerianPoly 5 =
      1 + 26 * Polynomial.X + 66 * Polynomial.X ^ 2 + 26 * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 := by
  rw [eulerianPoly_eq_hirzebruchEulerianPoly (by omega), Polynomial.hirzebruchEulerianPoly_five]
  ring

/-! #### MacMahon–Carlitz Refined Eulerian Polynomial $\tilde{A}_d(t, q)$ -/

/-- The MacMahon–Carlitz refined Eulerian polynomial
$\tilde{A}_d(t, q) = \sum_{\sigma \in S_d} q^{\mathrm{maj}(\sigma)} t^{\mathrm{desc}(\sigma)} \in
(\mathbb{Z}[T; T^{-1}])[X]$. -/
noncomputable def refinedEulerianPoly (d : ℕ) : Polynomial (LaurentPolynomial ℤ) :=
  ∑ σ : Equiv.Perm (Fin d),
    Polynomial.C (LaurentPolynomial.T (σ.majorIndex : ℤ)) * Polynomial.X ^ σ.descentCount

/-- Definitional unfolding of `refinedEulerianPoly`. -/
theorem refinedEulerianPoly_def (d : ℕ) :
    refinedEulerianPoly d =
      ∑ σ : Equiv.Perm (Fin d),
        Polynomial.C (LaurentPolynomial.T (σ.majorIndex : ℤ)) * Polynomial.X ^ σ.descentCount :=
  rfl

/-- Bridge expressing `refinedEulerianPoly d` as the image under `Polynomial.toLaurent` of the
bivariate polynomial in `(Polynomial ℤ)[X]`. -/
theorem refinedEulerianPoly_eq_map_toLaurent (d : ℕ) :
    refinedEulerianPoly d =
      (∑ σ : Equiv.Perm (Fin d),
        Polynomial.C (Polynomial.X ^ σ.majorIndex : Polynomial ℤ) *
          Polynomial.X ^ σ.descentCount).map Polynomial.toLaurent := by
  rw [refinedEulerianPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.toLaurent_X_pow]

/-- Specializing $q = 1$ in `refinedEulerianPoly d` via `evalOneLaurent` recovers `eulerianPoly d`.
-/
@[simp, grind =]
theorem map_evalOneLaurent_refinedEulerianPoly (d : ℕ) :
    (refinedEulerianPoly d).map evalOneLaurent = eulerianPoly d := by
  rw [refinedEulerianPoly_def, eulerianPoly_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp

/-- Explicit evaluation $\tilde{A}_0(t, q) = 1$. -/
@[simp, grind =]
theorem refinedEulerianPoly_zero : refinedEulerianPoly 0 = 1 := by
  simp [refinedEulerianPoly_def, Finset.univ_unique]

/-- Explicit evaluation $\tilde{A}_1(t, q) = 1$. -/
@[simp, grind =]
theorem refinedEulerianPoly_one : refinedEulerianPoly 1 = 1 := by
  simp [refinedEulerianPoly_def, Finset.univ_unique]

private def permCountMaj (d k r : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦
    σ.descentCount = k ∧ σ.majorIndex = r).card

private lemma coeff_coeff_refinedEulerianPoly (d k : ℕ) (m : ℤ) :
    ((refinedEulerianPoly d).coeff k).coeff m =
      ∑ r ∈ Finset.range (d.choose 2 + 1),
        if m = (r : ℤ) then (permCountMaj d k r : ℤ) else 0 := by
  classical
  rw [refinedEulerianPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hterm0 : ∀ σ : Equiv.Perm (Fin d),
      (if k = σ.descentCount then LaurentPolynomial.T (σ.majorIndex : ℤ) else 0).coeff m =
        if k = σ.descentCount ∧ (σ.majorIndex : ℤ) = m then (1 : ℤ) else 0 := fun σ ↦ by
    split_ifs with h1 h2 h2
    · rw [LaurentPolynomial.T_apply, ite_eq_left h2.2]
    · rw [LaurentPolynomial.T_apply, ite_eq_right]
      intro hm; exact h2 ⟨h1, hm⟩
    · exact False.elim (h1 h2.1)
    · simp
  simp_rw [hterm0]
  by_cases hm : 0 ≤ m ∧ m.toNat < d.choose 2 + 1
  · rw [Finset.sum_eq_single m.toNat]
    · have hcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm.1
      rw [ite_eq_left hcast.symm, permCountMaj]
      have hterm : ∀ σ : Equiv.Perm (Fin d),
          (if k = σ.descentCount ∧ (σ.majorIndex : ℤ) = m then (1 : ℤ) else 0) =
            if σ.descentCount = k ∧ σ.majorIndex = m.toNat then (1 : ℤ) else 0 := fun σ ↦ by
        split_ifs with h1 h2 h2 <;> omega
      simp_rw [hterm, Finset.sum_boole]
    · intro r _ hrm
      rw [ite_eq_right]
      omega
    · intro hnot; exact (hnot (Finset.mem_range.mpr hm.2)).elim
  · trans (0 : ℤ)
    · refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hmaj := σ.majorIndex_le_choose_two
      rw [ite_eq_right]
      rintro ⟨_, h2⟩; omega
    · symm; refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [ite_eq_right]; have := Finset.mem_range.mp hr; omega

private lemma natDegree_refinedEulerianPoly_le (d : ℕ) :
    (refinedEulerianPoly d).natDegree ≤ d - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [refinedEulerianPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
  have := σ.descentCount_le_pred; omega

private lemma coeff_refinedEulerianPoly_eq (d k : ℕ) :
    (refinedEulerianPoly d).coeff k =
      ∑ r ∈ Finset.range (d.choose 2 + 1),
        LaurentPolynomial.C (permCountMaj d k r : ℤ) * LaurentPolynomial.T (r : ℤ) := by
  ext m
  rw [coeff_coeff_refinedEulerianPoly, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [eq_comm]

private lemma polynomial_C_mul_X_coeff (a : LaurentPolynomial ℤ) (n k : ℕ) :
    (Polynomial.C a * Polynomial.X ^ n).coeff k = if n = k then a else 0 := by
  rw [Polynomial.coeff_C_mul_X_pow]; simp_rw [eq_comm]

/-- Explicit evaluation $\tilde{A}_2(t, q) = 1 + q t$. -/
theorem refinedEulerianPoly_two :
    refinedEulerianPoly 2 =
      1 + Polynomial.C (LaurentPolynomial.T 1) * Polynomial.X := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
  by_cases hk : k ≤ 1
  · rw [coeff_refinedEulerianPoly_eq, show Nat.choose 2 2 + 1 = 2 by decide]
    interval_cases k
    · have h0 : permCountMaj 2 0 0 = 1 ∧ permCountMaj 2 0 1 = 0 := by decide
      simp [Finset.sum_range_succ, h0.1, h0.2]
    · have h1 : permCountMaj 2 1 0 = 0 ∧ permCountMaj 2 1 1 = 1 := by decide
      simp [Finset.sum_range_succ, h1.1, h1.2]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_refinedEulerianPoly_le 2) (by omega)),
      ite_eq_right (by omega), ite_eq_right (by omega), zero_add]

/-- Explicit evaluation $\tilde{A}_3(t, q) = 1 + 2(1 + q) q t + q^3 t^2$. -/
theorem refinedEulerianPoly_three :
    refinedEulerianPoly 3 =
      1 + Polynomial.C (2 * (1 + LaurentPolynomial.T 1) * LaurentPolynomial.T 1) * Polynomial.X +
        Polynomial.C (LaurentPolynomial.T 3) * Polynomial.X ^ 2 := by
  have hc1 : (2 * (1 + LaurentPolynomial.T 1) * LaurentPolynomial.T 1 : LaurentPolynomial ℤ) =
      LaurentPolynomial.C 2 * LaurentPolynomial.T 1 +
        LaurentPolynomial.C 2 * LaurentPolynomial.T 2 := by
    have h2 : (2 : LaurentPolynomial ℤ) = LaurentPolynomial.C 2 := by norm_cast
    rw [h2, mul_add, mul_one, add_mul, mul_assoc, ← LaurentPolynomial.T_add]; norm_num
  rw [hc1]
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X, polynomial_C_mul_X_coeff]
  by_cases hk : k ≤ 2
  · rw [coeff_refinedEulerianPoly_eq, show Nat.choose 3 2 + 1 = 4 by decide]
    interval_cases k
    · have h0 : permCountMaj 3 0 0 = 1 ∧ permCountMaj 3 0 1 = 0 ∧ permCountMaj 3 0 2 = 0 ∧
          permCountMaj 3 0 3 = 0 := by decide
      rcases h0 with ⟨e0, e1, e2, e3⟩
      simp [Finset.sum_range_succ, e0, e1, e2, e3]
    · have h1 : permCountMaj 3 1 0 = 0 ∧ permCountMaj 3 1 1 = 2 ∧ permCountMaj 3 1 2 = 2 ∧
          permCountMaj 3 1 3 = 0 := by decide
      rcases h1 with ⟨e0, e1, e2, e3⟩
      simp [Finset.sum_range_succ, e0, e1, e2, e3]
    · have h2 : permCountMaj 3 2 0 = 0 ∧ permCountMaj 3 2 1 = 0 ∧ permCountMaj 3 2 2 = 0 ∧
          permCountMaj 3 2 3 = 1 := by decide
      rcases h2 with ⟨e0, e1, e2, e3⟩
      simp [Finset.sum_range_succ, e0, e1, e2, e3]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_refinedEulerianPoly_le 3) (by omega)),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      zero_add, add_zero]

/-- Explicit evaluation
$\tilde{A}_4(t, q) = 1 + (3 + 5 q + 3 q^2) q t + (3 + 5 q + 3 q^2) q^3 t^2 + q^6 t^3$. -/
theorem refinedEulerianPoly_four :
    refinedEulerianPoly 4 =
      1 + Polynomial.C ((3 + 5 * LaurentPolynomial.T 1 + 3 * LaurentPolynomial.T 2) *
          LaurentPolynomial.T 1) * Polynomial.X +
        Polynomial.C ((3 + 5 * LaurentPolynomial.T 1 + 3 * LaurentPolynomial.T 2) *
          LaurentPolynomial.T 3) * Polynomial.X ^ 2 +
        Polynomial.C (LaurentPolynomial.T 6) * Polynomial.X ^ 3 := by
  have hcast : (3 : LaurentPolynomial ℤ) = LaurentPolynomial.C 3 ∧
      (5 : LaurentPolynomial ℤ) = LaurentPolynomial.C 5 := ⟨by norm_cast, by norm_cast⟩
  have hc1 : ((3 + 5 * LaurentPolynomial.T 1 + 3 * LaurentPolynomial.T 2) *
      LaurentPolynomial.T 1 : LaurentPolynomial ℤ) =
      LaurentPolynomial.C 3 * LaurentPolynomial.T 1 +
        LaurentPolynomial.C 5 * LaurentPolynomial.T 2 +
        LaurentPolynomial.C 3 * LaurentPolynomial.T 3 := by
    rw [hcast.1, hcast.2, add_mul, add_mul, mul_assoc, mul_assoc, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add]; norm_num
  have hc2 : ((3 + 5 * LaurentPolynomial.T 1 + 3 * LaurentPolynomial.T 2) *
      LaurentPolynomial.T 3 : LaurentPolynomial ℤ) =
      LaurentPolynomial.C 3 * LaurentPolynomial.T 3 +
        LaurentPolynomial.C 5 * LaurentPolynomial.T 4 +
        LaurentPolynomial.C 3 * LaurentPolynomial.T 5 := by
    rw [hcast.1, hcast.2, add_mul, add_mul, mul_assoc, mul_assoc, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add]; norm_num
  rw [hc1, hc2]
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X, polynomial_C_mul_X_coeff, polynomial_C_mul_X_coeff]
  by_cases hk : k ≤ 3
  · rw [coeff_refinedEulerianPoly_eq, show Nat.choose 4 2 + 1 = 7 by decide]
    interval_cases k
    · have h0 : permCountMaj 4 0 0 = 1 ∧ permCountMaj 4 0 1 = 0 ∧ permCountMaj 4 0 2 = 0 ∧
          permCountMaj 4 0 3 = 0 ∧ permCountMaj 4 0 4 = 0 ∧ permCountMaj 4 0 5 = 0 ∧
          permCountMaj 4 0 6 = 0 := by decide
      rcases h0 with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      simp [Finset.sum_range_succ, e0, e1, e2, e3, e4, e5, e6]
    · have h1 : permCountMaj 4 1 0 = 0 ∧ permCountMaj 4 1 1 = 3 ∧ permCountMaj 4 1 2 = 5 ∧
          permCountMaj 4 1 3 = 3 ∧ permCountMaj 4 1 4 = 0 ∧ permCountMaj 4 1 5 = 0 ∧
          permCountMaj 4 1 6 = 0 := by decide
      rcases h1 with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      simp [Finset.sum_range_succ, e0, e1, e2, e3, e4, e5, e6]
    · have h2 : permCountMaj 4 2 0 = 0 ∧ permCountMaj 4 2 1 = 0 ∧ permCountMaj 4 2 2 = 0 ∧
          permCountMaj 4 2 3 = 3 ∧ permCountMaj 4 2 4 = 5 ∧ permCountMaj 4 2 5 = 3 ∧
          permCountMaj 4 2 6 = 0 := by decide
      rcases h2 with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      simp [Finset.sum_range_succ, e0, e1, e2, e3, e4, e5, e6]
    · have h3 : permCountMaj 4 3 0 = 0 ∧ permCountMaj 4 3 1 = 0 ∧ permCountMaj 4 3 2 = 0 ∧
          permCountMaj 4 3 3 = 0 ∧ permCountMaj 4 3 4 = 0 ∧ permCountMaj 4 3 5 = 0 ∧
          permCountMaj 4 3 6 = 1 := by decide
      rcases h3 with ⟨e0, e1, e2, e3, e4, e5, e6⟩
      simp [Finset.sum_range_succ, e0, e1, e2, e3, e4, e5, e6]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_refinedEulerianPoly_le 4) (by omega)),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), zero_add, add_zero, add_zero]

end EulerianPolynomials

end Papers.arxiv_2206_15029
