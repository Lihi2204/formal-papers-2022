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

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Regular.RegularSequence
public import Papers.arxiv_2206_15029.CrossPolytopeSeries

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cross-Polytope $\Xi_d$: Complete-Intersection Presentation, Bigrading, and Regular Sequence

Complete-intersection presentation
$R_{\Xi_d} \cong k[x_0, x_{01}, \dots, x_{0d}, x_{11}, \dots, x_{1d}] /
\langle x_{0j} x_{1j} - x_0^2 \mid 1 \le j \le d \rangle$
(`Example 1.6`), projective toric complete-intersection embedding into $\mathbb{P}^{2d}$ and its
$d = 2$ del Pezzo surface specialization with four singular points, and the regular-sequence and
$(\mathbb{N} \times \mathbb{Z})$-bidegree homogeneity proofs (`Proposition 2.2`) for the quadric
relations cutting out the toric coordinate ring of the cross-polytope $\Xi_d$ from Adeyemo and
Szendrői, *Refined Ehrhart series and bigraded rings* (`arXiv:2206.15029v1`), formalized under
standard Lean axioms.

## Main declarations

- Complete-intersection toric presentation of $R_{\Xi_d}$ (`Example 1.6`):
  - `Papers.arxiv_2206_15029.CrossVar`,
    `Papers.arxiv_2206_15029.crossVarEquivLatticeSetOne`,
    `Papers.arxiv_2206_15029.crossRel`,
    `Papers.arxiv_2206_15029.crossIdeal`,
    `Papers.arxiv_2206_15029.freeCrossRel`,
    `Papers.arxiv_2206_15029.freeCrossIdeal`,
    `Papers.arxiv_2206_15029.crossEvalHom`,
    `Papers.arxiv_2206_15029.ker_crossEvalHom`,
    `Papers.arxiv_2206_15029.ker_polytopeEvalHom_crossPolytope`,
    `Papers.arxiv_2206_15029.crossPolytopeQuotientAlgEquiv`.
- Regular-sequence and $(\mathbb{N} \times \mathbb{Z})$-bidegree homogeneity (`Proposition 2.2`):
  - `Papers.arxiv_2206_15029.isRegular_crossRel_list`,
    `Papers.arxiv_2206_15029.crossVarBidegree`,
    `Papers.arxiv_2206_15029.crossMonomialBidegree`,
    `Papers.arxiv_2206_15029.crossEvalHom_X_none_mem_polytopeBigrading`,
    `Papers.arxiv_2206_15029.crossEvalHom_X_inl_mem_polytopeBigrading`,
    `Papers.arxiv_2206_15029.crossEvalHom_X_inr_mem_polytopeBigrading`,
    `Papers.arxiv_2206_15029.crossEvalHom_X_mem_polytopeBigrading`,
    `Papers.arxiv_2206_15029.crossRel_bihomogeneous`,
    `Papers.arxiv_2206_15029.isHomogeneous_crossRel`.
- Projective complete intersection and $d = 2$ del Pezzo specialization (`Example 1.6`):
  - `Papers.arxiv_2206_15029.isClosedImmersion_toricProjEmbedding_crossPolytope`,
    `Papers.arxiv_2206_15029.crossPolytope_completeIntersection_proj`,
    `Papers.arxiv_2206_15029.crossIdeal_two`,
    `Papers.arxiv_2206_15029.crossPolytopeTwoQuotientAlgEquiv`,
    `Papers.arxiv_2206_15029.crossEhrhartPoly_two`,
    `Papers.arxiv_2206_15029.leadingCoeff_crossEhrhartPoly_two`,
    `Papers.arxiv_2206_15029.crossTwoJacobian`,
    `Papers.arxiv_2206_15029.crossTwoJacobian_minors_zero_iff_four_sing_pts`,
    `Papers.arxiv_2206_15029.crossTwoJacobian_rank_lt_two_iff_four_sing_pts`.

## Source correspondence

- `main.tex` (`arXiv:2206.15029v1`):
  - §1.2, Example 1.6 (lines 218–236): `CrossVar`, `crossVarEquivLatticeSetOne`, `crossRel`,
    `crossIdeal`, `freeCrossRel`, `freeCrossIdeal`, `crossEvalHom`, `ker_crossEvalHom`,
    `ker_polytopeEvalHom_crossPolytope`, `crossPolytopeQuotientAlgEquiv`,
    `isClosedImmersion_toricProjEmbedding_crossPolytope`,
    `crossPolytope_completeIntersection_proj`, `crossIdeal_two`,
    `crossPolytopeTwoQuotientAlgEquiv`, `crossEhrhartPoly_two`,
    `leadingCoeff_crossEhrhartPoly_two`, `crossTwoJacobian`,
    `crossTwoJacobian_minors_zero_iff_four_sing_pts`,
    `crossTwoJacobian_rank_lt_two_iff_four_sing_pts`.
  - §2.3 (lines 291–305, Proposition 2.2 `\label{prop:cross}`): `isRegular_crossRel_list`,
    `crossVarBidegree`, `crossMonomialBidegree`, `crossEvalHom_X_none_mem_polytopeBigrading`,
    `crossEvalHom_X_inl_mem_polytopeBigrading`, `crossEvalHom_X_inr_mem_polytopeBigrading`,
    `crossEvalHom_X_mem_polytopeBigrading`, `crossRel_bihomogeneous`, `isHomogeneous_crossRel`.
-/

@[expose] public section

open scoped Pointwise Polynomial PowerSeries LaurentPolynomial

namespace Papers.arxiv_2206_15029

/-! ### 1. Complete-Intersection Presentation and Regular Sequence for $R_{\Xi_d}$ -/

section CrossCompleteIntersection

/-- Variable index type for the polynomial presentation of $R_{\Xi_d}$ (`Example 1.6`):
`none` corresponds to $x_0$ (the origin), `some (Sum.inl j)` corresponds to $x_{0j}$ ($+e_j$),
and `some (Sum.inr j)` corresponds to $x_{1j}$ ($-e_j$). -/
abbrev CrossVar (d : ℕ) : Type := Option (Fin d ⊕ Fin d)

/-- Canonical bijection between `CrossVar d` and the degree-$1$ lattice points of
`crossPolytope d`. -/
@[no_expose]
noncomputable def crossVarEquivLatticeSetOne (d : ℕ) :
    CrossVar d ≃ LatticePolytope.latticeSet (crossPolytope d) 1 := by
  let f : CrossVar d → LatticePolytope.latticeSet (crossPolytope d) 1 := fun
    | none => ⟨0, by rw [latticeSet_crossPolytope_one]; exact Or.inl (Or.inl rfl)⟩
    | some (Sum.inl j) =>
      ⟨Pi.single j 1, by rw [latticeSet_crossPolytope_one]; exact Or.inl (Or.inr ⟨j, rfl⟩)⟩
    | some (Sum.inr j) =>
      ⟨-Pi.single j 1, by rw [latticeSet_crossPolytope_one]; exact Or.inr ⟨j, rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun a b hab ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
    rcases a with _ | (i | i) <;> rcases b with _ | (j | j)
    · rfl
    · exfalso; have := congrFun hval j; simp [f] at this
    · exfalso; have := congrFun hval j; simp [f] at this
    · exfalso; have := congrFun hval i; simp [f] at this
    · congr 2; by_contra hij; have := congrFun hval i; simp [f, hij] at this
    · exfalso; have h1 := congrFun hval i; by_cases hij : i = j <;> simp [f, hij] at h1
    · exfalso; have := congrFun hval i; simp [f] at this
    · exfalso; have h1 := congrFun hval i; by_cases hij : i = j <;> simp [f, hij] at h1
    · congr 2; by_contra hij; have := congrFun hval i; simp [f, hij] at this
  · rw [latticeSet_crossPolytope_one] at hz
    rcases hz with ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some (Sum.inl j), rfl⟩
    · exact ⟨some (Sum.inr j), rfl⟩

/-- `crossVarEquivLatticeSetOne d none` is the origin $0 \in \mathbb{Z}^d$. -/
@[simp, grind =]
theorem coe_crossVarEquivLatticeSetOne_none (d : ℕ) :
    (crossVarEquivLatticeSetOne d none).1 = 0 := by rfl

/-- `crossVarEquivLatticeSetOne d (some (Sum.inl j))` is $+e_j$. -/
@[simp, grind =]
theorem coe_crossVarEquivLatticeSetOne_inl (d : ℕ) (j : Fin d) :
    (crossVarEquivLatticeSetOne d (some (Sum.inl j))).1 = Pi.single j 1 := by rfl

/-- `crossVarEquivLatticeSetOne d (some (Sum.inr j))` is $-e_j$. -/
@[simp, grind =]
theorem coe_crossVarEquivLatticeSetOne_inr (d : ℕ) (j : Fin d) :
    (crossVarEquivLatticeSetOne d (some (Sum.inr j))).1 = -Pi.single j 1 := by rfl

/-- The $j$-th quadric relation $x_{0j} x_{1j} - x_0^2 \in k[x_0, x_{0j}, x_{1j}]$. -/
noncomputable def crossRel (k : Type*) [CommRing k] {d : ℕ} (j : Fin d) :
    MvPolynomial (CrossVar d) k :=
  MvPolynomial.X (some (Sum.inl j)) * MvPolynomial.X (some (Sum.inr j)) -
    MvPolynomial.X none ^ 2

/-- Definitional unfolding of `crossRel`. -/
theorem crossRel_def (k : Type*) [CommRing k] {d : ℕ} (j : Fin d) :
    crossRel k j =
      MvPolynomial.X (some (Sum.inl j)) * MvPolynomial.X (some (Sum.inr j)) -
        MvPolynomial.X none ^ 2 := rfl

/-- The defining ideal $\langle x_{0j} x_{1j} - x_0^2 \mid 1 \le j \le d \rangle$ in
$k[x_0, x_{0j}, x_{1j}]$. -/
noncomputable def crossIdeal (k : Type*) [CommRing k] (d : ℕ) :
    Ideal (MvPolynomial (CrossVar d) k) :=
  Ideal.span (Set.range (crossRel k : Fin d → MvPolynomial (CrossVar d) k))

/-- Definitional unfolding of `crossIdeal`. -/
theorem crossIdeal_def (k : Type*) [CommRing k] (d : ℕ) :
    crossIdeal k d =
      Ideal.span (Set.range (crossRel k : Fin d → MvPolynomial (CrossVar d) k)) := rfl

/-- The $j$-th quadric relation $x_{e_j, 1} x_{-e_j, 1} - x_{0, 1}^2$ inside
`FreePolytopeAlgebra k (crossPolytope d)`. -/
noncomputable def freeCrossRel (k : Type*) [CommRing k] {d : ℕ} (j : Fin d) :
    FreePolytopeAlgebra k (crossPolytope d) :=
  MvPolynomial.rename (crossVarEquivLatticeSetOne d) (crossRel k j)

/-- The quadric relation ideal inside `FreePolytopeAlgebra k (crossPolytope d)`. -/
noncomputable def freeCrossIdeal (k : Type*) [CommRing k] (d : ℕ) :
    Ideal (FreePolytopeAlgebra k (crossPolytope d)) :=
  Ideal.span (Set.range (freeCrossRel k : Fin d → FreePolytopeAlgebra k (crossPolytope d)))

/-- Evaluation homomorphism $k[x_0, x_{0j}, x_{1j}] \to R_{\Xi_d}$ obtained by composing
`polytopeEvalHom` with `MvPolynomial.rename (crossVarEquivLatticeSetOne d)`. -/
noncomputable def crossEvalHom (k : Type*) [CommRing k] (d : ℕ) :
    MvPolynomial (CrossVar d) k →ₐ[k]
      PolytopeRing k (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d) :=
  (polytopeEvalHom k (crossPolytope d) (crossPolytope_nonempty d)
    (convex_crossPolytope d)).comp (MvPolynomial.rename (crossVarEquivLatticeSetOne d))

/-- `crossEvalHom k d` vanishes on each quadric relation `crossRel k j`. -/
@[simp, grind =]
theorem crossEvalHom_crossRel (k : Type*) [CommRing k] {d : ℕ} (j : Fin d) :
    crossEvalHom k d (crossRel k j) = 0 := by
  rw [crossEvalHom, AlgHom.comp_apply, crossRel_def, map_sub, map_mul, map_pow,
    MvPolynomial.rename_X, MvPolynomial.rename_X, MvPolynomial.rename_X,
    map_sub, map_mul, map_pow, polytopeEvalHom_X, polytopeEvalHom_X, polytopeEvalHom_X,
    sq, coneMonomial_mul, coneMonomial_mul]
  rw [sub_eq_zero]; congr 1; simp

private lemma crossIdeal_le_ker_crossEvalHom (k : Type*) [CommRing k] (d : ℕ) :
    crossIdeal k d ≤ RingHom.ker (crossEvalHom k d).toRingHom := by
  rw [crossIdeal_def, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact crossEvalHom_crossRel k j

private def crossConeOfExp (d : ℕ) (μ : CrossVar d →₀ ℕ) :
    polytopeConeMonoid (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d) :=
  ⟨(∑ v : CrossVar d, μ v,
      fun j : Fin d ↦ (μ (some (Sum.inl j)) : ℤ) - (μ (some (Sum.inr j)) : ℤ)),
    mem_latticeSet_crossPolytope_iff_natAbs.mpr <| by
      have hsub : ∀ j : Fin d,
          ((μ (some (Sum.inl j)) : ℤ) - (μ (some (Sum.inr j)) : ℤ)).natAbs ≤
            μ (some (Sum.inl j)) + μ (some (Sum.inr j)) := fun j ↦ by omega
      calc ∑ j : Fin d, ((μ (some (Sum.inl j)) : ℤ) - (μ (some (Sum.inr j)) : ℤ)).natAbs
          ≤ ∑ j : Fin d, (μ (some (Sum.inl j)) + μ (some (Sum.inr j))) :=
            Finset.sum_le_sum fun j _ ↦ hsub j
        _ ≤ μ none + ∑ j : Fin d, (μ (some (Sum.inl j)) + μ (some (Sum.inr j))) := by omega
        _ = ∑ v : CrossVar d, μ v := by
            rw [Fintype.sum_option, Fintype.sum_sum_type, Finset.sum_add_distrib]⟩

private noncomputable def crossExpOfCone {d : ℕ}
    (m : polytopeConeMonoid (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d)) :
    CrossVar d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | none => m.1.1 - ∑ j : Fin d, (m.1.2 j).natAbs
    | some (Sum.inl j) => (m.1.2 j).toNat
    | some (Sum.inr j) => (-(m.1.2 j)).toNat

private lemma crossConeOfExp_crossExpOfCone {d : ℕ}
    (m : polytopeConeMonoid (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d)) :
    crossConeOfExp d (crossExpOfCone m) = m := by
  rcases m with ⟨⟨r, v⟩, hv⟩
  rw [mem_polytopeConeMonoid, mem_latticeSet_crossPolytope_iff_natAbs] at hv
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · dsimp [crossConeOfExp, crossExpOfCone]
    rw [Fintype.sum_option, Fintype.sum_sum_type]; dsimp only; rw [← Finset.sum_add_distrib]
    have hsum_abs : (∑ j : Fin d, ((v j).toNat + (-v j).toNat)) = ∑ j : Fin d, (v j).natAbs :=
      Finset.sum_congr rfl fun j _ ↦ by omega
    rw [hsum_abs]; exact Nat.sub_add_cancel hv
  · dsimp [crossConeOfExp, crossExpOfCone]; omega

private lemma crossEvalHom_monomial (k : Type*) [CommRing k] (d : ℕ) (μ : CrossVar d →₀ ℕ) :
    crossEvalHom k d (MvPolynomial.monomial μ 1) =
      AddMonoidAlgebra.single (crossConeOfExp d μ) (1 : k) := by
  classical
  have h1 : (MvPolynomial.monomial μ (1 : k)) =
      ∏ v : CrossVar d, MvPolynomial.X v ^ μ v := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod,
      ← Finset.prod_subset (Finset.subset_univ μ.support)]
    intro v _ hv; simp [Finsupp.notMem_support_iff.mp hv]
  rw [h1, map_prod]
  have hterm : ∀ v : CrossVar d,
      crossEvalHom k d (MvPolynomial.X v ^ μ v) =
        AddMonoidAlgebra.single
          (μ v • (⟨(1, (crossVarEquivLatticeSetOne d v).1),
            (crossVarEquivLatticeSetOne d v).2⟩ :
            polytopeConeMonoid (crossPolytope d) (crossPolytope_nonempty d)
              (convex_crossPolytope d))) (1 : k) := fun v ↦ by
    rw [map_pow, crossEvalHom, AlgHom.comp_apply, MvPolynomial.rename_X, polytopeEvalHom_X,
      coneMonomial_def, AddMonoidAlgebra.single_pow, one_pow]
  simp_rw [hterm]
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1; apply Subtype.ext
  let S : polytopeConeMonoid (crossPolytope d) (crossPolytope_nonempty d)
      (convex_crossPolytope d) :=
    ∑ v : CrossVar d,
      μ v • (⟨(1, (crossVarEquivLatticeSetOne d v).1),
        (crossVarEquivLatticeSetOne d v).2⟩ :
        polytopeConeMonoid (crossPolytope d) (crossPolytope_nonempty d)
          (convex_crossPolytope d))
  have hsum_val : S.1 = ∑ v : CrossVar d, μ v • ((1 : ℕ), (crossVarEquivLatticeSetOne d v).1) := by
    let sub := AddSubmonoid.subtype
      (polytopeConeMonoid (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d))
    change sub S = _; dsimp only [S]; rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [map_nsmul]; rfl
  change S.1 = (crossConeOfExp d μ).1
  rw [hsum_val]
  refine Prod.ext (by simp [Prod.fst_sum, crossConeOfExp]) (funext fun j ↦ ?_)
  simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, crossConeOfExp]
  rw [Fintype.sum_option, Fintype.sum_sum_type, coe_crossVarEquivLatticeSetOne_none,
    Pi.zero_apply, smul_zero, zero_add]
  simp_rw [coe_crossVarEquivLatticeSetOne_inl, coe_crossVarEquivLatticeSetOne_inr, Pi.neg_apply]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
  · simp; ring
  · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
  · intro h; exact (h (Finset.mem_univ j)).elim
  · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
  · intro h; exact (h (Finset.mem_univ j)).elim

private lemma monomial_sub_canonical_mem_crossIdeal (k : Type*) [CommRing k] (d : ℕ)
    (μ : CrossVar d →₀ ℕ) :
    MvPolynomial.monomial μ (1 : k) -
        MvPolynomial.monomial (crossExpOfCone (crossConeOfExp d μ)) (1 : k) ∈
      crossIdeal k d := by
  classical
  let π := Ideal.Quotient.mk (crossIdeal k d)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  have hrel : ∀ j : Fin d,
      π (MvPolynomial.X (some (Sum.inl j))) * π (MvPolynomial.X (some (Sum.inr j))) =
        π (MvPolynomial.X none) ^ 2 := by
    intro j
    have hm : crossRel k j ∈ crossIdeal k d :=
      Ideal.subset_span ⟨j, rfl⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, crossRel_def, map_sub, map_mul, map_pow,
      sub_eq_zero] at hm
    exact hm
  have heval_pi : ∀ ν : CrossVar d →₀ ℕ,
      π (MvPolynomial.monomial ν (1 : k)) =
        π (MvPolynomial.X none) ^ (ν none) *
          ∏ j : Fin d,
            (π (MvPolynomial.X (some (Sum.inl j))) ^ (ν (some (Sum.inl j))) *
              π (MvPolynomial.X (some (Sum.inr j))) ^ (ν (some (Sum.inr j)))) := by
    intro ν
    have hν : (MvPolynomial.monomial ν (1 : k)) = ∏ v : CrossVar d, MvPolynomial.X v ^ ν v := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod,
        ← Finset.prod_subset (Finset.subset_univ ν.support)]
      intro v _ hv
      simp [Finsupp.notMem_support_iff.mp hv]
    rw [hν, map_prod, Fintype.prod_option, Fintype.prod_sum_type, Finset.prod_mul_distrib]
    simp [map_pow]
  have hpair : ∀ (a b : ℕ) (j : Fin d),
      π (MvPolynomial.X (some (Sum.inl j))) ^ a *
        π (MvPolynomial.X (some (Sum.inr j))) ^ b =
        π (MvPolynomial.X none) ^ (2 * min a b) *
          π (MvPolynomial.X (some (Sum.inl j))) ^ (((a : ℤ) - (b : ℤ)).toNat) *
          π (MvPolynomial.X (some (Sum.inr j))) ^ (((b : ℤ) - (a : ℤ)).toNat) := by
    intro a b j
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, show ((a : ℤ) - (b : ℤ)).toNat = 0 by omega,
        show ((b : ℤ) - (a : ℤ)).toNat = b - a by omega, pow_zero, mul_one]
      conv_lhs => rw [show b = a + (b - a) by omega]
      rw [pow_add, ← mul_assoc, ← mul_pow, hrel j, ← pow_mul, mul_comm 2 a]
    · rw [min_eq_right hba, show ((a : ℤ) - (b : ℤ)).toNat = a - b by omega,
        show ((b : ℤ) - (a : ℤ)).toNat = 0 by omega, pow_zero, mul_one]
      conv_lhs => rw [show a = (a - b) + b by omega]
      rw [pow_add, mul_assoc, ← mul_pow, hrel j, ← pow_mul, mul_comm 2 b]
      ring
  rw [heval_pi μ, heval_pi (crossExpOfCone (crossConeOfExp d μ))]
  simp_rw [hpair (μ (some (Sum.inl _))) (μ (some (Sum.inr _)))]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hexp_none : μ none + ∑ j : Fin d, 2 * min (μ (some (Sum.inl j))) (μ (some (Sum.inr j))) =
      crossExpOfCone (crossConeOfExp d μ) none := by
    dsimp [crossExpOfCone, crossConeOfExp]
    rw [Fintype.sum_option, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hsum_abs : (∑ j : Fin d,
        ((μ (some (Sum.inl j)) : ℤ) - (μ (some (Sum.inr j)) : ℤ)).natAbs) =
        ∑ j : Fin d,
          (μ (some (Sum.inl j)) + μ (some (Sum.inr j)) -
            2 * min (μ (some (Sum.inl j))) (μ (some (Sum.inr j)))) :=
      Finset.sum_congr rfl fun j _ ↦ by omega
    rw [hsum_abs]
    have hle2 : ∑ j : Fin d,
        (μ (some (Sum.inl j)) + μ (some (Sum.inr j)) -
          2 * min (μ (some (Sum.inl j))) (μ (some (Sum.inr j)))) ≤
        ∑ j : Fin d, (μ (some (Sum.inl j)) + μ (some (Sum.inr j))) :=
      Finset.sum_le_sum fun j _ ↦ by omega
    have hsub : (∑ j : Fin d, (μ (some (Sum.inl j)) + μ (some (Sum.inr j)))) -
        (∑ j : Fin d,
          (μ (some (Sum.inl j)) + μ (some (Sum.inr j)) -
            2 * min (μ (some (Sum.inl j))) (μ (some (Sum.inr j))))) =
        ∑ j : Fin d, 2 * min (μ (some (Sum.inl j))) (μ (some (Sum.inr j))) := by
      have h1 : (∑ j : Fin d,
          ((μ (some (Sum.inl j)) + μ (some (Sum.inr j))) -
            2 * min (μ (some (Sum.inl j))) (μ (some (Sum.inr j))))) +
          ∑ j : Fin d, 2 * min (μ (some (Sum.inl j))) (μ (some (Sum.inr j))) =
          ∑ j : Fin d, (μ (some (Sum.inl j)) + μ (some (Sum.inr j))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by omega
      omega
    rw [Nat.add_sub_assoc hle2, hsub]
  have hexp_inl : ∀ j : Fin d,
      ((μ (some (Sum.inl j)) : ℤ) - (μ (some (Sum.inr j)) : ℤ)).toNat =
        crossExpOfCone (crossConeOfExp d μ) (some (Sum.inl j)) := by
    intro j
    dsimp [crossExpOfCone, crossConeOfExp]
  have hexp_inr : ∀ j : Fin d,
      ((μ (some (Sum.inr j)) : ℤ) - (μ (some (Sum.inl j)) : ℤ)).toNat =
        crossExpOfCone (crossConeOfExp d μ) (some (Sum.inr j)) := by
    intro j
    dsimp [crossExpOfCone, crossConeOfExp]
    congr 1
    ring
  rw [← hexp_none, pow_add, Finset.prod_mul_distrib]
  simp_rw [← hexp_inl, ← hexp_inr]
  ring

/-- Exact kernel characterization for `crossEvalHom`:
$\ker(k[x_0, x_{0j}, x_{1j}] \to R_{\Xi_d}) = \langle x_{0j} x_{1j} - x_0^2 \mid 1 \le j \le d
\rangle$. -/
theorem ker_crossEvalHom (k : Type*) [CommRing k] (d : ℕ) :
    RingHom.ker (crossEvalHom k d).toRingHom = crossIdeal k d := by
  apply le_antisymm _ (crossIdeal_le_ker_crossEvalHom k d)
  intro f hf
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
  let f₀ : MvPolynomial (CrossVar d) k :=
    ∑ μ ∈ f.support, f.coeff μ • MvPolynomial.monomial (crossExpOfCone (crossConeOfExp d μ)) 1
  have hdiff : f - f₀ ∈ crossIdeal k d := by
    have hf_sub : f - f₀ =
        ∑ μ ∈ f.support,
          MvPolynomial.C (f.coeff μ) * (MvPolynomial.monomial μ (1 : k) -
            MvPolynomial.monomial (crossExpOfCone (crossConeOfExp d μ)) 1) := by
      conv_lhs => rw [f.as_sum]
      dsimp only [f₀]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [← MvPolynomial.smul_eq_C_mul, smul_sub]
      congr 1
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hf_sub]
    exact Ideal.sum_mem _ fun μ _ ↦ Ideal.mul_mem_left _ (MvPolynomial.C (f.coeff μ))
      (monomial_sub_canonical_mem_crossIdeal k d μ)
  have hf0_eval : crossEvalHom k d f₀ = 0 := by
    have hdiff_ker : crossEvalHom k d (f - f₀) = 0 :=
      crossIdeal_le_ker_crossEvalHom k d hdiff
    rw [map_sub, hf, zero_sub, neg_eq_zero] at hdiff_ker
    exact hdiff_ker
  have hf0_zero : f₀ = 0 := by
    classical
    let S := f.support.image (crossConeOfExp d)
    have hcoeff_sum : ∀ m : polytopeConeMonoid (crossPolytope d)
        (crossPolytope_nonempty d) (convex_crossPolytope d),
        (crossEvalHom k d f₀).coeff m =
          ∑ μ ∈ f.support.filter (fun ν ↦ crossConeOfExp d ν = m), f.coeff μ := by
      intro m
      dsimp only [f₀]
      rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      simp_rw [map_smul, crossEvalHom_monomial, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, crossConeOfExp_crossExpOfCone]
      rw [Finset.sum_filter]
    have hsum_zero : ∀ m,
        (∑ μ ∈ f.support.filter (fun ν ↦ crossConeOfExp d ν = m), f.coeff μ) = 0 := by
      intro m
      rw [← hcoeff_sum m, hf0_eval]
      rfl
    have hfiber :
        f₀ = ∑ m ∈ S,
          (∑ μ ∈ f.support.filter (fun ν ↦ crossConeOfExp d ν = m), f.coeff μ) •
            MvPolynomial.monomial (crossExpOfCone m) (1 : k) := by
      dsimp only [f₀, S]
      rw [← Finset.sum_fiberwise_of_maps_to (s := f.support)
        (t := f.support.image (crossConeOfExp d)) (g := crossConeOfExp d)
        (fun μ hμ ↦ Finset.mem_image_of_mem _ hμ)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [(Finset.mem_filter.mp hμ).2]
    rw [hfiber]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [hsum_zero m, zero_smul]
  rw [hf0_zero, sub_zero] at hdiff
  exact hdiff

/-- Exact kernel characterization for `polytopeEvalHom` on `crossPolytope d`:
$\ker(S_{\Xi_d} \to R_{\Xi_d}) = \langle x_{e_j, 1} x_{-e_j, 1} - x_{0, 1}^2 \mid 1 \le j \le d
\rangle$. -/
theorem ker_polytopeEvalHom_crossPolytope (k : Type*) [CommRing k] (d : ℕ) :
    RingHom.ker
        (polytopeEvalHom k (crossPolytope d) (crossPolytope_nonempty d)
          (convex_crossPolytope d)).toRingHom =
      freeCrossIdeal k d := by
  let e := MvPolynomial.renameEquiv k (crossVarEquivLatticeSetOne d)
  have hker : RingHom.ker (crossEvalHom k d).toRingHom =
      Ideal.comap e.toRingHom
        (RingHom.ker (polytopeEvalHom k (crossPolytope d) (crossPolytope_nonempty d)
          (convex_crossPolytope d)).toRingHom) := by
    ext x
    exact Iff.rfl
  rw [ker_crossEvalHom] at hker
  have himg : Ideal.map e.toRingHom (crossIdeal k d) = freeCrossIdeal k d := by
    rw [crossIdeal_def, freeCrossIdeal, Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  rw [← himg, hker]
  exact (Ideal.map_comap_of_surjective (f := e.toRingHom) e.surjective _).symm

/-- Complete-intersection $k$-algebra isomorphism:
$$
  k[x_0, x_{01}, \dots, x_{0d}, x_{11}, \dots, x_{1d}] /
    \langle x_{0j} x_{1j} - x_0^2 \mid 1 \le j \le d \rangle \simeq_{\mathrm{alg}} R_{\Xi_d}.
$$ -/
@[no_expose]
noncomputable def crossPolytopeQuotientAlgEquiv (k : Type*) [CommRing k] (d : ℕ) :
    (MvPolynomial (CrossVar d) k ⧸ crossIdeal k d) ≃ₐ[k]
      PolytopeRing k (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d) :=
  let liftHom : (MvPolynomial (CrossVar d) k ⧸ crossIdeal k d) →ₐ[k]
      PolytopeRing k (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d) :=
    Ideal.Quotient.liftₐ (crossIdeal k d) (crossEvalHom k d) fun _ ha ↦
      RingHom.mem_ker.mp (crossIdeal_le_ker_crossEvalHom k d ha)
  AlgEquiv.ofBijective liftHom
    ⟨by
      change Function.Injective liftHom.toRingHom
      rw [RingHom.injective_iff_ker_eq_bot]
      have hker : RingHom.ker liftHom.toRingHom =
          (RingHom.ker (crossEvalHom k d).toRingHom).map (Ideal.Quotient.mk (crossIdeal k d)) := by
        ext x
        refine Quotient.inductionOn' x fun p ↦ ?_
        change crossEvalHom k d p = 0 ↔
          Ideal.Quotient.mk (crossIdeal k d) p ∈
            (RingHom.ker (crossEvalHom k d).toRingHom).map
              (Ideal.Quotient.mk (crossIdeal k d))
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        refine ⟨fun hp ↦ ⟨p, hp, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ ?_⟩
        have hsub : p - q ∈ crossIdeal k d := Ideal.Quotient.eq.mp hqp.symm
        have hpq : crossEvalHom k d (p - q) = 0 :=
          RingHom.mem_ker.mp (crossIdeal_le_ker_crossEvalHom k d hsub)
        rw [map_sub] at hpq
        exact (sub_eq_zero.mp hpq).trans (RingHom.mem_ker.mp hq)
      rw [hker, ker_crossEvalHom, Ideal.map_quotient_self],
    fun y ↦ by
      have hsurj : Function.Surjective (crossEvalHom k d) := by
        have hcomp : ⇑(crossEvalHom k d) =
            ⇑(polytopeEvalHom k (crossPolytope d) (crossPolytope_nonempty d)
              (convex_crossPolytope d)) ∘
              ⇑(MvPolynomial.rename (crossVarEquivLatticeSetOne d)) := rfl
        rw [hcomp]
        exact (polytopeEvalHom_surjective_of_isNormal k (crossPolytope_nonempty d)
          (convex_crossPolytope d) (isNormalLatticePolytope_crossPolytope d)).comp
          (MvPolynomial.renameEquiv k (crossVarEquivLatticeSetOne d)).surjective
      obtain ⟨p, rfl⟩ := hsurj y
      exact ⟨Ideal.Quotient.mk (crossIdeal k d) p, rfl⟩⟩

/-- Evaluation of `crossPolytopeQuotientAlgEquiv` on a quotient class agrees with `crossEvalHom`. -/
@[simp, grind =]
theorem crossPolytopeQuotientAlgEquiv_mk (k : Type*) [CommRing k] (d : ℕ)
    (p : MvPolynomial (CrossVar d) k) :
    crossPolytopeQuotientAlgEquiv k d (Ideal.Quotient.mk (crossIdeal k d) p) =
      crossEvalHom k d p := by rfl

/-! #### Regular sequence proof for `[crossRel k 0, ..., crossRel k (d - 1)]` -/

private noncomputable def crossRedExp (d m : ℕ) (μ : CrossVar d →₀ ℕ) : CrossVar d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | none =>
      μ none + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m),
        min (μ (some (Sum.inl j))) (μ (some (Sum.inr j)))
    | some (Sum.inl j) =>
      if (j : ℕ) < m then ((μ (some (Sum.inl j)) : ℤ) - (μ (some (Sum.inr j)) : ℤ)).toNat
      else μ (some (Sum.inl j))
    | some (Sum.inr j) =>
      if (j : ℕ) < m then ((μ (some (Sum.inr j)) : ℤ) - (μ (some (Sum.inl j)) : ℤ)).toNat
      else μ (some (Sum.inr j))

private noncomputable def crossRedMap (k : Type*) [CommRing k] (d m : ℕ) :
    MvPolynomial (CrossVar d) k →ₗ[k] MvPolynomial (CrossVar d) k :=
  AddMonoidAlgebra.mapDomainLinearMap k k (crossRedExp d m)

private lemma crossRedExp_add_pair_of_lt {d m : ℕ} {j₀ : Fin d} (hj₀ : (j₀ : ℕ) < m)
    (μ : CrossVar d →₀ ℕ) :
    crossRedExp d m
        (μ + Finsupp.single (some (Sum.inl j₀)) 1 + Finsupp.single (some (Sum.inr j₀)) 1) =
      crossRedExp d m (μ + Finsupp.single none 2) := by
  ext v
  rcases v with _ | (j | j) <;> dsimp [crossRedExp]
  · let μ₁ : CrossVar d →₀ ℕ :=
      μ + Finsupp.single (some (Sum.inl j₀)) 1 + Finsupp.single (some (Sum.inr j₀)) 1
    let μ₂ : CrossVar d →₀ ℕ := μ + Finsupp.single none 2
    change μ₁ none + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m),
        min (μ₁ (some (Sum.inl j))) (μ₁ (some (Sum.inr j))) =
      μ₂ none + 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m),
        min (μ₂ (some (Sum.inl j))) (μ₂ (some (Sum.inr j)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)]
    have herase :
        (∑ j ∈ (Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m)).erase j₀,
          min (μ₁ (some (Sum.inl j))) (μ₁ (some (Sum.inr j)))) =
          ∑ j ∈ (Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m)).erase j₀,
            min (μ₂ (some (Sum.inl j))) (μ₂ (some (Sum.inr j))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      simp [μ₁, μ₂, hne]
    rw [herase]
    have h1n : μ₁ none = μ none := by simp [μ₁]
    have h2n : μ₂ none = μ none + 2 := by simp [μ₂]
    have h1l : μ₁ (some (Sum.inl j₀)) = μ (some (Sum.inl j₀)) + 1 := by simp [μ₁]
    have h1r : μ₁ (some (Sum.inr j₀)) = μ (some (Sum.inr j₀)) + 1 := by simp [μ₁]
    have h2l : μ₂ (some (Sum.inl j₀)) = μ (some (Sum.inl j₀)) := by simp [μ₂]
    have h2r : μ₂ (some (Sum.inr j₀)) = μ (some (Sum.inr j₀)) := by simp [μ₂]
    rw [h1n, h2n, h1l, h1r, h2l, h2r]
    omega
  · split_ifs with hjm
    · by_cases hjj0 : j = j₀
      · subst hjj0
        simp only [Finsupp.single_apply, Option.some.injEq, reduceCtorEq, ↓reduceIte]
        omega
      · simp [hjj0]
    · exact by have hne : j ≠ j₀ := fun h ↦ hjm (h ▸ hj₀); simp [hne]
  · split_ifs with hjm
    · by_cases hjj0 : j = j₀
      · subst hjj0
        simp only [Finsupp.single_apply, Option.some.injEq, reduceCtorEq, ↓reduceIte]
        omega
      · simp [hjj0]
    · exact by have hne : j ≠ j₀ := fun h ↦ hjm (h ▸ hj₀); simp [hne]

private lemma crossRedMap_mul_crossRel_eq_zero (k : Type*) [CommRing k] {d m : ℕ} {j₀ : Fin d}
    (hj₀ : (j₀ : ℕ) < m) (p : MvPolynomial (CrossVar d) k) :
    crossRedMap k d m (p * crossRel k j₀) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  | monomial μ c =>
    rw [crossRel_def, mul_sub, map_sub]
    have h1 : MvPolynomial.monomial μ c *
        (MvPolynomial.X (some (Sum.inl j₀)) * MvPolynomial.X (some (Sum.inr j₀))) =
        MvPolynomial.monomial
          (μ + Finsupp.single (some (Sum.inl j₀)) 1 + Finsupp.single (some (Sum.inr j₀)) 1) c := by
      simp [MvPolynomial.X, add_assoc]
    have h2 : MvPolynomial.monomial μ c * MvPolynomial.X (none : CrossVar d) ^ 2 =
        MvPolynomial.monomial (μ + Finsupp.single none 2) c := by
      simp [MvPolynomial.X, pow_two,
        show Finsupp.single (none : CrossVar d) 1 + Finsupp.single none 1 = Finsupp.single none 2
          from (Finsupp.single_add _ 1 1).symm]
    rw [h1, h2]
    change AddMonoidAlgebra.mapDomainLinearMap k k (crossRedExp d m)
        (AddMonoidAlgebra.single _ c) -
      AddMonoidAlgebra.mapDomainLinearMap k k (crossRedExp d m)
        (AddMonoidAlgebra.single _ c) = 0
    rw [AddMonoidAlgebra.mapDomainLinearMap_single, AddMonoidAlgebra.mapDomainLinearMap_single,
      crossRedExp_add_pair_of_lt hj₀, sub_self]

private noncomputable def crossIdealPrefix (k : Type*) [CommRing k] (d m : ℕ) :
    Ideal (MvPolynomial (CrossVar d) k) :=
  Ideal.span ((fun j : Fin d ↦ crossRel k j) '' {j : Fin d | (j : ℕ) < m})

private lemma mem_crossIdealPrefix_imp_crossRedMap_eq_zero (k : Type*) [CommRing k] (d m : ℕ)
    {f : MvPolynomial (CrossVar d) k} (hf : f ∈ crossIdealPrefix k d m) :
    crossRedMap k d m f = 0 := by
  have hall : ∀ p : MvPolynomial (CrossVar d) k, crossRedMap k d m (p * f) = 0 := by
    refine Submodule.span_induction
      (p := fun g _ ↦ ∀ p : MvPolynomial (CrossVar d) k, crossRedMap k d m (p * g) = 0)
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨j, hj, rfl⟩ p
      exact crossRedMap_mul_crossRel_eq_zero k hj p
    · intro p
      rw [mul_zero, map_zero]
    · intro x y _ _ hx hy p
      rw [mul_add, map_add, hx p, hy p, add_zero]
    · intro q x _ hx p
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (p * q)
  simpa using hall 1

private lemma sub_crossRedMap_mem_crossIdealPrefix (k : Type*) [CommRing k] (d m : ℕ)
    (f : MvPolynomial (CrossVar d) k) :
    f - crossRedMap k d m f ∈ crossIdealPrefix k d m := by
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ ha hb
  | monomial μ c =>
    have hmem : MvPolynomial.monomial μ (1 : k) -
        MvPolynomial.monomial (crossRedExp d m μ) (1 : k) ∈ crossIdealPrefix k d m := by
      let π := Ideal.Quotient.mk (crossIdealPrefix k d m)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have hrel : ∀ j : Fin d, (j : ℕ) < m →
          π (MvPolynomial.X (some (Sum.inl j))) * π (MvPolynomial.X (some (Sum.inr j))) =
            π (MvPolynomial.X none) ^ 2 := by
        intro j hj
        have hm : crossRel k j ∈ crossIdealPrefix k d m :=
          Ideal.subset_span ⟨j, hj, rfl⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem, crossRel_def, map_sub, map_mul, map_pow,
          sub_eq_zero] at hm
        exact hm
      have heval_pi : ∀ ν : CrossVar d →₀ ℕ,
          π (MvPolynomial.monomial ν (1 : k)) =
            π (MvPolynomial.X none) ^ (ν none) *
              ∏ j : Fin d,
                (π (MvPolynomial.X (some (Sum.inl j))) ^ (ν (some (Sum.inl j))) *
                  π (MvPolynomial.X (some (Sum.inr j))) ^ (ν (some (Sum.inr j)))) := by
        intro ν
        have hν : (MvPolynomial.monomial ν (1 : k)) = ∏ v : CrossVar d, MvPolynomial.X v ^ ν v := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod,
            ← Finset.prod_subset (Finset.subset_univ ν.support)]
          intro v _ hv
          simp [Finsupp.notMem_support_iff.mp hv]
        rw [hν, map_prod, Fintype.prod_option, Fintype.prod_sum_type, Finset.prod_mul_distrib]
        simp [map_pow]
      have hpair : ∀ j : Fin d,
          π (MvPolynomial.X (some (Sum.inl j))) ^ (μ (some (Sum.inl j))) *
            π (MvPolynomial.X (some (Sum.inr j))) ^ (μ (some (Sum.inr j))) =
            (if (j : ℕ) < m then
              π (MvPolynomial.X none) ^
                (2 * min (μ (some (Sum.inl j))) (μ (some (Sum.inr j)))) else 1) *
              π (MvPolynomial.X (some (Sum.inl j))) ^ (crossRedExp d m μ (some (Sum.inl j))) *
              π (MvPolynomial.X (some (Sum.inr j))) ^ (crossRedExp d m μ (some (Sum.inr j))) := by
        intro j
        by_cases hjm : (j : ℕ) < m
        · rw [ite_eq_left hjm]
          dsimp [crossRedExp]
          simp only [ite_eq_left hjm]
          generalize ha : μ (some (Sum.inl j)) = a
          generalize hb : μ (some (Sum.inr j)) = b
          rcases le_total a b with hab | hba
          · rw [min_eq_left hab, show ((a : ℤ) - (b : ℤ)).toNat = 0 by omega,
              show ((b : ℤ) - (a : ℤ)).toNat = b - a by omega, pow_zero, mul_one]
            conv_lhs => rw [show b = a + (b - a) by omega]
            rw [pow_add, ← mul_assoc, ← mul_pow, hrel j hjm, ← pow_mul, mul_comm 2 a]
          · rw [min_eq_right hba, show ((a : ℤ) - (b : ℤ)).toNat = a - b by omega,
              show ((b : ℤ) - (a : ℤ)).toNat = 0 by omega, pow_zero, mul_one]
            conv_lhs => rw [show a = (a - b) + b by omega]
            rw [pow_add, mul_assoc, ← mul_pow, hrel j hjm, ← pow_mul, mul_comm 2 b]
            ring
        · rw [ite_eq_right hjm, one_mul]
          dsimp [crossRedExp]
          simp only [ite_eq_right hjm]
      rw [heval_pi μ, heval_pi (crossRedExp d m μ)]
      simp_rw [hpair]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite,
        Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
      have hnone : crossRedExp d m μ none =
          μ none + ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m),
            2 * min (μ (some (Sum.inl j))) (μ (some (Sum.inr j))) := by
        dsimp [crossRedExp]
        rw [Finset.mul_sum]
      rw [hnone, pow_add, Finset.prod_mul_distrib]
      ring
    change MvPolynomial.monomial μ c -
        AddMonoidAlgebra.mapDomainLinearMap k k (crossRedExp d m)
          (AddMonoidAlgebra.single μ c) ∈ crossIdealPrefix k d m
    rw [AddMonoidAlgebra.mapDomainLinearMap_single]
    have hsm : MvPolynomial.monomial μ c -
        (AddMonoidAlgebra.single (crossRedExp d m μ) c : MvPolynomial (CrossVar d) k) =
        MvPolynomial.C c *
          (MvPolynomial.monomial μ (1 : k) - MvPolynomial.monomial (crossRedExp d m μ) 1) := by
      rw [← MvPolynomial.smul_eq_C_mul, smul_sub, MvPolynomial.smul_monomial,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rfl
    rw [hsm]
    exact Ideal.mul_mem_left _ (MvPolynomial.C c) hmem

private lemma crossRedMap_eq_self_of_reduced (k : Type*) [CommRing k] (d m : ℕ)
    {g : MvPolynomial (CrossVar d) k}
    (hg : ∀ μ ∈ g.support, ∀ j : Fin d, (j : ℕ) < m →
      μ (some (Sum.inl j)) = 0 ∨ μ (some (Sum.inr j)) = 0) :
    crossRedMap k d m g = g := by
  have hred : ∀ μ ∈ g.support, crossRedExp d m μ = μ := by
    intro μ hμ
    ext v
    rcases v with _ | (j | j) <;> dsimp [crossRedExp]
    · have hmin : ∀ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < m),
          min (μ (some (Sum.inl j))) (μ (some (Sum.inr j))) = 0 := fun j hj ↦ by
        rcases hg μ hμ j (Finset.mem_filter.mp hj).2 with h0 | h0 <;> simp [h0]
      rw [Finset.sum_eq_zero hmin, mul_zero, add_zero]
    · split_ifs with hjm
      · rcases hg μ hμ j hjm with h0 | h0 <;> simp [h0]
      · rfl
    · split_ifs with hjm
      · rcases hg μ hμ j hjm with h0 | h0 <;> simp [h0]
      · rfl
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  change AddMonoidAlgebra.mapDomainLinearMap k k (crossRedExp d m)
      (AddMonoidAlgebra.single μ (g.coeff μ)) = MvPolynomial.monomial μ (g.coeff μ)
  rw [AddMonoidAlgebra.mapDomainLinearMap_single, hred μ hμ]
  rfl

private lemma isSMulRegular_crossIdealPrefix (k : Type*) [CommRing k] {d : ℕ} (j₀ : Fin d) :
    IsSMulRegular (MvPolynomial (CrossVar d) k ⧸ crossIdealPrefix k d j₀.1) (crossRel k j₀) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro f hf
  rw [smul_eq_mul] at hf
  let g := crossRedMap k d j₀.1 f
  have hfg : f - g ∈ crossIdealPrefix k d j₀.1 := sub_crossRedMap_mem_crossIdealPrefix k d j₀.1 f
  have hg_mem : crossRel k j₀ * g ∈ crossIdealPrefix k d j₀.1 := by
    have hmul_sub : crossRel k j₀ * (f - g) ∈ crossIdealPrefix k d j₀.1 :=
      Ideal.mul_mem_left _ _ hfg
    simpa [mul_sub] using Ideal.sub_mem _ hf hmul_sub
  have hg_red_zero : crossRedMap k d j₀.1 (crossRel k j₀ * g) = 0 :=
    mem_crossIdealPrefix_imp_crossRedMap_eq_zero k d j₀.1 hg_mem
  have hg_supp_red : ∀ μ ∈ g.support, ∀ j : Fin d, (j : ℕ) < j₀.1 →
      μ (some (Sum.inl j)) = 0 ∨ μ (some (Sum.inr j)) = 0 := by
    intro μ hμ j hj
    dsimp [g, crossRedMap] at hμ
    rw [AddMonoidAlgebra.mapDomainLinearMap] at hμ
    change μ ∈ (AddMonoidAlgebra.mapDomain (crossRedExp d j₀.1) f).coeff.support at hμ
    obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
    dsimp [crossRedExp]
    simp only [ite_eq_left hj]
    omega
  have hmul1 : MvPolynomial.X (some (Sum.inl j₀)) * MvPolynomial.X (some (Sum.inr j₀)) * g =
      MvPolynomial.monomial
        (Finsupp.single (some (Sum.inl j₀)) 1 + Finsupp.single (some (Sum.inr j₀)) 1) (1 : k) *
        g := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hmul2 : MvPolynomial.X (none : CrossVar d) ^ 2 * g =
      MvPolynomial.monomial (Finsupp.single (none : CrossVar d) 2) (1 : k) * g := by
    rw [MvPolynomial.X, pow_two, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
  have hmul_supp_red : ∀ μ ∈ (crossRel k j₀ * g).support, ∀ j : Fin d, (j : ℕ) < j₀.1 →
      μ (some (Sum.inl j)) = 0 ∨ μ (some (Sum.inr j)) = 0 := by
    intro μ hμ j hj
    have hjne : j ≠ j₀ := Fin.ne_of_lt hj
    rw [crossRel_def, sub_mul] at hμ
    rcases Finset.mem_union.mp (Finsupp.support_sub hμ) with h1 | h2
    · rw [hmul1] at h1
      obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)]
      simpa [Finsupp.add_apply, Finsupp.single_apply, hjne] using hg_supp_red β hβ j hj
    · rw [hmul2] at h2
      obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)]
      simpa [Finsupp.add_apply, Finsupp.single_apply] using hg_supp_red β hβ j hj
  have hmul_zero : crossRel k j₀ * g = 0 := by
    rw [← crossRedMap_eq_self_of_reduced k d j₀.1 hmul_supp_red]; exact hg_red_zero
  have hg_zero : g = 0 := by
    by_contra hgne
    let degSet := g.support.image (fun μ ↦ μ none)
    have hdeg_ne : degSet.Nonempty := (MvPolynomial.support_nonempty.mpr hgne).image _
    let M := degSet.max' hdeg_ne
    obtain ⟨μ₀, hμ₀_supp, hμ₀_none⟩ := Finset.mem_image.mp (Finset.max'_mem degSet hdeg_ne)
    have hmax : ∀ ν ∈ g.support, ν none ≤ M := fun ν hν ↦
      Finset.le_max' degSet (ν none) (Finset.mem_image_of_mem _ hν)
    let τ : CrossVar d →₀ ℕ := μ₀ + Finsupp.single (none : CrossVar d) 2
    have hcoeff_mul : (crossRel k j₀ * g).coeff τ = -g.coeff μ₀ := by
      rw [crossRel_def, sub_mul, MvPolynomial.coeff_sub]
      have hterm1 : (MvPolynomial.X (some (Sum.inl j₀)) * MvPolynomial.X (some (Sum.inr j₀)) *
          g).coeff τ = 0 := by
        rw [hmul1, MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · rw [one_mul]; by_contra hne0
          let σ : CrossVar d →₀ ℕ :=
            τ - (Finsupp.single (some (Sum.inl j₀)) 1 + Finsupp.single (some (Sum.inr j₀)) 1)
          have hleM := hmax σ (MvPolynomial.mem_support_iff.mpr hne0)
          have hnone_eq : σ none = M + 2 := by simp [σ, τ, hμ₀_none, M]
          omega
        · rfl
      have hterm2 : (MvPolynomial.X (none : CrossVar d) ^ 2 * g).coeff τ = g.coeff μ₀ := by
        rw [hmul2, MvPolynomial.coeff_monomial_mul']
        split_ifs with h
        · rw [one_mul]; congr 1; exact add_tsub_cancel_right μ₀ (Finsupp.single none 2)
        · exact (h le_add_self).elim
      rw [hterm1, hterm2, zero_sub]
    have hc0 : (crossRel k j₀ * g).coeff τ = 0 := by simp [hmul_zero]
    rw [hc0] at hcoeff_mul
    exact MvPolynomial.mem_support_iff.mp hμ₀_supp (neg_eq_zero.mp hcoeff_mul.symm)
  rw [hg_zero, sub_zero] at hfg; exact hfg

private lemma isWeaklyRegular_crossRel_drop (k : Type*) [CommRing k] (d m : ℕ) (hm : m ≤ d) :
    RingTheory.Sequence.IsWeaklyRegular
        (MvPolynomial (CrossVar d) k ⧸ crossIdealPrefix k d (d - m))
        (List.ofFn fun i : Fin m ↦ crossRel k (⟨(d - m) + i.1, by omega⟩ : Fin d)) := by
  induction m with
  | zero =>
    rw [List.ofFn_zero]
    exact RingTheory.Sequence.IsWeaklyRegular.nil _ _
  | succ m ih =>
    rw [List.ofFn_succ, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    let j₀ : Fin d := ⟨d - (m + 1), by omega⟩
    refine ⟨isSMulRegular_crossIdealPrefix k j₀, ?_⟩
    have hprefix_succ :
        crossIdealPrefix k d (d - m) =
          Ideal.span {crossRel k j₀} ⊔ crossIdealPrefix k d (d - (m + 1)) := by
      apply le_antisymm
      · rw [crossIdealPrefix, Ideal.span_le]
        rintro _ ⟨j, hj, rfl⟩
        have hjlt : (j : ℕ) < d - m := hj
        rcases lt_or_eq_of_le (show (j : ℕ) ≤ d - (m + 1) by omega) with hjlt' | hjeq
        · exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, hjlt', rfl⟩)
        · have hjj0 : j = j₀ := Fin.ext hjeq
          subst hjj0
          exact Ideal.mem_sup_left (Ideal.subset_span rfl)
      · refine sup_le ?_ ?_
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          exact Ideal.subset_span ⟨j₀, by dsimp [j₀]; omega, rfl⟩
        · rw [crossIdealPrefix, Ideal.span_le]
          rintro _ ⟨j, hj, rfl⟩
          have hjlt : (j : ℕ) < d - (m + 1) := hj
          exact Ideal.subset_span ⟨j, by change (j : ℕ) < d - m; omega, rfl⟩
    have hsmul_eq : (crossRel k j₀) • (⊤ : Submodule (MvPolynomial (CrossVar d) k)
        (MvPolynomial (CrossVar d) k ⧸ crossIdealPrefix k d (d - (m + 1)))) =
        Submodule.restrictScalars (MvPolynomial (CrossVar d) k)
          ((crossIdealPrefix k d (d - m)).map
            (Ideal.Quotient.mk (crossIdealPrefix k d (d - (m + 1))))) := by
      apply le_antisymm
      · rintro _ ⟨x, _, rfl⟩
        refine Quotient.inductionOn' x fun p ↦ ?_
        change Ideal.Quotient.mk _ (crossRel k j₀ * p) ∈
          (crossIdealPrefix k d (d - m)).map
            (Ideal.Quotient.mk (crossIdealPrefix k d (d - (m + 1))))
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        refine ⟨crossRel k j₀ * p, Ideal.mul_mem_right _ _ ?_, rfl⟩
        rw [hprefix_succ]
        exact Ideal.mem_sup_left (Ideal.subset_span rfl)
      · intro x hx
        change x ∈ (crossIdealPrefix k d (d - m)).map
            (Ideal.Quotient.mk (crossIdealPrefix k d (d - (m + 1)))) at hx
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
        rcases hx with ⟨p, hp, rfl⟩
        rw [hprefix_succ, Submodule.mem_sup] at hp
        rcases hp with ⟨a, ha, b, hb, rfl⟩
        rw [Ideal.mem_span_singleton] at ha
        rcases ha with ⟨q, rfl⟩
        have hb0 : Ideal.Quotient.mk (crossIdealPrefix k d (d - (m + 1))) b = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hb
        rw [map_add, hb0, add_zero]
        refine ⟨Ideal.Quotient.mk (crossIdealPrefix k d (d - (m + 1))) q, Submodule.mem_top, ?_⟩
        rfl
    have e₁ :
        QuotSMulTop (crossRel k j₀)
          (MvPolynomial (CrossVar d) k ⧸ crossIdealPrefix k d (d - (m + 1))) ≃ₗ[
            MvPolynomial (CrossVar d) k]
        (MvPolynomial (CrossVar d) k ⧸ crossIdealPrefix k d (d - (m + 1))) ⧸
          Submodule.restrictScalars (MvPolynomial (CrossVar d) k)
            ((crossIdealPrefix k d (d - m)).map
              (Ideal.Quotient.mk (crossIdealPrefix k d (d - (m + 1))))) :=
      Submodule.quotEquivOfEq _ _ hsmul_eq
    have hle_prefix : crossIdealPrefix k d (d - (m + 1)) ≤ crossIdealPrefix k d (d - m) := by
      rw [hprefix_succ]
      exact le_sup_right
    have e₂ :
        ((MvPolynomial (CrossVar d) k ⧸ crossIdealPrefix k d (d - (m + 1))) ⧸
          Submodule.restrictScalars (MvPolynomial (CrossVar d) k)
            ((crossIdealPrefix k d (d - m)).map
              (Ideal.Quotient.mk (crossIdealPrefix k d (d - (m + 1)))))) ≃ₗ[
                MvPolynomial (CrossVar d) k]
        (MvPolynomial (CrossVar d) k ⧸ crossIdealPrefix k d (d - m)) := by
      let f : (MvPolynomial (CrossVar d) k ⧸ crossIdealPrefix k d (d - (m + 1))) →ₗ[
          MvPolynomial (CrossVar d) k]
          (MvPolynomial (CrossVar d) k ⧸ crossIdealPrefix k d (d - m)) :=
        { toFun := Ideal.Quotient.factor hle_prefix
          map_add' := fun x y ↦ map_add _ x y
          map_smul' := fun r x ↦ by
            refine Quotient.inductionOn' x fun p ↦ ?_
            change Ideal.Quotient.mk _ (r * p) = r • Ideal.Quotient.mk _ p
            rfl }
      have hf_ker : LinearMap.ker f =
          Submodule.restrictScalars (MvPolynomial (CrossVar d) k)
            ((crossIdealPrefix k d (d - m)).map
              (Ideal.Quotient.mk (crossIdealPrefix k d (d - (m + 1))))) := by
        ext x
        refine Quotient.inductionOn' x fun p ↦ ?_
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk (crossIdealPrefix k d (d - m)) p = 0 ↔
          Ideal.Quotient.mk (crossIdealPrefix k d (d - (m + 1))) p ∈
            (crossIdealPrefix k d (d - m)).map
              (Ideal.Quotient.mk (crossIdealPrefix k d (d - (m + 1))))
        rw [Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        refine ⟨fun hp ↦ ⟨p, hp, rfl⟩, fun ⟨q, hq, hqp⟩ ↦ ?_⟩
        have hsub : p - q ∈ crossIdealPrefix k d (d - (m + 1)) :=
          Ideal.Quotient.eq.mp hqp.symm
        have hsub' : p - q ∈ crossIdealPrefix k d (d - m) := hle_prefix hsub
        simpa using Ideal.add_mem _ hsub' hq
      have hf_surj : Function.Surjective f := fun y ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk _ p, rfl⟩
      exact (Submodule.quotEquivOfEq _ _ hf_ker.symm).trans (f.quotKerEquivOfSurjective hf_surj)
    have heq_list :
        (List.ofFn fun i : Fin m ↦ crossRel k (⟨(d - (m + 1)) + i.succ.1, by omega⟩ : Fin d)) =
          List.ofFn fun i : Fin m ↦ crossRel k (⟨(d - m) + i.1, by omega⟩ : Fin d) := by
      congr 1; funext i; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
    rw [heq_list]
    exact ((e₁.trans e₂).isWeaklyRegular_congr _).mpr (ih (by omega))

/-- Over any nontrivial commutative ring $k$ and for any $d \in \mathbb{N}$, the quadric relations
$[x_{0j} x_{1j} - x_0^2 \mid 0 \le j < d]$ form a regular sequence in $k[x_0, x_{0j}, x_{1j}]$. -/
theorem isRegular_crossRel_list (k : Type*) [CommRing k] [Nontrivial k] (d : ℕ) :
    RingTheory.Sequence.IsRegular (MvPolynomial (CrossVar d) k)
      (List.ofFn fun j : Fin d ↦ crossRel k j) := by
  have hweak : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (CrossVar d) k)
      (List.ofFn fun j : Fin d ↦ crossRel k j) := by
    have h0 := isWeaklyRegular_crossRel_drop k d d le_rfl
    have hbot : crossIdealPrefix k d (d - d) = ⊥ := by
      rw [Nat.sub_self, crossIdealPrefix]
      have hempty : ((fun j : Fin d ↦ crossRel k j) '' {j : Fin d | (j : ℕ) < 0}) = ∅ := by
        ext x; simp
      rw [hempty, Ideal.span_empty]
    let e := Submodule.quotEquivOfEqBot (crossIdealPrefix k d (d - d)) hbot
    have heq : (List.ofFn fun j : Fin d ↦ crossRel k j) =
        List.ofFn fun i : Fin d ↦ crossRel k (⟨(d - d) + i.1, by omega⟩ : Fin d) := by
      congr 1; funext i; congr 1; apply Fin.ext; simp
    rw [heq]
    exact (e.isWeaklyRegular_congr _).mp h0
  refine ⟨hweak, ?_⟩
  have hof : Ideal.ofList (List.ofFn fun j : Fin d ↦ crossRel k j) = crossIdeal k d := by
    dsimp only [Ideal.ofList]
    rw [crossIdeal_def]
    congr 1
    ext x
    exact List.mem_ofFn
  rw [hof, smul_eq_mul, Ideal.mul_top]
  intro htop
  have h1 : (1 : MvPolynomial (CrossVar d) k) ∈ crossIdeal k d := by
    rw [← htop]; trivial
  have heval := crossIdeal_le_ker_crossEvalHom k d h1
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_one] at heval
  exact one_ne_zero heval

end CrossCompleteIntersection

/-! ### 2. $(\mathbb{N} \times \mathbb{Z})$-Bidegree Weight and Bihomogeneity -/

section CrossBidegreeHomogeneity

/-- The $(\mathbb{N} \times \mathbb{Z})$-bidegree weight assigned to each generator of
$k[x_0, x_{01}, \dots, x_{0d}, x_{11}, \dots, x_{1d}]$ for a weight vector $a \in \mathbb{Z}^d$:
$x_0 \mapsto (1, 0)$, $x_{0j} \mapsto (1, a_j)$, and $x_{1j} \mapsto (1, -a_j)$. -/
def crossVarBidegree {d : ℕ} (a : Fin d → ℤ) : CrossVar d → ℕ × ℤ
  | none => (1, 0)
  | some (Sum.inl j) => (1, a j)
  | some (Sum.inr j) => (1, -a j)

/-- Definitional unfolding of `crossVarBidegree`. -/
theorem crossVarBidegree_def {d : ℕ} (a : Fin d → ℤ) :
    crossVarBidegree a = fun
      | none => (1, 0)
      | some (Sum.inl j) => (1, a j)
      | some (Sum.inr j) => (1, -a j) := rfl

/-- Evaluation of `crossVarBidegree` on `none` ($x_0$). -/
@[simp, grind =]
theorem crossVarBidegree_none {d : ℕ} (a : Fin d → ℤ) :
    crossVarBidegree a none = (1, 0) := rfl

/-- Evaluation of `crossVarBidegree` on `some (Sum.inl j)` ($x_{0j}$). -/
@[simp, grind =]
theorem crossVarBidegree_inl {d : ℕ} (a : Fin d → ℤ) (j : Fin d) :
    crossVarBidegree a (some (Sum.inl j)) = (1, a j) := rfl

/-- Evaluation of `crossVarBidegree` on `some (Sum.inr j)` ($x_{1j}$). -/
@[simp, grind =]
theorem crossVarBidegree_inr {d : ℕ} (a : Fin d → ℤ) (j : Fin d) :
    crossVarBidegree a (some (Sum.inr j)) = (1, -a j) := rfl

/-- Total $(\mathbb{N} \times \mathbb{Z})$-bidegree of an exponent vector $\mu : \mathrm{CrossVar}\,
d \to_0 \mathbb{N}$ induced by `crossVarBidegree a`: first component is total degree
$\sum_v \mu(v)$ and second component is the $a$-weight $\sum_v \mu(v) \cdot w_2(v)$. -/
def crossMonomialBidegree {d : ℕ} (a : Fin d → ℤ) (μ : CrossVar d →₀ ℕ) : ℕ × ℤ :=
  (∑ v : CrossVar d, μ v, ∑ v : CrossVar d, (μ v : ℤ) * (crossVarBidegree a v).2)

/-- Definitional unfolding of `crossMonomialBidegree`. -/
theorem crossMonomialBidegree_def {d : ℕ} (a : Fin d → ℤ) :
    crossMonomialBidegree a = fun μ ↦
      (∑ v : CrossVar d, μ v, ∑ v : CrossVar d, (μ v : ℤ) * (crossVarBidegree a v).2) := rfl

/-- Pointwise evaluation of `crossMonomialBidegree`. -/
@[simp, grind =]
theorem crossMonomialBidegree_apply {d : ℕ} (a : Fin d → ℤ) (μ : CrossVar d →₀ ℕ) :
    crossMonomialBidegree a μ =
      (∑ v : CrossVar d, μ v, ∑ v : CrossVar d, (μ v : ℤ) * (crossVarBidegree a v).2) := rfl

/-- Under `crossEvalHom k d`, the generator $x_0$ lands in bidegree `(1, 0)`. -/
theorem crossEvalHom_X_none_mem_polytopeBigrading (k : Type*) [CommRing k] {d : ℕ}
    (a : Fin d → ℤ) :
    crossEvalHom k d (MvPolynomial.X (none : CrossVar d)) ∈
      polytopeBigrading k (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d)
        a (1, 0) := by
  rw [crossEvalHom, AlgHom.comp_apply, MvPolynomial.rename_X, polytopeEvalHom_X]
  simpa [coe_crossVarEquivLatticeSetOne_none] using
    coneMonomial_mem_polytopeBigrading k (crossPolytope d) (crossPolytope_nonempty d)
      (convex_crossPolytope d) a 1 (crossVarEquivLatticeSetOne d none).1
      (crossVarEquivLatticeSetOne d none).2

/-- Under `crossEvalHom k d`, the generator $x_{0j}$ lands in bidegree `(1, a j)`. -/
theorem crossEvalHom_X_inl_mem_polytopeBigrading (k : Type*) [CommRing k] {d : ℕ}
    (a : Fin d → ℤ) (j : Fin d) :
    crossEvalHom k d (MvPolynomial.X (some (Sum.inl j))) ∈
      polytopeBigrading k (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d)
        a (1, a j) := by
  rw [crossEvalHom, AlgHom.comp_apply, MvPolynomial.rename_X, polytopeEvalHom_X]
  have hdot : intDot (crossVarEquivLatticeSetOne d (some (Sum.inl j))).1 a = a j := by
    simp [coe_crossVarEquivLatticeSetOne_inl, intDot_def, Pi.single_apply]
  simpa [hdot] using
    coneMonomial_mem_polytopeBigrading k (crossPolytope d) (crossPolytope_nonempty d)
      (convex_crossPolytope d) a 1 (crossVarEquivLatticeSetOne d (some (Sum.inl j))).1
      (crossVarEquivLatticeSetOne d (some (Sum.inl j))).2

/-- Under `crossEvalHom k d`, the generator $x_{1j}$ lands in bidegree `(1, -a j)`. -/
theorem crossEvalHom_X_inr_mem_polytopeBigrading (k : Type*) [CommRing k] {d : ℕ}
    (a : Fin d → ℤ) (j : Fin d) :
    crossEvalHom k d (MvPolynomial.X (some (Sum.inr j))) ∈
      polytopeBigrading k (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d)
        a (1, -a j) := by
  rw [crossEvalHom, AlgHom.comp_apply, MvPolynomial.rename_X, polytopeEvalHom_X]
  have hdot : intDot (crossVarEquivLatticeSetOne d (some (Sum.inr j))).1 a = -a j := by
    simp [coe_crossVarEquivLatticeSetOne_inr, intDot_def, Pi.single_apply]
  simpa [hdot] using
    coneMonomial_mem_polytopeBigrading k (crossPolytope d) (crossPolytope_nonempty d)
      (convex_crossPolytope d) a 1 (crossVarEquivLatticeSetOne d (some (Sum.inr j))).1
      (crossVarEquivLatticeSetOne d (some (Sum.inr j))).2

/-- Uniform bidegree placement of every generator `MvPolynomial.X v` under `crossEvalHom k d`:
`crossEvalHom k d (X v)` lies in `polytopeBigrading ... a (crossVarBidegree a v)`. -/
theorem crossEvalHom_X_mem_polytopeBigrading (k : Type*) [CommRing k] {d : ℕ}
    (a : Fin d → ℤ) (v : CrossVar d) :
    crossEvalHom k d (MvPolynomial.X v) ∈
      polytopeBigrading k (crossPolytope d) (crossPolytope_nonempty d) (convex_crossPolytope d)
        a (crossVarBidegree a v) := by
  rcases v with _ | (j | j)
  · exact crossEvalHom_X_none_mem_polytopeBigrading k a
  · exact crossEvalHom_X_inl_mem_polytopeBigrading k a j
  · exact crossEvalHom_X_inr_mem_polytopeBigrading k a j

/-- Every monomial in the support of the quadric relation `crossRel k j = x_{0j} x_{1j} - x_0^2`
has total degree `2` and `a`-weight `0`, i.e., `crossRel k j` is bihomogeneous of bidegree
`(2, 0)` for every integer weight vector `a`. -/
theorem crossRel_bihomogeneous (k : Type*) [CommRing k] {d : ℕ} (a : Fin d → ℤ) (j : Fin d) :
    ∀ μ ∈ (crossRel k j).support, crossMonomialBidegree a μ = (2, 0) := by
  intro μ hμ
  rw [crossRel_def] at hμ
  rcases Finset.mem_union.mp (Finsupp.support_sub hμ) with h1 | h2
  · have hmul : MvPolynomial.X (some (Sum.inl j)) * MvPolynomial.X (some (Sum.inr j)) =
        MvPolynomial.monomial
          (Finsupp.single (some (Sum.inl j)) 1 + Finsupp.single (some (Sum.inr j)) 1) (1 : k) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmul] at h1
    have hμ_eq : μ = Finsupp.single (some (Sum.inl j)) 1 + Finsupp.single (some (Sum.inr j)) 1 :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
    subst hμ_eq
    simp [crossMonomialBidegree_apply, Finset.sum_add_distrib, add_mul, Finsupp.single_apply]
  · have hpow : (MvPolynomial.X (none : CrossVar d) : MvPolynomial (CrossVar d) k) ^ 2 =
        MvPolynomial.monomial (Finsupp.single (none : CrossVar d) 2) (1 : k) := by
      rw [MvPolynomial.X, pow_two, MvPolynomial.monomial_mul_monomial, one_mul,
        ← Finsupp.single_add]
    rw [hpow] at h2
    have hμ_eq : μ = Finsupp.single (none : CrossVar d) 2 :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)
    subst hμ_eq
    simp [crossMonomialBidegree_apply, Finsupp.single_apply]

/-- Each quadric relation `crossRel k j` is homogeneous of total degree `2`. -/
theorem isHomogeneous_crossRel (k : Type*) [CommRing k] {d : ℕ} (j : Fin d) :
    (crossRel k j).IsHomogeneous 2 := by
  intro μ hμ
  have hbi := crossRel_bihomogeneous k (0 : Fin d → ℤ) j μ (MvPolynomial.mem_support_iff.mpr hμ)
  have hfst : ∑ v : CrossVar d, μ v = 2 := congrArg Prod.fst hbi
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simpa using hfst

end CrossBidegreeHomogeneity

/-! ### 3. Projective Complete Intersection and $d = 2$ Del Pezzo Surface Specialization -/

section CrossProjAndDimTwo

/-- The projective toric morphism $\nu_{\Xi_d} : \mathrm{Proj}\, R_{\Xi_d} \longrightarrow
\mathrm{Proj}\, S_{\Xi_d}$ into $\mathbb{P}^{2d}$ is a closed immersion. -/
theorem isClosedImmersion_toricProjEmbedding_crossPolytope (k : Type*) [CommRing k] (d : ℕ) :
    let _ : GradedAlgebra
        (MvPolynomial.homogeneousSubmodule
          (LatticePolytope.latticeSet (crossPolytope d) 1) k) :=
      MvPolynomial.gradedAlgebra
    AlgebraicGeometry.IsClosedImmersion
      (toricProjEmbedding k (crossPolytope_nonempty d) (convex_crossPolytope d)
        (isNormalLatticePolytope_crossPolytope d)) :=
  isClosedImmersion_toricProjEmbedding k (crossPolytope_nonempty d) (convex_crossPolytope d)
    (isNormalLatticePolytope_crossPolytope d)

/-- Complete-intersection projective embedding of $X_{\Xi_d}$ into $\mathrm{Proj}\, S_{\Xi_d}
\cong \mathbb{P}^{2d}$: the toric embedding $\nu_{\Xi_d}$ is a closed immersion into projective
space with $2d + 1$ homogeneous coordinates, whose defining ideal is generated by the regular
sequence of $d$ quadrics `crossRel k j` ($0 \le j < d$). -/
theorem crossPolytope_completeIntersection_proj (k : Type*) [CommRing k] [Nontrivial k] (d : ℕ) :
    let _ : GradedAlgebra
        (MvPolynomial.homogeneousSubmodule
          (LatticePolytope.latticeSet (crossPolytope d) 1) k) :=
      MvPolynomial.gradedAlgebra
    AlgebraicGeometry.IsClosedImmersion
        (toricProjEmbedding k (crossPolytope_nonempty d) (convex_crossPolytope d)
          (isNormalLatticePolytope_crossPolytope d)) ∧
      LatticePolytope.ehrCount (crossPolytope d) 1 = 2 * d + 1 ∧
      RingHom.ker
          (polytopeEvalHom k (crossPolytope d) (crossPolytope_nonempty d)
            (convex_crossPolytope d)).toRingHom =
        freeCrossIdeal k d ∧
      RingTheory.Sequence.IsRegular (MvPolynomial (CrossVar d) k)
        (List.ofFn fun j : Fin d ↦ crossRel k j) :=
  ⟨isClosedImmersion_toricProjEmbedding_crossPolytope k d,
    ehrCount_crossPolytope_one d,
    ker_polytopeEvalHom_crossPolytope k d,
    isRegular_crossRel_list k d⟩

/-- Explicit two-generator presentation of `crossIdeal k 2`:
$\langle x_{01} x_{11} - x_0^2,\; x_{02} x_{12} - x_0^2 \rangle$. -/
theorem crossIdeal_two (k : Type*) [CommRing k] :
    crossIdeal k 2 =
      Ideal.span
        ({MvPolynomial.X (some (Sum.inl (0 : Fin 2))) *
            MvPolynomial.X (some (Sum.inr (0 : Fin 2))) - MvPolynomial.X none ^ 2,
          MvPolynomial.X (some (Sum.inl (1 : Fin 2))) *
            MvPolynomial.X (some (Sum.inr (1 : Fin 2))) - MvPolynomial.X none ^ 2} :
          Set (MvPolynomial (CrossVar 2) k)) := by
  rw [crossIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, crossRel_def]
  constructor
  · rintro ⟨j, hj⟩; fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Explicit $k$-algebra isomorphism for $d = 2$:
$k[x_0, x_{01}, x_{02}, x_{11}, x_{12}] / \langle x_{01} x_{11} - x_0^2,\;
x_{02} x_{12} - x_0^2 \rangle \simeq_{\mathrm{alg}} R_{\Xi_2}$. -/
@[no_expose]
noncomputable def crossPolytopeTwoQuotientAlgEquiv (k : Type*) [CommRing k] :
    (MvPolynomial (CrossVar 2) k ⧸
        Ideal.span
          ({MvPolynomial.X (some (Sum.inl (0 : Fin 2))) *
              MvPolynomial.X (some (Sum.inr (0 : Fin 2))) - MvPolynomial.X none ^ 2,
            MvPolynomial.X (some (Sum.inl (1 : Fin 2))) *
              MvPolynomial.X (some (Sum.inr (1 : Fin 2))) - MvPolynomial.X none ^ 2} :
            Set (MvPolynomial (CrossVar 2) k))) ≃ₐ[k]
      PolytopeRing k (crossPolytope 2) (crossPolytope_nonempty 2) (convex_crossPolytope 2) :=
  (Ideal.quotientEquivAlgOfEq k (crossIdeal_two k).symm).trans
    (crossPolytopeQuotientAlgEquiv k 2)

/-- Explicit Ehrhart polynomial of the $2$-dimensional cross-polytope $\Xi_2$:
$L_{\Xi_2}(X) = 2 X^2 + 2 X + 1 \in \mathbb{Q}[X]$ (a degree-$4$ surface, since leading
coefficient $2 = 4 / 2!$). -/
theorem crossEhrhartPoly_two :
    crossEhrhartPoly 2 = 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
  rw [crossEhrhartPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.preHilbertPoly, ascPochhammer_succ_right, ascPochhammer_zero, one_mul,
    Nat.factorial_two, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
    Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.zero_comp,
    Polynomial.C_0, Polynomial.C_1]
  have hC2 : Polynomial.C (2 : ℚ) = (2 : Polynomial ℚ) := rfl
  have hhalf : Polynomial.C (2 : ℚ)⁻¹ * 2 = 1 := by
    rw [← hC2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  rw [hC2]
  linear_combination (2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1) * hhalf

/-- The leading coefficient of `crossEhrhartPoly 2` is $2 = \deg(X_{\Xi_2}) / 2!$, corresponding
to the projective degree $\deg(X_{\Xi_2}) = 4$ of the del Pezzo surface $X_{\Xi_2} \subset
\mathbb{P}^4$. -/
theorem leadingCoeff_crossEhrhartPoly_two :
    (crossEhrhartPoly 2).leadingCoeff = 2 := by
  rw [Polynomial.leadingCoeff, natDegree_crossEhrhartPoly, crossEhrhartPoly_two]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

/-- The $2 \times 5$ Jacobian matrix of the two defining quadrics
$(x_{01} x_{11} - x_0^2,\; x_{02} x_{12} - x_0^2)$ of $X_{\Xi_2} \subset \mathbb{P}^4$ evaluated
at a point $p : \mathrm{CrossVar}\, 2 \to k$. -/
noncomputable def crossTwoJacobian {k : Type*} [CommRing k] (p : CrossVar 2 → k) :
    Matrix (Fin 2) (CrossVar 2) k :=
  Matrix.of fun i v ↦ MvPolynomial.eval p (MvPolynomial.pderiv v (crossRel k i))

/-- Definitional unfolding of `crossTwoJacobian`. -/
theorem crossTwoJacobian_def {k : Type*} [CommRing k] (p : CrossVar 2 → k) :
    crossTwoJacobian p =
      Matrix.of fun i v ↦ MvPolynomial.eval p (MvPolynomial.pderiv v (crossRel k i)) := rfl

private lemma crossTwoJacobian_apply_0 {k : Type*} [CommRing k] (p : CrossVar 2 → k) :
    crossTwoJacobian p 0 none = -2 * p none ∧
    crossTwoJacobian p 0 (some (Sum.inl 0)) = p (some (Sum.inr 0)) ∧
    crossTwoJacobian p 0 (some (Sum.inr 0)) = p (some (Sum.inl 0)) ∧
    crossTwoJacobian p 0 (some (Sum.inl 1)) = 0 ∧
    crossTwoJacobian p 0 (some (Sum.inr 1)) = 0 := by
  simp only [crossTwoJacobian, Matrix.of_apply, crossRel_def, map_sub, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, map_add,
    map_mul, map_pow, MvPolynomial.eval_X, map_natCast]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma crossTwoJacobian_apply_1 {k : Type*} [CommRing k] (p : CrossVar 2 → k) :
    crossTwoJacobian p 1 none = -2 * p none ∧
    crossTwoJacobian p 1 (some (Sum.inl 0)) = 0 ∧
    crossTwoJacobian p 1 (some (Sum.inr 0)) = 0 ∧
    crossTwoJacobian p 1 (some (Sum.inl 1)) = p (some (Sum.inr 1)) ∧
    crossTwoJacobian p 1 (some (Sum.inr 1)) = p (some (Sum.inl 1)) := by
  simp only [crossTwoJacobian, Matrix.of_apply, crossRel_def, map_sub, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, map_add,
    map_mul, map_pow, MvPolynomial.eval_X, map_natCast]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma crossTwoJacobian_row1_eq_zero {k : Type*} [CommRing k] (c : k)
    {v₀ : CrossVar 2}
    (hv₀ : v₀ = some (Sum.inl (0 : Fin 2)) ∨ v₀ = some (Sum.inr (0 : Fin 2))) :
    (crossTwoJacobian (c • Pi.single (M := fun _ : CrossVar 2 ↦ k) v₀ 1)).row 1 = 0 := by
  have ⟨h1n, h1l0, h1r0, h1l1, h1r1⟩ :=
    crossTwoJacobian_apply_1 (c • Pi.single (M := fun _ : CrossVar 2 ↦ k) v₀ 1)
  rcases hv₀ with rfl | rfl <;>
  · funext v
    rcases v with _ | (j | j)
    · simp [Matrix.row_apply, h1n]
    · fin_cases j <;> simp [Matrix.row_apply, h1l0, h1l1]
    · fin_cases j <;> simp [Matrix.row_apply, h1r0, h1r1]

private lemma crossTwoJacobian_row0_eq_zero {k : Type*} [CommRing k] (c : k)
    {v₀ : CrossVar 2}
    (hv₀ : v₀ = some (Sum.inl (1 : Fin 2)) ∨ v₀ = some (Sum.inr (1 : Fin 2))) :
    (crossTwoJacobian (c • Pi.single (M := fun _ : CrossVar 2 ↦ k) v₀ 1)).row 0 = 0 := by
  have ⟨h0n, h0l0, h0r0, h0l1, h0r1⟩ :=
    crossTwoJacobian_apply_0 (c • Pi.single (M := fun _ : CrossVar 2 ↦ k) v₀ 1)
  rcases hv₀ with rfl | rfl <;>
  · funext v
    rcases v with _ | (j | j)
    · simp [Matrix.row_apply, h0n]
    · fin_cases j <;> simp [Matrix.row_apply, h0l0, h0l1]
    · fin_cases j <;> simp [Matrix.row_apply, h0r0, h0r1]

/-- Over any integral domain $k$ with $2 \ne 0$, a nonzero point $p \in k^5 \setminus \{0\}$
satisfying $x_{01} x_{11} - x_0^2 = x_{02} x_{12} - x_0^2 = 0$ has all $2 \times 2$ minors of the
Jacobian matrix `crossTwoJacobian p` vanishing if and only if $p$ is a nonzero scalar multiple of
one of the four coordinate basis vectors $e_{01}, e_{11}, e_{02}, e_{12}$ (corresponding to the
four singular points of $X_{\Xi_2} \subset \mathbb{P}^4$). -/
theorem crossTwoJacobian_minors_zero_iff_four_sing_pts {k : Type*} [CommRing k] [IsDomain k]
    (h2 : (2 : k) ≠ 0) {p : CrossVar 2 → k} (hp0 : p ≠ 0)
    (hsurf : ∀ i : Fin 2, MvPolynomial.eval p (crossRel k i) = 0) :
    (∀ u v : CrossVar 2, ((crossTwoJacobian p).submatrix id ![u, v]).det = 0) ↔
      ∃ c : k, c ≠ 0 ∧
        (p = c • Pi.single (some (Sum.inl (0 : Fin 2))) 1 ∨
         p = c • Pi.single (some (Sum.inr (0 : Fin 2))) 1 ∨
         p = c • Pi.single (some (Sum.inl (1 : Fin 2))) 1 ∨
         p = c • Pi.single (some (Sum.inr (1 : Fin 2))) 1) := by
  have ⟨h0n, h0l0, h0r0, h0l1, h0r1⟩ := crossTwoJacobian_apply_0 p
  have ⟨h1n, h1l0, h1r0, h1l1, h1r1⟩ := crossTwoJacobian_apply_1 p
  have hrel0 : p (some (Sum.inl 0)) * p (some (Sum.inr 0)) = p none ^ 2 := by
    have h := hsurf 0
    simp only [crossRel_def, map_sub, map_mul, map_pow, MvPolynomial.eval_X, sub_eq_zero] at h
    exact h
  have hrel1 : p (some (Sum.inl 1)) * p (some (Sum.inr 1)) = p none ^ 2 := by
    have h := hsurf 1
    simp only [crossRel_def, map_sub, map_mul, map_pow, MvPolynomial.eval_X, sub_eq_zero] at h
    exact h
  constructor
  · intro hminors
    have hdet_eq : ∀ u v : CrossVar 2,
        crossTwoJacobian p 0 u * crossTwoJacobian p 1 v -
          crossTwoJacobian p 0 v * crossTwoJacobian p 1 u = 0 := fun u v ↦ by
      have h := hminors u v; rwa [Matrix.det_fin_two] at h
    have hm_nr0 : 2 * p none * p (some (Sum.inl 0)) = 0 := by
      have h := hdet_eq none (some (Sum.inr 0))
      rw [h0n, h0r0, h1n, h1r0] at h; linear_combination h
    have hm_l0l1 : p (some (Sum.inr 0)) * p (some (Sum.inr 1)) = 0 := by
      have h := hdet_eq (some (Sum.inl 0)) (some (Sum.inl 1))
      rw [h0l0, h0l1, h1l0, h1l1] at h; linear_combination h
    have hm_l0r1 : p (some (Sum.inr 0)) * p (some (Sum.inl 1)) = 0 := by
      have h := hdet_eq (some (Sum.inl 0)) (some (Sum.inr 1))
      rw [h0l0, h0r1, h1l0, h1r1] at h; linear_combination h
    have hm_r0l1 : p (some (Sum.inl 0)) * p (some (Sum.inr 1)) = 0 := by
      have h := hdet_eq (some (Sum.inr 0)) (some (Sum.inl 1))
      rw [h0r0, h0l1, h1r0, h1l1] at h; linear_combination h
    have hm_r0r1 : p (some (Sum.inl 0)) * p (some (Sum.inl 1)) = 0 := by
      have h := hdet_eq (some (Sum.inr 0)) (some (Sum.inr 1))
      rw [h0r0, h0r1, h1r0, h1r1] at h; linear_combination h
    have hp_none : p none = 0 := by
      by_contra hne
      have hl0 : p (some (Sum.inl 0)) = 0 :=
        (mul_eq_zero.mp hm_nr0).resolve_left (mul_ne_zero h2 hne)
      rw [hl0, zero_mul] at hrel0
      exact hne (sq_eq_zero_iff.mp hrel0.symm)
    rw [hp_none, zero_pow two_ne_zero] at hrel0 hrel1
    have hsingle : ∀ (v₀ : CrossVar 2),
        (∀ v, v ≠ v₀ → p v = 0) → p = p v₀ • Pi.single v₀ 1 := fun v₀ hv ↦ funext fun v ↦ by
      by_cases h : v = v₀
      · subst h; simp
      · simp [hv v h, Pi.single_eq_of_ne h]
    by_cases hl0 : p (some (Sum.inl 0)) ≠ 0
    · have hr0 : p (some (Sum.inr 0)) = 0 := (mul_eq_zero.mp hrel0).resolve_left hl0
      have hl1 : p (some (Sum.inl 1)) = 0 := (mul_eq_zero.mp hm_r0r1).resolve_left hl0
      have hr1 : p (some (Sum.inr 1)) = 0 := (mul_eq_zero.mp hm_r0l1).resolve_left hl0
      refine ⟨p (some (Sum.inl 0)), hl0, Or.inl (hsingle _ fun v hv ↦ ?_)⟩
      rcases v with _ | (j | j)
      · exact hp_none
      · fin_cases j <;> [exact (hv rfl).elim; exact hl1]
      · fin_cases j <;> assumption
    · push Not at hl0
      by_cases hr0 : p (some (Sum.inr 0)) ≠ 0
      · have hl1 : p (some (Sum.inl 1)) = 0 := (mul_eq_zero.mp hm_l0r1).resolve_left hr0
        have hr1 : p (some (Sum.inr 1)) = 0 := (mul_eq_zero.mp hm_l0l1).resolve_left hr0
        refine ⟨p (some (Sum.inr 0)), hr0, Or.inr (Or.inl (hsingle _ fun v hv ↦ ?_))⟩
        rcases v with _ | (j | j)
        · exact hp_none
        · fin_cases j <;> assumption
        · fin_cases j <;> [exact (hv rfl).elim; exact hr1]
      · push Not at hr0
        by_cases hl1 : p (some (Sum.inl 1)) ≠ 0
        · have hr1 : p (some (Sum.inr 1)) = 0 := (mul_eq_zero.mp hrel1).resolve_left hl1
          refine ⟨p (some (Sum.inl 1)), hl1, Or.inr (Or.inr (Or.inl (hsingle _ fun v hv ↦ ?_)))⟩
          rcases v with _ | (j | j)
          · exact hp_none
          · fin_cases j <;> [exact hl0; exact (hv rfl).elim]
          · fin_cases j <;> assumption
        · push Not at hl1
          have hr1 : p (some (Sum.inr 1)) ≠ 0 := fun hr1 ↦ hp0 (funext fun v ↦ by
            rcases v with _ | (j | j)
            · exact hp_none
            · fin_cases j <;> assumption
            · fin_cases j <;> assumption)
          refine ⟨p (some (Sum.inr 1)), hr1, Or.inr (Or.inr (Or.inr (hsingle _ fun v hv ↦ ?_)))⟩
          rcases v with _ | (j | j)
          · exact hp_none
          · fin_cases j <;> assumption
          · fin_cases j <;> [exact hr0; exact (hv rfl).elim]
  · have hrow : ∀ {q : CrossVar 2 → k} {i : Fin 2}, (crossTwoJacobian q).row i = 0 →
        ∀ u v : CrossVar 2, ((crossTwoJacobian q).submatrix id ![u, v]).det = 0 := by
      intro q i hi u v
      fin_cases i
      · have h0 : ∀ w, crossTwoJacobian q 0 w = 0 := fun w ↦ congrFun hi w
        simp [Matrix.det_fin_two, h0]
      · have h1 : ∀ w, crossTwoJacobian q 1 w = 0 := fun w ↦ congrFun hi w
        simp [Matrix.det_fin_two, h1]
    rintro ⟨c, _, rfl | rfl | rfl | rfl⟩
    · exact hrow (crossTwoJacobian_row1_eq_zero c (Or.inl rfl))
    · exact hrow (crossTwoJacobian_row1_eq_zero c (Or.inr rfl))
    · exact hrow (crossTwoJacobian_row0_eq_zero c (Or.inl rfl))
    · exact hrow (crossTwoJacobian_row0_eq_zero c (Or.inr rfl))

/-- Over any field $k$ of characteristic $\ne 2$, the $2 \times 5$ Jacobian matrix
`crossTwoJacobian p` at a nonzero point $p \in k^5 \setminus \{0\}$ lying on
$X_{\Xi_2} = \{x_{01} x_{11} = x_{02} x_{12} = x_0^2\} \subset \mathbb{P}^4$ has rank $< 2$ if and
only if $p$ is a nonzero scalar multiple of one of the four coordinate basis vectors
$e_{01}, e_{11}, e_{02}, e_{12}$ (the four $A_1$ singular points of $X_{\Xi_2}$). -/
theorem crossTwoJacobian_rank_lt_two_iff_four_sing_pts {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) {p : CrossVar 2 → k} (hp0 : p ≠ 0)
    (hsurf : ∀ i : Fin 2, MvPolynomial.eval p (crossRel k i) = 0) :
    (crossTwoJacobian p).rank < 2 ↔
      ∃ c : k, c ≠ 0 ∧
        (p = c • Pi.single (some (Sum.inl (0 : Fin 2))) 1 ∨
         p = c • Pi.single (some (Sum.inr (0 : Fin 2))) 1 ∨
         p = c • Pi.single (some (Sum.inl (1 : Fin 2))) 1 ∨
         p = c • Pi.single (some (Sum.inr (1 : Fin 2))) 1) := by
  rw [← crossTwoJacobian_minors_zero_iff_four_sing_pts h2 hp0 hsurf]
  constructor
  · intro hlt u v
    by_contra hdet
    have hrank2 : ((crossTwoJacobian p).submatrix id ![u, v]).rank = 2 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    have hle := Matrix.rank_submatrix_le (crossTwoJacobian p) id ![u, v]
    omega
  · intro hminors
    have hrank_of_row : ∀ {q : CrossVar 2 → k} {i₀ : Fin 2}, (crossTwoJacobian q).row i₀ = 0 →
        (crossTwoJacobian q).rank < 2 := fun {q i₀} hrow ↦
      Nat.lt_of_le_of_lt
        (Matrix.rank_le_card_of_support_subset _ ({1 - i₀} : Finset (Fin 2)) fun i hi ↦ by
          fin_cases i₀ <;> fin_cases i <;> simp_all)
        (by simp)
    rcases (crossTwoJacobian_minors_zero_iff_four_sing_pts h2 hp0 hsurf).mp hminors with
      ⟨c, _, rfl | rfl | rfl | rfl⟩
    · exact hrank_of_row (crossTwoJacobian_row1_eq_zero c (Or.inl rfl))
    · exact hrank_of_row (crossTwoJacobian_row1_eq_zero c (Or.inr rfl))
    · exact hrank_of_row (crossTwoJacobian_row0_eq_zero c (Or.inl rfl))
    · exact hrank_of_row (crossTwoJacobian_row0_eq_zero c (Or.inr rfl))

end CrossProjAndDimTwo

end Papers.arxiv_2206_15029
