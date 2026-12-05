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
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2206_15029.Defs
public import Papers.arxiv_2206_15029.HypercubeSeries
public import Papers.arxiv_2206_15029.RefinedEhrhart
public import Papers.arxiv_2206_15029.Simplex

import PaperLib.RingTheory.SegreSubalgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Segre Geometry, Quadric Counts, Cubic Syzygies, and Symmetric Linear Forms for $C_d$

Segre coordinate-ring representation of $R_{C_d}$, the projective closed immersion
$\nu_d : X_{C_d} \hookrightarrow \mathrm{Proj}\, S_{C_d} \cong \mathbb{P}^{2^d - 1}$, scheme-level
identification of $\nu_{C_2}$ with the Segre embedding
$\mathbb{P}^1 \times \mathbb{P}^1 \hookrightarrow \mathbb{P}^3$, quadric counts
$c_d = \binom{2^d + 1}{2} - 3^d$, codimensions and cubic syzygies for $d = 3, 4$, and symmetric
linear forms $y_0, \dots, y_d$ with empty projective vanishing locus on $(\mathbb{P}^1)^d$ for
Adeyemo and Szendrői, *Refined Ehrhart series and bigraded rings* (`arXiv:2206.15029v1`),
formalized in Lean with standard Lean axioms.

## Main declarations

- Segre coordinate-ring representation and projective embeddings:
  - `Papers.arxiv_2206_15029.segreMonomialExp`, `Papers.arxiv_2206_15029.segreSubring`,
    `Papers.arxiv_2206_15029.segreRingHom`, `Papers.arxiv_2206_15029.segreRingHom_injective`,
    `Papers.arxiv_2206_15029.range_segreRingHom`, `Papers.arxiv_2206_15029.segreRingEquiv`,
    `Papers.arxiv_2206_15029.segreSubringEquiv`: isomorphism of $R_{C_d}$ ($d \ge 1$) with the
    uniform-multidegree $d$-fold Segre subring of $k[s_1, t_1, \dots, s_d, t_d]$.
  - `Papers.arxiv_2206_15029.isClosedImmersion_toricProjEmbedding_unitHypercube`,
    `Papers.arxiv_2206_15029.unitHypercubeAmbientProjIsoProjectiveSpace`,
    `Papers.arxiv_2206_15029.unitSquareProjIsoSegreProduct`,
    `Papers.arxiv_2206_15029.unitSquare_toricProjEmbedding_eq_segreEmbedding`,
    `Papers.arxiv_2206_15029.range_segreEmbedding_unitSquare_eq_zeroLocus`: projective closed
    immersion $\nu_d : X_{C_d} \hookrightarrow \mathrm{Proj}\, S_{C_d} \cong \mathbb{P}^{2^d - 1}$
    and scheme/vanishing-locus identification for $d = 2$ with `AlgebraicGeometry.segreEmbedding`.
- Quadric count $c_d$, Ehrhart expansion, ideal dimensions, and $d = 3$ cubic syzygies:
  - `Papers.arxiv_2206_15029.cubeQuadricCount`, `Papers.arxiv_2206_15029.cubeQuadricCount_pos`,
    `Papers.arxiv_2206_15029.coeff_one_sub_pow_two_pow_mul_ehrhartSeries_unitHypercube`,
    `Papers.arxiv_2206_15029.cubeSegreCodim`: $c_d = \binom{2^d + 1}{2} - 3^d$, explicit values
    $c_2 = 1$, $c_3 = 9$, $c_4 = 55$, and the $O(t^3)$ expansion of $(1 - t)^{2^d} E_{C_d}(t)$.
  - `Papers.arxiv_2206_15029.finrank_cubeQuadricIdeal_inf_homogeneousSubmodule`,
    `Papers.arxiv_2206_15029.finrank_cubeQuadricIdeal_deg_two`,
    `Papers.arxiv_2206_15029.cubeQuadricMulMap`,
    `Papers.arxiv_2206_15029.cubeQuadricMulMap_surjective`,
    `Papers.arxiv_2206_15029.finrank_ker_cubeQuadricMulMap_three`: homogeneous ideal dimensions
    and the $16$-dimensional space of cubic syzygies among the $9$ quadric generators for $d = 3$.
- Symmetric linear forms $y_0, \dots, y_d$ and Segre vanishing locus:
  - `Papers.arxiv_2206_15029.symmCubeForm`, `Papers.arxiv_2206_15029.symmCubeImage`,
    `Papers.arxiv_2206_15029.symmCubeForm_isHomogeneous`,
    `Papers.arxiv_2206_15029.symmCubeImage_mem_polytopeBigrading`,
    `Papers.arxiv_2206_15029.segrePt`,
    `Papers.arxiv_2206_15029.eval_segrePt_mem_cubeQuadricIdeal`,
    `Papers.arxiv_2206_15029.sum_C_eval_symmCubeForm_segrePt_mul_X_pow`,
    `Papers.arxiv_2206_15029.not_forall_eval_symmCubeForm_segrePt_eq_zero`,
    `Papers.arxiv_2206_15029.segre_vanishingLocus_symmCubeForm_empty`.

## Source correspondence

- `main.tex`:
  - §1.2 (Example 1.5, lines 198–216): `segreRingHom`, `segreRingEquiv`,
    `isClosedImmersion_toricProjEmbedding_unitHypercube`, `unitSquareProjIsoSegreProduct`,
    `unitSquare_toricProjEmbedding_eq_segreEmbedding`,
    `range_segreEmbedding_unitSquare_eq_zeroLocus`, `cubeQuadricCount_two`,
    `cubeQuadricCount_three`, `cubeSegreCodim_three`, `finrank_cubeQuadricIdeal_deg_two_three`,
    `finrank_ker_cubeQuadricMulMap_three`.
  - §2.4 (lines 378–385, 393–396, 408–415): `cubeQuadricCount`, `cubeQuadricCount_four`,
    `cubeQuadricCount_pos`, `cubeSegreCodim_four`, `finrank_cubeQuadricIdeal_deg_two_four`,
    `coeff_one_sub_pow_two_pow_mul_ehrhartSeries_unitHypercube`, `symmCubeForm`, `symmCubeImage`,
    `symmCubeImage_mem_polytopeBigrading`, `not_forall_eval_symmCubeForm_segrePt_eq_zero`,
    `segre_vanishingLocus_symmCubeForm_empty`.
-/

public section

open CategoryTheory
open scoped Polynomial PowerSeries TensorProduct

namespace Papers.arxiv_2206_15029

/-! ### 1. Segre Coordinate-Ring Representation and Projective Embedding -/

section SegreCoordinateRing

/-- Exponent map $(r, v) \mapsto \sum_j ((r - v_j) e_{j, 0} + v_j e_{j, 1})$ from the hypercube
cone monoid into monomial exponents of `MvPolynomial (Fin d × Fin 2) k`. -/
noncomputable def segreMonomialExp (d : ℕ) :
    polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) →+
      (Fin d × Fin 2 →₀ ℕ) where
  toFun m :=
    Finsupp.equivFunOnFinite.symm fun p : Fin d × Fin 2 ↦
      if p.2 = 0 then m.1.1 - (m.1.2 p.1).toNat else (m.1.2 p.1).toNat
  map_zero' := by ext ⟨j, b⟩; simp [Finsupp.equivFunOnFinite]
  map_add' m₁ m₂ := by
    ext ⟨j, b⟩
    have h₁ := (mem_latticeSet_unitHypercube.mp m₁.2) j
    have h₂ := (mem_latticeSet_unitHypercube.mp m₂.2) j
    change (if b = 0 then (m₁.1.1 + m₂.1.1) - (m₁.1.2 j + m₂.1.2 j).toNat
        else (m₁.1.2 j + m₂.1.2 j).toNat) =
      (if b = 0 then m₁.1.1 - (m₁.1.2 j).toNat else (m₁.1.2 j).toNat) +
        (if b = 0 then m₂.1.1 - (m₂.1.2 j).toNat else (m₂.1.2 j).toNat)
    split_ifs <;> omega

/-- Definitional unfolding of `segreMonomialExp`. -/
theorem segreMonomialExp_def (d : ℕ)
    (m : polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)) :
    segreMonomialExp d m =
      Finsupp.equivFunOnFinite.symm fun p : Fin d × Fin 2 ↦
        if p.2 = 0 then m.1.1 - (m.1.2 p.1).toNat else (m.1.2 p.1).toNat := by rfl

/-- Evaluation of `segreMonomialExp` at a first-coordinate variable `(j, 0)`. -/
@[simp, grind =]
theorem segreMonomialExp_apply_zero (d : ℕ)
    (m : polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d))
    (j : Fin d) :
    segreMonomialExp d m (j, 0) = m.1.1 - (m.1.2 j).toNat := by simp [segreMonomialExp_def]

/-- Evaluation of `segreMonomialExp` at a second-coordinate variable `(j, 1)`. -/
@[simp, grind =]
theorem segreMonomialExp_apply_one (d : ℕ)
    (m : polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d))
    (j : Fin d) :
    segreMonomialExp d m (j, 1) = (m.1.2 j).toNat := by simp [segreMonomialExp_def]

/-- Every monomial exponent in the image of `segreMonomialExp d` has uniform bidegree `m.1.1` in
each factor `j : Fin d`. -/
theorem segreMonomialExp_sum_eq (d : ℕ)
    (m : polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d))
    (j : Fin d) :
    segreMonomialExp d m (j, 0) + segreMonomialExp d m (j, 1) = m.1.1 := by
  have hj := (mem_latticeSet_unitHypercube.mp m.2) j
  rw [segreMonomialExp_apply_zero, segreMonomialExp_apply_one]; omega

/-- For $d \ge 1$, the exponent map `segreMonomialExp d` is injective. -/
theorem segreMonomialExp_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (segreMonomialExp d) := by
  intro m₁ m₂ h
  have h0 : m₁.1.1 = m₂.1.1 := by
    rw [← segreMonomialExp_sum_eq d m₁ ⟨0, hd⟩, ← segreMonomialExp_sum_eq d m₂ ⟨0, hd⟩, h]
  apply Subtype.ext; apply Prod.ext h0; funext j
  have h1 : (m₁.1.2 j).toNat = (m₂.1.2 j).toNat := by
    simpa only [segreMonomialExp_apply_one] using DFunLike.congr_fun h (j, 1)
  have hj₁ := (mem_latticeSet_unitHypercube.mp m₁.2) j
  have hj₂ := (mem_latticeSet_unitHypercube.mp m₂.2) j
  omega

/-- The uniform-multidegree $d$-fold Segre subalgebra of `MvPolynomial (Fin d × Fin 2) k`, spanned
by monomials whose degree in `(j, 0)` plus degree in `(j, 1)` is constant across all `j : Fin d`. -/
def segreSubring (k : Type*) [CommRing k] (d : ℕ) :
    Subalgebra k (MvPolynomial (Fin d × Fin 2) k) where
  carrier := {p | ∀ e ∈ p.support, ∃ r : ℕ, ∀ j : Fin d, e (j, 0) + e (j, 1) = r}
  mul_mem' {p q} hp hq e he := by
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
    obtain ⟨r₁, hr₁⟩ := hp e₁ he₁; obtain ⟨r₂, hr₂⟩ := hq e₂ he₂
    exact ⟨r₁ + r₂, fun j ↦ by simp only [Finsupp.coe_add, Pi.add_apply]; linarith [hr₁ j, hr₂ j]⟩
  one_mem' e he := by
    have he0 : e = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset
      (show e ∈ (MvPolynomial.monomial 0 (1 : k)).support from he))
    subst he0; exact ⟨0, fun _ ↦ by simp⟩
  add_mem' {p q} hp hq e he :=
    (Finset.mem_union.mp (MvPolynomial.support_add he)).elim (hp e) (hq e)
  zero_mem' e he := by simp at he
  algebraMap_mem' c e he := by
    change e ∈ (MvPolynomial.C c : MvPolynomial (Fin d × Fin 2) k).support at he
    rw [MvPolynomial.C_apply] at he
    have he0 : e = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
    subst he0; exact ⟨0, fun _ ↦ by simp⟩

/-- Definitional carrier of `segreSubring`. -/
theorem segreSubring_def (k : Type*) [CommRing k] (d : ℕ) :
    (segreSubring k d : Set (MvPolynomial (Fin d × Fin 2) k)) =
      {p | ∀ e ∈ p.support, ∃ r : ℕ, ∀ j : Fin d, e (j, 0) + e (j, 1) = r} := by rfl

/-- Membership characterization for `segreSubring`. -/
@[simp, grind =]
theorem mem_segreSubring_iff {k : Type*} [CommRing k] {d : ℕ}
    {p : MvPolynomial (Fin d × Fin 2) k} :
    p ∈ segreSubring k d ↔ ∀ e ∈ p.support, ∃ r : ℕ, ∀ j : Fin d, e (j, 0) + e (j, 1) = r := by
  rfl

/-- The $k$-algebra homomorphism $R_{C_d} \to k[s_1, t_1, \dots, s_d, t_d]$ mapping each cone
monomial $x_{v, r}$ to $\prod_{j = 1}^d s_j^{r - v_j} t_j^{v_j}$. -/
noncomputable def segreRingHom (k : Type*) [CommRing k] (d : ℕ) :
    PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) →ₐ[k]
      MvPolynomial (Fin d × Fin 2) k :=
  AddMonoidAlgebra.lift k _ _
    { toFun := fun m ↦ MvPolynomial.monomial (segreMonomialExp d (Multiplicative.toAdd m)) (1 : k)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul] }

/-- Definitional unfolding of `segreRingHom`. -/
theorem segreRingHom_def (k : Type*) [CommRing k] (d : ℕ) :
    segreRingHom k d =
      AddMonoidAlgebra.lift k _ _
        { toFun := fun m ↦
            MvPolynomial.monomial (segreMonomialExp d (Multiplicative.toAdd m)) (1 : k)
          map_one' := by simp
          map_mul' := fun x y ↦ by simp [toAdd_mul] } := by rfl

/-- Evaluation of `segreRingHom` on a single `AddMonoidAlgebra.single` term. -/
@[simp, grind =]
theorem segreRingHom_single (k : Type*) [CommRing k] (d : ℕ)
    (m : polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d))
    (c : k) :
    segreRingHom k d (AddMonoidAlgebra.single m c) =
      MvPolynomial.monomial (segreMonomialExp d m) c := by
  rw [segreRingHom_def, AddMonoidAlgebra.lift_single]; simp [MvPolynomial.smul_monomial]

/-- Evaluation of `segreRingHom` on `coneMonomial` as a single multivariate monomial. -/
theorem segreRingHom_coneMonomial_eq_monomial (k : Type*) [CommRing k] (d : ℕ) (r : ℕ)
    (v : Fin d → ℤ) (hv : v ∈ LatticePolytope.latticeSet (unitHypercube d) r) :
    segreRingHom k d (coneMonomial k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d) r v hv) =
      MvPolynomial.monomial (segreMonomialExp d ⟨(r, v), hv⟩) 1 := by
  rw [coneMonomial_def, segreRingHom_single]

/-- Explicit Segre product formula for `segreRingHom` on `coneMonomial`:
$x_{v, r} \mapsto \prod_{j : \mathrm{Fin}\, d} X(j, 0)^{r - v_j} X(j, 1)^{v_j}$. -/
@[simp]
theorem segreRingHom_coneMonomial (k : Type*) [CommRing k] (d : ℕ) (r : ℕ)
    (v : Fin d → ℤ) (hv : v ∈ LatticePolytope.latticeSet (unitHypercube d) r) :
    segreRingHom k d (coneMonomial k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d) r v hv) =
      ∏ j : Fin d,
        MvPolynomial.X (j, (0 : Fin 2)) ^ (r - (v j).toNat) *
          MvPolynomial.X (j, (1 : Fin 2)) ^ (v j).toNat := by
  rw [segreRingHom_coneMonomial_eq_monomial, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_two, segreMonomialExp_apply_zero, segreMonomialExp_apply_one]

/-- Coefficient extraction for `segreRingHom`: for $d \ge 1$, the coefficient of
`segreMonomialExp d m` in `segreRingHom k d f` recovers `f.coeff m`. -/
theorem coeff_segreRingHom_exp (k : Type*) [CommRing k] {d : ℕ} (hd : 1 ≤ d)
    (f : PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d))
    (m : polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)) :
    (segreRingHom k d f).coeff (segreMonomialExp d m) = f.coeff m := by
  induction f using AddMonoidAlgebra.induction_on with
  | of a =>
    rw [AddMonoidAlgebra.of_apply, segreRingHom_single, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_single]
    by_cases h : a = m
    · subst h; simp
    · have hne : segreMonomialExp d a ≠ segreMonomialExp d m :=
        fun heq ↦ h (segreMonomialExp_injective hd heq)
      simp [h, hne]
  | add f g hf hg => simp [map_add, hf, hg]
  | smul r f hf => simp [map_smul, hf]

/-- For $d \ge 1$, `segreRingHom k d` is injective. -/
theorem segreRingHom_injective (k : Type*) [CommRing k] {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (segreRingHom k d) := by
  intro f g hfg; ext m
  rw [← coeff_segreRingHom_exp k hd f m, ← coeff_segreRingHom_exp k hd g m, hfg]

/-- The image of `segreRingHom k d` is precisely the uniform-multidegree Segre subalgebra
`segreSubring k d`. -/
theorem range_segreRingHom (k : Type*) [CommRing k] (d : ℕ) :
    (segreRingHom k d).range = segreSubring k d := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    change segreRingHom k d f ∈ segreSubring k d
    induction f using AddMonoidAlgebra.induction_on with
    | of m =>
      rw [AddMonoidAlgebra.of_apply, segreRingHom_single, mem_segreSubring_iff]
      intro e he
      have heq : e = segreMonomialExp d m :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
      subst heq; exact ⟨m.1.1, fun j ↦ segreMonomialExp_sum_eq d m j⟩
    | add f g hf hg => rw [map_add]; exact (segreSubring k d).add_mem hf hg
    | smul c f hf => rw [map_smul]; exact (segreSubring k d).smul_mem hf c
  · intro p hp
    rw [mem_segreSubring_iff] at hp; rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun e he ↦ ?_
    obtain ⟨r, hr⟩ := hp e he
    let v : Fin d → ℤ := fun j ↦ (e (j, 1) : ℤ)
    have hv : v ∈ LatticePolytope.latticeSet (unitHypercube d) r := by
      rw [mem_latticeSet_unitHypercube]
      intro j; have hj := hr j; dsimp only [v]; exact ⟨Int.natCast_nonneg _, by omega⟩
    let m : polytopeConeMonoid (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d) := ⟨(r, v), hv⟩
    have hexp : segreMonomialExp d m = e := by
      ext ⟨j, b⟩; fin_cases b
      · change segreMonomialExp d m (j, 0) = e (j, 0)
        rw [segreMonomialExp_apply_zero]; have hj := hr j
        change r - ((e (j, 1) : ℤ)).toNat = e (j, 0); omega
      · change segreMonomialExp d m (j, 1) = e (j, 1)
        rw [segreMonomialExp_apply_one]; change ((e (j, 1) : ℤ)).toNat = e (j, 1); omega
    refine ⟨AddMonoidAlgebra.single m (p.coeff e), ?_⟩
    change segreRingHom k d (AddMonoidAlgebra.single m (p.coeff e)) =
      MvPolynomial.monomial e (p.coeff e)
    rw [segreRingHom_single, hexp]

/-- For $d \ge 1$, the $k$-algebra isomorphism $R_{C_d} \simeq_{\mathrm{alg}}
\mathrm{range}(\mathrm{segreRingHom}\, k\, d)$. -/
noncomputable def segreRingEquiv (k : Type*) [CommRing k] {d : ℕ} (hd : 1 ≤ d) :
    PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) ≃ₐ[k]
      (segreRingHom k d).range :=
  AlgEquiv.ofInjective (segreRingHom k d) (segreRingHom_injective k hd)

/-- Underlying value of `segreRingEquiv`. -/
@[simp, grind =]
theorem coe_segreRingEquiv_apply (k : Type*) [CommRing k] {d : ℕ} (hd : 1 ≤ d)
    (f : PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)) :
    (segreRingEquiv k hd f : MvPolynomial (Fin d × Fin 2) k) = segreRingHom k d f := by rfl

/-- For $d \ge 1$, the $k$-algebra isomorphism $R_{C_d} \simeq_{\mathrm{alg}} \mathrm{segreSubring}
\, k\, d$ identifying the hypercube cone ring with the homogeneous coordinate ring of
$(\mathbb{P}^1)^d$ embedded by $\mathcal{O}(1, \dots, 1)$. -/
noncomputable def segreSubringEquiv (k : Type*) [CommRing k] {d : ℕ} (hd : 1 ≤ d) :
    PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) ≃ₐ[k]
      segreSubring k d :=
  (segreRingEquiv k hd).trans (Subalgebra.equivOfEq _ _ (range_segreRingHom k d))

/-- Underlying value of `segreSubringEquiv`. -/
@[simp, grind =]
theorem coe_segreSubringEquiv_apply (k : Type*) [CommRing k] {d : ℕ} (hd : 1 ≤ d)
    (f : PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)) :
    (segreSubringEquiv k hd f : MvPolynomial (Fin d × Fin 2) k) = segreRingHom k d f := by rfl

/-! #### Projective closed immersion $\nu_d$ and $d = 2$ Segre embedding -/

/-- Over any commutative ring $k$, the projective toric embedding
$\nu_{C_d} : \mathrm{Proj}\, R_{C_d} \hookrightarrow \mathrm{Proj}\, S_{C_d}$ of the unit
$d$-hypercube is a closed immersion. -/
theorem isClosedImmersion_toricProjEmbedding_unitHypercube (k : Type*) [CommRing k] (d : ℕ) :
    let _ : GradedAlgebra
        (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k) :=
      MvPolynomial.gradedAlgebra
    AlgebraicGeometry.IsClosedImmersion
      (toricProjEmbedding k (unitHypercube_nonempty d) (convex_unitHypercube d)
        (isNormalLatticePolytope_unitHypercube d)) :=
  isClosedImmersion_toricProjEmbedding k (unitHypercube_nonempty d) (convex_unitHypercube d)
    (isNormalLatticePolytope_unitHypercube d)

/-- Canonical bijection between the $2^d$ degree-$1$ lattice points of $C_d$ and
`Fin ((2 ^ d - 1) + 1)`. -/
noncomputable def latticeSetUnitHypercubeOneEquivFin (d : ℕ) :
    LatticePolytope.latticeSet (unitHypercube d) 1 ≃ Fin ((2 ^ d - 1) + 1) :=
  (latticeSetUnitHypercubeOneEquiv d).trans
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact (Nat.sub_add_cancel Nat.one_le_two_pow).symm))

/-- Scheme isomorphism $\mathrm{Proj}\, S_{C_d} \cong \mathbb{P}^{2^d - 1}_k$ identifying the
ambient projective space of the unit hypercube with standard projective space of dimension
$2^d - 1$. -/
noncomputable def unitHypercubeAmbientProjIsoProjectiveSpace (k : Type*) [CommRing k] (d : ℕ) :
    let _ : GradedAlgebra
        (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k) :=
      MvPolynomial.gradedAlgebra
    AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k) ≅
      AlgebraicGeometry.projectiveSpace k (2 ^ d - 1) :=
  let _ : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k) :=
    MvPolynomial.gradedAlgebra
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin ((2 ^ d - 1) + 1)) k) :=
    MvPolynomial.gradedAlgebra
  let e := latticeSetUnitHypercubeOneEquivFin d
  let f : MvPolynomial.homogeneousSubmodule (Fin ((2 ^ d - 1) + 1)) k →+*ᵍ
      MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k :=
    { toRingHom := (MvPolynomial.renameEquiv k e.symm).toRingHom
      map_mem := fun hx ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous }
  let g : MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin ((2 ^ d - 1) + 1)) k :=
    { toRingHom := (MvPolynomial.renameEquiv k e).toRingHom
      map_mem := fun hx ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous }
  let iso := AlgebraicGeometry.Proj.mapIso f g
    (MvPolynomial.renameEquiv k e.symm).apply_symm_apply
    (MvPolynomial.renameEquiv k e.symm).symm_apply_apply
  iso ≪≫ AlgebraicGeometry.coordProjectiveSpaceFinIsoProjectiveSpace k (2 ^ d - 1)

/-- The composite morphism $\nu_d : X_{C_d} \hookrightarrow \mathbb{P}^{2^d - 1}_k$ is a closed
immersion over any commutative ring $k$. -/
theorem isClosedImmersion_toricProjEmbedding_unitHypercube_toProjectiveSpace
    (k : Type*) [CommRing k] (d : ℕ) :
    let _ : GradedAlgebra
        (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k) :=
      MvPolynomial.gradedAlgebra
    AlgebraicGeometry.IsClosedImmersion
      (toricProjEmbedding k (unitHypercube_nonempty d) (convex_unitHypercube d)
          (isNormalLatticePolytope_unitHypercube d) ≫
        (unitHypercubeAmbientProjIsoProjectiveSpace k d).hom) := by
  let _ : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k) :=
    MvPolynomial.gradedAlgebra
  have := isClosedImmersion_toricProjEmbedding_unitHypercube k d
  infer_instance

section UnitSquareSegre

universe u

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.SegreSubalgebra.gradedAlgebraLeft

/-- Grading on the $2 \times 2$ Segre subalgebra over `k : Type u`. -/
noncomputable abbrev unitSquareSegreGrading (k : Type u) [CommRing k] :=
  (MvPolynomial.segreSubalgebra k (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2))).grading
    (MvPolynomial.weightedHomogeneousSubmodule k
      (Sum.elim (1 : ULift.{u} (Fin 2) → ℕ) (0 : ULift.{u} (Fin 2) → ℕ)))

private def finTwoProdEquivSum :
    (Fin 2 × Fin 2) ≃ (ULift.{u} (Fin 2) ⊕ ULift.{u} (Fin 2)) where
  toFun p := if p.1 = 0 then Sum.inl (ULift.up p.2) else Sum.inr (ULift.up p.2)
  invFun s := match s with | Sum.inl a => (0, a.down) | Sum.inr b => (1, b.down)
  left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> rfl
  right_inv := fun s ↦ by rcases s with ⟨a⟩ | ⟨b⟩ <;> rfl

private def uliftFinTwoProdEquivUnitSquare :
    (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) ≃ LatticePolytope.latticeSet (unitHypercube 2) 1 where
  toFun p := ⟨![(p.1.down : ℤ), (p.2.down : ℤ)], by
    rw [latticeSet_unitHypercube_one]; intro j; fin_cases j <;> simp <;> omega⟩
  invFun z :=
    (ULift.up ⟨(z.1 0).toNat, by have := (mem_latticeSet_unitHypercube.mp z.2) 0; omega⟩,
     ULift.up ⟨(z.1 1).toNat, by have := (mem_latticeSet_unitHypercube.mp z.2) 1; omega⟩)
  left_inv := fun ⟨⟨a⟩, ⟨b⟩⟩ ↦ by ext <;> simp
  right_inv z := by
    apply Subtype.ext; funext j; fin_cases j
    · exact Int.toNat_of_nonneg ((mem_latticeSet_unitHypercube.mp z.2) 0).1
    · exact Int.toNat_of_nonneg ((mem_latticeSet_unitHypercube.mp z.2) 1).1

private lemma degLeft_mapDomain_finTwoProd (e : Fin 2 × Fin 2 →₀ ℕ) :
    MvPolynomial.degLeft (Finsupp.mapDomain finTwoProdEquivSum.{u} e) = e (0, 0) + e (0, 1) := by
  rw [MvPolynomial.degLeft_eq_sum]
  have hs : ∀ f : ULift.{u} (Fin 2) → ℕ, ∑ i : ULift.{u} (Fin 2), f i =
      f (ULift.up 0) + f (ULift.up 1) := fun f ↦ by
    rw [← Equiv.sum_comp Equiv.ulift.symm, Fin.sum_univ_two]; rfl
  rw [hs]
  have h0 : Finsupp.mapDomain finTwoProdEquivSum.{u} e (Sum.inl (ULift.up (0 : Fin 2))) =
      e (0, 0) := by
    simpa [finTwoProdEquivSum] using
      Finsupp.mapDomain_apply_of_injective finTwoProdEquivSum.{u}.injective e (0, 0)
  have h1 : Finsupp.mapDomain finTwoProdEquivSum.{u} e (Sum.inl (ULift.up (1 : Fin 2))) =
      e (0, 1) := by
    simpa [finTwoProdEquivSum] using
      Finsupp.mapDomain_apply_of_injective finTwoProdEquivSum.{u}.injective e (0, 1)
  rw [h0, h1]

private lemma degRight_mapDomain_finTwoProd (e : Fin 2 × Fin 2 →₀ ℕ) :
    MvPolynomial.degRight (Finsupp.mapDomain finTwoProdEquivSum.{u} e) = e (1, 0) + e (1, 1) := by
  rw [MvPolynomial.degRight_eq_sum]
  have hs : ∀ f : ULift.{u} (Fin 2) → ℕ, ∑ i : ULift.{u} (Fin 2), f i =
      f (ULift.up 0) + f (ULift.up 1) := fun f ↦ by
    rw [← Equiv.sum_comp Equiv.ulift.symm, Fin.sum_univ_two]; rfl
  rw [hs]
  have h0 : Finsupp.mapDomain finTwoProdEquivSum.{u} e (Sum.inr (ULift.up (0 : Fin 2))) =
      e (1, 0) := by
    simpa [finTwoProdEquivSum] using
      Finsupp.mapDomain_apply_of_injective finTwoProdEquivSum.{u}.injective e (1, 0)
  have h1 : Finsupp.mapDomain finTwoProdEquivSum.{u} e (Sum.inr (ULift.up (1 : Fin 2))) =
      e (1, 1) := by
    simpa [finTwoProdEquivSum] using
      Finsupp.mapDomain_apply_of_injective finTwoProdEquivSum.{u}.injective e (1, 1)
  rw [h0, h1]

private lemma rename_finTwoProd_mem_segreSubalgebra_iff (k : Type u) [CommRing k]
    (p : MvPolynomial (Fin 2 × Fin 2) k) :
    MvPolynomial.rename finTwoProdEquivSum.{u} p ∈
        MvPolynomial.segreSubalgebra k (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ↔
      p ∈ segreSubring k 2 := by
  rw [MvPolynomial.mem_segreSubalgebra_iff_coeff, mem_segreSubring_iff]
  constructor
  · intro h e he
    refine ⟨e (0, 0) + e (0, 1), fun j ↦ ?_⟩
    fin_cases j
    · rfl
    · change e (1, 0) + e (1, 1) = e (0, 0) + e (0, 1)
      by_contra hne
      have hc := h (Finsupp.mapDomain finTwoProdEquivSum.{u} e) (by
        rw [degLeft_mapDomain_finTwoProd, degRight_mapDomain_finTwoProd]; exact Ne.symm hne)
      rw [MvPolynomial.coeff_rename_mapDomain _ finTwoProdEquivSum.{u}.injective] at hc
      exact (MvPolynomial.mem_support_iff.mp he) hc
  · intro h d hd
    let e := Finsupp.mapDomain finTwoProdEquivSum.{u}.symm d
    have hde : Finsupp.mapDomain finTwoProdEquivSum.{u} e = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← hde, MvPolynomial.coeff_rename_mapDomain _ finTwoProdEquivSum.{u}.injective]
    by_contra hc
    obtain ⟨r, hr⟩ := h e (MvPolynomial.mem_support_iff.mpr hc)
    rw [← hde, degLeft_mapDomain_finTwoProd, degRight_mapDomain_finTwoProd] at hd
    exact hd ((hr 0).trans (hr 1).symm)

/-- $k$-algebra isomorphism $R_{C_2} \simeq_{\mathrm{alg}} \mathrm{segreSubalgebra}\, k\,
(\mathrm{ULift}\, (\mathrm{Fin}\, 2))\, (\mathrm{ULift}\, (\mathrm{Fin}\, 2))$. -/
noncomputable def unitSquareAlgEquivSegre (k : Type u) [CommRing k] :
    PolytopeRing k (unitHypercube 2) (unitHypercube_nonempty 2) (convex_unitHypercube 2) ≃ₐ[k]
      MvPolynomial.segreSubalgebra k (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) :=
  (segreSubringEquiv k (by decide : 1 ≤ 2)).trans
    (AlgEquiv.ofBijective
      { toFun := fun p ↦ ⟨MvPolynomial.rename finTwoProdEquivSum.{u} p.1,
          (rename_finTwoProd_mem_segreSubalgebra_iff k p.1).mpr p.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
        commutes' := fun c ↦ Subtype.ext (MvPolynomial.rename_C _ c) }
      ⟨fun x y hxy ↦ Subtype.ext ((MvPolynomial.renameEquiv k finTwoProdEquivSum.{u}).injective
          (congrArg Subtype.val hxy)),
       fun y ↦ ⟨⟨MvPolynomial.rename finTwoProdEquivSum.{u}.symm y.1,
          (rename_finTwoProd_mem_segreSubalgebra_iff k _).mp (by
            rw [MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id]
            exact y.2)⟩,
          Subtype.ext (by simp [MvPolynomial.rename_rename])⟩⟩)

/-- Graded ring homomorphism from $R_{C_2}$ to `unitSquareSegreGrading k`. -/
noncomputable def unitSquareToSegreGradedHom (k : Type u) [CommRing k] :
    polytopeGrading k (unitHypercube 2) (unitHypercube_nonempty 2) (convex_unitHypercube 2) →+*ᵍ
      unitSquareSegreGrading k where
  toRingHom := (unitSquareAlgEquivSegre k).toRingHom
  map_mem := by
    intro r x hx
    rw [mem_polytopeGrading_iff] at hx
    rw [Subalgebra.mem_grading_iff]
    change MvPolynomial.rename finTwoProdEquivSum.{u} (segreRingHom k 2 x) ∈
      MvPolynomial.weightedHomogeneousSubmodule k
        (Sum.elim (1 : ULift.{u} (Fin 2) → ℕ) (0 : ULift.{u} (Fin 2) → ℕ)) r
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    intro d hd
    let e := Finsupp.mapDomain finTwoProdEquivSum.{u}.symm d
    have hde : Finsupp.mapDomain finTwoProdEquivSum.{u} e = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← hde, MvPolynomial.coeff_rename_mapDomain _ finTwoProdEquivSum.{u}.injective] at hd
    have hsup : (segreRingHom k 2 x).coeff e ≠ 0 := hd
    have hsum : segreRingHom k 2 x =
        ∑ m ∈ x.coeff.support, MvPolynomial.monomial (segreMonomialExp 2 m) (x.coeff m) := by
      have hxsum : x = ∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m) := by
        ext m; simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      conv_lhs => rw [hxsum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ segreRingHom_single k 2 m (x.coeff m)
    rw [hsum, MvPolynomial.coeff_sum] at hsup
    obtain ⟨m, hm, hme⟩ : ∃ m ∈ x.coeff.support,
        (MvPolynomial.monomial (segreMonomialExp 2 m) (x.coeff m)).coeff e ≠ 0 := by
      by_contra h; push Not at h; exact hsup (Finset.sum_eq_zero h)
    rw [MvPolynomial.coeff_monomial] at hme
    have heq : segreMonomialExp 2 m = e := by by_contra hne; simp [hne] at hme
    rw [← hde, ← MvPolynomial.degLeft_apply_eq_weight, degLeft_mapDomain_finTwoProd, ← heq,
      segreMonomialExp_sum_eq]
    exact hx m hm

/-- Inverse graded ring homomorphism from `unitSquareSegreGrading k` to
`polytopeGrading k (unitHypercube 2)`. -/
noncomputable def segreToUnitSquareGradedHom (k : Type u) [CommRing k] :
    unitSquareSegreGrading k →+*ᵍ
      polytopeGrading k (unitHypercube 2) (unitHypercube_nonempty 2) (convex_unitHypercube 2) where
  toRingHom := (unitSquareAlgEquivSegre k).symm.toRingHom
  map_mem := by
    intro r y hy
    rw [mem_polytopeGrading_iff]
    intro m hm
    let x := (unitSquareAlgEquivSegre k).symm y
    have hcoeff : (segreRingHom k 2 x).coeff (segreMonomialExp 2 m) ≠ 0 := by
      rw [coeff_segreRingHom_exp k (by decide : 1 ≤ 2)]; exact Finsupp.mem_support_iff.mp hm
    have hyval : (MvPolynomial.rename finTwoProdEquivSum.{u} (segreRingHom k 2 x)) = y.1 :=
      congrArg Subtype.val ((unitSquareAlgEquivSegre k).apply_symm_apply y)
    have hcoeff' :
        y.1.coeff (Finsupp.mapDomain finTwoProdEquivSum.{u} (segreMonomialExp 2 m)) ≠ 0 := by
      rw [← hyval, MvPolynomial.coeff_rename_mapDomain _ finTwoProdEquivSum.{u}.injective]
      exact hcoeff
    have hwt : y.1 ∈ MvPolynomial.weightedHomogeneousSubmodule k
        (Sum.elim (1 : ULift.{u} (Fin 2) → ℕ) (0 : ULift.{u} (Fin 2) → ℕ)) r :=
      (Subalgebra.mem_grading_iff _ _).mp hy
    have hdeg := (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mp hwt hcoeff'
    rw [← MvPolynomial.degLeft_apply_eq_weight, degLeft_mapDomain_finTwoProd,
      segreMonomialExp_sum_eq] at hdeg
    exact hdeg

private lemma unitSquareToSegreGradedHom_rightInverse (k : Type u) [CommRing k] :
    Function.RightInverse (unitSquareToSegreGradedHom k) (segreToUnitSquareGradedHom k) :=
  fun x ↦ (unitSquareAlgEquivSegre k).symm_apply_apply x

private lemma unitSquareToSegreGradedHom_leftInverse (k : Type u) [CommRing k] :
    Function.LeftInverse (unitSquareToSegreGradedHom k) (segreToUnitSquareGradedHom k) :=
  fun y ↦ (unitSquareAlgEquivSegre k).apply_symm_apply y

/-- Scheme isomorphism $\mathrm{Proj}\, R_{C_2} \cong \mathbb{P}^1_k \times_{\mathrm{Spec}\, k}
\mathbb{P}^1_k$ over any commutative ring $k$. -/
noncomputable def unitSquareProjIsoSegreProduct (k : Type u) [CommRing k] :
    AlgebraicGeometry.Proj
        (polytopeGrading k (unitHypercube 2) (unitHypercube_nonempty 2)
          (convex_unitHypercube 2)) ≅
      CategoryTheory.Limits.pullback
        (AlgebraicGeometry.Proj.toSpecCoeff
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) k))
        (AlgebraicGeometry.Proj.toSpecCoeff
          (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) k)) :=
  AlgebraicGeometry.Proj.mapIso (segreToUnitSquareGradedHom k) (unitSquareToSegreGradedHom k)
    (unitSquareToSegreGradedHom_rightInverse k) (unitSquareToSegreGradedHom_leftInverse k) ≪≫
    (AlgebraicGeometry.segreProductIso k (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2))).symm

private noncomputable def unitSquareRenameGradedHom (k : Type u) [CommRing k] :
    MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) k →+*ᵍ
      MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube 2) 1) k where
  toRingHom := (MvPolynomial.renameEquiv k uliftFinTwoProdEquivUnitSquare.{u}).toRingHom
  map_mem hx := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous

private noncomputable def unitSquareRenameInvGradedHom (k : Type u) [CommRing k] :
    MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube 2) 1) k →+*ᵍ
      MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) k where
  toRingHom := (MvPolynomial.renameEquiv k uliftFinTwoProdEquivUnitSquare.{u}.symm).toRingHom
  map_mem hx := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous

/-- Scheme isomorphism identifying $\mathrm{Proj}\, S_{C_2}$ with
$\mathrm{Proj}\, k[x_{00}, x_{01}, x_{10}, x_{11}]$ via `uliftFinTwoProdEquivUnitSquare`. -/
noncomputable def unitSquareAmbientProjIso (k : Type u) [CommRing k] :
    AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube 2) 1) k) ≅
      AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) k) :=
  AlgebraicGeometry.Proj.mapIso (unitSquareRenameGradedHom k) (unitSquareRenameInvGradedHom k)
    (MvPolynomial.renameEquiv k uliftFinTwoProdEquivUnitSquare.{u}).apply_symm_apply
    (MvPolynomial.renameEquiv k uliftFinTwoProdEquivUnitSquare.{u}).symm_apply_apply

/-- Under `unitSquareProjIsoSegreProduct` and `unitSquareAmbientProjIso`, the toric projective
embedding $\nu_{C_2} : \mathrm{Proj}\, R_{C_2} \hookrightarrow \mathrm{Proj}\, S_{C_2}$ is
identified with `AlgebraicGeometry.segreEmbedding k (ULift (Fin 2)) (ULift (Fin 2))`. -/
theorem unitSquare_toricProjEmbedding_eq_segreEmbedding (k : Type u) [CommRing k] :
    (unitSquareProjIsoSegreProduct k).inv ≫
        toricProjEmbedding k (unitHypercube_nonempty 2) (convex_unitHypercube 2)
          (isNormalLatticePolytope_unitHypercube 2) ≫
        (unitSquareAmbientProjIso k).hom =
      AlgebraicGeometry.segreEmbedding k (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) := by
  rw [AlgebraicGeometry.segreEmbedding_def, unitSquareProjIsoSegreProduct,
    Iso.trans_inv, Iso.symm_inv, Category.assoc]
  congr 1
  have hhom :
      ((unitSquareToSegreGradedHom k).comp
        (polytopeEvalGradedHom k (unitHypercube 2) (unitHypercube_nonempty 2)
          (convex_unitHypercube 2)).toGradedRingHom).comp (unitSquareRenameGradedHom k) =
        AlgebraicGeometry.segreGradedHom k (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) := by
    apply GradedRingHom.ext; intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [AlgebraicGeometry.segreGradedHom_C]
      apply Subtype.ext
      change MvPolynomial.rename finTwoProdEquivSum.{u} (segreRingHom k 2
        (polytopeEvalHom k (unitHypercube 2) (unitHypercube_nonempty 2) (convex_unitHypercube 2)
          (MvPolynomial.rename uliftFinTwoProdEquivUnitSquare.{u} (MvPolynomial.C c)))) =
        MvPolynomial.C c
      rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      exact MvPolynomial.rename_C _ c
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p₁ q h₁ =>
      rcases q with ⟨⟨a⟩, ⟨b⟩⟩
      simp only [map_mul, h₁]
      congr 1; apply Subtype.ext
      change MvPolynomial.rename finTwoProdEquivSum.{u} (segreRingHom k 2
        (polytopeEvalHom k (unitHypercube 2) (unitHypercube_nonempty 2) (convex_unitHypercube 2)
          (MvPolynomial.rename uliftFinTwoProdEquivUnitSquare.{u}
            (MvPolynomial.X (ULift.up a, ULift.up b))))) =
        (AlgebraicGeometry.segreGradedHom k _ _ (MvPolynomial.X (ULift.up a, ULift.up b)) :
          MvPolynomial _ k)
      rw [MvPolynomial.rename_X, polytopeEvalHom_X, segreRingHom_coneMonomial,
        AlgebraicGeometry.segreGradedHom_X, MvPolynomial.SegreSubalgebra.coe_gen,
        MvPolynomial.segreGen_def, Fin.prod_univ_two, map_mul, map_mul, map_mul]
      fin_cases a <;> fin_cases b <;>
        simp [uliftFinTwoProdEquivUnitSquare, finTwoProdEquivSum, MvPolynomial.rename_X]
  have h1 : (AlgebraicGeometry.Proj.mapIso (segreToUnitSquareGradedHom k)
        (unitSquareToSegreGradedHom k) (unitSquareToSegreGradedHom_rightInverse k)
        (unitSquareToSegreGradedHom_leftInverse k)).inv =
      AlgebraicGeometry.Proj.map (unitSquareToSegreGradedHom k) _ :=
    AlgebraicGeometry.Proj.mapIso_inv _ _ _ _
  have h2 : (unitSquareAmbientProjIso k).hom =
      AlgebraicGeometry.Proj.map (unitSquareRenameGradedHom k) _ :=
    AlgebraicGeometry.Proj.mapIso_hom _ _ _ _
  rw [h1, h2, AlgebraicGeometry.segreSubalgebraToProj_def, toricProjEmbedding_def,
    ← AlgebraicGeometry.Proj.map_comp, ← AlgebraicGeometry.Proj.map_comp]
  exact AlgebraicGeometry.Proj.map_congr hhom _ _

/-- For $d = 2$, the set-theoretic image of the Segre embedding
`AlgebraicGeometry.segreEmbedding k (Fin 2) (Fin 2)` in $\mathbb{P}^3_k$ is cut out by the exact
quadric $x_{00} x_{11} - x_{01} x_{10}$ defining `unitSquareQuotientAlgEquiv k`. -/
theorem range_segreEmbedding_unitSquare_eq_zeroLocus (k : Type) [CommRing k] :
    Set.range (AlgebraicGeometry.segreEmbedding k (Fin 2) (Fin 2)) =
      (ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin 2 × Fin 2) k)
        ({(MvPolynomial.X ((0 : Fin 2), (0 : Fin 2)) : MvPolynomial (Fin 2 × Fin 2) k) *
            MvPolynomial.X (1, 1) -
          MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)} :
          Set (MvPolynomial (Fin 2 × Fin 2) k)) :
        Set (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2 × Fin 2) k))) :=
  AlgebraicGeometry.range_segreEmbedding_fin_two k

end UnitSquareSegre

end SegreCoordinateRing

/-! ### 2. Quadric Count $c_d$, Codimensions, Ideal Dimensions, and $d = 3$ Cubic Syzygies -/

section QuadricCountsAndSyzygies

/-- The number $c_d = \binom{2^d + 1}{2} - 3^d$ of linearly independent quadratic relations cutting
out the Segre image $\nu_d((\mathbb{P}^1)^d) \subset \mathbb{P}^{2^d - 1}$. -/
def cubeQuadricCount (d : ℕ) : ℕ :=
  (2 ^ d + 1).choose 2 - 3 ^ d

/-- Definitional unfolding of `cubeQuadricCount`. -/
theorem cubeQuadricCount_def (d : ℕ) :
    cubeQuadricCount d = (2 ^ d + 1).choose 2 - 3 ^ d := by rfl

/-- Explicit quadric count $c_0 = 0$. -/
theorem cubeQuadricCount_zero : cubeQuadricCount 0 = 0 := by rw [cubeQuadricCount_def]; decide

/-- Explicit quadric count $c_1 = 0$. -/
theorem cubeQuadricCount_one : cubeQuadricCount 1 = 0 := by rw [cubeQuadricCount_def]; decide

/-- Explicit quadric count $c_2 = 1$ (single Segre quadric in $\mathbb{P}^3$). -/
theorem cubeQuadricCount_two : cubeQuadricCount 2 = 1 := by rw [cubeQuadricCount_def]; decide

/-- Explicit quadric count $c_3 = 9$ (nine quadrics cutting out $(\mathbb{P}^1)^3 \subset
\mathbb{P}^7$). -/
theorem cubeQuadricCount_three : cubeQuadricCount 3 = 9 := by rw [cubeQuadricCount_def]; decide

/-- Explicit quadric count $c_4 = 55$ (fifty-five quadrics cutting out $(\mathbb{P}^1)^4 \subset
\mathbb{P}^{15}$). -/
theorem cubeQuadricCount_four : cubeQuadricCount 4 = 55 := by rw [cubeQuadricCount_def]; decide

private lemma two_mul_choose_two_pow_add_one (d : ℕ) :
    2 * (2 ^ d + 1).choose 2 = (2 ^ d + 1) * 2 ^ d := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have heven : Even ((2 ^ d + 1) * 2 ^ d) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨1, by norm_num⟩
    · exact (even_two.pow_of_ne_zero hd.ne').mul_left _
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)

/-- For every $d \in \mathbb{N}$, $3^d \le \binom{2^d + 1}{2}$. -/
theorem three_pow_le_choose_two_pow_add_one (d : ℕ) :
    3 ^ d ≤ (2 ^ d + 1).choose 2 := by
  have h : 2 * 3 ^ d ≤ (2 ^ d + 1) * 2 ^ d := by
    induction d with
    | zero => norm_num
    | succ n ih =>
      have hpow : 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.le_mul_self (2 ^ n)
      calc 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by ring
        _ ≤ 3 * ((2 ^ n + 1) * 2 ^ n) := Nat.mul_le_mul_left 3 ih
        _ ≤ (2 ^ (n + 1) + 1) * 2 ^ (n + 1) := by
            have : (2 ^ (n + 1) + 1) * 2 ^ (n + 1) = 4 * (2 ^ n * 2 ^ n) + 2 * 2 ^ n := by ring
            have : 3 * ((2 ^ n + 1) * 2 ^ n) = 3 * (2 ^ n * 2 ^ n) + 3 * 2 ^ n := by ring
            omega
  have h2 := two_mul_choose_two_pow_add_one d
  omega

/-- For $d \ge 2$, the quadric count $c_d = \binom{2^d + 1}{2} - 3^d$ is strictly positive. -/
theorem cubeQuadricCount_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cubeQuadricCount d := by
  rw [cubeQuadricCount_def]
  have h : ∀ m : ℕ, 2 * 3 ^ (2 + m) < (2 ^ (2 + m) + 1) * 2 ^ (2 + m) := by
    intro m; induction m with
    | zero => norm_num
    | succ n ih =>
      have hpow : 2 ^ (2 + n) ≤ 2 ^ (2 + n) * 2 ^ (2 + n) := Nat.le_mul_self _
      have hstep : 2 * 3 ^ (2 + (n + 1)) = 3 * (2 * 3 ^ (2 + n)) := by ring
      have hmul : 3 * (2 * 3 ^ (2 + n)) < 3 * ((2 ^ (2 + n) + 1) * 2 ^ (2 + n)) :=
        Nat.mul_lt_mul_of_pos_left ih (by decide)
      have h1 : 3 * ((2 ^ (2 + n) + 1) * 2 ^ (2 + n)) =
          3 * (2 ^ (2 + n) * 2 ^ (2 + n)) + 3 * 2 ^ (2 + n) := by ring
      have h2' : (2 ^ (2 + (n + 1)) + 1) * 2 ^ (2 + (n + 1)) =
          4 * (2 ^ (2 + n) * 2 ^ (2 + n)) + 2 * 2 ^ (2 + n) := by ring
      omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hlt := h m
  have h2 := two_mul_choose_two_pow_add_one (2 + m)
  omega

/-- Codimension $(2^d - 1) - d$ of the Segre embedding
$\nu_d : (\mathbb{P}^1)^d \hookrightarrow \mathbb{P}^{2^d - 1}$. -/
def cubeSegreCodim (d : ℕ) : ℕ :=
  (2 ^ d - 1) - d

/-- Definitional unfolding of `cubeSegreCodim`. -/
theorem cubeSegreCodim_def (d : ℕ) : cubeSegreCodim d = (2 ^ d - 1) - d := by rfl

/-- For $d = 2$, $(\mathbb{P}^1)^2 \hookrightarrow \mathbb{P}^3$ has codimension $1$. -/
theorem cubeSegreCodim_two : cubeSegreCodim 2 = 1 := by rw [cubeSegreCodim_def]; decide

/-- For $d = 3$, $(\mathbb{P}^1)^3 \hookrightarrow \mathbb{P}^7$ has codimension $4$. -/
theorem cubeSegreCodim_three : cubeSegreCodim 3 = 4 := by rw [cubeSegreCodim_def]; decide

/-- For $d = 4$, $(\mathbb{P}^1)^4 \hookrightarrow \mathbb{P}^{15}$ has codimension $11$. -/
theorem cubeSegreCodim_four : cubeSegreCodim 4 = 11 := by rw [cubeSegreCodim_def]; decide

private lemma coeff_mul_zero_eq (f g : PowerSeries ℝ) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  have ha : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
  rw [PowerSeries.coeff_mul, ha, Finset.sum_singleton]

private lemma coeff_mul_one_eq (f g : PowerSeries ℝ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  have ha : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [PowerSeries.coeff_mul, ha]; simp

private lemma coeff_mul_two_eq (f g : PowerSeries ℝ) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
        PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  have ha : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [PowerSeries.coeff_mul, ha]; simp [add_assoc]

private lemma coeff_zero_one_sub_X_pow (n : ℕ) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X : PowerSeries ℝ) ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coeff_mul_zero_eq, ih]; simp

private lemma coeff_one_one_sub_X_pow (n : ℕ) :
    PowerSeries.coeff 1 ((1 - PowerSeries.X : PowerSeries ℝ) ^ n) = -(n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coeff_mul_one_eq, coeff_zero_one_sub_X_pow, ih]; simp

private lemma coeff_two_one_sub_X_pow (n : ℕ) :
    PowerSeries.coeff 2 ((1 - PowerSeries.X : PowerSeries ℝ) ^ n) = (n.choose 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_mul_two_eq, coeff_zero_one_sub_X_pow, coeff_one_one_sub_X_pow, ih]
    have h2 : PowerSeries.coeff 2 (1 - PowerSeries.X : PowerSeries ℝ) = 0 := by
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]; simp
    have h1 : PowerSeries.coeff 1 (1 - PowerSeries.X : PowerSeries ℝ) = -1 := by simp
    have h0 : PowerSeries.coeff 0 (1 - PowerSeries.X : PowerSeries ℝ) = 1 := by simp
    rw [h2, h1, h0, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]; ring

/-- General degree-$\le 2$ expansion of $(1 - t)^{2^d} E_{C_d}(t) = 1 - c_d t^2 + O(t^3)$:
coefficients of $t^0$, $t^1$, and $t^2$ are $1$, $0$, and $-c_d$. -/
theorem coeff_one_sub_pow_two_pow_mul_ehrhartSeries_unitHypercube (d : ℕ) :
    PowerSeries.coeff 0
        ((1 - PowerSeries.X) ^ (2 ^ d) * LatticePolytope.ehrhartSeries (unitHypercube d)) = 1 ∧
      PowerSeries.coeff 1
        ((1 - PowerSeries.X) ^ (2 ^ d) * LatticePolytope.ehrhartSeries (unitHypercube d)) = 0 ∧
      PowerSeries.coeff 2
        ((1 - PowerSeries.X) ^ (2 ^ d) * LatticePolytope.ehrhartSeries (unitHypercube d)) =
        -(cubeQuadricCount d : ℝ) := by
  have he0 : PowerSeries.coeff 0 (LatticePolytope.ehrhartSeries (unitHypercube d)) = 1 := by
    simp [LatticePolytope.coeff_ehrhartSeries, ehrCount_unitHypercube]
  have he1 :
      PowerSeries.coeff 1 (LatticePolytope.ehrhartSeries (unitHypercube d)) = (2 ^ d : ℝ) := by
    simp [LatticePolytope.coeff_ehrhartSeries, ehrCount_unitHypercube]
  have he2 :
      PowerSeries.coeff 2 (LatticePolytope.ehrhartSeries (unitHypercube d)) = (3 ^ d : ℝ) := by
    simp [LatticePolytope.coeff_ehrhartSeries, ehrCount_unitHypercube]
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_mul_zero_eq, coeff_zero_one_sub_X_pow, he0, mul_one]
  · rw [coeff_mul_one_eq, coeff_zero_one_sub_X_pow, coeff_one_one_sub_X_pow, he0, he1]; simp
  · rw [coeff_mul_two_eq, coeff_zero_one_sub_X_pow, coeff_one_one_sub_X_pow,
      coeff_two_one_sub_X_pow, he0, he1, he2, cubeQuadricCount_def,
      Nat.cast_sub (three_pow_le_choose_two_pow_add_one d)]
    have hch : (2 : ℝ) * (((2 ^ d + 1).choose 2 : ℕ) : ℝ) = ((2 ^ d : ℝ) + 1) * (2 ^ d : ℝ) := by
      exact_mod_cast two_mul_choose_two_pow_add_one d
    have hch2 : (((2 ^ d + 1).choose 2 : ℕ) : ℝ) = (((2 ^ d).choose 2 : ℕ) : ℝ) + (2 ^ d : ℝ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
    push_cast; linarith

/-! #### Homogeneous ideal dimensions and $d = 3$ cubic syzygies -/

/-- Homogeneous piece $I_{C_d} \cap S_{C_d, r}$ of the hypercube quadric ideal in degree $r$. -/
noncomputable abbrev cubeQuadricIdealPiece (k : Type*) [CommRing k] (d r : ℕ) :
    Submodule k (FreePolytopeAlgebra k (unitHypercube d)) :=
  (cubeQuadricIdeal k d).restrictScalars k ⊓
    MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k r

private noncomputable def cubeEvalDegMap (k : Type*) [CommRing k] (d r : ℕ) :
    MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k r →ₗ[k]
      polytopeGrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) r :=
  ((polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
      (convex_unitHypercube d)).toLinearMap.domRestrict _).codRestrict
    (polytopeGrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) r)
    (fun f ↦ polytopeEvalHom_mem_polytopeGrading k (unitHypercube d) (unitHypercube_nonempty d)
      (convex_unitHypercube d) f.2)

private lemma isHomogeneous_prod_X {σ R ι : Type*} [CommSemiring R] (s : Finset ι) (g : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (g i) : MvPolynomial σ R)).IsHomogeneous s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one σ R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (MvPolynomial.isHomogeneous_X R (g a)).mul ih

private lemma cubeEvalDegMap_surjective (k : Type*) [CommRing k] (d r : ℕ) :
    Function.Surjective (cubeEvalDegMap k d r) := by
  intro y
  let b := polytopeGradingBasis k (unitHypercube d) (unitHypercube_nonempty d)
    (convex_unitHypercube d) r
  have hy : (b.repr y).sum (fun v c ↦ c • b v) = y := by
    simpa [Finsupp.linearCombination_apply] using b.linearCombination_repr y
  suffices hbasis : ∀ v : LatticePolytope.latticeSet (unitHypercube d) r,
      ∃ f : MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k r,
        cubeEvalDegMap k d r f = b v by
    choose f hf using hbasis
    refine ⟨(b.repr y).sum (fun v c ↦ c • f v), ?_⟩
    rw [Finsupp.sum, map_sum]; simp_rw [map_smul, hf]; exact hy
  rintro ⟨v, hv⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hv0 : v = 0 := Set.mem_singleton_iff.mp
      ((LatticePolytope.latticeSet_zero_of_nonempty (unitHypercube_nonempty d)) ▸ hv)
    subst hv0
    refine ⟨⟨1, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (MvPolynomial.isHomogeneous_one _ _)⟩, Subtype.ext ?_⟩
    change polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d) 1 =
      (b ⟨0, hv⟩ : PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d))
    rw [map_one, coe_polytopeGradingBasis_apply, coneMonomial_zero]
  · obtain ⟨w, hw, hsum⟩ :=
      (isNormalLatticePolytope_iff_forall_one_le.mp (isNormalLatticePolytope_unitHypercube d))
        hr v hv
    let p : FreePolytopeAlgebra k (unitHypercube d) := ∏ i : Fin r, MvPolynomial.X ⟨w i, hw i⟩
    have hp : p ∈ MvPolynomial.homogeneousSubmodule
        (LatticePolytope.latticeSet (unitHypercube d) 1) k r := by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa [p] using isHomogeneous_prod_X (R := k) (Finset.univ : Finset (Fin r))
        (fun i ↦ (⟨w i, hw i⟩ : LatticePolytope.latticeSet (unitHypercube d) 1))
    refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
    change polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d) p =
      (b ⟨v, hv⟩ : PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d)
        (convex_unitHypercube d))
    rw [coe_polytopeGradingBasis_apply, map_prod]
    simp_rw [polytopeEvalHom_X]
    rw [coneMonomial_prod_fin]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    congr 1; exact hsum.symm

private noncomputable def kerCubeEvalDegMapEquiv (k : Type*) [CommRing k] (d r : ℕ) :
    LinearMap.ker (cubeEvalDegMap k d r) ≃ₗ[k] cubeQuadricIdealPiece k d r :=
  let φ : LinearMap.ker (cubeEvalDegMap k d r) →ₗ[k] cubeQuadricIdealPiece k d r :=
    { toFun := fun x ↦ ⟨x.1.1, by
        refine ⟨?_, x.1.2⟩
        have hx : polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
            (convex_unitHypercube d) x.1.1 = 0 := congrArg Subtype.val x.2
        have hmem : x.1.1 ∈ RingHom.ker (polytopeEvalHom k (unitHypercube d)
            (unitHypercube_nonempty d) (convex_unitHypercube d)).toRingHom := hx
        rw [ker_polytopeEvalHom_unitHypercube k d] at hmem; exact hmem⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearEquiv.ofBijective φ
    ⟨fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : cubeQuadricIdealPiece k d r ↦ z.1) hxy)),
     fun y ↦ ⟨⟨⟨y.1, y.2.2⟩, Subtype.ext (by
       change polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d)
         (convex_unitHypercube d) y.1 = 0
       have hmem : y.1 ∈ RingHom.ker (polytopeEvalHom k (unitHypercube d)
           (unitHypercube_nonempty d) (convex_unitHypercube d)).toRingHom := by
         rw [ker_polytopeEvalHom_unitHypercube k d]; exact y.2.1
       exact hmem)⟩, Subtype.ext rfl⟩⟩

/-- Over any field $k$, the degree-$r$ homogeneous piece $I_{C_d} \cap S_{C_d, r}$ of the
hypercube quadric ideal has dimension $\binom{2^d + r - 1}{r} - (r + 1)^d$. -/
theorem finrank_cubeQuadricIdeal_inf_homogeneousSubmodule (k : Type*) [Field k] (d r : ℕ) :
    Module.finrank k (cubeQuadricIdealPiece k d r) = (2 ^ d + r - 1).choose r - (r + 1) ^ d := by
  let _ : Fintype (LatticePolytope.latticeSet (unitHypercube d) 1) :=
    Fintype.ofEquiv (Fin d → Fin 2) (latticeSetUnitHypercubeOneEquiv d).symm
  have hcard : Fintype.card (LatticePolytope.latticeSet (unitHypercube d) 1) = 2 ^ d := by
    rw [Fintype.card_congr (latticeSetUnitHypercubeOneEquiv d),
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hfinS : Module.finrank k
      (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k r) =
      (2 ^ d + r - 1).choose r := by
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, hcard, Nat.multichoose_eq]
  have hfinR : Module.finrank k
      (polytopeGrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) r) =
      (r + 1) ^ d := by
    rw [finrank_polytopeGrading k (unitHypercube_nonempty d) (convex_unitHypercube d)
      (isBounded_unitHypercube d) r, ehrCount_unitHypercube]
  have hrn := LinearMap.finrank_range_add_finrank_ker (cubeEvalDegMap k d r)
  have hrange : LinearMap.range (cubeEvalDegMap k d r) = ⊤ :=
    LinearMap.range_eq_top.mpr (cubeEvalDegMap_surjective k d r)
  rw [hrange, finrank_top, hfinS, hfinR] at hrn
  rw [← (kerCubeEvalDegMapEquiv k d r).finrank_eq]; omega

/-- Over any field $k$, the space of quadratic relations $I_{C_d} \cap S_{C_d, 2}$ has dimension
`cubeQuadricCount d`. -/
theorem finrank_cubeQuadricIdeal_deg_two (k : Type*) [Field k] (d : ℕ) :
    Module.finrank k (cubeQuadricIdealPiece k d 2) = cubeQuadricCount d := by
  rw [finrank_cubeQuadricIdeal_inf_homogeneousSubmodule, cubeQuadricCount_def]
  have h : 2 ^ d + 2 - 1 = 2 ^ d + 1 := Nat.add_sub_cancel (2 ^ d + 1) 1
  rw [h]

/-- For $d = 3$, the ideal $I_{C_3}$ has $9$ linearly independent quadric generators. -/
theorem finrank_cubeQuadricIdeal_deg_two_three (k : Type*) [Field k] :
    Module.finrank k (cubeQuadricIdealPiece k 3 2) = 9 := by
  rw [finrank_cubeQuadricIdeal_deg_two, cubeQuadricCount_three]

/-- For $d = 4$, the ideal $I_{C_4}$ has $55$ linearly independent quadric generators. -/
theorem finrank_cubeQuadricIdeal_deg_two_four (k : Type*) [Field k] :
    Module.finrank k (cubeQuadricIdealPiece k 4 2) = 55 := by
  rw [finrank_cubeQuadricIdeal_deg_two, cubeQuadricCount_four]

/-- For $d = 3$, the cubic homogeneous piece $I_{C_3} \cap S_{C_3, 3}$ has dimension $56$. -/
theorem finrank_cubeQuadricIdeal_deg_three_three (k : Type*) [Field k] :
    Module.finrank k (cubeQuadricIdealPiece k 3 3) = 56 := by
  rw [finrank_cubeQuadricIdeal_inf_homogeneousSubmodule]; decide

/-- Multiplication map $S_{C_d, 1} \otimes_k (I_{C_d} \cap S_{C_d, 2}) \to I_{C_d} \cap S_{C_d, 3}$
whose kernel is the space of linear (cubic) syzygies among the quadric relations of $I_{C_d}$. -/
noncomputable def cubeQuadricMulMap (k : Type*) [CommRing k] (d : ℕ) :
    (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k 1 ⊗[k]
        cubeQuadricIdealPiece k d 2) →ₗ[k]
      cubeQuadricIdealPiece k d 3 :=
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun g ↦ ⟨f.1 * g.1,
            ⟨Ideal.mul_mem_left (cubeQuadricIdeal k d) f.1 g.2.1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (((MvPolynomial.mem_homogeneousSubmodule _ _).mp f.2).mul
                  ((MvPolynomial.mem_homogeneousSubmodule _ _).mp g.2.2))⟩⟩
          map_add' := fun g₁ g₂ ↦ Subtype.ext (mul_add f.1 g₁.1 g₂.1)
          map_smul' := fun c g ↦ Subtype.ext (by simp) }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro g; apply Subtype.ext; exact add_mul f₁.1 f₂.1 g.1
      map_smul' := fun c f ↦ by
        apply LinearMap.ext; intro g; apply Subtype.ext; simp }

/-- Evaluation of `cubeQuadricMulMap` on pure tensors. -/
@[simp, grind =]
theorem cubeQuadricMulMap_tmul (k : Type*) [CommRing k] (d : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k 1)
    (g : cubeQuadricIdealPiece k d 2) :
    (cubeQuadricMulMap k d (f ⊗ₜ[k] g) : FreePolytopeAlgebra k (unitHypercube d)) = f.1 * g.1 := by
  rfl

private lemma homogeneousComponent_three_mul_deg_two {σ R : Type*} [CommRing R]
    (p q : MvPolynomial σ R) (hq : q.IsHomogeneous 2) :
    MvPolynomial.homogeneousComponent 3 (p * q) =
      MvPolynomial.homogeneousComponent 1 p * q := by
  classical
  ext e
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with he
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hsum : xy.1.degree + xy.2.degree = 3 := by
      have h1 : xy.1 + xy.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      rw [← map_add, h1, he]
    by_cases h2 : xy.2.degree = 2
    · have h1 : xy.1.degree = 1 := by omega
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
    · have hq0 : q.coeff xy.2 = 0 := hq.coeff_eq_zero h2
      simp [hq0]
  · symm
    exact ((MvPolynomial.homogeneousComponent_isHomogeneous 1 p).mul hq).coeff_eq_zero he

/-- Because $I_{C_d}$ is generated by quadratic binomials, the multiplication map
$S_{C_d, 1} \otimes_k (I_{C_d} \cap S_{C_d, 2}) \to I_{C_d} \cap S_{C_d, 3}$ is surjective for
every $d \in \mathbb{N}$. -/
theorem cubeQuadricMulMap_surjective (k : Type*) [CommRing k] (d : ℕ) :
    Function.Surjective (cubeQuadricMulMap k d) := by
  rintro ⟨h, hhI, hh3⟩
  let S : Set (FreePolytopeAlgebra k (unitHypercube d)) :=
    {f | ∃ v v' w w' : LatticePolytope.latticeSet (unitHypercube d) 1,
      v.1 + v'.1 = w.1 + w'.1 ∧
        f = MvPolynomial.X v * MvPolynomial.X v' - MvPolynomial.X w * MvPolynomial.X w'}
  have hS_mem : ∀ g ∈ S, g ∈ cubeQuadricIdealPiece k d 2 := by
    rintro g ⟨v, v', w, w', hsum, rfl⟩
    refine ⟨by rw [cubeQuadricIdeal_def]; exact Ideal.subset_span ⟨v, v', w, w', hsum, rfl⟩, ?_⟩
    change _ ∈ MvPolynomial.homogeneousSubmodule _ k 2
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact ((MvPolynomial.isHomogeneous_X k v).mul (MvPolynomial.isHomogeneous_X k v')).sub
      ((MvPolynomial.isHomogeneous_X k w).mul (MvPolynomial.isHomogeneous_X k w'))
  have hhS : h ∈ Submodule.span (FreePolytopeAlgebra k (unitHypercube d)) S := by
    rw [cubeQuadricIdeal_def] at hhI; exact hhI
  obtain ⟨c, hc_sub, hc_sum⟩ := Submodule.mem_span_set.mp hhS
  let t : MvPolynomial.homogeneousSubmodule
      (LatticePolytope.latticeSet (unitHypercube d) 1) k 1 ⊗[k]
      cubeQuadricIdealPiece k d 2 :=
    ∑ g ∈ c.support.attach,
      ⟨MvPolynomial.homogeneousComponent 1 (c g.1),
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.homogeneousComponent_isHomogeneous 1 (c g.1))⟩ ⊗ₜ[k]
        ⟨g.1, hS_mem g.1 (hc_sub g.2)⟩
  refine ⟨t, Subtype.ext ?_⟩
  rw [map_sum, Submodule.coe_sum]
  simp_rw [cubeQuadricMulMap_tmul]
  have h3 : h = MvPolynomial.homogeneousComponent 3 h :=
    (MvPolynomial.homogeneousComponent_eq_self
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hh3)).symm
  rw [h3, ← hc_sum, Finsupp.sum, map_sum,
    ← Finset.sum_attach c.support (fun g ↦ MvPolynomial.homogeneousComponent 3 (c g • g))]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hg2 : g.1.IsHomogeneous 2 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mp (hS_mem g.1 (hc_sub g.2)).2
  change MvPolynomial.homogeneousComponent 1 (c g.1) * g.1 =
    MvPolynomial.homogeneousComponent 3 (c g.1 * g.1)
  exact (homogeneousComponent_three_mul_deg_two (c g.1) g.1 hg2).symm

/-- For $d = 3$, the space of cubic syzygies (the kernel of the multiplication map
$S_{C_3, 1} \otimes_k (I_{C_3} \cap S_{C_3, 2}) \to I_{C_3} \cap S_{C_3, 3}$) has dimension $16$,
matching the $9 \times 16$ Gorenstein resolution of $R_{C_3}$. -/
theorem finrank_ker_cubeQuadricMulMap_three (k : Type*) [Field k] :
    Module.finrank k (LinearMap.ker (cubeQuadricMulMap k 3)) = 16 := by
  let _ : Fintype (LatticePolytope.latticeSet (unitHypercube 3) 1) :=
    Fintype.ofEquiv (Fin 3 → Fin 2) (latticeSetUnitHypercubeOneEquiv 3).symm
  have hcard : Fintype.card (LatticePolytope.latticeSet (unitHypercube 3) 1) = 8 := by
    rw [Fintype.card_congr (latticeSetUnitHypercubeOneEquiv 3),
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  have hfin1 : Module.finrank k
      (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube 3) 1) k 1) =
      8 := by
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, hcard, Nat.multichoose_eq]; decide
  have hfin2 : Module.finrank k (cubeQuadricIdealPiece k 3 2) = 9 :=
    finrank_cubeQuadricIdeal_deg_two_three k
  have hfin3 : Module.finrank k (cubeQuadricIdealPiece k 3 3) = 56 :=
    finrank_cubeQuadricIdeal_deg_three_three k
  have hfinTen : Module.finrank k
      (MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube 3) 1) k 1 ⊗[k]
        cubeQuadricIdealPiece k 3 2) = 72 := by
    rw [Module.finrank_tensorProduct, hfin1, hfin2]
  have hrn := LinearMap.finrank_range_add_finrank_ker (K := k) (cubeQuadricMulMap k 3)
  have hrange : LinearMap.range (cubeQuadricMulMap k 3) = ⊤ :=
    LinearMap.range_eq_top.mpr (cubeQuadricMulMap_surjective k 3)
  rw [hrange, finrank_top, hfinTen, hfin3] at hrn
  omega

end QuadricCountsAndSyzygies

/-! ### 3. Symmetric Linear Forms $y_0, \dots, y_d$ and Segre Vanishing-Locus Emptiness -/

section SymmetricLinearForms

/-- Finite set of all $2^d$ degree-$1$ lattice points of `unitHypercube d`. -/
def unitHypercubeOneFinset (d : ℕ) : Finset (LatticePolytope.latticeSet (unitHypercube d) 1) :=
  Finset.univ.map (latticeSetUnitHypercubeOneEquiv d).symm.toEmbedding

/-- Every degree-$1$ lattice point of `unitHypercube d` belongs to `unitHypercubeOneFinset d`. -/
@[simp]
theorem mem_unitHypercubeOneFinset {d : ℕ}
    (v : LatticePolytope.latticeSet (unitHypercube d) 1) :
    v ∈ unitHypercubeOneFinset d := by
  simp only [unitHypercubeOneFinset, Finset.mem_map, Finset.mem_univ,
    Equiv.toEmbedding_apply, true_and]
  exact ⟨latticeSetUnitHypercubeOneEquiv d v,
    (latticeSetUnitHypercubeOneEquiv d).symm_apply_apply v⟩

/-- `unitHypercubeOneFinset d` coincides with `Finset.univ` for any `Fintype` instance. -/
theorem unitHypercubeOneFinset_eq_univ (d : ℕ)
    [Fintype (LatticePolytope.latticeSet (unitHypercube d) 1)] :
    unitHypercubeOneFinset d = Finset.univ := by ext v; simp

/-- The $m$-th symmetric linear form
$$y_m = \sum_{\substack{v \in C_d \cap \mathbb{Z}^d \\ v \cdot (1, \dots, 1) = m}} x_{v, 1} \in
S_{C_d}$$
for $0 \le m \le d$. -/
noncomputable def symmCubeForm (k : Type*) [CommRing k] (d : ℕ) (m : Fin (d + 1)) :
    FreePolytopeAlgebra k (unitHypercube d) :=
  ∑ v ∈ (unitHypercubeOneFinset d).filter
      (fun v : LatticePolytope.latticeSet (unitHypercube d) 1 ↦
        intDot v.1 (onesWeight d) = (m : ℤ)),
    MvPolynomial.X v

/-- Definitional unfolding of `symmCubeForm`. -/
theorem symmCubeForm_def (k : Type*) [CommRing k] (d : ℕ) (m : Fin (d + 1)) :
    symmCubeForm k d m =
      ∑ v ∈ (unitHypercubeOneFinset d).filter
          (fun v : LatticePolytope.latticeSet (unitHypercube d) 1 ↦
            intDot v.1 (onesWeight d) = (m : ℤ)),
        MvPolynomial.X v := by rfl

/-- Expression of `symmCubeForm` as a sum over `Finset.univ.filter` for any `Fintype` instance. -/
theorem symmCubeForm_eq_sum_univ (k : Type*) [CommRing k] (d : ℕ) (m : Fin (d + 1))
    [Fintype (LatticePolytope.latticeSet (unitHypercube d) 1)] :
    symmCubeForm k d m =
      ∑ v ∈ Finset.univ.filter
          (fun v : LatticePolytope.latticeSet (unitHypercube d) 1 ↦
            intDot v.1 (onesWeight d) = (m : ℤ)),
        MvPolynomial.X v := by rw [symmCubeForm_def, unitHypercubeOneFinset_eq_univ]

/-- Each symmetric linear form lies in the degree-$1$ homogeneous submodule of $S_{C_d}$. -/
theorem symmCubeForm_mem_homogeneousSubmodule (k : Type*) [CommRing k] (d : ℕ) (m : Fin (d + 1)) :
    symmCubeForm k d m ∈
      MvPolynomial.homogeneousSubmodule (LatticePolytope.latticeSet (unitHypercube d) 1) k 1 := by
  rw [symmCubeForm_def]
  exact Submodule.sum_mem _ fun v _ ↦
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k v)

/-- Each symmetric linear form `symmCubeForm k d m` is homogeneous of degree $1$. -/
theorem symmCubeForm_isHomogeneous (k : Type*) [CommRing k] (d : ℕ) (m : Fin (d + 1)) :
    (symmCubeForm k d m).IsHomogeneous 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mp (symmCubeForm_mem_homogeneousSubmodule k d m)

/-- The image $[y_m] \in R_{C_d}$ of the $m$-th symmetric linear form under `polytopeEvalHom`. -/
noncomputable def symmCubeImage (k : Type*) [CommRing k] (d : ℕ) (m : Fin (d + 1)) :
    PolytopeRing k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) :=
  polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
    (symmCubeForm k d m)

/-- Definitional unfolding of `symmCubeImage`. -/
theorem symmCubeImage_def (k : Type*) [CommRing k] (d : ℕ) (m : Fin (d + 1)) :
    symmCubeImage k d m =
      polytopeEvalHom k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
        (symmCubeForm k d m) := by rfl

/-- Each $[y_m] \in R_{C_d}$ is bihomogeneous of bidegree $(1, m)$ for the symmetric bigrading
`onesWeight d`. -/
theorem symmCubeImage_mem_polytopeBigrading (k : Type*) [CommRing k] (d : ℕ) (m : Fin (d + 1)) :
    symmCubeImage k d m ∈
      polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d)
        (onesWeight d) (1, (m : ℤ)) := by
  rw [symmCubeImage_def, symmCubeForm_def, map_sum]
  refine Submodule.sum_mem _ fun v hv ↦ ?_
  have hdot : intDot v.1 (onesWeight d) = (m : ℤ) := (Finset.mem_filter.mp hv).2
  rw [polytopeEvalHom_X, ← hdot]
  exact coneMonomial_mem_polytopeBigrading k (unitHypercube d) (unitHypercube_nonempty d)
    (convex_unitHypercube d) (onesWeight d) 1 v.1 v.2

/-- Each $[y_m] \in R_{C_d}$ is homogeneous of degree $1$ for the standard dilation grading. -/
theorem symmCubeImage_mem_polytopeGrading (k : Type*) [CommRing k] (d : ℕ) (m : Fin (d + 1)) :
    symmCubeImage k d m ∈
      polytopeGrading k (unitHypercube d) (unitHypercube_nonempty d) (convex_unitHypercube d) 1 :=
  polytopeEvalHom_mem_polytopeGrading k (unitHypercube d) (unitHypercube_nonempty d)
    (convex_unitHypercube d) (symmCubeForm_mem_homogeneousSubmodule k d m)

/-- The affine Segre image of $([a_1 : b_1], \dots, [a_d : b_d]) \in (\mathbb{P}^1)^d$ in
$\mathbb{A}^{2^d}$, assigning to each vertex $v \in \{0, 1\}^d$ the product
$\prod_{i = 1}^d (\text{if } v_i = 0 \text{ then } a_i \text{ else } b_i)$. -/
def segrePt {k : Type*} [CommRing k] {d : ℕ} (a b : Fin d → k) :
    LatticePolytope.latticeSet (unitHypercube d) 1 → k :=
  fun v ↦ ∏ i : Fin d, if v.1 i = 0 then a i else b i

/-- Definitional unfolding of `segrePt`. -/
theorem segrePt_def {k : Type*} [CommRing k] {d : ℕ} (a b : Fin d → k) :
    segrePt a b = fun v ↦ ∏ i : Fin d, if v.1 i = 0 then a i else b i := by rfl

/-- Pointwise evaluation of `segrePt`. -/
@[simp, grind =]
theorem segrePt_apply {k : Type*} [CommRing k] {d : ℕ} (a b : Fin d → k)
    (v : LatticePolytope.latticeSet (unitHypercube d) 1) :
    segrePt a b v = ∏ i : Fin d, if v.1 i = 0 then a i else b i := by rfl

/-- Every element of `cubeQuadricIdeal k d` vanishes at `segrePt a b`, showing that `segrePt a b`
lies on the Segre image $\mathrm{im}\,\nu_{C_d}$. -/
theorem eval_segrePt_mem_cubeQuadricIdeal {k : Type*} [CommRing k] {d : ℕ} (a b : Fin d → k)
    {f : FreePolytopeAlgebra k (unitHypercube d)} (hf : f ∈ cubeQuadricIdeal k d) :
    MvPolynomial.eval (segrePt a b) f = 0 := by
  have hker : cubeQuadricIdeal k d ≤ RingHom.ker (MvPolynomial.eval (segrePt a b)) := by
    rw [cubeQuadricIdeal_def, Ideal.span_le]
    rintro g ⟨v, v', w, w', hsum, rfl⟩
    change MvPolynomial.eval (segrePt a b)
        (MvPolynomial.X v * MvPolynomial.X v' - MvPolynomial.X w * MvPolynomial.X w') = 0
    simp only [map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero, segrePt_apply,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hv := (Set.ext_iff.mp (latticeSet_unitHypercube_one d) v.1).mp v.2 i
    have hv' := (Set.ext_iff.mp (latticeSet_unitHypercube_one d) v'.1).mp v'.2 i
    have hw := (Set.ext_iff.mp (latticeSet_unitHypercube_one d) w.1).mp w.2 i
    have hw' := (Set.ext_iff.mp (latticeSet_unitHypercube_one d) w'.1).mp w'.2 i
    have hi : v.1 i + v'.1 i = w.1 i + w'.1 i := congrFun hsum i
    rcases hv with h | h <;> rcases hv' with h' | h' <;>
      rcases hw with k | k <;> rcases hw' with k' | k'
    all_goals simp only [h, h', k, k', ↓reduceIte, one_ne_zero] at hi ⊢
    all_goals first | exact mul_comm _ _ | omega
  exact hker hf

private def finsetEquivUnitHypercubeOne (d : ℕ) :
    Finset (Fin d) ≃ LatticePolytope.latticeSet (unitHypercube d) 1 where
  toFun s := ⟨fun i ↦ if i ∈ s then 1 else 0, by
    rw [latticeSet_unitHypercube_one]; intro i; dsimp only; split_ifs <;> simp⟩
  invFun v := Finset.univ.filter fun i : Fin d ↦ v.1 i = 1
  left_inv s := by ext i; simp
  right_inv v := by
    apply Subtype.ext; funext i
    have hi := (Set.ext_iff.mp (latticeSet_unitHypercube_one d) v.1).mp v.2 i
    rcases hi with h | h <;> simp [h]

/-- Generating-polynomial identity for the evaluations of $y_0, \dots, y_d$ at a Segre point:
$$\sum_{m = 0}^d y_m(\mathrm{segrePt}\, a\, b) X^m = \prod_{i = 1}^d (a_i + b_i X).$$ -/
theorem sum_C_eval_symmCubeForm_segrePt_mul_X_pow {k : Type*} [CommRing k] {d : ℕ}
    (a b : Fin d → k) :
    ∑ m : Fin (d + 1),
        Polynomial.C (MvPolynomial.eval (segrePt a b) (symmCubeForm k d m)) *
          Polynomial.X ^ (m : ℕ) =
      ∏ i : Fin d, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) := by
  have hrhs :
      ∏ i : Fin d, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) =
        ∑ s : Finset (Fin d),
          Polynomial.C (segrePt a b (finsetEquivUnitHypercubeOne d s)) *
            Polynomial.X ^ s.card := by
    have hcomm :
        (∏ i : Fin d, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) =
          ∏ i : Fin d, (Polynomial.C (b i) * Polynomial.X + Polynomial.C (a i)) :=
      Finset.prod_congr rfl fun i _ ↦ add_comm _ _
    rw [hcomm, Fintype.prod_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : ∏ i ∈ sᶜ, Polynomial.C (a i) = Polynomial.C (∏ i ∈ sᶜ, a i) := (map_prod _ _ _).symm
    have h2 : ∏ i ∈ s, (Polynomial.C (b i) * Polynomial.X) =
        Polynomial.C (∏ i ∈ s, b i) * Polynomial.X ^ s.card := by
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
    have h3 : segrePt a b (finsetEquivUnitHypercubeOne d s) =
        (∏ i ∈ s, b i) * (∏ i ∈ sᶜ, a i) := by
      rw [segrePt_apply, ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin d))
        (fun i ↦ i ∈ s)]
      congr 1
      · have hs : Finset.univ.filter (fun i : Fin d ↦ i ∈ s) = s := by ext i; simp
        rw [hs]; exact Finset.prod_congr rfl fun i hi ↦ by simp [finsetEquivUnitHypercubeOne, hi]
      · have hsc : Finset.univ.filter (fun i : Fin d ↦ i ∉ s) = sᶜ := by ext i; simp
        rw [hsc]
        exact Finset.prod_congr rfl fun i hi ↦ by
          have hni : i ∉ s := Finset.mem_compl.mp hi
          simp [finsetEquivUnitHypercubeOne, hni]
    rw [h1, h2, h3, map_mul]; ring
  rw [hrhs]
  have hcard : ∀ s : Finset (Fin d),
      intDot (finsetEquivUnitHypercubeOne d s).1 (onesWeight d) = (s.card : ℤ) := fun s ↦ by
    rw [intDot_onesWeight]; simp [finsetEquivUnitHypercubeOne]
  have hsum :
      ∑ s : Finset (Fin d),
          Polynomial.C (segrePt a b (finsetEquivUnitHypercubeOne d s)) * Polynomial.X ^ s.card =
        ∑ m : Fin (d + 1),
          ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin d) ↦ s.card = (m : ℕ)),
            Polynomial.C (segrePt a b (finsetEquivUnitHypercubeOne d s)) *
              Polynomial.X ^ (m : ℕ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset (Fin d) ↦
        (⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin d))⟩ : Fin (d + 1)))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfilt : Finset.univ.filter (fun s : Finset (Fin d) ↦
        (⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin d))⟩ : Fin (d + 1)) =
          m) =
        Finset.univ.filter (fun s : Finset (Fin d) ↦ s.card = (m : ℕ)) := by
      ext s; simp [Fin.ext_iff]
    rw [hfilt]; exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
  rw [hsum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum, symmCubeForm_def, map_sum]
  congr 2
  refine Finset.sum_bij (fun v _ ↦ (finsetEquivUnitHypercubeOne d).symm v) ?_ ?_ ?_ ?_
  · intro v hv; rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcv := hcard ((finsetEquivUnitHypercubeOne d).symm v)
    rw [(finsetEquivUnitHypercubeOne d).apply_symm_apply v, hv.2] at hcv
    exact Int.ofNat.inj hcv.symm
  · intro v₁ _ v₂ _ h; exact (finsetEquivUnitHypercubeOne d).symm.injective h
  · intro s hs; rw [Finset.mem_filter] at hs
    refine ⟨finsetEquivUnitHypercubeOne d s, ?_, (finsetEquivUnitHypercubeOne d).symm_apply_apply s⟩
    rw [Finset.mem_filter]; exact ⟨mem_unitHypercubeOneFinset _, by rw [hcard, hs.2]⟩
  · intro v _; simp

/-- Over any commutative integral domain $k$, the $d + 1$ symmetric linear forms $y_0, \dots, y_d$
cannot all vanish at the Segre image of a projective point
$([a_1 : b_1], \dots, [a_d : b_d]) \in (\mathbb{P}^1)^d$. -/
theorem not_forall_eval_symmCubeForm_segrePt_eq_zero {k : Type*} [CommRing k] [IsDomain k]
    {d : ℕ} {a b : Fin d → k} (h : ∀ i : Fin d, a i ≠ 0 ∨ b i ≠ 0) :
    ¬ ∀ m : Fin (d + 1), MvPolynomial.eval (segrePt a b) (symmCubeForm k d m) = 0 := by
  intro hall
  have hprod :
      (∏ i : Fin d, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) = 0 := by
    rw [← sum_C_eval_symmCubeForm_segrePt_mul_X_pow]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [hall m, map_zero, zero_mul]
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  have ha : a i = 0 := by simpa using congrArg (fun p : Polynomial k ↦ p.coeff 0) hi
  have hb : b i = 0 := by simpa using congrArg (fun p : Polynomial k ↦ p.coeff 1) hi
  exact (h i).elim (fun hne ↦ hne ha) (fun hne ↦ hne hb)

/-- Set-theoretic formulation of projective vanishing-locus emptiness on $(\mathbb{P}^1)^d$:
the locus of projective coordinates $([a_1 : b_1], \dots, [a_d : b_d]) \in (\mathbb{P}^1)^d$
whose Segre image lies on $V_+(y_0, \dots, y_d)$ is empty. -/
theorem segre_vanishingLocus_symmCubeForm_empty (k : Type*) [CommRing k] [IsDomain k] (d : ℕ) :
    {p : (Fin d → k) × (Fin d → k) |
      (∀ i : Fin d, p.1 i ≠ 0 ∨ p.2 i ≠ 0) ∧
        ∀ m : Fin (d + 1), MvPolynomial.eval (segrePt p.1 p.2) (symmCubeForm k d m) = 0} = ∅ := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun h ↦ not_forall_eval_symmCubeForm_segrePt_eq_zero h

end SymmetricLinearForms

end Papers.arxiv_2206_15029
