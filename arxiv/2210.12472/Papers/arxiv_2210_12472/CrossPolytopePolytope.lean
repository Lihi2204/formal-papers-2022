module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Optimal Antipodal
   Configuration of $2d$ Points on a Sphere in $\mathbb R^d$ for Covering", arXiv:2210.12472,
   https://arxiv.org/abs/2210.12472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12472.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Antipodal Cross-Polytopes, Facet Decomposition, and Radial Sphere Partition

Geometric and measure-theoretic structure of antipodal $2d$-point configurations on $S^{d-1}$ in
general position, together with the covering value and facet geometry of regular cross-polytopes,
for Sergiy Borodachov's paper *Optimal Antipodal Configuration of $2d$ Points on a Sphere in
$\mathbb R^d$ for Covering* (`arXiv:2210.12472v1`).

## Main declarations

* `Papers.«arxiv-2210.12472».exists_basis_of_isAntipodal_inGeneralPosition`,
  `Papers.«arxiv-2210.12472».injective_of_isAntipodal_inGeneralPosition`: basis extraction and
  distinctness of antipodal $2d$-point configurations in general position.
* `Papers.«arxiv-2210.12472».dotCovering_stdCrossPolytope`,
  `Papers.«arxiv-2210.12472».injective_of_isRegularCrossPolytope`,
  `Papers.«arxiv-2210.12472».dotCovering_of_isRegularCrossPolytope`: inner-product covering value
  $1 / \sqrt{d}$ and distinctness for regular cross-polytopes.
* `Papers.«arxiv-2210.12472».finPredSuccEquiv`, `Papers.«arxiv-2210.12472».antipodalFacetSimplex`,
  `Papers.«arxiv-2210.12472».lemma_q_facets_with_normals`,
  `Papers.«arxiv-2210.12472».lemma_q_antipodal_facets`: facet decomposition of the antipodal
  polytope $D(\omega_{2d})$, supporting hyperplanes, measure-zero overlaps, and radial partition
  of $S^{d-1}$.
* `Papers.«arxiv-2210.12472».toSphere_radialProjImage_stdCrossPolytope_facet`,
  `Papers.«arxiv-2210.12472».isRegularSimplex_stdCrossPolytope_facet`,
  `Papers.«arxiv-2210.12472».exists_unitNormal_stdCrossPolytope_facet`,
  `Papers.«arxiv-2210.12472».inner_eq_zero_of_isRegularSimplex_height_inv_sqrt`,
  `Papers.«arxiv-2210.12472».isRegularCrossPolytope_of_regular_facet_height_inv_sqrt`:
  standard cross-polytope facet volume $2^{-d} \mathrm{Vol}_{d-1}(S^{d-1})$, regularity, and
  orthogonality criterion for the equality case.

## Source correspondence

* Section 2 distinctness observation (`main.tex:111`):
  `exists_basis_of_isAntipodal_inGeneralPosition`, `injective_of_isAntipodal_inGeneralPosition`.
* Lemma `\ref{q}` (`main.tex:223-239`): `antipodalFacetSimplex`, `lemma_q_facets_with_normals`,
  `lemma_q_antipodal_facets`.
* Section 4 covering computation for regular cross-polytopes (`main.tex:268`):
  `dotCovering_stdCrossPolytope`, `injective_of_isRegularCrossPolytope`,
  `dotCovering_of_isRegularCrossPolytope`.
* Section 4 standard facet volume and orthogonality characterization (`main.tex:276-281`):
  `toSphere_radialProjImage_stdCrossPolytope_facet`, `isRegularSimplex_stdCrossPolytope_facet`,
  `exists_unitNormal_stdCrossPolytope_facet`,
  `inner_eq_zero_of_isRegularSimplex_height_inv_sqrt`,
  `isRegularCrossPolytope_of_regular_facet_height_inv_sqrt`.
-/

public section

namespace Papers.arxiv_2210_12472

open scoped InnerProductSpace MeasureTheory ENNReal Pointwise
open Metric Set Filter Topology MeasureTheory

section DistinctnessAndBasis

private theorem card_union_neg_of_linearIndependent {d : ℕ} {y : Fin d → Euc d}
    (hy : LinearIndependent ℝ y) :
    (Finset.univ.image y ∪ Finset.univ.image (fun i ↦ -y i)).card = 2 * d := by
  classical
  have hdisj : Disjoint (Finset.univ.image y) (Finset.univ.image (fun i ↦ -y i)) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨j, _, hj⟩
    by_cases hij : i = j
    · subst hij
      have hzero : (2 : ℝ) • y i = 0 := by
        rw [two_smul]
        conv_lhs => arg 1; rw [← hj]
        exact neg_add_cancel (y i)
      exact hy.ne_zero i ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
    · have hsum : ∑ k : Fin d, (if k = i then (1 : ℝ) else if k = j then 1 else 0) • y k = 0 := by
        have h1 : ∀ k : Fin d,
            (if k = i then (1 : ℝ) else if k = j then 1 else 0) • y k =
              (if k = i then y i else 0) + (if k = j then y j else 0) := by
          intro k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← hj, neg_add_cancel]
      have hcoeff := (Fintype.linearIndependent_iff.mp hy) _ hsum i
      simp at hcoeff
  have hneg_inj : Function.Injective (fun i : Fin d ↦ -y i) := neg_injective.comp hy.injective
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hy.injective,
    Finset.card_image_of_injective _ hneg_inj]
  simp [two_mul]

private theorem range_eq_union_neg_of_antipodal_subset {d : ℕ} {ω : Fin (2 * d) → UnitSphere d}
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) (hant : IsAntipodal ω)
    (hsub : ∀ i : Fin d, y i ∈ Set.range fun k ↦ (ω k : Euc d)) :
    (Set.range fun k ↦ (ω k : Euc d)) = Set.range y ∪ Set.range (fun i ↦ -y i) := by
  classical
  have hneg : ∀ i : Fin d, -y i ∈ Set.range fun k ↦ (ω k : Euc d) := by
    intro i
    rcases hsub i with ⟨k, hk⟩
    obtain ⟨j, hj⟩ := (isAntipodal_iff ω).mp hant k
    exact ⟨j, by dsimp at hk ⊢; rw [hj, hk]⟩
  have hsub_fin : Finset.univ.image y ∪ Finset.univ.image (fun i ↦ -y i) ⊆
      Finset.univ.image (fun k : Fin (2 * d) ↦ (ω k : Euc d)) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      rcases hsub i with ⟨k, hk⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      rcases hneg i with ⟨k, hk⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
  have hcard_le : (Finset.univ.image (fun k : Fin (2 * d) ↦ (ω k : Euc d))).card ≤
      (Finset.univ.image y ∪ Finset.univ.image (fun i ↦ -y i)).card := by
    rw [card_union_neg_of_linearIndependent hy]
    exact Finset.card_image_le.trans (by simp)
  have heq := Finset.eq_of_subset_of_card_le hsub_fin hcard_le
  ext v
  have hmem : v ∈ Finset.univ.image (fun k : Fin (2 * d) ↦ (ω k : Euc d)) ↔
      v ∈ Finset.univ.image y ∪ Finset.univ.image (fun i ↦ -y i) := by rw [heq]
  simpa [Finset.mem_image, Finset.mem_union, Set.mem_range, Set.mem_union] using hmem

private theorem injective_of_range_eq_union_neg {d : ℕ} {ω : Fin (2 * d) → UnitSphere d}
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y)
    (hrange : (Set.range fun i ↦ (ω i : Euc d)) = Set.range y ∪ Set.range (fun i ↦ -y i)) :
    Function.Injective ω := by
  classical
  have hfin : Finset.univ.image (fun i : Fin (2 * d) ↦ (ω i : Euc d)) =
      Finset.univ.image y ∪ Finset.univ.image (fun i ↦ -y i) := by
    ext v
    have hmem : v ∈ Set.range (fun i : Fin (2 * d) ↦ (ω i : Euc d)) ↔
        v ∈ Set.range y ∪ Set.range (fun i ↦ -y i) := by rw [hrange]
    simpa [Finset.mem_image, Finset.mem_union, Set.mem_range, Set.mem_union] using hmem
  have hcard : (Finset.univ.image (fun i : Fin (2 * d) ↦ (ω i : Euc d))).card =
      (Finset.univ : Finset (Fin (2 * d))).card := by
    rw [hfin, card_union_neg_of_linearIndependent hy]; simp
  have hinjOn := Finset.card_image_iff.mp hcard
  intro i j hij
  exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) (congrArg Subtype.val hij)

/-- An antipodal $2d$-point configuration on $S^{d-1}$ in general position consists of $\pm y_i$
for a basis $\{y_1, \dots, y_d\}$ of $\mathbb{R}^d$. -/
theorem exists_basis_of_isAntipodal_inGeneralPosition {d : ℕ} (_hd : 2 ≤ d)
    {ω : Fin (2 * d) → UnitSphere d} (hant : IsAntipodal ω)
    (hgp : InGeneralPosition (Set.range fun i ↦ (ω i : Euc d))) :
    ∃ y : Fin d → Euc d,
      LinearIndependent ℝ y ∧
      (Set.range fun i ↦ (ω i : Euc d)) = Set.range y ∪ Set.range (fun i ↦ -y i) := by
  classical
  set S : Set (Euc d) := Set.range fun i ↦ (ω i : Euc d)
  have hspan : Submodule.span ℝ S = ⊤ := by
    by_contra hne
    have haff : (Submodule.span ℝ S).toAffineSubspace ≠ ⊤ := fun htop ↦ hne <| by
      ext x
      have hx : x ∈ (Submodule.span ℝ S).toAffineSubspace := htop.symm ▸ trivial
      simpa using hx
    exact ((inGeneralPosition_iff _).mp hgp) _ haff Submodule.subset_span
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ S
  rw [hspan] at ht_span
  let b : Module.Basis t ℝ (Euc d) :=
    Module.Basis.mk ht_li (by simpa [Subtype.range_coe_subtype] using ht_span.ge)
  have : Finite t := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ (Euc d))
  have : Fintype t := Fintype.ofFinite t
  have hcard_t : Fintype.card t = d := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    omega
  let e : Fin d ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
  let y : Fin d → Euc d := fun i ↦ (e i : Euc d)
  have hy_li : LinearIndependent ℝ y := ht_li.comp e e.injective
  exact ⟨y, hy_li, range_eq_union_neg_of_antipodal_subset hy_li hant fun i ↦ ht_sub (e i).2⟩

/-- An antipodal $2d$-point configuration on $S^{d-1}$ in general position has pairwise distinct
points. -/
theorem injective_of_isAntipodal_inGeneralPosition {d : ℕ} (hd : 2 ≤ d)
    {ω : Fin (2 * d) → UnitSphere d} (hant : IsAntipodal ω)
    (hgp : InGeneralPosition (Set.range fun i ↦ (ω i : Euc d))) :
    Function.Injective ω := by
  obtain ⟨y, hy_li, hrange⟩ := exists_basis_of_isAntipodal_inGeneralPosition hd hant hgp
  exact injective_of_range_eq_union_neg hy_li hrange

end DistinctnessAndBasis

section RegularCrossPolytopeDotCovering

/-- Any $2d$-point configuration whose range is a regular cross-polytope has pairwise distinct
points. -/
theorem injective_of_isRegularCrossPolytope {d : ℕ} {ω : Fin (2 * d) → UnitSphere d}
    (hrcp : IsRegularCrossPolytope (Set.range fun i ↦ (ω i : Euc d))) :
    Function.Injective ω := by
  rcases (isRegularCrossPolytope_iff _).mp hrcp with ⟨b, hb⟩
  exact injective_of_range_eq_union_neg b.toBasis.linearIndependent hb

private theorem range_stdCrossPolytope (d : ℕ) :
    (Set.range fun i ↦ (stdCrossPolytope d i : Euc d)) =
      Set.range (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)) ∪
      Set.range (fun j : Fin d ↦ -EuclideanSpace.single j (1 : ℝ)) := by
  ext v
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨m, rfl⟩
    cases hs : (finSumFinEquiv (m := d) (n := d)).symm (m.cast (by omega)) with
    | inl j =>
        left
        refine ⟨j, ?_⟩
        have hm : m = ((finSumFinEquiv (m := d) (n := d)) (Sum.inl j)).cast (by omega) := by
          ext; simpa using congrArg Fin.val (congrArg (finSumFinEquiv (m := d) (n := d)) hs)
        rw [hm, stdCrossPolytope_inl]
    | inr j =>
        right
        refine ⟨j, ?_⟩
        have hm : m = ((finSumFinEquiv (m := d) (n := d)) (Sum.inr j)).cast (by omega) := by
          ext; simpa using congrArg Fin.val (congrArg (finSumFinEquiv (m := d) (n := d)) hs)
        rw [hm, stdCrossPolytope_inr]
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, stdCrossPolytope_inl j⟩
    · exact ⟨_, stdCrossPolytope_inr j⟩

private theorem dotCovering_eq_of_range_eq {d N : ℕ} (hN : 1 ≤ N)
    {ω₁ ω₂ : Fin N → UnitSphere d}
    (h : (Set.range fun i ↦ (ω₁ i : Euc d)) = Set.range fun i ↦ (ω₂ i : Euc d)) :
    dotCovering ω₁ = dotCovering ω₂ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hsup : ∀ x : UnitSphere d,
      (⨆ i : Fin N, ⟪(x : Euc d), (ω₁ i : Euc d)⟫_ℝ) =
        ⨆ i : Fin N, ⟪(x : Euc d), (ω₂ i : Euc d)⟫_ℝ := fun x ↦ by
    apply le_antisymm
    · refine ciSup_le fun i ↦ ?_
      rcases (h ▸ ⟨i, rfl⟩ : (ω₁ i : Euc d) ∈ Set.range fun j ↦ (ω₂ j : Euc d)) with ⟨j, hj⟩
      exact hj ▸ le_ciSup (f := fun k ↦ ⟪(x : Euc d), (ω₂ k : Euc d)⟫_ℝ)
        (Finite.bddAbove_range _) j
    · refine ciSup_le fun j ↦ ?_
      rcases (h.symm ▸ ⟨j, rfl⟩ : (ω₂ j : Euc d) ∈ Set.range fun i ↦ (ω₁ i : Euc d)) with ⟨i, hi⟩
      exact hi ▸ le_ciSup (f := fun k ↦ ⟪(x : Euc d), (ω₁ k : Euc d)⟫_ℝ)
        (Finite.bddAbove_range _) i
  rw [dotCovering_def, dotCovering_def]
  congr 1; ext r; simp [hsup]

private theorem dotCovering_comp_linearIsometryEquiv {d N : ℕ}
    (U : Euc d ≃ₗᵢ[ℝ] Euc d) (ω : Fin N → UnitSphere d) :
    dotCovering (fun i ↦ (⟨U (ω i : Euc d), by
      rw [mem_sphere_zero_iff_norm, U.norm_map, mem_sphere_zero_iff_norm.mp (ω i).2]⟩ :
      UnitSphere d)) = dotCovering ω := by
  rw [dotCovering_def, dotCovering_def]
  congr 1; ext r; simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨U.symm (x : Euc d), by
      rw [mem_sphere_zero_iff_norm, U.symm.norm_map, mem_sphere_zero_iff_norm.mp x.2]⟩, ?_⟩
    congr 1; ext i
    simpa [LinearIsometryEquiv.apply_symm_apply] using
      (U.inner_map_map (U.symm (x : Euc d)) (ω i : Euc d)).symm
  · rintro ⟨x, rfl⟩
    refine ⟨⟨U (x : Euc d), by
      rw [mem_sphere_zero_iff_norm, U.norm_map, mem_sphere_zero_iff_norm.mp x.2]⟩, ?_⟩
    congr 1; ext i
    exact U.inner_map_map (x : Euc d) (ω i : Euc d)

/-- The inner-product covering quantity of the standard cross-polytope is $1 / \sqrt{d}$. -/
theorem dotCovering_stdCrossPolytope {d : ℕ} (hd : 2 ≤ d) :
    dotCovering (stdCrossPolytope d) = 1 / Real.sqrt d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  apply le_antisymm
  · let x₀ : UnitSphere d :=
      ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 / Real.sqrt d : ℝ)), by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖WithLp.toLp 2 (fun _ : Fin d ↦ (1 / Real.sqrt d : ℝ))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]
          exact mul_one_div_cancel hd_pos.ne'
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin d ↦ (1 / Real.sqrt d : ℝ)))]⟩
    refine (dotCovering_le (stdCrossPolytope d) x₀).trans ?_
    have : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
    refine ciSup_le fun k ↦ ?_
    have hmem : (stdCrossPolytope d k : Euc d) ∈
        Set.range (fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)) ∪
        Set.range (fun j : Fin d ↦ -EuclideanSpace.single j (1 : ℝ)) :=
      range_stdCrossPolytope d ▸ ⟨k, rfl⟩
    rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [← hj, EuclideanSpace.inner_single_right]; simp [x₀]
    · rw [← hj, inner_neg_right, EuclideanSpace.inner_single_right]
      have hnn : (0 : ℝ) ≤ 1 / Real.sqrt d := by positivity
      simp only [one_mul, RCLike.conj_to_real, x₀]
      linarith
  · rw [le_dotCovering_iff (by omega) (by omega)]
    intro x
    have hsum : ∑ j : Fin d, ((x : Euc d) j) ^ 2 = 1 := by
      have hsq : ‖(x : Euc d)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hex : ∃ j : Fin d, 1 / Real.sqrt d ≤ |(x : Euc d) j| := by
      by_contra hlt; push Not at hlt
      have hlt_sq : ∀ j : Fin d, ((x : Euc d) j) ^ 2 < 1 / (d : ℝ) := fun j ↦ by
        have h1 : |(x : Euc d) j| ^ 2 < (1 / Real.sqrt d) ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg ((x : Euc d) j),
            show (0 : ℝ) < 1 / Real.sqrt d by positivity]) (hlt j)
        rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt hd_pos.le] at h1
      have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j _ ↦ hlt_sq j)
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hd_pos.ne'] at hsum_lt
      exact lt_irrefl 1 hsum_lt
    obtain ⟨j, hj⟩ := hex
    by_cases hpos : 0 ≤ (x : Euc d) j
    · refine ⟨((finSumFinEquiv (m := d) (n := d)) (Sum.inl j)).cast (by omega), ?_⟩
      rw [stdCrossPolytope_inl, EuclideanSpace.inner_single_right]
      simpa [abs_of_nonneg hpos] using hj
    · refine ⟨((finSumFinEquiv (m := d) (n := d)) (Sum.inr j)).cast (by omega), ?_⟩
      rw [stdCrossPolytope_inr, inner_neg_right, EuclideanSpace.inner_single_right]
      simpa [abs_of_neg (lt_of_not_ge hpos)] using hj

/-- Every regular cross-polytope configuration on $S^{d-1}$ has inner-product covering quantity
equal to $1 / \sqrt{d}$. -/
theorem dotCovering_of_isRegularCrossPolytope {d : ℕ} (hd : 2 ≤ d)
    {ω : Fin (2 * d) → UnitSphere d}
    (hrcp : IsRegularCrossPolytope (Set.range fun i ↦ (ω i : Euc d))) :
    dotCovering ω = 1 / Real.sqrt d := by
  rcases (isRegularCrossPolytope_iff _).mp hrcp with ⟨b, hb⟩
  let U : Euc d ≃ₗᵢ[ℝ] Euc d := b.repr.symm
  let ω' : Fin (2 * d) → UnitSphere d := fun i ↦
    ⟨U (stdCrossPolytope d i : Euc d), by
      rw [mem_sphere_zero_iff_norm, U.norm_map,
        mem_sphere_zero_iff_norm.mp (stdCrossPolytope d i).2]⟩
  have hrange : (Set.range fun i ↦ (ω i : Euc d)) = Set.range fun i ↦ (ω' i : Euc d) := by
    rw [hb]
    have himg : (Set.range fun i ↦ (ω' i : Euc d)) =
        U '' Set.range (fun i ↦ (stdCrossPolytope d i : Euc d)) := by
      ext v; simp [ω', Set.mem_image, Set.mem_range]
    rw [himg, range_stdCrossPolytope d, Set.image_union]
    have hbj : ∀ j : Fin d, b.repr.symm (EuclideanSpace.single j 1) = b j := fun j ↦ by
      apply b.repr.injective
      rw [b.repr.apply_symm_apply, b.repr_self]
    ext v; simp only [Set.mem_union, Set.mem_image, Set.mem_range, U]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact Or.inl ⟨EuclideanSpace.single j 1, ⟨j, rfl⟩, hbj j⟩
      · exact Or.inr ⟨-EuclideanSpace.single j 1, ⟨j, rfl⟩, by rw [map_neg, hbj j]⟩
    · rintro (⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · exact Or.inl ⟨j, (hbj j).symm⟩
      · exact Or.inr ⟨j, by rw [map_neg, hbj j]⟩
  rw [dotCovering_eq_of_range_eq (by omega) hrange, dotCovering_comp_linearIsometryEquiv,
    dotCovering_stdCrossPolytope hd]

end RegularCrossPolytopeDotCovering

section AntipodalPolytopeFacets

/-- Canonical index equivalence $\mathrm{Fin}((d - 1) + 1) \simeq \mathrm{Fin}\,d$ for $d \ge 1$. -/
def finPredSuccEquiv {d : ℕ} (hd : 1 ≤ d) : Fin ((d - 1) + 1) ≃ Fin d :=
  finCongr (Nat.sub_add_cancel hd)

/-- Definitional unfolding of `finPredSuccEquiv`. -/
theorem finPredSuccEquiv_def {d : ℕ} (hd : 1 ≤ d) :
    finPredSuccEquiv hd = finCongr (Nat.sub_add_cancel hd) := by
  rfl

private def sBool (b : Bool) : ℝ := if b then 1 else -1

private theorem sBool_sq (b : Bool) : sBool b * sBool b = 1 := by cases b <;> simp [sBool]

private theorem abs_sBool (b : Bool) : |sBool b| = 1 := by cases b <;> simp [sBool]

private theorem sBool_ne_zero (b : Bool) : sBool b ≠ 0 := by cases b <;> simp [sBool]

private theorem sBool_ne_iff {b₁ b₂ : Bool} : b₁ ≠ b₂ → sBool b₂ = -sBool b₁ := by
  cases b₁ <;> cases b₂ <;> simp [sBool]

private theorem linearIndependent_signed_basis {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) (σ : Fin d → Bool) :
    LinearIndependent ℝ
      (fun j : Fin ((d - 1) + 1) ↦
        (if σ (finPredSuccEquiv (by omega) j) then (1 : ℝ) else -1) •
          y (finPredSuccEquiv (by omega) j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let e := finPredSuccEquiv (by omega : 1 ≤ d)
  have hsum : ∑ i : Fin d, (g (e.symm i) * sBool (σ i)) • y i = 0 := by
    rw [← e.sum_comp]
    convert hg using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [e, sBool]
  have hzero := (Fintype.linearIndependent_iff.mp hy) _ hsum (e j)
  rw [Equiv.symm_apply_apply] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (sBool_ne_zero (σ (e j)))

/-- The $(d - 1)$-simplex spanned by the signed basis vertices $\{\pm y_1, \dots, \pm y_d\}$
determined by a sign vector $\sigma \colon \mathrm{Fin}\,d \to \mathrm{Bool}$. -/
noncomputable def antipodalFacetSimplex {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) (σ : Fin d → Bool) :
    Affine.Simplex ℝ (Euc d) (d - 1) where
  points := fun j ↦
    (if σ (finPredSuccEquiv (by omega) j) then (1 : ℝ) else -1) •
      y (finPredSuccEquiv (by omega) j)
  independent := (linearIndependent_signed_basis hd hy σ).affineIndependent

/-- Definitional vertex formula for `antipodalFacetSimplex`. -/
@[simp, grind =]
theorem antipodalFacetSimplex_points {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) (σ : Fin d → Bool)
    (j : Fin ((d - 1) + 1)) :
    (antipodalFacetSimplex hd hy σ).points j =
      (if σ (finPredSuccEquiv (by omega) j) then (1 : ℝ) else -1) •
        y (finPredSuccEquiv (by omega) j) := by
  rfl

private noncomputable def basisOfLinIndep {d : ℕ} (hd : 1 ≤ d) {y : Fin d → Euc d}
    (hy : LinearIndependent ℝ y) : Module.Basis (Fin d) ℝ (Euc d) :=
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  basisOfLinearIndependentOfCardEqFinrank hy (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

private theorem basisOfLinIndep_apply {d : ℕ} (hd : 1 ≤ d) {y : Fin d → Euc d}
    (hy : LinearIndependent ℝ y) (i : Fin d) :
    basisOfLinIndep hd hy i = y i := by
  simp [basisOfLinIndep]

private theorem mem_convexHull_antipodal_iff {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) (x : Euc d) :
    x ∈ convexHull ℝ (Set.range y ∪ Set.range (fun i ↦ -y i)) ↔
      ∑ i : Fin d, |(basisOfLinIndep (by omega) hy).repr x i| ≤ 1 := by
  set b := basisOfLinIndep (by omega : 1 ≤ d) hy
  set D := convexHull ℝ (Set.range y ∪ Set.range (fun i ↦ -y i))
  constructor
  · intro hx
    let S₁ : Set (Euc d) := {v : Euc d | ∑ i : Fin d, |b.repr v i| ≤ 1}
    have hconv : Convex ℝ S₁ := fun u hu v hv a c ha hc hac ↦ by
      change ∑ i : Fin d, |b.repr (a • u + c • v) i| ≤ 1
      calc
        ∑ i : Fin d, |b.repr (a • u + c • v) i|
            ≤ ∑ i : Fin d, (|a * b.repr u i| + |c * b.repr v i|) :=
              Finset.sum_le_sum fun i _ ↦ by
                simpa [map_add, map_smul, smul_eq_mul] using
                  abs_add_le (a * b.repr u i) (c * b.repr v i)
        _ = a * (∑ i : Fin d, |b.repr u i|) + c * (∑ i : Fin d, |b.repr v i|) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
              · rw [abs_mul, abs_of_nonneg ha]
              · rw [abs_mul, abs_of_nonneg hc]
        _ ≤ a * 1 + c * 1 := by
              gcongr
              · exact hu
              · exact hv
        _ = 1 := by linarith
    have hsub : Set.range y ∪ Set.range (fun i ↦ -y i) ⊆ S₁ := by
      rintro v (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · change ∑ i : Fin d, |b.repr (y j) i| ≤ 1
        rw [← basisOfLinIndep_apply (by omega) hy j, b.repr_self,
          Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm]) (by simp)]
        simp
      · change ∑ i : Fin d, |b.repr (-y j) i| ≤ 1
        rw [← basisOfLinIndep_apply (by omega) hy j, map_neg, b.repr_self,
          Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi.symm]) (by simp)]
        simp
    exact convexHull_min hsub hconv hx
  · intro hx
    have hD_conv : Convex ℝ D := convex_convexHull ℝ _
    have h0_mem : (0 : Euc d) ∈ D := by
      let i₀ : Fin d := ⟨0, by omega⟩
      have hcomb := hD_conv (subset_convexHull ℝ _ (Or.inl ⟨i₀, rfl⟩))
        (subset_convexHull ℝ _ (Or.inr ⟨i₀, rfl⟩))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert hcomb using 1; simp [smul_neg]
    set s : ℝ := ∑ i : Fin d, |b.repr x i|
    let w : Option (Fin d) → ℝ := Option.elim' (1 - s) (fun i ↦ |b.repr x i|)
    let p : Option (Fin d) → Euc d :=
      Option.elim' 0 (fun i ↦ (if 0 ≤ b.repr x i then (1 : ℝ) else -1) • y i)
    have hcomb := hD_conv.sum_mem (t := Finset.univ) (w := w) (z := p)
      (fun a _ ↦ by cases a with | none => exact sub_nonneg.mpr hx | some i => exact abs_nonneg _)
      (by rw [Fintype.sum_option]; dsimp [w, s]; ring)
      (fun a _ ↦ by
        cases a with
        | none => exact h0_mem
        | some i =>
            dsimp [p]; split_ifs
            · simpa using subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
            · simpa using subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩))
    have hsum_eq : ∑ a : Option (Fin d), w a • p a = x := by
      rw [Fintype.sum_option]
      dsimp [w, p]
      rw [smul_zero, zero_add]
      have hrepr : ∑ i : Fin d, (b.repr x i) • b i = x := by simp
      conv_rhs => rw [← hrepr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [basisOfLinIndep_apply (by omega) hy i, smul_smul]
      congr 1
      split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (lt_of_not_ge h), mul_neg_one, neg_neg]
    rwa [hsum_eq] at hcomb

private theorem continuous_l1_norm_basis {d : ℕ} (hd : 1 ≤ d) {y : Fin d → Euc d}
    (hy : LinearIndependent ℝ y) :
    Continuous fun x : Euc d ↦ ∑ i : Fin d, |(basisOfLinIndep hd hy).repr x i| := by
  have hterm : ∀ i : Fin d, Continuous fun x : Euc d ↦ |(basisOfLinIndep hd hy).repr x i| :=
    fun i ↦ continuous_abs.comp ((basisOfLinIndep hd hy).coord i).continuous_of_finiteDimensional
  have hgen : ∀ s : Finset (Fin d),
      Continuous fun x : Euc d ↦ ∑ i ∈ s, |(basisOfLinIndep hd hy).repr x i| := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a t hat ih =>
        simp_rw [Finset.sum_insert hat]
        exact (hterm a).add ih
  exact hgen Finset.univ

private theorem interior_convexHull_antipodal {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) :
    interior (convexHull ℝ (Set.range y ∪ Set.range (fun i ↦ -y i))) =
      {x : Euc d | ∑ i : Fin d, |(basisOfLinIndep (by omega) hy).repr x i| < 1} := by
  set b := basisOfLinIndep (by omega : 1 ≤ d) hy
  set D := convexHull ℝ (Set.range y ∪ Set.range (fun i ↦ -y i))
  set Φ : Euc d → ℝ := fun x ↦ ∑ i : Fin d, |b.repr x i|
  have hΦ : Continuous Φ := continuous_l1_norm_basis (by omega) hy
  have hD_eq : D = {x : Euc d | Φ x ≤ 1} := by ext x; exact mem_convexHull_antipodal_iff hd hy x
  have hU_open : IsOpen {x : Euc d | Φ x < 1} := isOpen_lt hΦ continuous_const
  have hU_sub : {x : Euc d | Φ x < 1} ⊆ D := fun x hx ↦ by
    rw [hD_eq]; exact le_of_lt (Set.mem_ofPred_eq.mp hx)
  apply Set.Subset.antisymm
  · intro x hx
    have hxD : Φ x ≤ 1 := by
      have h := interior_subset hx
      rwa [hD_eq] at h
    rcases lt_or_eq_of_le hxD with hlt | heq
    · exact hlt
    · exfalso
      have htend : Tendsto (fun t : ℝ ↦ (1 + t) • x) (𝓝[>] 0) (𝓝 x) := by
        have h1 : Tendsto (fun t : ℝ ↦ (1 + t) • x) (𝓝 (0 : ℝ)) (𝓝 ((1 + (0 : ℝ)) • x)) :=
          ((continuous_const.add continuous_id).smul continuous_const).continuousAt.tendsto
        simpa using h1.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 + t) • x ∈ D ∧ 0 < t :=
        (htend.eventually (mem_interior_iff_mem_nhds.mp hx)).and self_mem_nhdsWithin
      obtain ⟨t, htD, htpos⟩ := hev.exists
      have htD' : Φ ((1 + t) • x) ≤ 1 := by rwa [hD_eq] at htD
      have hscale : Φ ((1 + t) • x) = (1 + t) * Φ x := by
        dsimp [Φ]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (by linarith)]
      rw [hscale, heq, mul_one] at htD'
      linarith
  · exact interior_maximal hU_sub hU_open

/-- The origin lies in the interior of the convex hull of $\{\pm y_1, \dots, \pm y_d\}$ for any
linearly independent family $\{y_1, \dots, y_d\}$ in $\mathbb{R}^d$. -/
theorem zero_mem_interior_convexHull_antipodal {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) :
    (0 : Euc d) ∈ interior (convexHull ℝ (Set.range y ∪ Set.range (fun i ↦ -y i))) := by
  rw [interior_convexHull_antipodal hd hy]; simp

private theorem frontier_convexHull_antipodal {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) :
    frontier (convexHull ℝ (Set.range y ∪ Set.range (fun i ↦ -y i))) =
      {x : Euc d | ∑ i : Fin d, |(basisOfLinIndep (by omega) hy).repr x i| = 1} := by
  set b := basisOfLinIndep (by omega : 1 ≤ d) hy
  set D := convexHull ℝ (Set.range y ∪ Set.range (fun i ↦ -y i))
  have hD_eq : D = {x : Euc d | ∑ i : Fin d, |b.repr x i| ≤ 1} := by
    ext x; exact mem_convexHull_antipodal_iff hd hy x
  have hD_closed : IsClosed D := by
    rw [hD_eq]; exact isClosed_le (continuous_l1_norm_basis (by omega) hy) continuous_const
  rw [frontier, hD_closed.closure_eq, interior_convexHull_antipodal hd hy, hD_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨le_of_eq h, ge_of_eq h⟩⟩

private theorem mem_antipodalFacetSimplex_closedSimplex_iff {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) (σ : Fin d → Bool) (x : Euc d) :
    x ∈ (antipodalFacetSimplex hd hy σ).closedSimplex ↔
      (∀ i : Fin d, 0 ≤ sBool (σ i) * (basisOfLinIndep (by omega) hy).repr x i) ∧
        ∑ i : Fin d, sBool (σ i) * (basisOfLinIndep (by omega) hy).repr x i = 1 := by
  set b := basisOfLinIndep (by omega : 1 ≤ d) hy
  let e := finPredSuccEquiv (by omega : 1 ≤ d)
  rw [Affine.Simplex.mem_closedSimplex_iff]
  constructor
  · rintro ⟨α, hα_nn, hα_sum, hα_eq⟩
    have hcoord : ∀ i : Fin d, b.repr x i = α (e.symm i) * sBool (σ i) := by
      have hlin : ∑ i : Fin d, (α (e.symm i) * sBool (σ i)) • b i = x := by
        rw [← e.sum_comp]
        convert hα_eq using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [antipodalFacetSimplex_points, Equiv.symm_apply_apply,
          basisOfLinIndep_apply (by omega) hy, mul_smul]
        rfl
      intro i
      rw [← hlin, map_sum]
      simp [Finsupp.single_apply]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hcoord i, mul_left_comm, sBool_sq, mul_one]
      exact hα_nn (e.symm i)
    · calc
        ∑ i : Fin d, sBool (σ i) * b.repr x i
            = ∑ i : Fin d, α (e.symm i) := Finset.sum_congr rfl fun i _ ↦ by
                rw [hcoord i, mul_left_comm, sBool_sq, mul_one]
        _ = ∑ j : Fin ((d - 1) + 1), α j := by rw [← e.sum_comp]; simp
        _ = 1 := hα_sum
  · rintro ⟨hnn, hsum⟩
    refine ⟨fun j ↦ sBool (σ (e j)) * b.repr x (e j), fun j ↦ hnn (e j), ?_, ?_⟩
    · rw [e.sum_comp (fun i ↦ sBool (σ i) * b.repr x i)]; exact hsum
    · have hrepr : ∑ i : Fin d, (b.repr x i) • b i = x := by simp
      conv_rhs => rw [← hrepr, ← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [antipodalFacetSimplex_points, basisOfLinIndep_apply (by omega) hy, smul_smul]
      congr 1
      change (sBool (σ (e j)) * b.repr x (e j)) * sBool (σ (e j)) = b.repr x (e j)
      rw [mul_right_comm, sBool_sq, one_mul]

/-- The frontier of the antipodal polytope $\mathrm{conv}\{\pm y_1, \dots, \pm y_d\}$ is the union
of the $2^d$ facet simplices `antipodalFacetSimplex`. -/
theorem frontier_convexHull_antipodal_eq_iUnion {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) :
    frontier (convexHull ℝ (Set.range y ∪ Set.range (fun i ↦ -y i))) =
      ⋃ σ : Fin d → Bool, (antipodalFacetSimplex hd hy σ).closedSimplex := by
  rw [frontier_convexHull_antipodal hd hy]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion,
    mem_antipodalFacetSimplex_closedSimplex_iff hd hy]
  constructor
  · intro hx
    refine ⟨fun i ↦ decide (0 ≤ (basisOfLinIndep (by omega) hy).repr x i), fun i ↦ ?_, ?_⟩
    · by_cases h : 0 ≤ (basisOfLinIndep (by omega) hy).repr x i
      · simp [sBool, h]
      · simp only [sBool, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        linarith [lt_of_not_ge h]
    · rw [← hx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : 0 ≤ (basisOfLinIndep (by omega) hy).repr x i
      · simp [sBool, h, abs_of_nonneg h]
      · simp [sBool, h, abs_of_neg (lt_of_not_ge h)]
  · rintro ⟨σ, hnn, hsum⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := abs_of_nonneg (hnn i)
    rwa [abs_mul, abs_sBool, one_mul] at h1

private theorem exists_supporting_normal_antipodalFacet {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) (σ : Fin d → Bool) :
    ∃ (z : UnitSphere d) (a : ℝ),
      0 < a ∧
      (∀ j : Fin ((d - 1) + 1),
        ⟪(z : Euc d), (antipodalFacetSimplex hd hy σ).points j⟫_ℝ = a) ∧
      (∀ x ∈ convexHull ℝ (Set.range y ∪ Set.range (fun i ↦ -y i)),
        |⟪(z : Euc d), x⟫_ℝ| ≤ a) ∧
      (0 : Euc d) ∉ affineSpan ℝ (Set.range (antipodalFacetSimplex hd hy σ).points) := by
  set b := basisOfLinIndep (by omega : 1 ≤ d) hy
  let φ : Euc d →ₗ[ℝ] ℝ := ∑ i : Fin d, sBool (σ i) • b.coord i
  have hφ_apply : ∀ x : Euc d, φ x = ∑ i : Fin d, sBool (σ i) * b.repr x i := fun x ↦ by
    simp [φ, LinearMap.sum_apply, smul_eq_mul]
  let φc : Euc d →L[ℝ] ℝ := ⟨φ, φ.continuous_of_finiteDimensional⟩
  let w : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm φc
  have hw_inner : ∀ x : Euc d, ⟪w, x⟫_ℝ = φ x := fun x ↦ by simp [w, φc]
  have hw_ne : w ≠ 0 := by
    intro hw0
    let i₀ : Fin d := ⟨0, by omega⟩
    have h1 := hw_inner (sBool (σ i₀) • b i₀)
    rw [hw0, inner_zero_left, hφ_apply, map_smul, b.repr_self] at h1
    simp [Finsupp.single_apply, sBool_sq] at h1
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let a : ℝ := ‖w‖⁻¹
  let z : UnitSphere d := ⟨a • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hwnorm_pos), inv_mul_cancel₀ hwnorm_pos.ne']⟩
  have hz_inner : ∀ x : Euc d, ⟪(z : Euc d), x⟫_ℝ = a * φ x := fun x ↦ by
    change ⟪a • w, x⟫_ℝ = a * φ x; rw [real_inner_smul_left, hw_inner]
  have hpts : ∀ j : Fin ((d - 1) + 1),
      ⟪(z : Euc d), (antipodalFacetSimplex hd hy σ).points j⟫_ℝ = a := fun j ↦ by
    rw [hz_inner, hφ_apply]
    let e := finPredSuccEquiv (by omega : 1 ≤ d)
    have hp : (antipodalFacetSimplex hd hy σ).points j = sBool (σ (e j)) • b (e j) := by
      rw [antipodalFacetSimplex_points, basisOfLinIndep_apply (by omega) hy]; rfl
    rw [hp, map_smul, b.repr_self]
    simp [Finsupp.single_apply, sBool_sq]
  refine ⟨z, a, inv_pos.mpr hwnorm_pos, hpts, fun x hx ↦ ?_, fun h0 ↦ ?_⟩
  · rw [hz_inner, abs_mul, abs_of_pos (inv_pos.mpr hwnorm_pos)]
    have hle : |φ x| ≤ 1 := by
      rw [hφ_apply]
      calc
        |∑ i : Fin d, sBool (σ i) * b.repr x i|
            ≤ ∑ i : Fin d, |sBool (σ i) * b.repr x i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, |b.repr x i| :=
              Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_sBool, one_mul]
        _ ≤ 1 := (mem_convexHull_antipodal_iff hd hy x).mp hx
    nlinarith [inv_pos.mpr hwnorm_pos]
  · let H : AffineSubspace ℝ (Euc d) :=
      { carrier := {x : Euc d | ⟪(z : Euc d), x⟫_ℝ = a}
        smul_vsub_vadd_mem' := fun k p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
          change ⟪(z : Euc d), k • (p₁ -ᵥ p₂) +ᵥ p₃⟫_ℝ = a
          rw [vadd_eq_add, vsub_eq_sub, inner_add_right, inner_smul_right, inner_sub_right]
          rw [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃
          rw [hp₁, hp₂, hp₃]; ring }
    have h0H : (0 : Euc d) ∈ H := (affineSpan_le.mpr (by rintro _ ⟨j, rfl⟩; exact hpts j)) h0
    change ⟪(z : Euc d), (0 : Euc d)⟫_ℝ = a at h0H
    rw [inner_zero_right] at h0H
    linarith [inv_pos.mpr hwnorm_pos]

/-- Distinct facet simplices of the antipodal polytope intersect in a set of
$(d - 1)$-dimensional Euclidean Hausdorff measure zero. -/
theorem euclideanHausdorffMeasure_inter_antipodalFacetSimplex_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) {σ₁ σ₂ : Fin d → Bool} (hne : σ₁ ≠ σ₂) :
    μHE[d - 1]
      ((antipodalFacetSimplex hd hy σ₁).closedSimplex ∩
        (antipodalFacetSimplex hd hy σ₂).closedSimplex) = 0 := by
  set b := basisOfLinIndep (by omega : 1 ≤ d) hy
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, σ₁ i₀ ≠ σ₂ i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let φ₁ : Euc d →ₗ[ℝ] ℝ := ∑ i : Fin d, sBool (σ₁ i) • b.coord i
  have hφ₁_apply : ∀ x : Euc d, φ₁ x = ∑ i : Fin d, sBool (σ₁ i) * b.repr x i := fun x ↦ by
    simp [φ₁, LinearMap.sum_apply, smul_eq_mul]
  let L : AffineSubspace ℝ (Euc d) :=
    { carrier := {x : Euc d | b.repr x i₀ = 0 ∧ φ₁ x = 1}
      smul_vsub_vadd_mem' := fun k p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        rw [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃ ⊢
        rw [vadd_eq_add, vsub_eq_sub]
        exact ⟨by simp [map_add, map_smul, map_sub, hp₁.1, hp₂.1, hp₃.1],
          by simp [map_add, map_smul, map_sub, hp₁.2, hp₂.2, hp₃.2]⟩ }
  have hsub : (antipodalFacetSimplex hd hy σ₁).closedSimplex ∩
      (antipodalFacetSimplex hd hy σ₂).closedSimplex ⊆ (L : Set (Euc d)) := by
    rintro x ⟨hx₁, hx₂⟩
    rw [mem_antipodalFacetSimplex_closedSimplex_iff hd hy] at hx₁ hx₂
    refine ⟨?_, by rw [hφ₁_apply]; exact hx₁.2⟩
    have h1 : 0 ≤ sBool (σ₁ i₀) * b.repr x i₀ := hx₁.1 i₀
    have h2 : 0 ≤ sBool (σ₂ i₀) * b.repr x i₀ := hx₂.1 i₀
    rw [sBool_ne_iff hi₀, neg_mul] at h2
    exact (mul_eq_zero.mp (by linarith)).resolve_left (sBool_ne_zero (σ₁ i₀))
  have ⟨i₁, hi₁⟩ : ∃ i₁ : Fin d, i₁ ≠ i₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin d) = i₀
    · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
      have := congrArg Fin.val (heq.trans h0.symm); norm_num at this
    · exact ⟨⟨0, by omega⟩, h0⟩
  let p : Euc d := sBool (σ₁ i₁) • b i₁
  have hp_mem : p ∈ L := ⟨by simp [p, map_smul, b.repr_self, hi₁],
    by rw [hφ₁_apply]; simp [p, map_smul, b.repr_self, Finsupp.single_apply, sBool_sq]⟩
  have : Nonempty L := ⟨⟨p, hp_mem⟩⟩
  let T : Euc d →ₗ[ℝ] ℝ × ℝ := LinearMap.prod (b.coord i₀) φ₁
  have hT_surj : Function.Surjective T := by
    rintro ⟨r, s⟩
    let c := (s - r * sBool (σ₁ i₀)) * sBool (σ₁ i₁)
    refine ⟨r • b i₀ + c • b i₁, Prod.ext ?_ ?_⟩
    · change b.repr (r • b i₀ + c • b i₁) i₀ = r
      simp [map_add, map_smul, b.repr_self, hi₁]
    · change φ₁ (r • b i₀ + c • b i₁) = s
      rw [map_add, map_smul, map_smul, hφ₁_apply, hφ₁_apply]
      simp only [b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_eq_mul, c]
      have hsq := sBool_sq (σ₁ i₁)
      rw [mul_assoc, hsq, mul_one]; ring
  have hdir_le : L.direction ≤ LinearMap.ker T := by
    intro v hv
    have hv_mem : v + p ∈ L := by
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv hp_mem
    rw [LinearMap.mem_ker]
    refine Prod.ext ?_ ?_
    · change b.repr v i₀ = 0
      have h1 : b.repr (v + p) i₀ = 0 := hv_mem.1
      rwa [map_add, Finsupp.add_apply, hp_mem.1, add_zero] at h1
    · change φ₁ v = 0
      have h2 : φ₁ (v + p) = 1 := hv_mem.2
      rw [map_add, hp_mem.2] at h2; linarith
  have hker_dim : Module.finrank ℝ (LinearMap.ker T) = d - 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [LinearMap.range_eq_top.mpr hT_surj, finrank_top] at hrn
    have hE : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    have hP : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    omega
  have hdir_lt : (Module.finrank ℝ L.direction : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have hle : Module.finrank ℝ L.direction ≤ d - 2 :=
      (Submodule.finrank_mono hdir_le).trans_eq hker_dim
    exact_mod_cast (by omega : Module.finrank ℝ L.direction < d - 1)
  have hHE_univ : μHE[d - 1] (Set.univ : Set L.direction) = 0 := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff,
      Real.hausdorffMeasure_of_finrank_lt hdir_lt]; simp
  have hL_zero : μHE[d - 1] (L : Set (Euc d)) = 0 := by
    let q : L := ⟨p, hp_mem⟩
    have himg : (fun v : L.direction ↦ ((v +ᵥ q : L) : Euc d)) '' Set.univ = (L : Set (Euc d)) := by
      rw [Set.image_univ]; exact AffineSubspace.range_coe_vadd L q
    rw [← himg, (AffineSubspace.isometry_coe_vadd L q).euclideanHausdorffMeasure_image, hHE_univ]
  exact measure_mono_null hsub hL_zero

private theorem radialProjImage_antipodalFacetSimplex_eq {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) (σ : Fin d → Bool) :
    radialProjImage (antipodalFacetSimplex hd hy σ).closedSimplex =
      {u : UnitSphere d |
        ∀ i : Fin d, 0 ≤ sBool (σ i) * (basisOfLinIndep (by omega) hy).repr (u : Euc d) i} := by
  set b := basisOfLinIndep (by omega : 1 ≤ d) hy
  ext u
  rw [mem_radialProjImage_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hx0, hxu⟩ i
    have hx_mem := (mem_antipodalFacetSimplex_closedSimplex_iff hd hy σ x).mp hx
    rw [← hxu, radialProj_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_left_comm]
    exact mul_nonneg (inv_nonneg.mpr (norm_pos_iff.mpr hx0).le) (hx_mem.1 i)
  · intro hu
    set s : ℝ := ∑ i : Fin d, sBool (σ i) * b.repr (u : Euc d) i
    have hu_ne : (u : Euc d) ≠ 0 := fun h0 ↦ by
      have hn := mem_sphere_zero_iff_norm.mp u.2; rw [h0, norm_zero] at hn; norm_num at hn
    have hs_pos : 0 < s := by
      have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, b.repr (u : Euc d) i₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hrepr0 : b.repr (u : Euc d) = 0 := Finsupp.ext fun i ↦ by simpa using hall i
        exact hu_ne (b.repr.injective (by simpa using hrepr0))
      have hpos : 0 < sBool (σ i₀) * b.repr (u : Euc d) i₀ :=
        lt_of_le_of_ne (hu i₀) (Ne.symm (mul_ne_zero (sBool_ne_zero (σ i₀)) hi₀))
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ ↦ hu i) (Finset.mem_univ i₀))
    let x : Euc d := s⁻¹ • (u : Euc d)
    have hx_ne : x ≠ 0 := fun h0 ↦
      hu_ne ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero hs_pos.ne'))
    refine ⟨x, (mem_antipodalFacetSimplex_closedSimplex_iff hd hy σ x).mpr ⟨fun i ↦ ?_, ?_⟩,
      hx_ne, ?_⟩
    · simp only [x, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm]; exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (hu i)
    · calc
        ∑ i : Fin d, sBool (σ i) * b.repr x i
            = s⁻¹ * ∑ i : Fin d, sBool (σ i) * b.repr (u : Euc d) i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp only [x, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
        _ = 1 := inv_mul_cancel₀ hs_pos.ne'
    · rw [radialProj_def, show ‖x‖ = s⁻¹ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
          mem_sphere_zero_iff_norm.mp u.2, mul_one],
        inv_inv, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]

/-- The radial projection of each antipodal facet simplex is closed and Borel measurable. -/
theorem measurableSet_radialProjImage_antipodalFacetSimplex {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) (σ : Fin d → Bool) :
    MeasurableSet (radialProjImage (antipodalFacetSimplex hd hy σ).closedSimplex) := by
  rw [radialProjImage_antipodalFacetSimplex_eq hd hy σ]
  have heq : {u : UnitSphere d |
      ∀ i : Fin d, 0 ≤ sBool (σ i) * (basisOfLinIndep (by omega) hy).repr (u : Euc d) i} =
      ⋂ i : Fin d, {u : UnitSphere d |
        0 ≤ sBool (σ i) * (basisOfLinIndep (by omega) hy).repr (u : Euc d) i} := by ext u; simp
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const <|
    continuous_const.mul <|
      ((basisOfLinIndep (by omega) hy).coord i).continuous_of_finiteDimensional.comp
        continuous_subtype_val).measurableSet

/-- The radial projections of the $2^d$ antipodal facet simplices cover the unit sphere. -/
theorem iUnion_radialProjImage_antipodalFacetSimplex {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) :
    (⋃ σ : Fin d → Bool, radialProjImage (antipodalFacetSimplex hd hy σ).closedSimplex) =
      Set.univ := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true,
    radialProjImage_antipodalFacetSimplex_eq hd hy, Set.mem_ofPred_eq]
  refine ⟨fun i ↦ decide (0 ≤ (basisOfLinIndep (by omega) hy).repr (u : Euc d) i), fun i ↦ ?_⟩
  by_cases h : 0 ≤ (basisOfLinIndep (by omega) hy).repr (u : Euc d) i
  · simp [sBool, h]
  · simp only [sBool, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    linarith [lt_of_not_ge h]

/-- Distinct antipodal facet simplices have radially projected intersection of spherical
measure zero. -/
theorem toSphere_inter_radialProjImage_antipodalFacetSimplex_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) {σ₁ σ₂ : Fin d → Bool} (hne : σ₁ ≠ σ₂) :
    (volume : Measure (Euc d)).toSphere
      (radialProjImage (antipodalFacetSimplex hd hy σ₁).closedSimplex ∩
        radialProjImage (antipodalFacetSimplex hd hy σ₂).closedSimplex) = 0 := by
  set b := basisOfLinIndep (by omega : 1 ≤ d) hy
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, σ₁ i₀ ≠ σ₂ i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let K : Submodule ℝ (Euc d) := LinearMap.ker (b.coord i₀)
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
    have hmem : b i₀ ∈ K := htop.symm ▸ trivial
    have h1 : b.repr (b i₀) i₀ = 0 := hmem
    simp [b.repr_self] at h1
  let E₀ : Set (UnitSphere d) := {u : UnitSphere d | (u : Euc d) ∈ K}
  have hE₀_meas : MeasurableSet E₀ :=
    (isClosed_eq ((b.coord i₀).continuous_of_finiteDimensional.comp continuous_subtype_val)
      continuous_const).measurableSet
  have hsub : radialProjImage (antipodalFacetSimplex hd hy σ₁).closedSimplex ∩
      radialProjImage (antipodalFacetSimplex hd hy σ₂).closedSimplex ⊆ E₀ := by
    rintro u ⟨hu₁, hu₂⟩
    rw [radialProjImage_antipodalFacetSimplex_eq hd hy] at hu₁ hu₂
    have h1 : 0 ≤ sBool (σ₁ i₀) * b.repr (u : Euc d) i₀ := hu₁ i₀
    have h2 : 0 ≤ sBool (σ₂ i₀) * b.repr (u : Euc d) i₀ := hu₂ i₀
    rw [sBool_ne_iff hi₀, neg_mul] at h2
    have hprod : sBool (σ₁ i₀) * b.repr (u : Euc d) i₀ = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (sBool_ne_zero (σ₁ i₀))
  have hcone_sub : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : UnitSphere d → Euc d) '' E₀) ⊆
      (K : Set (Euc d)) := by
    rintro _ ⟨t, _, _, ⟨u, hu, rfl⟩, rfl⟩; exact K.smul_mem t hu
  have hE₀_zero : (volume : Measure (Euc d)).toSphere E₀ = 0 := by
    rw [Measure.toSphere_apply' (volume : Measure (Euc d)) hE₀_meas,
      measure_mono_null hcone_sub (Measure.addHaar_submodule volume K hK_ne_top), mul_zero]
  exact measure_mono_null hsub hE₀_zero

private theorem measure_biUnion_finset_of_inter_eq_zero {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (A : ι → Set α)
    (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (A i ∩ A j) = 0) :
    μ (⋃ i ∈ s, A i) = ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
      have hU_meas : MeasurableSet (⋃ i ∈ t, A i) :=
        Finset.measurableSet_biUnion t fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)
      have hdisj : AEDisjoint μ (A a) (⋃ i ∈ t, A i) := by
        rw [AEDisjoint, Set.inter_iUnion₂]
        exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
          hinter a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
            (fun h ↦ hat (h ▸ hi))
      rw [measure_union₀ hU_meas.nullMeasurableSet hdisj]
      congr 1
      exact ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦
          hinter i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)

/-- The spherical measures of the radial projections of the $2^d$ antipodal facet simplices sum
to the total spherical measure of $S^{d-1}$. -/
theorem sum_toSphere_radialProjImage_antipodalFacetSimplex {d : ℕ} (hd : 2 ≤ d)
    {y : Fin d → Euc d} (hy : LinearIndependent ℝ y) :
    ∑ σ : Fin d → Bool,
      (volume : Measure (Euc d)).toSphere
        (radialProjImage (antipodalFacetSimplex hd hy σ).closedSimplex) =
      (volume : Measure (Euc d)).toSphere Set.univ := by
  have h := measure_biUnion_finset_of_inter_eq_zero (volume : Measure (Euc d)).toSphere
    Finset.univ (fun σ : Fin d → Bool ↦
      radialProjImage (antipodalFacetSimplex hd hy σ).closedSimplex)
    (fun σ _ ↦ measurableSet_radialProjImage_antipodalFacetSimplex hd hy σ)
    (fun σ₁ _ σ₂ _ hne ↦
      toSphere_inter_radialProjImage_antipodalFacetSimplex_eq_zero hd hy hne)
  rw [← h]
  congr 1
  simpa using iUnion_radialProjImage_antipodalFacetSimplex hd hy

/-- Structured facet decomposition of the antipodal polytope $D(\omega_{2d})$, including unit
outward supporting normals, positive supporting heights, and the radial sphere partition. -/
theorem lemma_q_facets_with_normals {d : ℕ} (hd : 2 ≤ d)
    {ω : Fin (2 * d) → UnitSphere d} (hant : IsAntipodal ω)
    (hgp : InGeneralPosition (Set.range fun i ↦ (ω i : Euc d))) :
    ∃ (F : Fin (2 ^ d) → Affine.Simplex ℝ (Euc d) (d - 1))
      (z : Fin (2 ^ d) → UnitSphere d) (a : Fin (2 ^ d) → ℝ),
      (0 : Euc d) ∈ interior (convexHull ℝ (Set.range fun i ↦ (ω i : Euc d))) ∧
      (∀ k j, (F k).points j ∈ Set.range fun i ↦ (ω i : Euc d)) ∧
      frontier (convexHull ℝ (Set.range fun i ↦ (ω i : Euc d))) =
        ⋃ k : Fin (2 ^ d), (F k).closedSimplex ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → μHE[d - 1] ((F k₁).closedSimplex ∩ (F k₂).closedSimplex) = 0) ∧
      (∀ k, (0 : Euc d) ∉ affineSpan ℝ (Set.range (F k).points)) ∧
      (∀ k, 0 < a k) ∧
      (∀ k j, ⟪(z k : Euc d), (F k).points j⟫_ℝ = a k) ∧
      (∀ k x, x ∈ convexHull ℝ (Set.range fun i ↦ (ω i : Euc d)) →
        |⟪(z k : Euc d), x⟫_ℝ| ≤ a k) ∧
      (∀ k, (Set.range fun i ↦ (ω i : Euc d)) =
        Set.range (F k).points ∪ Set.range (fun j ↦ -(F k).points j)) ∧
      (∀ k, MeasurableSet (radialProjImage (F k).closedSimplex)) ∧
      (⋃ k : Fin (2 ^ d), radialProjImage (F k).closedSimplex) = Set.univ ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        (volume : Measure (Euc d)).toSphere
          (radialProjImage (F k₁).closedSimplex ∩ radialProjImage (F k₂).closedSimplex) = 0) ∧
      ∑ k : Fin (2 ^ d),
        (volume : Measure (Euc d)).toSphere (radialProjImage (F k).closedSimplex) =
        (volume : Measure (Euc d)).toSphere Set.univ := by
  classical
  obtain ⟨y, hy_li, hrange⟩ := exists_basis_of_isAntipodal_inGeneralPosition hd hant hgp
  let e : Fin (2 ^ d) ≃ (Fin d → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  let F : Fin (2 ^ d) → Affine.Simplex ℝ (Euc d) (d - 1) :=
    fun k ↦ antipodalFacetSimplex hd hy_li (e k)
  choose z a ha_pos hz_pts hz_bound h0_not_mem using
    fun k ↦ exists_supporting_normal_antipodalFacet hd hy_li (e k)
  refine ⟨F, z, a, ?_, ?_, ?_, ?_, h0_not_mem, ha_pos, hz_pts, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrange]; exact zero_mem_interior_convexHull_antipodal hd hy_li
  · intro k j
    rw [hrange]; dsimp [F]; rw [antipodalFacetSimplex_points]
    split_ifs
    · exact Or.inl ⟨finPredSuccEquiv (by omega) j, by simp⟩
    · exact Or.inr ⟨finPredSuccEquiv (by omega) j, by simp⟩
  · rw [hrange, frontier_convexHull_antipodal_eq_iUnion hd hy_li]
    ext x; simp only [Set.mem_iUnion, F]
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨e.symm σ, by simpa using hσ⟩, fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩
  · intro k₁ k₂ hne
    exact euclideanHausdorffMeasure_inter_antipodalFacetSimplex_eq_zero hd hy_li
      (fun h ↦ hne (e.injective h))
  · intro k x hx; rw [hrange] at hx; exact hz_bound k x hx
  · intro k
    rw [hrange]
    ext v
    let eFin := finPredSuccEquiv (by omega : 1 ≤ d)
    simp only [Set.mem_union, Set.mem_range, F, antipodalFacetSimplex_points]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · cases hs : e k i
        · exact Or.inr ⟨eFin.symm i, by simp [hs, eFin]⟩
        · exact Or.inl ⟨eFin.symm i, by simp [hs, eFin]⟩
      · cases hs : e k i
        · exact Or.inl ⟨eFin.symm i, by simp [hs, eFin]⟩
        · exact Or.inr ⟨eFin.symm i, by simp [hs, eFin]⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · cases e k (eFin j) <;> simp
      · cases e k (eFin j) <;> simp
  · intro k; exact measurableSet_radialProjImage_antipodalFacetSimplex hd hy_li (e k)
  · rw [← iUnion_radialProjImage_antipodalFacetSimplex hd hy_li]
    ext u; simp only [Set.mem_iUnion, F]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨σ, hσ⟩ ↦ ⟨e.symm σ, by simpa using hσ⟩⟩
  · intro k₁ k₂ hne
    exact toSphere_inter_radialProjImage_antipodalFacetSimplex_eq_zero hd hy_li
      (fun h ↦ hne (e.injective h))
  · rw [← sum_toSphere_radialProjImage_antipodalFacetSimplex hd hy_li]
    exact Equiv.sum_comp e (fun σ ↦ (volume : Measure (Euc d)).toSphere
      (radialProjImage (antipodalFacetSimplex hd hy_li σ).closedSimplex))

/-- For an antipodal $2d$-point configuration on $S^{d-1}$ in general position, the origin lies
in the interior of $D(\omega_{2d})$, and $\partial D(\omega_{2d})$ is the union of $2^d$
$(d - 1)$-simplices with vertices in $\omega_{2d}$, pairwise intersections of $(d - 1)$-dimensional
measure zero, and affine hulls not passing through the origin. -/
theorem lemma_q_antipodal_facets {d : ℕ} (hd : 2 ≤ d)
    {ω : Fin (2 * d) → UnitSphere d} (hant : IsAntipodal ω)
    (hgp : InGeneralPosition (Set.range fun i ↦ (ω i : Euc d))) :
    (0 : Euc d) ∈ interior (convexHull ℝ (Set.range fun i ↦ (ω i : Euc d))) ∧
    ∃ F : Fin (2 ^ d) → Affine.Simplex ℝ (Euc d) (d - 1),
      (∀ k j, (F k).points j ∈ Set.range fun i ↦ (ω i : Euc d)) ∧
      frontier (convexHull ℝ (Set.range fun i ↦ (ω i : Euc d))) =
        ⋃ k : Fin (2 ^ d), (F k).closedSimplex ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → μHE[d - 1] ((F k₁).closedSimplex ∩ (F k₂).closedSimplex) = 0) ∧
      (∀ k, (0 : Euc d) ∉ affineSpan ℝ (Set.range (F k).points)) := by
  obtain ⟨F, _, _, h0, hverts, hfront, hinter, hno0, -, -, -, -, -, -, -, -⟩ :=
    lemma_q_facets_with_normals hd hant hgp
  exact ⟨h0, F, hverts, hfront, hinter, hno0⟩

end AntipodalPolytopeFacets

section StandardFacetAndOrthogonality

private noncomputable def signFlipEquiv {d : ℕ} (σ : Fin d → Bool) : Euc d ≃ₗᵢ[ℝ] Euc d where
  toLinearEquiv :=
    { toFun := fun x : Euc d ↦ WithLp.toLp 2 (fun i ↦ sBool (σ i) * x i)
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm]
      invFun := fun x : Euc d ↦ WithLp.toLp 2 (fun i ↦ sBool (σ i) * x i)
      left_inv := fun x ↦ by ext i; simp [← mul_assoc, sBool_sq]
      right_inv := fun x ↦ by ext i; simp [← mul_assoc, sBool_sq] }
  norm_map' := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ sBool (σ i) * x i)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, abs_sBool]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem signFlipEquiv_apply {d : ℕ} (σ : Fin d → Bool) (x : Euc d) (i : Fin d) :
    (signFlipEquiv σ x) i = sBool (σ i) * x i := by
  rfl

private theorem basisOfLinIndep_basisFun_repr {d : ℕ} (hd : 1 ≤ d) (x : Euc d) (i : Fin d) :
    (basisOfLinIndep hd
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent).repr x i = x i := by
  have hb : basisOfLinIndep hd
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
    ext j; simp [basisOfLinIndep]
  rw [hb]; simp [EuclideanSpace.basisFun_repr]

/-- Every facet of the standard cross-polytope has radial projection onto $S^{d-1}$ of spherical
measure $2^{-d}$ times the total measure of $S^{d-1}$. -/
theorem toSphere_radialProjImage_stdCrossPolytope_facet {d : ℕ} (hd : 2 ≤ d)
    (σ : Fin d → Bool) :
    (volume : Measure (Euc d)).toSphere
      (radialProjImage
        (antipodalFacetSimplex hd
          (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent σ).closedSimplex) =
      (2 ^ d : ENNReal)⁻¹ * (volume : Measure (Euc d)).toSphere Set.univ := by
  set hli := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent
  have heq_const : ∀ τ : Fin d → Bool,
      (volume : Measure (Euc d)).toSphere
        (radialProjImage (antipodalFacetSimplex hd hli τ).closedSimplex) =
      (volume : Measure (Euc d)).toSphere
        (radialProjImage (antipodalFacetSimplex hd hli (fun _ ↦ true)).closedSimplex) := by
    intro τ
    let U : Euc d ≃ₗᵢ[ℝ] Euc d := signFlipEquiv τ
    let f : UnitSphere d → UnitSphere d := Subtype.map U (fun x hx ↦ by simpa using hx)
    have hf_meas : Measurable f :=
      ((U.continuous.comp continuous_subtype_val).subtype_mk _).measurable
    have hmap_sphere : (volume : Measure (Euc d)).toSphere.map f =
        (volume : Measure (Euc d)).toSphere := by
      simpa [f, U.measurePreserving.map_eq] using
        LinearIsometryEquiv.map_toSphere U (volume : Measure (Euc d))
    have hA_meas := measurableSet_radialProjImage_antipodalFacetSimplex hd hli τ
    have hpre : f ⁻¹' radialProjImage (antipodalFacetSimplex hd hli τ).closedSimplex =
        radialProjImage (antipodalFacetSimplex hd hli (fun _ ↦ true)).closedSimplex := by
      ext u
      simp only [Set.mem_preimage, radialProjImage_antipodalFacetSimplex_eq hd hli,
        Set.mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      rw [basisOfLinIndep_basisFun_repr, basisOfLinIndep_basisFun_repr]
      change 0 ≤ sBool (τ i) * (U (u : Euc d)) i ↔ 0 ≤ sBool true * (u : Euc d) i
      rw [signFlipEquiv_apply, ← mul_assoc, sBool_sq, one_mul]; simp [sBool]
    conv_lhs => rw [← hmap_sphere]
    rw [Measure.map_apply hf_meas hA_meas, hpre]
  have hsum := sum_toSphere_radialProjImage_antipodalFacetSimplex hd hli
  have hmul : (2 ^ d : ENNReal) *
      (volume : Measure (Euc d)).toSphere
        (radialProjImage (antipodalFacetSimplex hd hli (fun _ ↦ true)).closedSimplex) =
      (volume : Measure (Euc d)).toSphere Set.univ := by
    rw [← hsum]
    calc
      (2 ^ d : ENNReal) *
          (volume : Measure (Euc d)).toSphere
            (radialProjImage (antipodalFacetSimplex hd hli (fun _ ↦ true)).closedSimplex)
          = ∑ _τ : Fin d → Bool,
              (volume : Measure (Euc d)).toSphere
                (radialProjImage (antipodalFacetSimplex hd hli (fun _ ↦ true)).closedSimplex) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul]; norm_cast
      _ = ∑ τ : Fin d → Bool,
            (volume : Measure (Euc d)).toSphere
              (radialProjImage (antipodalFacetSimplex hd hli τ).closedSimplex) :=
            Finset.sum_congr rfl fun τ _ ↦ (heq_const τ).symm
  rw [heq_const σ, ← hmul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

/-- Every facet of the standard cross-polytope is a regular $(d - 1)$-simplex. -/
theorem isRegularSimplex_stdCrossPolytope_facet {d : ℕ} (hd : 2 ≤ d) (σ : Fin d → Bool) :
    IsRegularSimplex
      (antipodalFacetSimplex hd
        (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent σ) := by
  rw [isRegularSimplex_iff]
  refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr (by norm_num), fun i j hij ↦ ?_⟩
  let e := finPredSuccEquiv (by omega : 1 ≤ d)
  have he_ne : e i ≠ e j := fun h ↦ hij (e.injective h)
  have horth := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal
  have hsq : dist
      ((antipodalFacetSimplex hd horth.linearIndependent σ).points i)
      ((antipodalFacetSimplex hd horth.linearIndependent σ).points j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
    simp only [antipodalFacetSimplex_points]
    have hni : ‖(sBool (σ (e i))) • (EuclideanSpace.basisFun (Fin d) ℝ (e i))‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_sBool, horth.1 (e i), mul_one]
    have hnj : ‖(sBool (σ (e j))) • (EuclideanSpace.basisFun (Fin d) ℝ (e j))‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_sBool, horth.1 (e j), mul_one]
    have hinner : ⟪(sBool (σ (e i))) • (EuclideanSpace.basisFun (Fin d) ℝ (e i)),
        (sBool (σ (e j))) • (EuclideanSpace.basisFun (Fin d) ℝ (e j))⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, horth.2 he_ne, mul_zero, mul_zero]
    change ‖(sBool (σ (e i))) • (EuclideanSpace.basisFun (Fin d) ℝ (e i))‖ ^ 2 -
      2 * ⟪(sBool (σ (e i))) • (EuclideanSpace.basisFun (Fin d) ℝ (e i)),
        (sBool (σ (e j))) • (EuclideanSpace.basisFun (Fin d) ℝ (e j))⟫_ℝ +
      ‖(sBool (σ (e j))) • (EuclideanSpace.basisFun (Fin d) ℝ (e j))‖ ^ 2 = 2
    rw [hni, hnj, hinner]; ring
  rw [← Real.sqrt_sq dist_nonneg, hsq]

/-- Each facet of the standard cross-polytope is inscribed in the intersection of $S^{d-1}$ with a
hyperplane at distance $1 / \sqrt{d}$ from the origin. -/
theorem exists_unitNormal_stdCrossPolytope_facet {d : ℕ} (hd : 2 ≤ d) (σ : Fin d → Bool) :
    ∃ z : UnitSphere d,
      ∀ j : Fin ((d - 1) + 1),
        ‖(antipodalFacetSimplex hd
          (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent σ).points j‖ = 1 ∧
        ⟪(z : Euc d),
          (antipodalFacetSimplex hd
            (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent σ).points j⟫_ℝ =
          1 / Real.sqrt d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let z : UnitSphere d :=
    ⟨WithLp.toLp 2 (fun i : Fin d ↦ sBool (σ i) / Real.sqrt d), by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖WithLp.toLp 2 (fun i : Fin d ↦ sBool (σ i) / Real.sqrt d)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ i : Fin d, ‖sBool (σ i) / Real.sqrt d‖ ^ 2 = 1 / (d : ℝ) := fun i ↦ by
          rw [Real.norm_eq_abs, sq_abs, div_pow, show sBool (σ i) ^ 2 = 1 by
            rw [sq]; exact sBool_sq (σ i), Real.sq_sqrt hd_pos.le]
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_one_div_cancel hd_pos.ne'
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin d ↦ sBool (σ i) / Real.sqrt d))]⟩
  refine ⟨z, fun j ↦ ?_⟩
  let e := finPredSuccEquiv (by omega : 1 ≤ d)
  have horth := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal
  constructor
  · rw [antipodalFacetSimplex_points]
    change ‖sBool (σ (e j)) • (EuclideanSpace.basisFun (Fin d) ℝ (e j))‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_sBool, horth.1 (e j), mul_one]
  · rw [antipodalFacetSimplex_points]
    change ⟪(z : Euc d), sBool (σ (e j)) • (EuclideanSpace.basisFun (Fin d) ℝ (e j))⟫_ℝ =
      1 / Real.sqrt d
    rw [real_inner_smul_right, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    simp only [one_mul, RCLike.conj_to_real, z]
    rw [mul_div_assoc', sBool_sq]

/-- Any regular $(d - 1)$-simplex inscribed in $S^{d-1} \cap \{x : \langle z, x \rangle =
1 / \sqrt{d}\}$ has mutually orthogonal vertices. -/
theorem inner_eq_zero_of_isRegularSimplex_height_inv_sqrt {d : ℕ} (hd : 2 ≤ d)
    (Y : Affine.Simplex ℝ (Euc d) (d - 1)) (z : UnitSphere d)
    (hY_sphere : ∀ i, ‖Y.points i‖ = 1)
    (hY_plane : ∀ i, ⟪(z : Euc d), Y.points i⟫_ℝ = 1 / Real.sqrt d)
    (hreg : IsRegularSimplex Y) :
    ∀ i j, i ≠ j → ⟪Y.points i, Y.points j⟫_ℝ = 0 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hinv_sq : 1 / Real.sqrt d * (1 / Real.sqrt d) = 1 / (d : ℝ) := by
    rw [← sq, div_pow, one_pow, Real.sq_sqrt hd_pos.le]
  obtain ⟨c, _, hc_dist⟩ := (isRegularSimplex_iff Y).mp hreg
  have hinner_const : ∀ i j, i ≠ j → ⟪Y.points i, Y.points j⟫_ℝ = 1 - c ^ 2 / 2 := fun i j hij ↦ by
    have hsq : dist (Y.points i) (Y.points j) ^ 2 = c ^ 2 := by rw [hc_dist i j hij]
    rw [dist_eq_norm, norm_sub_sq_real, hY_sphere i, hY_sphere j] at hsq; linarith
  let w : Fin ((d - 1) + 1) → Euc d := fun i ↦ Y.points i - (1 / Real.sqrt d) • (z : Euc d)
  have hz_norm : ‖(z : Euc d)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hw_orth : ∀ i, ⟪(z : Euc d), w i⟫_ℝ = 0 := fun i ↦ by
    dsimp [w]
    rw [inner_sub_right, hY_plane i, real_inner_smul_right, real_inner_self_eq_norm_sq, hz_norm]
    ring
  have hw_norm_sq : ∀ i, ‖w i‖ ^ 2 = 1 - 1 / (d : ℝ) := fun i ↦ by
    dsimp [w]
    rw [norm_sub_sq_real, hY_sphere i, norm_smul, hz_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity), real_inner_smul_right, real_inner_comm, hY_plane i,
      div_pow, one_pow, Real.sq_sqrt hd_pos.le]
    nlinarith
  set γ : ℝ := 1 - c ^ 2 / 2 - 1 / (d : ℝ)
  have hw_inner : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ = γ := fun i j hij ↦ by
    dsimp [w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner_const i j hij,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (z : Euc d) (Y.points i), hY_plane i, hY_plane j,
      real_inner_self_eq_norm_sq, hz_norm]
    dsimp [γ]; nlinarith
  let W : Euc d := ∑ i : Fin ((d - 1) + 1), w i
  have hW_mem : W ∈ (ℝ ∙ (z : Euc d))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    dsimp [W]
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_comm, hw_orth i]
  have hinner_w_W : ∀ i : Fin ((d - 1) + 1),
      ⟪w i, W⟫_ℝ = (1 - 1 / (d : ℝ)) + ((d : ℝ) - 1) * γ := fun i ↦ by
    dsimp [W]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      real_inner_self_eq_norm_sq, hw_norm_sq i]
    congr 1
    have hcard : (Finset.univ.erase i).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    calc
      ∑ j ∈ Finset.univ.erase i, ⟪w i, w j⟫_ℝ
          = ∑ _j ∈ Finset.univ.erase i, γ :=
              Finset.sum_congr rfl fun j hj ↦ hw_inner i j (Finset.mem_erase.mp hj).1.symm
      _ = ((d : ℝ) - 1) * γ := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub (by omega : 1 ≤ d),
                Nat.cast_one]
  let v : Fin (d - 1) → Euc d := fun k ↦ Y.points k.succ - Y.points 0
  have hv_sub : Submodule.span ℝ (Set.range v) ≤ (ℝ ∙ (z : Euc d))ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    dsimp [v]
    rw [inner_sub_left, real_inner_comm (z : Euc d) (Y.points k.succ),
      real_inner_comm (z : Euc d) (Y.points 0), hY_plane k.succ, hY_plane 0, sub_self]
  have hspan_eq : Submodule.span ℝ (Set.range v) = (ℝ ∙ (z : Euc d))ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq hv_sub ?_
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = d - 1 := by
      rw [finrank_span_eq_card Y.linearIndependent_points_succ_sub_zero, Fintype.card_fin]
    have hz_ne : (z : Euc d) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (z : Euc d))
    have h3 : Module.finrank ℝ (ℝ ∙ (z : Euc d)) = 1 := finrank_span_singleton hz_ne
    have h4 : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    omega
  have hW_orth_v : W ∈ (Submodule.span ℝ (Set.range v))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨k, rfl⟩
    have hv_eq : v k = w k.succ - w 0 := by dsimp [v, w]; abel
    rw [hv_eq, inner_sub_left, hinner_w_W k.succ, hinner_w_W 0, sub_self]
  have hW_zero : W = 0 := inner_self_eq_zero.mp ((hspan_eq ▸ hW_orth_v) W hW_mem)
  have hsum_zero : ∑ i : Fin ((d - 1) + 1), ⟪w i, W⟫_ℝ = 0 := by
    rw [← sum_inner, show ∑ i : Fin ((d - 1) + 1), w i = W from rfl, hW_zero, inner_zero_left]
  have hconst_zero : (1 - 1 / (d : ℝ)) + ((d : ℝ) - 1) * γ = 0 := by
    have hcard_eq : (((d - 1) + 1 : ℕ) : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
    have hval : ∑ i : Fin ((d - 1) + 1), ⟪w i, W⟫_ℝ =
        (d : ℝ) * ((1 - 1 / (d : ℝ)) + ((d : ℝ) - 1) * γ) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hinner_w_W i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hcard_eq]
    rw [hval] at hsum_zero
    exact (mul_eq_zero.mp hsum_zero).resolve_left hd_pos.ne'
  have hγ : γ = -(1 / (d : ℝ)) := by
    have hfac : ((d : ℝ) - 1) * (1 / (d : ℝ) + γ) = 0 := by
      have : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) * (1 / (d : ℝ)) := by field_simp [hd_pos.ne']
      linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left hd_sub_pos.ne']
  intro i j hij
  rw [hinner_const i j hij]; dsimp [γ] at hγ; linarith

/-- If an antipodal $2d$-point configuration on $S^{d-1}$ contains the vertices of a regular
$(d - 1)$-simplex lying in a hyperplane at distance $1 / \sqrt{d}$ from the origin, then the
configuration is a regular cross-polytope. -/
theorem isRegularCrossPolytope_of_regular_facet_height_inv_sqrt {d : ℕ} (hd : 2 ≤ d)
    {ω : Fin (2 * d) → UnitSphere d}
    (Y : Affine.Simplex ℝ (Euc d) (d - 1)) (z : UnitSphere d)
    (hY_sub : ∀ j, Y.points j ∈ Set.range fun i ↦ (ω i : Euc d))
    (hY_plane : ∀ j, ⟪(z : Euc d), Y.points j⟫_ℝ = 1 / Real.sqrt d)
    (hreg : IsRegularSimplex Y) (hant : IsAntipodal ω) :
    IsRegularCrossPolytope (Set.range fun i ↦ (ω i : Euc d)) := by
  have hY_sphere : ∀ j, ‖Y.points j‖ = 1 := fun j ↦ by
    rcases hY_sub j with ⟨i, hi⟩
    rw [← hi]; exact mem_sphere_zero_iff_norm.mp (ω i).2
  have horth_Y :=
    inner_eq_zero_of_isRegularSimplex_height_inv_sqrt hd Y z hY_sphere hY_plane hreg
  let e := (finPredSuccEquiv (by omega : 1 ≤ d)).symm
  let a : Fin d → Euc d := fun i ↦ Y.points (e i)
  have ha_orth : Orthonormal ℝ a := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [a, hY_sphere (e i)]
    · simp [a, hij, horth_Y (e i) (e j) (fun h ↦ hij (e.injective h))]
  have ha_li : LinearIndependent ℝ a := ha_orth.linearIndependent
  let b : OrthonormalBasis (Fin d) ℝ (Euc d) :=
    (basisOfLinIndep (by omega) ha_li).toOrthonormalBasis (by
      simpa [basisOfLinIndep] using ha_orth)
  have hb_apply : ∀ i : Fin d, (b i : Euc d) = a i := fun i ↦ by simp [b, basisOfLinIndep]
  rw [isRegularCrossPolytope_iff]
  refine ⟨b, ?_⟩
  simpa [hb_apply] using
    range_eq_union_neg_of_antipodal_subset ha_li hant fun i ↦ hY_sub (e i)

end StandardFacetAndOrthogonality

end Papers.arxiv_2210_12472
