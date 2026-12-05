module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander O. Ivanov and Alexey A. Tuzhilin, "Calculating Gromov-Hausdorff Distance by means of
Borsuk Number", arXiv:2203.04030 (https://arxiv.org/abs/2203.04030, 2022). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Topology.BorsukUlam.KuhnParity
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# Bacon's Equivalence, Diametrical Lusternik–Schnirelmann Spaces, and the Intrinsic Sphere

This module formalizes Bacon's topological equivalence between the Borsuk–Ulam coincidence property
and the Lusternik–Schnirelmann closed-covering property for normal spaces equipped with a free
continuous involution, introduces diametrical involutions and diametrical Lusternik–Schnirelmann
spaces ($\mathrm{dLS}_n$-spaces), and constructs the standard $n$-sphere $S^n(R)$ endowed with its
intrinsic geodesic (central-angle) metric together with its Riemannian metric bridge, Borsuk–Ulam
property, $\mathrm{dLS}_{n+1}$ property, and antipodal-free closed covering of strictly smaller
diameter.

## Main declarations

* `Papers.arxiv_2203_04030.exists_closed_cover_sphere_antipodal_disjoint`: covering of the unit
  sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` (`0 < n`) by `n + 1` closed sets none of
  which contains a pair of antipodal points.
* `Papers.arxiv_2203_04030.IsFreeContinuousInvolution` and
  `Papers.arxiv_2203_04030.bacon_antipodal_iff_closed_cover`: free continuous involutions and
  Bacon's equivalence between continuous coincidence maps into $\mathbb{R}^n$ and closed
  $(n + 1)$-coverings on normal spaces.
* `Papers.arxiv_2203_04030.IsDiametricalInvolution`, `Papers.arxiv_2203_04030.IsDLSSpace`,
  `Papers.arxiv_2203_04030.isDLSSpace_iff_fin`, `Papers.arxiv_2203_04030.IsDLSSpace.mono`,
  `Papers.arxiv_2203_04030.isDLSSpace_succ_of_diametrical_involution`, and
  `Papers.arxiv_2203_04030.isDLSSpace_of_diametrical_involution`: diametrical involutions,
  $\mathrm{dLS}_n$-spaces, finite-index characterization, monotonicity, and derivation from
  Bacon's theorem.
* `Papers.arxiv_2203_04030.IntrinsicSphere`: the standard $n$-sphere $S^n(R)$ in
  `EuclideanSpace ℝ (Fin (n + 1))` equipped with its intrinsic geodesic metric `|R| * angle p q`
  and induced sphere topology, along with
  `Papers.arxiv_2203_04030.IntrinsicSphere.homeomorphSphere`,
  `Papers.arxiv_2203_04030.IntrinsicSphere.dist_eq_sphericalDist`,
  `Papers.arxiv_2203_04030.IntrinsicSphere.dist_neg_self`, and
  `Papers.arxiv_2203_04030.IntrinsicSphere.diam_univ`.
* `Papers.arxiv_2203_04030.riemannianEDist_unitSphere_eq_angle`,
  `Papers.arxiv_2203_04030.riemannianEDist_euclideanUnitSphere_eq_angle`, and
  `Papers.arxiv_2203_04030.IntrinsicSphere.edist_eq_mul_riemannianEDist`: identification of the
  intrinsic central-angle distance with the Riemannian geodesic distance of the round sphere for
  `1 ≤ n`.
* `Papers.arxiv_2203_04030.IntrinsicSphere.exists_apply_neg_eq_of_continuous`,
  `Papers.arxiv_2203_04030.IntrinsicSphere.isDLSSpace_succ`, and
  `Papers.arxiv_2203_04030.IntrinsicSphere.exists_closed_cover_diam_lt`: the Borsuk–Ulam
  theorem on $S^n(R)$, proof that $S^n(R)$ is a $\mathrm{dLS}_{n+1}$-space for all
  $n \in \mathbb{N}$ and $R > 0$, and closed $(n + 2)$-covering of $S^n(R)$ by sets of diameter
  strictly less than $\mathrm{diam}\,S^n(R)$.

## Source correspondence

* `main.tex` (`arXiv:2203.04030`), Section 4, lines 470–492:
  - Theorem 4.3 (lines 472–478): `IsFreeContinuousInvolution`,
    `bacon_antipodal_iff_closed_cover`, `exists_closed_cover_sphere_antipodal_disjoint`.
  - Diametrical involutions and $\mathrm{dLS}_n$-spaces (lines 480–482):
    `IsDiametricalInvolution`, `IsDLSSpace`, `isDLSSpace_iff_fin`, `IsDLSSpace.mono`,
    `isDLSSpace_succ_of_diametrical_involution`, `isDLSSpace_of_diametrical_involution`.
  - Standard $n$-sphere $S^n(R)$ with intrinsic metric (line 488): `IntrinsicSphere`,
    `IntrinsicSphere.diam_univ`, `riemannianEDist_unitSphere_eq_angle`,
    `riemannianEDist_euclideanUnitSphere_eq_angle`,
    `IntrinsicSphere.edist_eq_mul_riemannianEDist`,
    `IntrinsicSphere.exists_apply_neg_eq_of_continuous`, `IntrinsicSphere.isDLSSpace_succ`,
    `IntrinsicSphere.exists_closed_cover_diam_lt`.
-/

@[expose] public section

open scoped Bundle Cardinal ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### Antipodal-Free Closed Coverings of the Unit Euclidean Sphere -/

namespace Papers.arxiv_2203_04030

open Metric TopologicalSpace

/-- For any positive integer `n`, the unit sphere `sphere (0 : EuclideanSpace ℝ (Fin n)) 1` admits
a closed covering by `n + 1` sets none of which contains a pair of antipodal points. -/
theorem exists_closed_cover_sphere_antipodal_disjoint {n : ℕ} (hn : 0 < n) :
    ∃ F : Fin (n + 1) → Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (∀ i, IsClosed (F i)) ∧ (⋃ i, F i) = Set.univ ∧ ∀ i y, y ∈ F i → -y ∉ F i := by
  let δ : ℝ := 1 / (2 * (n : ℝ) ^ 2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hδ_pos : 0 < δ := by positivity
  let φ : Fin (n + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
    Fin.lastCases (fun v ↦ -∑ k : Fin n, v k) (fun k v ↦ v k)
  have hcoord_cont : ∀ k : Fin n, Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) :=
    fun k ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k
  have hsum_cont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, v k) := by
    have hclm : (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, v k) =
        ⇑(∑ k : Fin n, EuclideanSpace.proj k) := by ext v; simp
    exact hclm ▸ ContinuousLinearMap.continuous _
  have hφ_cont : ∀ i : Fin (n + 1), Continuous (φ i) :=
    Fin.lastCases (by simpa [φ] using hsum_cont.neg) (fun k ↦ by simpa [φ] using hcoord_cont k)
  have hφ_neg : ∀ (i : Fin (n + 1)) (v : EuclideanSpace ℝ (Fin n)), φ i (-v) = -φ i v := fun i v ↦
    Fin.lastCases (by simp [φ, Finset.sum_neg_distrib]) (fun _ ↦ by simp [φ]) i
  let F : Fin (n + 1) → Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    fun i ↦ {y | δ ≤ φ i (y : EuclideanSpace ℝ (Fin n))}
  refine ⟨F, fun i ↦ isClosed_le continuous_const ((hφ_cont i).comp continuous_subtype_val), ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.2 fun y ↦ ?_
    by_contra hy
    have hlt : ∀ i : Fin (n + 1), φ i (y : EuclideanSpace ℝ (Fin n)) < δ := fun i ↦
      lt_of_not_ge fun hmem ↦ hy (Set.mem_iUnion.2 ⟨i, hmem⟩)
    have hk_lt : ∀ k : Fin n, (y : EuclideanSpace ℝ (Fin n)) k < δ := fun k ↦ by
      simpa [φ] using hlt k.castSucc
    have hsum_lt : -∑ k : Fin n, (y : EuclideanSpace ℝ (Fin n)) k < δ := by
      simpa [φ] using hlt (Fin.last n)
    have habs : ∀ k : Fin n, |(y : EuclideanSpace ℝ (Fin n)) k| ≤ (n : ℝ) * δ := by
      intro k
      have hle_sum : δ - (y : EuclideanSpace ℝ (Fin n)) k ≤
          ∑ j : Fin n, (δ - (y : EuclideanSpace ℝ (Fin n)) j) :=
        Finset.single_le_sum (fun j _ ↦ (sub_pos.2 (hk_lt j)).le) (Finset.mem_univ k)
      have hsum_eq : (∑ j : Fin n, (δ - (y : EuclideanSpace ℝ (Fin n)) j)) =
          (n : ℝ) * δ - ∑ j : Fin n, (y : EuclideanSpace ℝ (Fin n)) j := by
        simp [Finset.sum_sub_distrib]
      have h1 : 1 * δ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hn_one hδ_pos.le
      exact abs_le.2 ⟨by linarith, by linarith [hk_lt k]⟩
    have hnorm_sq : ∑ k : Fin n, ((y : EuclideanSpace ℝ (Fin n)) k) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 y.2, one_pow]
    have hsq_le : ∑ k : Fin n, ((y : EuclideanSpace ℝ (Fin n)) k) ^ 2 ≤
        (n : ℝ) * ((n : ℝ) * δ) ^ 2 := by
      calc ∑ k : Fin n, ((y : EuclideanSpace ℝ (Fin n)) k) ^ 2
          ≤ ∑ _k : Fin n, ((n : ℝ) * δ) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [← sq_abs, sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) (habs k)
        _ = (n : ℝ) * ((n : ℝ) * δ) ^ 2 := by simp
    have hval : (n : ℝ) * ((n : ℝ) * δ) ^ 2 = 1 / (4 * (n : ℝ)) := by
      dsimp [δ]; field_simp [hn_pos.ne']; ring
    have hlt_one : (1 : ℝ) / (4 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  · intro i y hy hnegy
    have h1 : δ ≤ φ i (y : EuclideanSpace ℝ (Fin n)) := hy
    change δ ≤ φ i ((-y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n))
      at hnegy
    rw [coe_neg_sphere, hφ_neg] at hnegy
    linarith

/-! ### Free Continuous Involutions and Bacon's Equivalence -/

section FreeContinuousInvolution

variable {X : Type*} [TopologicalSpace X]

/-- A map `A : X → X` on a topological space `X` is a free continuous involution if `A` is
continuous, involutive (`A (A x) = x` for all `x`), and fixed-point-free (`A x ≠ x` for all `x`). -/
def IsFreeContinuousInvolution (A : X → X) : Prop :=
  Continuous A ∧ Function.Involutive A ∧ ∀ x : X, A x ≠ x

/-- Definitional unfolding of `IsFreeContinuousInvolution`. -/
theorem isFreeContinuousInvolution_def (A : X → X) :
    IsFreeContinuousInvolution A = (Continuous A ∧ Function.Involutive A ∧ ∀ x : X, A x ≠ x) :=
  rfl

@[simp, grind =]
theorem isFreeContinuousInvolution_iff {A : X → X} :
    IsFreeContinuousInvolution A ↔ Continuous A ∧ Function.Involutive A ∧ ∀ x : X, A x ≠ x :=
  Iff.rfl

/-- Bacon's theorem: for a normal topological space `X` equipped with a free continuous involution
`A : X → X` and a positive integer `n`, every continuous map `f : X → EuclideanSpace ℝ (Fin n)`
identifies some orbit pair `f (A x) = f x` if and only if every closed covering of `X` by `n + 1`
sets contains at least one member holding both `x` and `A x` for some `x : X`. -/
theorem bacon_antipodal_iff_closed_cover [NormalSpace X] {A : X → X}
    (hA : IsFreeContinuousInvolution A) {n : ℕ} (hn : 0 < n) :
    (∀ f : X → EuclideanSpace ℝ (Fin n), Continuous f → ∃ x : X, f (A x) = f x) ↔
      (∀ C : Fin (n + 1) → Set X, (∀ i, IsClosed (C i)) → (⋃ i, C i) = Set.univ →
        ∃ i : Fin (n + 1), ∃ x : X, x ∈ C i ∧ A x ∈ C i) := by
  constructor
  · intro hbu C hC huniv
    by_contra! hno
    have hury : ∀ j : Fin n, ∃ g : C(X, ℝ),
        Set.EqOn g 0 (C j.castSucc) ∧ Set.EqOn g 1 (A ⁻¹' C j.castSucc) := by
      intro j
      obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed
        (hC j.castSucc) ((hC j.castSucc).preimage hA.1)
        (Set.disjoint_left.2 fun x hx hAx ↦ hno j.castSucc x hx hAx)
      exact ⟨g, hg0, hg1⟩
    choose g hg0 hg1 using hury
    let f : X → EuclideanSpace ℝ (Fin n) := fun x ↦ WithLp.toLp 2 (fun j ↦ g j x)
    have hf_cont : Continuous f := by
      rw [← (EuclideanSpace.equiv (Fin n) ℝ).comp_continuous_iff, continuous_pi_iff]
      intro j
      exact (g j).continuous
    obtain ⟨x₀, hx₀⟩ := hbu f hf_cont
    have hgj_eq : ∀ j : Fin n, g j (A x₀) = g j x₀ := fun j ↦
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hx₀
    have hnot_cast : ∀ (y : X), (∀ j : Fin n, g j (A y) = g j y) →
        ∀ j : Fin n, y ∉ C j.castSucc := by
      intro y hy j hyC
      have hAy : A y ∈ A ⁻¹' C j.castSucc := by
        change A (A y) ∈ C j.castSucc
        rwa [hA.2.1 y]
      have h0 : g j y = 0 := hg0 j hyC
      have h1 : g j (A y) = 1 := hg1 j hAy
      linarith [hy j]
    have hx₀_not : ∀ j : Fin n, x₀ ∉ C j.castSucc := hnot_cast x₀ hgj_eq
    have hAx₀_not : ∀ j : Fin n, A x₀ ∉ C j.castSucc :=
      hnot_cast (A x₀) (fun j ↦ by rw [hA.2.1 x₀, hgj_eq j])
    have hmem_last : ∀ y : X, (∀ j : Fin n, y ∉ C j.castSucc) → y ∈ C (Fin.last n) := by
      intro y hy_not
      have hy_univ : y ∈ ⋃ i : Fin (n + 1), C i := huniv.symm ▸ Set.mem_univ y
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy_univ
      refine Fin.lastCases (fun h ↦ h) (fun j hj ↦ False.elim (hy_not j hj)) i hi
    exact hno (Fin.last n) x₀ (hmem_last x₀ hx₀_not) (hmem_last (A x₀) hAx₀_not)
  · intro hcov f hf
    by_contra! hne
    obtain ⟨F, hF_closed, hF_univ, hF_disj⟩ :=
      exists_closed_cover_sphere_antipodal_disjoint hn
    have hsub_ne : ∀ x : X, f x - f (A x) ≠ 0 := fun x ↦ sub_ne_zero.2 (hne x).symm
    have hnorm_ne : ∀ x : X, ‖f x - f (A x)‖ ≠ 0 := fun x ↦ norm_ne_zero_iff.2 (hsub_ne x)
    let h : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun x ↦
      ⟨‖f x - f (A x)‖⁻¹ • (f x - f (A x)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (hnorm_ne x)]⟩
    have hh_cont : Continuous h := by
      have hdiff : Continuous (fun x : X ↦ f x - f (A x)) := hf.sub (hf.comp hA.1)
      exact Continuous.subtype_mk ((hdiff.norm.inv₀ hnorm_ne).smul hdiff) _
    have hh_anti : ∀ x : X, h (A x) = -h x := by
      intro x
      apply Subtype.ext
      change ‖f (A x) - f (A (A x))‖⁻¹ • (f (A x) - f (A (A x))) =
        -(‖f x - f (A x)‖⁻¹ • (f x - f (A x)))
      rw [hA.2.1 x, norm_sub_rev (f (A x)) (f x),
        show f (A x) - f x = -(f x - f (A x)) by abel, smul_neg]
    let C : Fin (n + 1) → Set X := fun i ↦ h ⁻¹' F i
    have hC_closed : ∀ i, IsClosed (C i) := fun i ↦ (hF_closed i).preimage hh_cont
    have hC_univ : (⋃ i, C i) = Set.univ := by
      rw [← Set.preimage_iUnion, hF_univ, Set.preimage_univ]
    obtain ⟨i, x, hx, hAx⟩ := hcov C hC_closed hC_univ
    have hneg_mem : -h x ∈ F i := by
      have hAx' : h (A x) ∈ F i := hAx
      rwa [hh_anti x] at hAx'
    exact hF_disj i (h x) hx hneg_mem

end FreeContinuousInvolution

/-! ### Diametrical Involutions and $\mathrm{dLS}_n$-Spaces -/

section DLSSpace

universe u

/-- An involution `A : X → X` on a pseudometric space `X` is diametrical if `A (A x) = x` and
`dist x (A x) = diam (Set.univ : Set X)` for every `x : X`. -/
def IsDiametricalInvolution {X : Type*} [PseudoMetricSpace X] (A : X → X) : Prop :=
  Function.Involutive A ∧ ∀ x : X, dist x (A x) = diam (Set.univ : Set X)

/-- Definitional unfolding of `IsDiametricalInvolution`. -/
theorem isDiametricalInvolution_def {X : Type*} [PseudoMetricSpace X] (A : X → X) :
    IsDiametricalInvolution A =
      (Function.Involutive A ∧ ∀ x : X, dist x (A x) = diam (Set.univ : Set X)) :=
  rfl

@[simp, grind =]
theorem isDiametricalInvolution_iff {X : Type*} [PseudoMetricSpace X] {A : X → X} :
    IsDiametricalInvolution A ↔
      Function.Involutive A ∧ ∀ x : X, dist x (A x) = diam (Set.univ : Set X) :=
  Iff.rfl

/-- A pseudometric space `X` is a diametrical `n`-space of Lusternik–Schnirelmann
(`IsDLSSpace n X`, written $\mathrm{dLS}_n$ in the literature) if `X` is bounded and every closed
covering of `X` of cardinality at most `n` contains a member holding two points at distance equal
to `diam (Set.univ : Set X)`. -/
def IsDLSSpace (n : ℕ) (X : Type u) [PseudoMetricSpace X] : Prop :=
  BoundedSpace X ∧
    ∀ (I : Type u) (C : I → Set X), #I ≤ (n : Cardinal.{u}) → (∀ i, IsClosed (C i)) →
      (⋃ i, C i) = Set.univ →
      ∃ i : I, ∃ x ∈ C i, ∃ x' ∈ C i, dist x x' = diam (Set.univ : Set X)

/-- Definitional unfolding of `IsDLSSpace`. -/
theorem isDLSSpace_def (n : ℕ) (X : Type u) [PseudoMetricSpace X] :
    IsDLSSpace n X =
      (BoundedSpace X ∧
        ∀ (I : Type u) (C : I → Set X), #I ≤ (n : Cardinal.{u}) → (∀ i, IsClosed (C i)) →
          (⋃ i, C i) = Set.univ →
          ∃ i : I, ∃ x ∈ C i, ∃ x' ∈ C i, dist x x' = diam (Set.univ : Set X)) :=
  rfl

@[simp, grind =]
theorem isDLSSpace_iff {n : ℕ} {X : Type u} [PseudoMetricSpace X] :
    IsDLSSpace n X ↔
      BoundedSpace X ∧
        ∀ (I : Type u) (C : I → Set X), #I ≤ (n : Cardinal.{u}) → (∀ i, IsClosed (C i)) →
          (⋃ i, C i) = Set.univ →
          ∃ i : I, ∃ x ∈ C i, ∃ x' ∈ C i, dist x x' = diam (Set.univ : Set X) :=
  Iff.rfl

/-- Every $\mathrm{dLS}_n$-space is a bounded metric space. -/
theorem IsDLSSpace.boundedSpace {n : ℕ} {X : Type u} [PseudoMetricSpace X] (h : IsDLSSpace n X) :
    BoundedSpace X :=
  h.1

/-- Characterization of `IsDLSSpace n X` in terms of closed coverings indexed by `Fin n`. -/
theorem isDLSSpace_iff_fin {n : ℕ} {X : Type u} [PseudoMetricSpace X] :
    IsDLSSpace n X ↔
      BoundedSpace X ∧
        ∀ C : Fin n → Set X, (∀ i, IsClosed (C i)) → (⋃ i, C i) = Set.univ →
          ∃ i : Fin n, ∃ x ∈ C i, ∃ x' ∈ C i, dist x x' = diam (Set.univ : Set X) := by
  constructor
  · rintro ⟨hbdd, hcov⟩
    refine ⟨hbdd, fun C hC huniv ↦ ?_⟩
    let C' : ULift.{u} (Fin n) → Set X := fun j ↦ C j.down
    have hcard : #(ULift.{u} (Fin n)) ≤ (n : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
    have hC' : ∀ j, IsClosed (C' j) := fun j ↦ hC j.down
    have huniv' : (⋃ j, C' j) = Set.univ := by
      refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (huniv.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion.2 ⟨ULift.up i, hi⟩
    obtain ⟨j, x, hx, x', hx', hd⟩ := hcov (ULift.{u} (Fin n)) C' hcard hC' huniv'
    exact ⟨j.down, x, hx, x', hx', hd⟩
  · rintro ⟨hbdd, hfin⟩
    refine ⟨hbdd, fun I C hcard hC huniv ↦ ?_⟩
    classical
    have hcard' : #I ≤ #(ULift.{u} (Fin n)) := by
      rwa [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast]
    obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hcard'
    let e : I → Fin n := fun i ↦ (f i).down
    have he : Function.Injective e := fun i₁ i₂ h ↦ f.injective (ULift.ext h)
    let D : Fin n → Set X := fun j ↦ if h : ∃ i : I, e i = j then C h.choose else ∅
    have hD_closed : ∀ j : Fin n, IsClosed (D j) := by
      intro j
      dsimp only [D]
      split_ifs with h
      · exact hC h.choose
      · exact isClosed_empty
    have hDe : ∀ i : I, D (e i) = C i := by
      intro i
      dsimp only [D]
      split_ifs with hex
      · rw [he hex.choose_spec]
      · exact False.elim (hex ⟨i, rfl⟩)
    have hD_univ : (⋃ j : Fin n, D j) = Set.univ := by
      refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
      have hx : x ∈ ⋃ i : I, C i := huniv.symm ▸ Set.mem_univ x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨e i, by rwa [hDe i]⟩
    obtain ⟨j, x, hx, x', hx', hd⟩ := hfin D hD_closed hD_univ
    dsimp only [D] at hx hx'
    split_ifs at hx hx' with hex
    · exact ⟨hex.choose, x, hx, x', hx', hd⟩
    · exact False.elim hx

/-- Monotonicity of the $\mathrm{dLS}_n$ property: if `m ≤ n` and `X` is a $\mathrm{dLS}_n$-space,
then `X` is a $\mathrm{dLS}_m$-space. -/
theorem IsDLSSpace.mono {m n : ℕ} {X : Type u} [PseudoMetricSpace X] (hmn : m ≤ n)
    (h : IsDLSSpace n X) : IsDLSSpace m X :=
  ⟨h.1, fun I C hcard ↦ h.2 I C (hcard.trans (Nat.cast_le.2 hmn))⟩

/-- If `A : X → X` is a free continuous diametrical involution on a bounded metric space `X`,
`0 < n`, and every continuous map `f : X → EuclideanSpace ℝ (Fin n)` satisfies `f (A x) = f x` at
some point `x : X`, then `X` is a $\mathrm{dLS}_{n+1}$-space by Bacon's equivalence. -/
theorem isDLSSpace_succ_of_diametrical_involution {X : Type u} [MetricSpace X] [BoundedSpace X]
    {A : X → X} (hfree : IsFreeContinuousInvolution A)
    (hdiam : IsDiametricalInvolution A) {n : ℕ} (hn : 0 < n)
    (hbu : ∀ f : X → EuclideanSpace ℝ (Fin n), Continuous f → ∃ x : X, f (A x) = f x) :
    IsDLSSpace (n + 1) X := by
  rw [isDLSSpace_iff_fin]
  refine ⟨inferInstance, fun C hC huniv ↦ ?_⟩
  obtain ⟨i, x, hx, hAx⟩ :=
    (bacon_antipodal_iff_closed_cover hfree hn).1 hbu C hC huniv
  exact ⟨i, x, hx, A x, hAx, hdiam.2 x⟩

/-- If `A : X → X` is a free continuous diametrical involution on a bounded metric space `X`,
`0 < n`, and every continuous map `f : X → EuclideanSpace ℝ (Fin n)` satisfies `f (A x) = f x` at
some point `x : X`, then `X` is a $\mathrm{dLS}_n$-space. -/
theorem isDLSSpace_of_diametrical_involution {X : Type u} [MetricSpace X] [BoundedSpace X]
    {A : X → X} (hfree : IsFreeContinuousInvolution A)
    (hdiam : IsDiametricalInvolution A) {n : ℕ} (hn : 0 < n)
    (hbu : ∀ f : X → EuclideanSpace ℝ (Fin n), Continuous f → ∃ x : X, f (A x) = f x) :
    IsDLSSpace n X :=
  (isDLSSpace_succ_of_diametrical_involution hfree hdiam hn hbu).mono (Nat.le_succ n)

end DLSSpace

/-! ### Chordal–Intrinsic Estimates and the Standard $n$-Sphere $S^n(R)$ -/

section ChordArcHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma chord_eq_two_mul_radius_mul_sin_half_angle {R : ℝ} (hR : 0 ≤ R)
    (p q : sphere (0 : E) R) :
    dist p q = 2 * R * Real.sin (InnerProductGeometry.angle (p : E) (q : E) / 2) := by
  set θ := InnerProductGeometry.angle (p : E) (q : E)
  have hp : ‖(p : E)‖ = R := mem_sphere_zero_iff_norm.1 p.2
  have hq : ‖(q : E)‖ = R := mem_sphere_zero_iff_norm.1 q.2
  have hinner : ⟪(p : E), (q : E)⟫ = Real.cos θ * (R * R) := by
    have h := (InnerProductGeometry.cos_angle_mul_norm_mul_norm (p : E) (q : E)).symm
    rwa [hp, hq] at h
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsq : dist p q ^ 2 = (2 * R * Real.sin (θ / 2)) ^ 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hp, hq, hinner, hcos]
    ring
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (InnerProductGeometry.angle_nonneg _ _) zero_le_two)
      (by linarith [InnerProductGeometry.angle_le_pi (p : E) (q : E), Real.pi_pos])
  have hrhs_nonneg : 0 ≤ 2 * R * Real.sin (θ / 2) := by positivity
  nlinarith [dist_nonneg (x := p) (y := q)]

private lemma chord_le_sphericalDist {R : ℝ} (hR : 0 ≤ R) (p q : sphere (0 : E) R) :
    dist p q ≤ sphericalDist R p q := by
  set θ := InnerProductGeometry.angle (p : E) (q : E)
  have hθ : 0 ≤ θ / 2 := div_nonneg (InnerProductGeometry.angle_nonneg _ _) zero_le_two
  calc
    dist p q = 2 * R * Real.sin (θ / 2) := chord_eq_two_mul_radius_mul_sin_half_angle hR p q
    _ ≤ 2 * R * (θ / 2) := mul_le_mul_of_nonneg_left (Real.sin_le hθ) (by positivity)
    _ = sphericalDist R p q := by rw [sphericalDist_apply]; ring

private lemma mul_sphericalDist_le_chord {R : ℝ} (hR : 0 ≤ R) (p q : sphere (0 : E) R) :
    (2 / Real.pi) * sphericalDist R p q ≤ dist p q := by
  set θ := InnerProductGeometry.angle (p : E) (q : E)
  have hθ0 : 0 ≤ θ / 2 := div_nonneg (InnerProductGeometry.angle_nonneg _ _) zero_le_two
  have hθpi : θ / 2 ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_right (InnerProductGeometry.angle_le_pi _ _) zero_le_two
  calc
    (2 / Real.pi) * sphericalDist R p q
        = 2 * R * (2 / Real.pi * (θ / 2)) := by rw [sphericalDist_apply]; ring
    _ ≤ 2 * R * Real.sin (θ / 2) :=
        mul_le_mul_of_nonneg_left (Real.mul_le_sin hθ0 hθpi) (by positivity)
    _ = dist p q := (chord_eq_two_mul_radius_mul_sin_half_angle hR p q).symm

end ChordArcHelpers

/-- The standard `n`-dimensional sphere of radius `R` in `EuclideanSpace ℝ (Fin (n + 1))`
equipped with its intrinsic central-angle metric `|R| * angle p q`. -/
@[ext]
structure IntrinsicSphere (n : ℕ) (R : ℝ) : Type where
  /-- The underlying point on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R`. -/
  val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R

namespace IntrinsicSphere

private lemma isEmpty_of_neg {n : ℕ} {R : ℝ} (hR : R < 0) : IsEmpty (IntrinsicSphere n R) :=
  ⟨fun p ↦ by
    have hnorm : ‖(p.val : EuclideanSpace ℝ (Fin (n + 1)))‖ = R :=
      mem_sphere_zero_iff_norm.1 p.val.2
    linarith [norm_nonneg (p.val : EuclideanSpace ℝ (Fin (n + 1)))]⟩

private lemma val_eq_zero_of_radius_zero {n : ℕ} (p : IntrinsicSphere n 0) :
    (p.val : EuclideanSpace ℝ (Fin (n + 1))) = 0 :=
  norm_eq_zero.1 (mem_sphere_zero_iff_norm.1 p.val.2)

/-- Intrinsic central-angle `MetricSpace` structure on `IntrinsicSphere n R`, whose underlying
uniformity and topology agree definitionally with those induced from
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R`. -/
noncomputable instance instMetricSpace (n : ℕ) (R : ℝ) : MetricSpace (IntrinsicSphere n R) where
  dist p q :=
    |R| * InnerProductGeometry.angle
      (p.val : EuclideanSpace ℝ (Fin (n + 1))) (q.val : EuclideanSpace ℝ (Fin (n + 1)))
  dist_self p := by
    rcases lt_trichotomy R 0 with hR | rfl | hR
    · exact ((isEmpty_of_neg hR).false p).elim
    · simp
    · simpa [abs_of_pos hR, sphericalDist_apply] using sphericalDist_self hR.le p.val
  dist_comm p q := by
    simp only [InnerProductGeometry.angle_comm]
  dist_triangle p q r := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (InnerProductGeometry.angle_le_angle_add_angle _ _ _) (abs_nonneg R)
  eq_of_dist_eq_zero {p q} h := by
    rcases lt_trichotomy R 0 with hR | rfl | hR
    · exact ((isEmpty_of_neg hR).false p).elim
    · exact IntrinsicSphere.ext (Subtype.ext
        ((val_eq_zero_of_radius_zero p).trans (val_eq_zero_of_radius_zero q).symm))
    · rw [abs_of_pos hR, ← sphericalDist_apply, sphericalDist_eq_zero_iff hR] at h
      exact IntrinsicSphere.ext h
  toUniformSpace := UniformSpace.comap IntrinsicSphere.val inferInstance
  uniformity_dist := by
    rw [uniformity_comap, PseudoMetricSpace.uniformity_dist]
    simp only [Filter.comap_iInf, Filter.comap_principal]
    rcases lt_trichotomy R 0 with hR | rfl | hR
    · refine iInf_congr fun ε ↦ iInf_congr fun _ ↦ congrArg Filter.principal ?_
      exact Set.ext fun pq ↦ ((isEmpty_of_neg hR).false pq.1).elim
    · refine iInf_congr fun ε ↦ iInf_congr fun hε ↦ congrArg Filter.principal ?_
      refine Set.ext fun pq ↦ ?_
      have hpq : pq.1.val = pq.2.val := Subtype.ext
        ((val_eq_zero_of_radius_zero pq.1).trans (val_eq_zero_of_radius_zero pq.2).symm)
      change dist pq.1.val pq.2.val < ε ↔
        |(0 : ℝ)| * InnerProductGeometry.angle _ _ < ε
      simp [hpq, hε]
    · refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun ε hε ↦ ?_
        have hδ : 0 < (2 / Real.pi) * ε := mul_pos (div_pos two_pos Real.pi_pos) hε
        refine iInf₂_le_of_le ((2 / Real.pi) * ε) hδ (Filter.principal_mono.2 fun pq hpq ↦ ?_)
        have hpq' : dist pq.1.val pq.2.val < (2 / Real.pi) * ε := hpq
        change |R| * InnerProductGeometry.angle _ _ < ε
        rw [abs_of_pos hR, ← sphericalDist_apply]
        have hle := mul_sphericalDist_le_chord hR.le pq.1.val pq.2.val
        have hlt : (2 / Real.pi) * sphericalDist R pq.1.val pq.2.val < (2 / Real.pi) * ε :=
          hle.trans_lt hpq'
        exact lt_of_mul_lt_mul_left hlt (div_nonneg zero_le_two Real.pi_pos.le)
      · refine le_iInf₂ fun ε hε ↦ iInf₂_le_of_le ε hε (Filter.principal_mono.2 fun pq hpq ↦ ?_)
        have hpq' : |R| * InnerProductGeometry.angle
            (pq.1.val : EuclideanSpace ℝ (Fin (n + 1)))
            (pq.2.val : EuclideanSpace ℝ (Fin (n + 1))) < ε := hpq
        have hlt : sphericalDist R pq.1.val pq.2.val < ε := by
          simpa only [abs_of_pos hR, sphericalDist_apply] using hpq'
        exact (chord_le_sphericalDist hR.le pq.1.val pq.2.val).trans_lt hlt

/-- Definitional formula for the intrinsic distance on `IntrinsicSphere n R`. -/
theorem dist_def {n : ℕ} {R : ℝ} (p q : IntrinsicSphere n R) :
    dist p q = |R| * InnerProductGeometry.angle
      (p.val : EuclideanSpace ℝ (Fin (n + 1))) (q.val : EuclideanSpace ℝ (Fin (n + 1))) :=
  rfl

@[simp, grind =]
theorem dist_eq {n : ℕ} {R : ℝ} (p q : IntrinsicSphere n R) :
    dist p q = |R| * InnerProductGeometry.angle
      (p.val : EuclideanSpace ℝ (Fin (n + 1))) (q.val : EuclideanSpace ℝ (Fin (n + 1))) :=
  rfl

/-- For `0 ≤ R`, the distance on `IntrinsicSphere n R` coincides with `Metric.sphericalDist R` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R`. -/
theorem dist_eq_sphericalDist {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (p q : IntrinsicSphere n R) :
    dist p q = sphericalDist R p.val q.val := by
  rw [dist_eq, abs_of_nonneg hR, sphericalDist_apply]

/-- Canonical homeomorphism between `IntrinsicSphere n R` and the Euclidean sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R`. -/
def homeomorphSphere (n : ℕ) (R : ℝ) :
    IntrinsicSphere n R ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R where
  toFun := IntrinsicSphere.val
  invFun := IntrinsicSphere.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

/-- Definitional unfolding of `IntrinsicSphere.homeomorphSphere`. -/
theorem homeomorphSphere_def (n : ℕ) (R : ℝ) :
    homeomorphSphere n R =
      { toFun := IntrinsicSphere.val
        invFun := IntrinsicSphere.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_induced_dom
        continuous_invFun := continuous_induced_rng.2 continuous_id } :=
  rfl

@[simp, grind =]
theorem homeomorphSphere_apply (n : ℕ) (R : ℝ) (p : IntrinsicSphere n R) :
    homeomorphSphere n R p = p.val :=
  rfl

@[simp, grind =]
theorem homeomorphSphere_symm_apply (n : ℕ) (R : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R) :
    (homeomorphSphere n R).symm x = ⟨x⟩ :=
  rfl

/-- `IntrinsicSphere n R` is compact for all `n : ℕ` and `R : ℝ`. -/
instance instCompactSpace (n : ℕ) (R : ℝ) : CompactSpace (IntrinsicSphere n R) :=
  let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  (homeomorphSphere n R).symm.compactSpace

/-- `IntrinsicSphere n R` is a bounded metric space for all `n : ℕ` and `R : ℝ`. -/
instance instBoundedSpace (n : ℕ) (R : ℝ) : BoundedSpace (IntrinsicSphere n R) :=
  ⟨isCompact_univ.isBounded⟩

/-- Antipodal negation on `IntrinsicSphere n R`. -/
noncomputable instance instNeg (n : ℕ) (R : ℝ) : Neg (IntrinsicSphere n R) where
  neg p := ⟨-p.val⟩

@[simp, grind =]
theorem val_neg {n : ℕ} {R : ℝ} (p : IntrinsicSphere n R) : (-p).val = -p.val :=
  rfl

/-- Antipodal negation on `IntrinsicSphere n R` is involutive. -/
noncomputable instance instInvolutiveNeg (n : ℕ) (R : ℝ) :
    InvolutiveNeg (IntrinsicSphere n R) where
  neg_neg p := IntrinsicSphere.ext (neg_neg p.val)

/-- Antipodal negation on `IntrinsicSphere n R` is continuous. -/
instance instContinuousNeg (n : ℕ) (R : ℝ) : ContinuousNeg (IntrinsicSphere n R) where
  continuous_neg := continuous_induced_rng.2 (continuous_neg.comp continuous_induced_dom)

/-- For `0 ≤ R`, `IntrinsicSphere n R` is nonempty. -/
theorem nonempty_of_nonneg {n : ℕ} {R : ℝ} (hR : 0 ≤ R) : Nonempty (IntrinsicSphere n R) :=
  ⟨⟨⟨EuclideanSpace.single 0 R, by
    rw [mem_sphere_zero_iff_norm]
    simp [Real.norm_of_nonneg hR]⟩⟩⟩

/-- For `0 < R`, `IntrinsicSphere n R` has at least two distinct points. -/
theorem nontrivial_of_pos {n : ℕ} {R : ℝ} (hR : 0 < R) : Nontrivial (IntrinsicSphere n R) := by
  let p : IntrinsicSphere n R := ⟨⟨EuclideanSpace.single 0 R, by
    rw [mem_sphere_zero_iff_norm]
    simp [Real.norm_of_nonneg hR.le]⟩⟩
  refine ⟨⟨p, -p, fun h ↦ ?_⟩⟩
  have h0 : (p.val : EuclideanSpace ℝ (Fin (n + 1))) 0 =
      ((-p).val : EuclideanSpace ℝ (Fin (n + 1))) 0 :=
    congrArg (fun q : IntrinsicSphere n R ↦ (q.val : EuclideanSpace ℝ (Fin (n + 1))) 0) h
  simp only [p, val_neg, coe_neg_sphere, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte] at h0
  linarith

/-- For `0 ≤ R`, the intrinsic distance between any point `p : IntrinsicSphere n R` and its
antipode `-p` is `Real.pi * R`. -/
theorem dist_neg_self {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (p : IntrinsicSphere n R) :
    dist p (-p) = Real.pi * R := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · rw [dist_eq]
    simp
  · have hp_ne : (p.val : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
      intro h0
      have hnorm : ‖(p.val : EuclideanSpace ℝ (Fin (n + 1)))‖ = R :=
        mem_sphere_zero_iff_norm.1 p.val.2
      rw [h0, norm_zero] at hnorm
      exact hR_pos.ne hnorm
    rw [dist_eq, abs_of_pos hR_pos, val_neg, coe_neg_sphere,
      InnerProductGeometry.angle_self_neg_of_ne_zero hp_ne, mul_comm]

/-- For `0 ≤ R`, the intrinsic diameter of `IntrinsicSphere n R` equals `Real.pi * R`. -/
theorem diam_univ {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    diam (Set.univ : Set (IntrinsicSphere n R)) = Real.pi * R := by
  obtain ⟨p₀⟩ := nonempty_of_nonneg (n := n) hR
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (mul_nonneg Real.pi_pos.le hR) fun p _ q _ ↦ ?_
    rw [dist_eq_sphericalDist hR, mul_comm]
    exact sphericalDist_le_mul_pi hR p.val q.val
  · rw [← dist_neg_self hR p₀]
    exact dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ p₀) (Set.mem_univ (-p₀))

end IntrinsicSphere

/-! ### Riemannian Intrinsic Metric Bridge -/

section RiemannianBridge

private lemma angle_le_sum_range_of_unitSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ℝ → sphere (0 : E) 1) (τ : ℕ → ℝ) :
    ∀ k : ℕ, InnerProductGeometry.angle (γ (τ 0) : E) (γ (τ k) : E) ≤
      ∑ j ∈ Finset.range k, InnerProductGeometry.angle (γ (τ j) : E) (γ (τ (j + 1)) : E)
  | 0 => by
    have hne : (γ (τ 0) : E) ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_eq_of_mem_sphere])
    simp [InnerProductGeometry.angle_self hne]
  | k + 1 => by
    rw [Finset.sum_range_succ]
    exact (InnerProductGeometry.angle_le_angle_add_angle
      (γ (τ 0) : E) (γ (τ k) : E) (γ (τ (k + 1)) : E)).trans
      (add_le_add_left (angle_le_sum_range_of_unitSphere γ τ k) _)

private lemma pathELength_eq_sum_range {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (γ : ℝ → sphere (0 : E) 1) {τ : ℕ → ℝ} (hτ : Monotone τ) :
    ∀ k : ℕ, (∑ j ∈ Finset.range k, Manifold.pathELength (𝓡 n) γ (τ j) (τ (j + 1))) =
      Manifold.pathELength (𝓡 n) γ (τ 0) (τ k)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, pathELength_eq_sum_range γ hτ k]
    exact Manifold.pathELength_add (hτ (Nat.zero_le k)) (hτ (Nat.le_succ k))

private lemma exists_orthogonal_greatCircle_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n)
    (u v : sphere (0 : E) 1) :
    ∃ (q : sphere (0 : E) 1) (hpq : ⟪(u : E), (q : E)⟫ = 0),
      TauCeti.sphereGreatCircle u q hpq (InnerProductGeometry.angle (u : E) (v : E)) = v := by
  set θ := InnerProductGeometry.angle (u : E) (v : E)
  have hu_norm : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hv_norm : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have huv_cos : ⟪(u : E), (v : E)⟫ = Real.cos θ := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (u : E) (v : E)
    simpa [hu_norm, hv_norm, θ] using h.symm
  let w : E := (v : E) - Real.cos θ • (u : E)
  have huw : ⟪(u : E), w⟫ = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, hu_norm, huv_cos]
  have hw_norm : ‖w‖ = Real.sin θ := by
    have hsq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, hu_norm,
        hv_norm, mul_one, sq_abs, real_inner_comm, huv_cos]
      linarith [Real.sin_sq_add_cos_sq θ]
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _)
    nlinarith [norm_nonneg w]
  by_cases hw0 : w = 0
  · have hsin0 : Real.sin θ = 0 := by simpa [hw0] using hw_norm.symm
    have hv_eq : (v : E) = Real.cos θ • (u : E) := sub_eq_zero.1 hw0
    have : FiniteDimensional ℝ E :=
      Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = n + 1)
    have hu_ne : (u : E) ≠ 0 := norm_ne_zero_iff.1 (by simp [hu_norm])
    have hfin_orth : 0 < Module.finrank ℝ (ℝ ∙ (u : E))ᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : E))
      rw [finrank_span_singleton hu_ne, (Fact.out : Module.finrank ℝ E = n + 1)] at hsum
      omega
    have : Nontrivial (ℝ ∙ (u : E))ᗮ := Module.nontrivial_of_finrank_pos hfin_orth
    obtain ⟨z, hz⟩ := exists_ne (0 : (ℝ ∙ (u : E))ᗮ)
    have hz_ne : (z : E) ≠ 0 := Submodule.coe_eq_zero.not.2 hz
    have hzn : ‖(z : E)‖ ≠ 0 := norm_ne_zero_iff.2 hz_ne
    let q : sphere (0 : E) 1 := ⟨‖(z : E)‖⁻¹ • (z : E), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hzn]⟩
    have hpq : ⟪(u : E), (q : E)⟫ = 0 := by
      change ⟪(u : E), ‖(z : E)‖⁻¹ • (z : E)⟫ = 0
      rw [real_inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_right.1 z.2, mul_zero]
    refine ⟨q, hpq, Subtype.ext ?_⟩
    simp [TauCeti.coe_sphereGreatCircle, hsin0, hv_eq]
  · have hsin_ne : Real.sin θ ≠ 0 := by
      rw [← hw_norm]
      exact norm_ne_zero_iff.2 hw0
    let q : sphere (0 : E) 1 := ⟨(Real.sin θ)⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, ← hw_norm, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]⟩
    have hpq : ⟪(u : E), (q : E)⟫ = 0 := by
      change ⟪(u : E), (Real.sin θ)⁻¹ • w⟫ = 0
      rw [real_inner_smul_right, huw, mul_zero]
    refine ⟨q, hpq, Subtype.ext ?_⟩
    simp [TauCeti.coe_sphereGreatCircle, q, smul_inv_smul₀ hsin_ne, w]

private lemma one_sub_mul_angle_le_toReal_pathELength {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {γ : ℝ → sphere (0 : E) 1} {u v : sphere (0 : E) 1}
    (hγ0 : γ 0 = u) (hγ1 : γ 1 = v) (hγ : CMDiff[Set.Icc 0 1] 1 γ)
    (htop : Manifold.pathELength (𝓡 n) γ 0 1 ≠ ⊤) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ε) * InnerProductGeometry.angle (u : E) (v : E) ≤
      (Manifold.pathELength (𝓡 n) γ 0 1).toReal := by
  let δ_ang : ℝ := Real.sqrt (6 * ε)
  have hδ_ang : 0 < δ_ang := Real.sqrt_pos.2 (by positivity)
  let δ_chord : ℝ := (2 / Real.pi) * δ_ang
  have hδ_chord : 0 < δ_chord := mul_pos (div_pos two_pos Real.pi_pos) hδ_ang
  obtain ⟨η, hη, hdist_uc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ.continuousOn) δ_chord hδ_chord
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / η)
  let M : ℕ := max m₀ 1
  have hM_pos : (0 : ℝ) < M :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
  have h1M_lt : 1 / (M : ℝ) < η := by
    rw [div_lt_iff₀ hM_pos]
    linarith [(div_lt_iff₀ hη).1 (hm₀.trans_le (Nat.cast_le.2 (le_max_left m₀ 1)))]
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ) / (M : ℝ)
  have hτ_mono : Monotone τ := fun a b hab ↦
    div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hM_pos.le
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτM : τ M = 1 := div_self hM_pos.ne'
  have hτ_mem : ∀ k ≤ M, τ k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨div_nonneg (Nat.cast_nonneg k) hM_pos.le, (div_le_one hM_pos).2 (Nat.cast_le.2 hk)⟩
  have hpiece : ∀ k < M,
      (1 - ε) * InnerProductGeometry.angle (γ (τ k) : E) (γ (τ (k + 1)) : E) ≤
        (Manifold.pathELength (𝓡 n) γ (τ k) (τ (k + 1))).toReal := by
    intro k hk
    have hk1_le : k + 1 ≤ M := Nat.succ_le_of_lt hk
    have hsub_Icc : Set.Icc (τ k) (τ (k + 1)) ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc (hτ_mem k hk.le).1 (hτ_mem (k + 1) hk1_le).2
    have hτ_dist : dist (τ k) (τ (k + 1)) < η := by
      have hd : dist (τ k) (τ (k + 1)) = 1 / (M : ℝ) := by
        rw [Real.dist_eq]; dsimp [τ]
        rw [← sub_div, show (k : ℝ) - ((k + 1 : ℕ) : ℝ) = -1 by push_cast; ring,
          abs_div, abs_neg, abs_one, abs_of_pos hM_pos]
      rwa [hd]
    have hchord_lt : dist (γ (τ k)) (γ (τ (k + 1))) < δ_chord :=
      hdist_uc (τ k) (hτ_mem k hk.le) (τ (k + 1)) (hτ_mem (k + 1) hk1_le) hτ_dist
    set θk := InnerProductGeometry.angle (γ (τ k) : E) (γ (τ (k + 1)) : E)
    have hθk_lt : θk < δ_ang := by
      have hle := mul_sphericalDist_le_chord zero_le_one (γ (τ k)) (γ (τ (k + 1)))
      rw [sphericalDist_one] at hle
      exact lt_of_mul_lt_mul_left (hle.trans_lt hchord_lt) (div_nonneg zero_le_two Real.pi_pos.le)
    have hθk_nonneg : 0 ≤ θk / 2 := div_nonneg (InnerProductGeometry.angle_nonneg _ _) zero_le_two
    have hsq_le : (θk / 2) ^ 2 ≤ 6 * ε := by
      have h1 : (θk / 2) ^ 2 ≤ (δ_ang / 2) ^ 2 :=
        sq_le_sq' (by linarith) (div_le_div_of_nonneg_right hθk_lt.le zero_le_two)
      have h2 : (δ_ang / 2) ^ 2 = 6 * ε / 4 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
      linarith
    have hsin_lower : (1 - ε) * θk ≤ 2 * Real.sin (θk / 2) := by
      have habs := Real.abs_sub_sin_le (θk / 2)
      rw [abs_of_nonneg hθk_nonneg] at habs
      have hsub : θk / 2 - Real.sin (θk / 2) ≤ (θk / 2) ^ 3 / 6 := (le_abs_self _).trans habs
      have hcube : (θk / 2) ^ 3 / 6 ≤ ε * (θk / 2) := by
        calc (θk / 2) ^ 3 / 6 = ((θk / 2) ^ 2 / 6) * (θk / 2) := by ring
          _ ≤ ε * (θk / 2) := mul_le_mul_of_nonneg_right (by linarith) hθk_nonneg
      linarith
    have hchord_eq : dist (γ (τ k)) (γ (τ (k + 1))) = 2 * Real.sin (θk / 2) := by
      simpa using chord_eq_two_mul_radius_mul_sin_half_angle zero_le_one (γ (τ k)) (γ (τ (k + 1)))
    have henorm_le : ‖(γ (τ (k + 1)) : E) - (γ (τ k) : E)‖ₑ ≤
        Manifold.pathELength (𝓡 n) γ (τ k) (τ (k + 1)) := by
      have h1 := TauCeti.Manifold.enorm_sub_le_mul_pathELength (f := Subtype.val)
        (C := (1 : ℝ≥0)) (hτ_mono (Nat.le_succ k))
        ((hγ.mono hsub_Icc).mdifferentiableOn one_ne_zero)
        ((contMDiff_coe_sphere (E := E) (n := n)).comp_contMDiffOn (hγ.mono hsub_Icc))
        (fun t _ ↦ (contMDiff_coe_sphere (E := E) (n := n) (γ t)).mdifferentiableAt one_ne_zero)
        fun t _ ↦ by
          change ‖mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) (γ t)
              (mfderiv[Set.Icc (τ k) (τ (k + 1))] γ t 1)‖ₑ ≤
            (1 : ℝ≥0) * ‖mfderiv[Set.Icc (τ k) (τ (k + 1))] γ t 1‖ₑ
          rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm,
            ← TauCeti.norm_tangentSpace_sphere]
      simpa only [ENNReal.coe_one, one_mul] using h1
    have hlen_ne_top : Manifold.pathELength (𝓡 n) γ (τ k) (τ (k + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top htop (Manifold.pathELength_mono (hτ_mem k hk.le).1 (hτ_mem _ hk1_le).2)
    have hchord_le_len : dist (γ (τ k)) (γ (τ (k + 1))) ≤
        (Manifold.pathELength (𝓡 n) γ (τ k) (τ (k + 1))).toReal := by
      rw [Subtype.dist_eq, dist_comm, dist_eq_norm, ← ENNReal.toReal_ofReal (norm_nonneg _),
        ofReal_norm]
      exact ENNReal.toReal_mono hlen_ne_top henorm_le
    exact (hsin_lower.trans_eq hchord_eq.symm).trans hchord_le_len
  have hang_tot : InnerProductGeometry.angle (u : E) (v : E) ≤
      ∑ j ∈ Finset.range M, InnerProductGeometry.angle (γ (τ j) : E) (γ (τ (j + 1)) : E) := by
    have h := angle_le_sum_range_of_unitSphere γ τ M
    rwa [hτ0, hτM, hγ0, hγ1] at h
  have hlen_tot : (∑ j ∈ Finset.range M,
      (Manifold.pathELength (𝓡 n) γ (τ j) (τ (j + 1))).toReal) =
        (Manifold.pathELength (𝓡 n) γ 0 1).toReal := by
    have hne : ∀ j ∈ Finset.range M,
        Manifold.pathELength (𝓡 n) γ (τ j) (τ (j + 1)) ≠ ⊤ := fun j hj ↦ by
      have hj_lt : j < M := Finset.mem_range.1 hj
      exact ne_top_of_le_ne_top htop
        (Manifold.pathELength_mono (hτ_mem j hj_lt.le).1
          (hτ_mem (j + 1) (Nat.succ_le_of_lt hj_lt)).2)
    rw [← ENNReal.toReal_sum hne, pathELength_eq_sum_range γ hτ_mono M, hτ0, hτM]
  calc
    (1 - ε) * InnerProductGeometry.angle (u : E) (v : E)
        ≤ (1 - ε) * ∑ j ∈ Finset.range M,
            InnerProductGeometry.angle (γ (τ j) : E) (γ (τ (j + 1)) : E) :=
          mul_le_mul_of_nonneg_left hang_tot (by linarith)
    _ = ∑ j ∈ Finset.range M,
          (1 - ε) * InnerProductGeometry.angle (γ (τ j) : E) (γ (τ (j + 1)) : E) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.range M,
          (Manifold.pathELength (𝓡 n) γ (τ j) (τ (j + 1))).toReal :=
        Finset.sum_le_sum fun j hj ↦ hpiece j (Finset.mem_range.1 hj)
    _ = (Manifold.pathELength (𝓡 n) γ 0 1).toReal := hlen_tot

/-- On the unit sphere `sphere (0 : E) 1` of an `(n + 1)`-dimensional real inner product space `E`
with `1 ≤ n`, the Riemannian extended distance induced by the round metric coincides with the
central angle `ENNReal.ofReal (InnerProductGeometry.angle (u : E) (v : E))`. -/
theorem riemannianEDist_unitSphere_eq_angle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 1 ≤ n)
    (u v : sphere (0 : E) 1) :
    Manifold.riemannianEDist (𝓡 n) u v =
      ENNReal.ofReal (InnerProductGeometry.angle (u : E) (v : E)) := by
  set θ := InnerProductGeometry.angle (u : E) (v : E)
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hpq, hγθ⟩ := exists_orthogonal_greatCircle_eq (n := n) hn u v
    set γ := TauCeti.sphereGreatCircle u q hpq
    have hγ_smooth : CMDiff[Set.Icc 0 θ] 1 γ :=
      ((TauCeti.contMDiff_sphereGreatCircle (n := n) u q hpq).of_le (by simp)).contMDiffOn
    calc
      Manifold.riemannianEDist (𝓡 n) u v
          ≤ Manifold.pathELength (𝓡 n) γ 0 θ :=
            Manifold.riemannianEDist_le_pathELength hγ_smooth
              (TauCeti.sphereGreatCircle_zero u q hpq) hγθ
              (InnerProductGeometry.angle_nonneg _ _)
      _ = ENNReal.ofReal (θ - 0) :=
            TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq_one
              fun t _ ↦ TauCeti.norm_curveVelocity_sphereGreatCircle u q hpq t
      _ = ENNReal.ofReal θ := by rw [sub_zero]
  · refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    by_cases htop : Manifold.pathELength (𝓡 n) γ 0 1 = ⊤
    · simp [htop]
    set L := (Manifold.pathELength (𝓡 n) γ 0 1).toReal
    rw [← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hlt
    have hθ_pos : 0 < θ := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
    let ε : ℝ := min (1 / 2) ((θ - L) / (2 * θ))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.2 hlt) (by positivity))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hεθ : ε * θ ≤ (θ - L) / 2 := by
      calc ε * θ ≤ ((θ - L) / (2 * θ)) * θ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hθ_pos.le
        _ = (θ - L) / 2 := by field_simp [hθ_pos.ne']
    linarith [one_sub_mul_angle_le_toReal_pathELength hγ0 hγ1 hγ htop hε0 hε1]

/-- On the Euclidean unit `n`-sphere `sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` with `1 ≤ n`,
the Riemannian extended distance induced by the round metric equals the central angle. -/
theorem riemannianEDist_euclideanUnitSphere_eq_angle {n : ℕ} (hn : 1 ≤ n)
    (u v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    Manifold.riemannianEDist (𝓡 n) u v =
      ENNReal.ofReal
        (InnerProductGeometry.angle
          (u : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1)))) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  exact riemannianEDist_unitSphere_eq_angle hn u v

namespace IntrinsicSphere

/-- For `1 ≤ n` and `0 < R`, the extended distance on `IntrinsicSphere n R` equals `R` times the
unit-sphere Riemannian extended distance `Manifold.riemannianEDist (𝓡 n)` pulled back along
radial rescaling. -/
theorem edist_eq_mul_riemannianEDist {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    (p q : IntrinsicSphere n R) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
    edist p q =
      ENNReal.ofReal R *
        Manifold.riemannianEDist (𝓡 n)
          ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin (n + 1))) hR).symm p.val)
          ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin (n + 1))) hR).symm q.val) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  rw [riemannianEDist_unitSphere_eq_angle hn, edist_dist, dist_eq, abs_of_pos hR,
    Homeomorph.coe_unitSphereRadial_symm_apply, Homeomorph.coe_unitSphereRadial_symm_apply,
    InnerProductGeometry.angle_smul_smul (inv_ne_zero hR.ne'),
    ENNReal.ofReal_mul hR.le]

end IntrinsicSphere

end RiemannianBridge

/-! ### Borsuk–Ulam, $\mathrm{dLS}_{n+1}$ Property, and Smaller-Diameter Coverings on $S^n(R)$ -/

namespace IntrinsicSphere

/-- For `0 < R`, antipodal negation on `IntrinsicSphere n R` is a free continuous involution. -/
theorem isFreeContinuousInvolution_neg {n : ℕ} {R : ℝ} (hR : 0 < R) :
    IsFreeContinuousInvolution
      (Neg.neg : IntrinsicSphere n R → IntrinsicSphere n R) :=
  ⟨continuous_neg, neg_neg, fun p hp ↦ by
    have hd : dist p (-p) = 0 := by rw [hp, dist_self]
    rw [dist_neg_self hR.le p] at hd
    linarith [mul_pos Real.pi_pos hR]⟩

/-- For `0 ≤ R`, antipodal negation on `IntrinsicSphere n R` is a diametrical involution. -/
theorem isDiametricalInvolution_neg {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    IsDiametricalInvolution (Neg.neg : IntrinsicSphere n R → IntrinsicSphere n R) :=
  ⟨neg_neg, fun p ↦ (dist_neg_self hR p).trans (diam_univ hR).symm⟩

/-- Borsuk–Ulam theorem on `IntrinsicSphere n R`: for any `n : ℕ`, `0 < R`, and continuous map
`f : IntrinsicSphere n R → EuclideanSpace ℝ (Fin n)`, there exists `p : IntrinsicSphere n R` with
`f (-p) = f p`. -/
theorem exists_apply_neg_eq_of_continuous {n : ℕ} {R : ℝ} (hR : 0 < R)
    {f : IntrinsicSphere n R → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) :
    ∃ p : IntrinsicSphere n R, f (-p) = f p := by
  by_contra! hne
  let toUnit : AntipodalSphere (n + 1) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun u ↦ ⟨u.1, u.2⟩
  have htoUnit_cont : Continuous toUnit :=
    Continuous.subtype_mk AntipodalSphere.continuous_val _
  let ι : AntipodalSphere (n + 1) → IntrinsicSphere n R := fun u ↦
    (homeomorphSphere n R).symm
      (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin (n + 1))) hR (toUnit u))
  have hι_cont : Continuous ι :=
    (homeomorphSphere n R).symm.continuous.comp
      ((Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin (n + 1))) hR).continuous.comp
        htoUnit_cont)
  let d : AntipodalSphere (n + 1) → EuclideanSpace ℝ (Fin n) := fun u ↦ f (ι u) - f (-ι u)
  have hd_cont : Continuous d := (hf.comp hι_cont).sub (hf.comp (continuous_neg.comp hι_cont))
  have hd_ne : ∀ u : AntipodalSphere (n + 1), d u ≠ 0 :=
    fun u ↦ sub_ne_zero.2 (hne (ι u)).symm
  have hnorm_ne : ∀ u : AntipodalSphere (n + 1), ‖d u‖ ≠ 0 :=
    fun u ↦ norm_ne_zero_iff.2 (hd_ne u)
  let F : AntipodalSphere (n + 1) → AntipodalSphere n := fun u ↦
    ⟨‖d u‖⁻¹ • d u, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (hnorm_ne u)]⟩
  have hF_cont : Continuous F :=
    Continuous.subtype_mk ((hd_cont.norm.inv₀ hnorm_ne).smul hd_cont) _
  have hF_anti : ∀ (g : Multiplicative (ZMod 2)) (u : AntipodalSphere (n + 1)),
      F (g • u) = g • F u := by
    intro g u
    by_cases hg : g = 1
    · subst hg
      simp
    · have hgu : toUnit (g • u) = -toUnit u := by
        apply Subtype.ext
        rw [coe_neg_sphere]
        change (g • u).1 = -u.1
        rw [AntipodalSphere.val_smul, SignCharacter.zmod2Sign_of_ne_one hg, neg_one_smul]
      have hι_gen : ι (g • u) = -ι u := by
        apply IntrinsicSphere.ext
        simp only [ι, homeomorphSphere_symm_apply, val_neg]
        exact (congrArg (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin (n + 1))) hR) hgu).trans
          (Homeomorph.unitSphereRadial_neg hR (toUnit u))
      have hd_gen : d (g • u) = -d u := by
        dsimp only [d]
        rw [hι_gen, neg_neg]
        abel
      apply AntipodalSphere.ext
      intro i
      rw [AntipodalSphere.val_smul_apply, SignCharacter.zmod2Sign_of_ne_one hg]
      change (‖d (g • u)‖⁻¹ • d (g • u)) i = -1 * (‖d u‖⁻¹ • d u) i
      rw [hd_gen, norm_neg, smul_neg, PiLp.neg_apply]
      ring
  exact no_antipodal_map_sphere_succ n F hF_cont hF_anti

/-- For every dimension `n : ℕ` and positive radius `R > 0`, the standard intrinsic `n`-sphere
`IntrinsicSphere n R` is a $\mathrm{dLS}_{n+1}$-space. -/
theorem isDLSSpace_succ {n : ℕ} {R : ℝ} (hR : 0 < R) :
    IsDLSSpace (n + 1) (IntrinsicSphere n R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isDLSSpace_iff_fin]
    refine ⟨inferInstance, fun C _ huniv ↦ ?_⟩
    obtain ⟨p₀⟩ := nonempty_of_nonneg (n := 0) hR.le
    have hmem : ∀ q : IntrinsicSphere 0 R, q ∈ C 0 := by
      intro q
      have hq : q ∈ ⋃ i : Fin 1, C i := huniv.symm ▸ Set.mem_univ q
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
      rwa [Fin.eq_zero i] at hi
    exact ⟨0, p₀, hmem p₀, -p₀, hmem (-p₀),
      (dist_neg_self hR.le p₀).trans (diam_univ hR.le).symm⟩
  · exact isDLSSpace_succ_of_diametrical_involution
      (isFreeContinuousInvolution_neg hR)
      (isDiametricalInvolution_neg hR.le) hn
      (fun _ hf ↦ exists_apply_neg_eq_of_continuous hR hf)

/-- For every dimension `n : ℕ` and positive radius `R > 0`, `IntrinsicSphere n R` admits a closed
covering by `n + 2` sets each of intrinsic diameter strictly smaller than
`diam (Set.univ : Set (IntrinsicSphere n R))`. -/
theorem exists_closed_cover_diam_lt {n : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ C : Fin (n + 2) → Set (IntrinsicSphere n R),
      (∀ i, IsClosed (C i)) ∧ (⋃ i, C i) = Set.univ ∧
        ∀ i, diam (C i) < diam (Set.univ : Set (IntrinsicSphere n R)) := by
  obtain ⟨F, hF_closed, hF_univ, hF_disj⟩ :=
    exists_closed_cover_sphere_antipodal_disjoint (Nat.succ_pos n)
  let ρ : IntrinsicSphere n R → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun p ↦
    (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin (n + 1))) hR).symm p.val
  have hρ_cont : Continuous ρ :=
    (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin (n + 1))) hR).symm.continuous.comp
      (homeomorphSphere n R).continuous
  let C : Fin (n + 2) → Set (IntrinsicSphere n R) := fun i ↦ ρ ⁻¹' F i
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦ (hF_closed i).preimage hρ_cont
  have hC_univ : (⋃ i, C i) = Set.univ := by
    rw [← Set.preimage_iUnion, hF_univ, Set.preimage_univ]
  refine ⟨C, hC_closed, hC_univ, fun i ↦ ?_⟩
  rw [diam_univ hR.le]
  rcases (C i).eq_empty_or_nonempty with hCi | hCi
  · rw [hCi, diam_empty]
    exact mul_pos Real.pi_pos hR
  · have hK_compact : IsCompact (C i ×ˢ C i) :=
      (hC_closed i).isCompact.prod (hC_closed i).isCompact
    obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hmax⟩ :=
      hK_compact.exists_isMaxOn (hCi.prod hCi) continuous_dist.continuousOn
    have hdiam_le : diam (C i) ≤ dist p₀ q₀ :=
      diam_le_of_forall_dist_le dist_nonneg fun p hp q hq ↦ isMaxOn_iff.1 hmax (p, q) ⟨hp, hq⟩
    have hdist_le : dist p₀ q₀ ≤ Real.pi * R := by
      rw [dist_eq_sphericalDist hR.le, mul_comm]
      exact sphericalDist_le_mul_pi hR.le p₀.val q₀.val
    refine hdiam_le.trans_lt (lt_of_le_of_ne hdist_le fun heq ↦ ?_)
    have hang_pi : InnerProductGeometry.angle
        (p₀.val : EuclideanSpace ℝ (Fin (n + 1)))
        (q₀.val : EuclideanSpace ℝ (Fin (n + 1))) = Real.pi := by
      rw [dist_eq, abs_of_pos hR, mul_comm Real.pi R] at heq
      exact mul_left_cancel₀ hR.ne' heq
    obtain ⟨_, r, hr, hq_eq⟩ := InnerProductGeometry.angle_eq_pi_iff.1 hang_pi
    have hp_norm : ‖(p₀.val : EuclideanSpace ℝ (Fin (n + 1)))‖ = R :=
      mem_sphere_zero_iff_norm.1 p₀.val.2
    have hq_norm : ‖(q₀.val : EuclideanSpace ℝ (Fin (n + 1)))‖ = R :=
      mem_sphere_zero_iff_norm.1 q₀.val.2
    have hr_neg_one : r = -1 := by
      rw [hq_eq, norm_smul, Real.norm_eq_abs, abs_of_neg hr, hp_norm] at hq_norm
      have h1 : -r = 1 := mul_right_cancel₀ hR.ne' (hq_norm.trans (one_mul R).symm)
      linarith
    have hq_neg : q₀ = -p₀ := by
      apply IntrinsicSphere.ext
      apply Subtype.ext
      rw [val_neg, coe_neg_sphere, hq_eq, hr_neg_one, neg_one_smul]
    have hneg_mem : -ρ p₀ ∈ F i := by
      have hqF : (Homeomorph.unitSphereRadial (EuclideanSpace ℝ (Fin (n + 1))) hR).symm q₀.val ∈
          F i := hq₀
      rw [hq_neg, val_neg, Homeomorph.unitSphereRadial_symm_neg] at hqF
      exact hqF
    exact hF_disj i (ρ p₀) hp₀ hneg_mem

end IntrinsicSphere

end Papers.arxiv_2203_04030
