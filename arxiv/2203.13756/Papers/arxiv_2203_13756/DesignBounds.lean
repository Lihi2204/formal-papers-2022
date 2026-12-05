module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Min-Max Polarization
   for Certain Classes of Sharp Configurations on the Sphere", arXiv:2203.13756,
   https://arxiv.org/abs/2203.13756, DOI: https://doi.org/10.1007/s00365-023-09661-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2203_13756.Defs

import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Funk–Hecke Zonal Invariance, Design Dot-Product Bounds, and Delsarte–Yudin Criterion

Formalizes the spherical-design and Funk–Hecke lemmas from Section 3 of Borodachov (2023):

1. **Funk–Hecke zonal integral**:
   Rotational invariance of
   $\int_{S^d} g(\langle \mathbf{z}, \mathbf{u} \rangle)\,d\sigma_d(\mathbf{u})$ over
   $\mathbf{z} \in S^d$ ($d \ge 1$) and strict positivity when $g \ge 0$ on $[-1, 1]$ with
   $g(t_0) > 0$ at some $t_0 \in (-1, 1)$.
2. **Lemma 3.2**:
   For a spherical $n$-design $\omega_N \subset S^d$ ($d \ge 1$) and any univariate polynomial
   $Q \in \mathbb{P}_n$, the zonal sum
   $J_Q(\mathbf{z}) = \sum_{i=1}^N Q(\langle \mathbf{z}, \mathbf{x}_i \rangle)$ is constant over
   $\mathbf{z} \in S^d$.
3. **Lemma 3.3**:
   For a spherical $(2n)$-design $\omega_N \subset S^d$ ($d \ge 1$), every $\mathbf{z} \in S^d$
   has at least $n + 1$ distinct inner products in $D(\mathbf{z}, \omega_N)$.
4. **Lemma 3.4**:
   In any strongly $m$-sharp configuration on $S^d$ ($d, m \ge 1$), no inner product between
   vectors equals $-1$.
5. **Lemma 3.5**:
   General Delsarte–Yudin polynomial upper-bound criterion for global maximizers and strict
   non-maximizers of $p^g(\cdot, \omega_N)$ on $S^d$.

## Main declarations

* `Papers.arxiv_2203_13756.integral_sphere_zonal_eq_beta`
* `Papers.arxiv_2203_13756.integral_sphere_zonal_const_of_unitSphere`
* `Papers.arxiv_2203_13756.integral_sphere_zonal_pos`
* `Papers.arxiv_2203_13756.zonalPotential_poly_eq_const`
* `Papers.arxiv_2203_13756.card_dotProductSet_ge_of_even_design`
* `Papers.arxiv_2203_13756.neg_one_notMem_pairInnerProducts_of_isStronglySharpConfig`
* `Papers.arxiv_2203_13756.zonalPotential_le_of_poly_majorant`
* `Papers.arxiv_2203_13756.zonalPotential_lt_of_poly_majorant_of_not_subset`

## Source correspondence

* `main.tex` (`arXiv:2203.13756v1`):
  * Equation : `integral_sphere_zonal_eq_beta`,
    `integral_sphere_zonal_const_of_unitSphere`, `integral_sphere_zonal_pos`.
  * Section 3, Lemma 3.2: `zonalPotential_poly_eq_const`.
  * Section 3, Lemma 3.3: `card_dotProductSet_ge_of_even_design`.
  * Section 3, Lemma 3.4:
    `neg_one_notMem_pairInnerProducts_of_isStronglySharpConfig`.
  * Section 3, Lemma 3.5: `zonalPotential_le_of_poly_majorant`,
    `zonalPotential_lt_of_poly_majorant_of_not_subset`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Metric Polynomial ProbabilityTheory Quadrature Set TauCeti
  TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2203_13756

/-! ### 1. Funk–Hecke Zonal Integral on $S^d$ -/

private def clampIcc (t : ℝ) : ℝ :=
  max (-1) (min 1 t)

private lemma clampIcc_mem_Icc (t : ℝ) : clampIcc t ∈ Icc (-1 : ℝ) 1 := by
  dsimp [clampIcc]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampIcc_eq_self {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : clampIcc t = t := by
  dsimp [clampIcc]
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_clampIcc : Continuous clampIcc :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma exists_bound_comp_clampIcc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
    ∃ C : ℝ, ∀ t : ℝ, ‖g (clampIcc t)‖ ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨M, fun t ↦ hM (clampIcc t) (clampIcc_mem_Icc t)⟩

/-- **Funk–Hecke Zonal Integral Identity**: for $d \ge 1$, $\mathbf{z} \in S^d$,
and any function $g$ continuous on $[-1, 1]$, integrating
$u \mapsto g(\langle \mathbf{z}, \mathbf{u} \rangle)$ against the normalized surface measure
$\sigma_d$ reduces to a symmetric $\mathrm{Beta}(d/2, d/2)$ integral on $[0, 1]$ independent of
$\mathbf{z}$. -/
theorem integral_sphere_zonal_eq_beta {d : ℕ} (hd : 1 ≤ d) (z : UnitSphere d)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
    ∫ u : UnitSphere d,
        g ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(sphereProbMeasure d) =
      ∫ x : ℝ, g (-1 + 2 * x) ∂(betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2)) := by
  let g1 : ℝ → ℝ := fun t ↦ g (clampIcc t)
  have hg1_cont : Continuous g1 := hg.comp_continuous continuous_clampIcc clampIcc_mem_Icc
  have hlhs_eq : (fun u : UnitSphere d ↦
      g ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫) =
      fun u : UnitSphere d ↦
        g1 ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    ext u
    dsimp [g1]
    rw [clampIcc_eq_self (inner_unitSphere_mem_Icc z u)]
  have hrhs_eq : (fun x : ℝ ↦ g (-1 + 2 * x)) =ᶠ[(ae (betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2)))]
      fun x ↦ g1 (-1 + 2 * x) := by
    filter_upwards [ae_mem_Icc_betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2)] with x hx
    dsimp [g1]
    rw [clampIcc_eq_self ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  rw [hlhs_eq, integral_congr_ae hrhs_eq, sphereProbMeasure_def]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := by simp
  have hd2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by omega
  have hmap := map_inner_uniformSphereMeasure hd2 (z : EuclideanSpace ℝ (Fin (d + 1)))
  have hznorm : ‖(z : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hdim_half : (((Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) - 1) / 2) =
      (d : ℝ) / 2 := by
    rw [hfinrank]
    push_cast
    ring
  rw [hznorm, hdim_half] at hmap
  simp only [one_mul] at hmap
  have hd_half_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have : IsProbabilityMeasure (betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2)) :=
    isProbabilityMeasureBeta hd_half_pos hd_half_pos
  obtain ⟨C, hC⟩ := exists_bound_comp_clampIcc hg
  have hmeas_inner : AEMeasurable
      (fun u : UnitSphere d ↦
        ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (continuous_const.inner continuous_subtype_val).measurable.aemeasurable
  have hmeas_aff : AEMeasurable (fun x : ℝ ↦ -1 + 2 * x)
      (betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2)) := by fun_prop
  have hint_lhs : Integrable g1
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).map
        (fun u : UnitSphere d ↦
          ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫)) := by
    rw [hmap]
    exact Integrable.of_bound hg1_cont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC _)
  have hint_rhs : Integrable g1
      ((betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2)).map (fun x : ℝ ↦ -1 + 2 * x)) :=
    Integrable.of_bound hg1_cont.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC _)
  calc
    ∫ u : UnitSphere d,
        g1 ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ t : ℝ, g1 t ∂((uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).map
          (fun u : UnitSphere d ↦
            ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫)) :=
        (integral_map hmeas_inner hint_lhs.aestronglyMeasurable).symm
    _ = ∫ t : ℝ, g1 t ∂((betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2)).map
          (fun x : ℝ ↦ -1 + 2 * x)) := by rw [hmap]
    _ = ∫ x : ℝ, g1 (-1 + 2 * x) ∂(betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2)) :=
        integral_map hmeas_aff hint_rhs.aestronglyMeasurable

/-- Rotational invariance of spherical zonal integrals on $S^d$ ($d \ge 1$). -/
theorem integral_sphere_zonal_const_of_unitSphere {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) (z₁ z₂ : UnitSphere d) :
    ∫ u : UnitSphere d,
        g ⟪(z₁ : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(sphereProbMeasure d) =
      ∫ u : UnitSphere d,
        g ⟪(z₂ : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(sphereProbMeasure d) := by
  rw [integral_sphere_zonal_eq_beta hd z₁ hg, integral_sphere_zonal_eq_beta hd z₂ hg]

/-- Strict positivity of the spherical zonal integral of a continuous function $p \ge 0$ on
$[-1, 1]$ that is strictly positive at some interior point $t_0 \in (-1, 1)$. -/
theorem integral_sphere_zonal_pos {d : ℕ} (hd : 1 ≤ d) (z : UnitSphere d)
    {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Icc (-1) 1))
    (hp_nonneg : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ p t)
    {t₀ : ℝ} (ht₀_mem : t₀ ∈ Ioo (-1 : ℝ) 1) (ht₀_pos : 0 < p t₀) :
    0 < ∫ u : UnitSphere d,
        p ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(sphereProbMeasure d) := by
  rw [integral_sphere_zonal_eq_beta hd z hp_cont]
  let β := betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2)
  have hd_half_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have : IsProbabilityMeasure β := isProbabilityMeasureBeta hd_half_pos hd_half_pos
  obtain ⟨C, hC⟩ := exists_bound_comp_clampIcc hp_cont
  let p1 : ℝ → ℝ := fun t ↦ p (clampIcc t)
  have hp1_cont : Continuous p1 := hp_cont.comp_continuous continuous_clampIcc clampIcc_mem_Icc
  have hp1_nonneg : ∀ x : ℝ, 0 ≤ p1 (-1 + 2 * x) := fun x ↦
    hp_nonneg _ (clampIcc_mem_Icc _)
  let x₀ : ℝ := (t₀ + 1) / 2
  have hx₀_eq : -1 + 2 * x₀ = t₀ := by dsimp [x₀]; ring
  have hx₀_Icc : x₀ ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [x₀]; linarith [ht₀_mem.1],
    by dsimp [x₀]; linarith [ht₀_mem.2]⟩
  have hp1_x₀ : 0 < p1 (-1 + 2 * x₀) := by
    dsimp [p1]
    rw [hx₀_eq, clampIcc_eq_self (Ioo_subset_Icc_self ht₀_mem)]
    exact ht₀_pos
  have hint : Integrable (fun x : ℝ ↦ p1 (-1 + 2 * x)) β :=
    Integrable.of_bound
      (hp1_cont.comp (continuous_const.add
        (continuous_const.mul continuous_id))).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC _)
  have hcongr : (fun x : ℝ ↦ p (-1 + 2 * x)) =ᶠ[(ae β)] fun x : ℝ ↦ p1 (-1 + 2 * x) := by
    filter_upwards [ae_mem_Icc_betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2)] with x hx
    dsimp [p1]
    rw [clampIcc_eq_self ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  rw [integral_congr_ae hcongr]
  have hsupp : x₀ ∈ β.support := by
    rw [support_betaMeasure hd_half_pos hd_half_pos]
    exact hx₀_Icc
  exact (integral_pos_iff_support_of_nonneg hp1_nonneg hint).mpr <| by
    rw [Function.support]
    have hopen : IsOpen {x : ℝ | p1 (-1 + 2 * x) ≠ 0} :=
      isOpen_ne_fun (hp1_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))
        continuous_const
    by_contra h0
    push Not at h0
    rw [nonpos_iff_eq_zero] at h0
    apply MeasureTheory.Measure.mem_support_iff.mp hsupp
    rw [Filter.eventually_smallSets]
    exact ⟨{x : ℝ | p1 (-1 + 2 * x) ≠ 0}, hopen.mem_nhds hp1_x₀.ne', fun s hs hpos ↦
      hpos.ne' (measure_mono_null hs h0)⟩

/-! ### 2. Polynomial Zonal Invariance and Design Dot-Product Bounds (Lemmas 3.2–3.4) -/

private lemma exists_mem_Ioo_not_isRoot_poly {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ t₀ ∈ Ioo a b, ¬ p.IsRoot t₀ := by
  have hinf : (Ioo a b).Infinite := Set.Ioo_infinite hab
  have hdiff : ((Ioo a b) \ (p.roots.toFinset : Set ℝ)).Infinite :=
    hinf.sdiff (Finset.finite_toSet _)
  obtain ⟨t₀, ht₀_mem, ht₀_not⟩ := hdiff.nonempty
  refine ⟨t₀, ht₀_mem, fun hroot ↦ ht₀_not ?_⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset]
  exact (mem_roots hp).mpr hroot

private lemma totalDegree_sum_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (b : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ b) :
    (∑ i ∈ s, f i).totalDegree ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact hf i (Finset.mem_insert_self i s)
    · exact ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)

private def innerMvPoly (d : ℕ) (z : UnitSphere d) : MvPolynomial (Fin (d + 1)) ℝ :=
  ∑ j : Fin (d + 1), MvPolynomial.C ((z : EuclideanSpace ℝ (Fin (d + 1))) j) * MvPolynomial.X j

private lemma totalDegree_innerMvPoly_le_one (d : ℕ) (z : UnitSphere d) :
    (innerMvPoly d z).totalDegree ≤ 1 := by
  unfold innerMvPoly
  refine totalDegree_sum_le Finset.univ _ 1 fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

private lemma sphereEval_innerMvPoly (d : ℕ) (z y : UnitSphere d) :
    MvPolynomial.sphereEval (innerMvPoly d z) y =
      ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  unfold innerMvPoly
  rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [MvPolynomial.sphereEval_apply, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma exists_mvPoly_eval_inner (d : ℕ) (z : UnitSphere d) (Q : ℝ[X]) :
    ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ Q.natDegree ∧
      ∀ y : UnitSphere d, MvPolynomial.sphereEval P y = Q.eval
        ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  refine ⟨Polynomial.aeval (innerMvPoly d z) Q, ?_, ?_⟩
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine totalDegree_sum_le _ _ Q.natDegree fun k hk ↦ ?_
    have hk_le : k ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    change (MvPolynomial.C (Q.coeff k)).totalDegree + (innerMvPoly d z ^ k).totalDegree ≤
      Q.natDegree
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ k).trans
      (by nlinarith [totalDegree_innerMvPoly_le_one d z])
  · intro y
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
      map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (MvPolynomial.sphereEval (MvPolynomial.C (Q.coeff k) * innerMvPoly d z ^ k)) y = _
    simp only [map_mul, map_pow, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      MvPolynomial.sphereEval_apply, MvPolynomial.eval_C]
    have hinner : MvPolynomial.eval (fun i ↦ (y : EuclideanSpace ℝ (Fin (d + 1))) i)
        (innerMvPoly d z) =
        ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
      simpa [MvPolynomial.sphereEval_apply] using sphereEval_innerMvPoly d z y
    rw [hinner]

/-- **Constancy of Polynomial Zonal Sums on Spherical Designs**:
If $\omega_N \subset S^d$ ($d \ge 1$) is a spherical $n$-design and $Q \in \mathbb{R}[X]$ has degree
at most $n$, then $J_Q(\mathbf{z}) = \sum_{i=1}^N Q(\langle \mathbf{z}, \mathbf{x}_i \rangle)$
is independent of $\mathbf{z} \in S^d$. -/
theorem zonalPotential_poly_eq_const {d n N : ℕ} (hd : 1 ≤ d)
    {ω : Fin N → UnitSphere d} (hω : IsSphericalDesign d n ω)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ n) (z₁ z₂ : UnitSphere d) :
    zonalPotential (fun t ↦ Q.eval t) ω z₁ = zonalPotential (fun t ↦ Q.eval t) ω z₂ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hω.one_le_card; omega)
  have heval : ∀ z : UnitSphere d,
      zonalPotential (fun t ↦ Q.eval t) ω z =
        (N : ℝ) * ∫ u : UnitSphere d,
          Q.eval ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
            ∂(sphereProbMeasure d) := by
    intro z
    obtain ⟨P, hP_deg, hP_eval⟩ := exists_mvPoly_eval_inner d z Q
    have hdes := (isSphericalDesign_iff d n ω).mp hω |>.2 P (hP_deg.trans hQ)
    have hsum : ∑ i : Fin N, MvPolynomial.sphereEval P (ω i) =
        zonalPotential (fun t ↦ Q.eval t) ω z := by
      simp only [zonalPotential_def]
      exact Finset.sum_congr rfl fun i _ ↦ hP_eval (ω i)
    have hint : ∫ u : UnitSphere d, MvPolynomial.sphereEval P u ∂(sphereProbMeasure d) =
        ∫ u : UnitSphere d,
          Q.eval ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
            ∂(sphereProbMeasure d) := by
      congr 1; ext u; exact hP_eval u
    rw [hsum, hint] at hdes
    rw [hdes]
    field_simp [hN_ne]
  rw [heval z₁, heval z₂,
    integral_sphere_zonal_const_of_unitSphere hd Q.continuous.continuousOn z₁ z₂]

/-- **Minimum Number of Distinct Dot Products for $(2n)$-Designs**:
If $\omega_N \subset S^d$ ($d \ge 1$) is a spherical $(2n)$-design, then for every point
$\mathbf{z} \in S^d$, the set $D(\mathbf{z}, \omega_N)$ contains at least $n + 1$ distinct
elements. -/
theorem card_dotProductSet_ge_of_even_design {d n N : ℕ} (hd : 1 ≤ d)
    {ω : Fin N → UnitSphere d} (hω : IsSphericalDesign d (2 * n) ω) (z : UnitSphere d) :
    n + 1 ≤ (dotProductSet z ω).card := by
  by_contra hlt
  push Not at hlt
  let D := dotProductSet z ω
  have hltD : D.card < n + 1 := hlt
  let p : ℝ[X] := ∏ s ∈ D, (Polynomial.X - Polynomial.C s) ^ 2
  have hp_deg : p.natDegree ≤ 2 * n := by
    have hmonic : ∀ s ∈ D, ((Polynomial.X - Polynomial.C s) ^ 2).Monic :=
      fun s _ ↦ (monic_X_sub_C s).pow 2
    rw [natDegree_prod_of_monic _ _ hmonic]
    have hdeg_s : ∀ s ∈ D, ((Polynomial.X - Polynomial.C s) ^ 2).natDegree = 2 := by
      intro s _
      rw [(monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C]
    rw [Finset.sum_congr rfl hdeg_s]
    simp only [Finset.sum_const, smul_eq_mul]
    omega
  have hp_nonneg : ∀ t : ℝ, 0 ≤ p.eval t := by
    intro t
    rw [eval_prod]
    exact Finset.prod_nonneg fun s _ ↦ by simp [sq_nonneg]
  have hp_vanish : ∀ i : Fin N,
      p.eval ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        0 := by
    intro i
    have hmem :
        ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈ D :=
      mem_dotProductSet_iff.mpr ⟨i, rfl⟩
    rw [eval_prod]
    exact Finset.prod_eq_zero hmem (by simp)
  obtain ⟨P, hP_deg, hP_eval⟩ := exists_mvPoly_eval_inner d z p
  have hdes := (isSphericalDesign_iff d (2 * n) ω).mp hω |>.2 P (hP_deg.trans hp_deg)
  have hsum0 : ∑ i : Fin N, MvPolynomial.sphereEval P (ω i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (hP_eval (ω i)).trans (hp_vanish i)
  rw [hsum0, mul_zero] at hdes
  have hint_eq : ∫ u : UnitSphere d, MvPolynomial.sphereEval P u ∂(sphereProbMeasure d) =
      ∫ u : UnitSphere d,
        p.eval ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(sphereProbMeasure d) := by
    congr 1; ext u; exact hP_eval u
  rw [hint_eq] at hdes
  have hp_ne_zero : p ≠ 0 := (monic_prod_of_monic _ _ fun s _ ↦ (monic_X_sub_C s).pow 2).ne_zero
  obtain ⟨t₀, ht₀_Ioo, ht₀_not_root⟩ :=
    exists_mem_Ioo_not_isRoot_poly hp_ne_zero (by norm_num : (-1 : ℝ) < 1)
  have ht₀_pos : 0 < p.eval t₀ :=
    lt_of_le_of_ne (hp_nonneg t₀) (Ne.symm (by simpa [IsRoot] using ht₀_not_root))
  have hpos := integral_sphere_zonal_pos hd z p.continuous.continuousOn
    (fun t _ ↦ hp_nonneg t) ht₀_Ioo ht₀_pos
  linarith

/-- **Absence of Antipodal Pairs in Strongly $m$-Sharp Configurations**:
If $\overline{\omega}_N \subset S^d$ ($d, m \ge 1$) is a strongly $m$-sharp configuration, then
$-1$ does not occur as an inner product between vectors in $\overline{\omega}_N$. -/
theorem neg_one_notMem_pairInnerProducts_of_isStronglySharpConfig {d m N : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {ω : Fin N → UnitSphere d} (hω : IsStronglySharpConfig m ω) :
    -1 ∉ pairInnerProducts ω := by
  intro hm1
  have hN1 : 1 ≤ N := hω.isSharpConfiguration.one_le_card
  let i₀ : Fin N := ⟨0, hN1⟩
  let S := (pairInnerProducts ω).erase (-1)
  have hS_card : S.card = m - 1 := by
    rw [Finset.card_erase_of_mem hm1, hω.isSharpConfiguration.card_pairInnerProducts]
  let q : ℝ[X] :=
    (Polynomial.X + Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ)) *
      ∏ s ∈ S, (Polynomial.X - Polynomial.C s) ^ 2
  have hq_monic : q.Monic :=
    (((monic_X_add_C (1 : ℝ)).mul (monic_X_sub_C (1 : ℝ))).mul
      (monic_prod_of_monic _ _ fun s _ ↦ (monic_X_sub_C s).pow 2))
  have hq_deg : q.natDegree = 2 * m := by
    dsimp [q]
    have hm12 :
        ((Polynomial.X + Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (1 : ℝ))).Monic :=
      (monic_X_add_C (1 : ℝ)).mul (monic_X_sub_C (1 : ℝ))
    have hm3 : (∏ s ∈ S, (Polynomial.X - Polynomial.C s) ^ 2).Monic :=
      monic_prod_of_monic _ _ fun s _ ↦ (monic_X_sub_C s).pow 2
    rw [Monic.natDegree_mul hm12 hm3,
      Monic.natDegree_mul (monic_X_add_C (1 : ℝ)) (monic_X_sub_C (1 : ℝ)),
      natDegree_X_add_C, natDegree_X_sub_C,
      natDegree_prod_of_monic _ _ fun s _ ↦ (monic_X_sub_C s).pow 2]
    have hdeg_s : ∀ s ∈ S, ((Polynomial.X - Polynomial.C s) ^ 2).natDegree = 2 := by
      intro s _
      rw [(monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C]
    rw [Finset.sum_congr rfl hdeg_s]
    simp only [Finset.sum_const, smul_eq_mul, hS_card]
    omega
  have hq_vanish : ∀ j : Fin N,
      q.eval ⟪(ω i₀ : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        0 := by
    intro j
    have hmem : ⟪(ω i₀ : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈
        insert 1 (pairInnerProducts ω) :=
      dotProductSet_self_subset_insert_one ω i₀ (mem_dotProductSet_iff.mpr ⟨j, rfl⟩)
    rw [eval_mul, eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_prod]
    rcases Finset.mem_insert.mp hmem with h1 | hp
    · rw [h1]; ring
    · by_cases hneg :
          ⟪(ω i₀ : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = -1
      · rw [hneg]; ring
      · have hS_mem :
            ⟪(ω i₀ : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈ S :=
          Finset.mem_erase.mpr ⟨hneg, hp⟩
        rw [Finset.prod_eq_zero hS_mem (by simp), mul_zero]
  obtain ⟨P, hP_deg, hP_eval⟩ := exists_mvPoly_eval_inner d (ω i₀) q
  have hdes := (isSphericalDesign_iff d (2 * m) ω).mp hω.isSphericalDesign |>.2 P
    (hP_deg.trans hq_deg.le)
  have hsum0 : ∑ j : Fin N, MvPolynomial.sphereEval P (ω j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ (hP_eval (ω j)).trans (hq_vanish j)
  rw [hsum0, mul_zero] at hdes
  have hint_eq : ∫ u : UnitSphere d, MvPolynomial.sphereEval P u ∂(sphereProbMeasure d) =
      ∫ u : UnitSphere d,
        q.eval ⟪(ω i₀ : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(sphereProbMeasure d) := by
    congr 1; ext u; exact hP_eval u
  rw [hint_eq] at hdes
  let negq : ℝ[X] := -q
  have hnegq_nonneg : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ negq.eval t := by
    intro t ht
    dsimp [negq]
    rw [eval_neg, eval_mul, eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_prod]
    have hprod_nn : 0 ≤ ∏ s ∈ S, ((Polynomial.X - Polynomial.C s) ^ 2).eval t :=
      Finset.prod_nonneg fun s _ ↦ by simp [sq_nonneg]
    have hquad_np : (t + 1) * (t - 1) ≤ 0 := by nlinarith [ht.1, ht.2]
    nlinarith
  obtain ⟨t₀, ht₀_Ioo, ht₀_not_root⟩ :=
    exists_mem_Ioo_not_isRoot_poly hq_monic.ne_zero (by norm_num : (-1 : ℝ) < 1)
  have ht₀_pos : 0 < negq.eval t₀ := by
    refine lt_of_le_of_ne (hnegq_nonneg t₀ (Ioo_subset_Icc_self ht₀_Ioo)) ?_
    intro h0
    apply ht₀_not_root
    simp only [IsRoot, negq, eval_neg] at h0 ⊢
    exact neg_eq_zero.mp h0.symm
  have hpos := integral_sphere_zonal_pos hd (ω i₀) negq.continuous.continuousOn
    hnegq_nonneg ht₀_Ioo ht₀_pos
  have hneg_int : ∫ u : UnitSphere d,
      negq.eval ⟪(ω i₀ : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
        ∂(sphereProbMeasure d) =
      -∫ u : UnitSphere d,
        q.eval ⟪(ω i₀ : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(sphereProbMeasure d) := by
    simp only [negq, eval_neg]
    exact integral_neg _
  rw [hneg_int, hdes, neg_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For a strongly $m$-sharp configuration $\overline{\omega}_N \subset S^d$
($d, m \ge 1$), no two points in $\overline{\omega}_N$ are antipodal. -/
theorem inner_ne_neg_one_of_isStronglySharpConfig {d m N : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {ω : Fin N → UnitSphere d} (hω : IsStronglySharpConfig m ω)
    (i j : Fin N) :
    ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))), (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ≠ -1 := by
  intro heq
  by_cases hij : ω i = ω j
  · have h1 := (inner_unitSphere_eq_one_iff (ω i) (ω j)).mpr hij
    linarith
  · apply neg_one_notMem_pairInnerProducts_of_isStronglySharpConfig hd hm hω
    exact mem_pairInnerProducts_iff.mpr ⟨i, j, fun h ↦ hij (congrArg ω h), hij, heq⟩

/-! ### 3. General Delsarte–Yudin Upper-Bound Criterion -/

/-- **General Delsarte–Yudin Maximality Criterion**:
Suppose $\omega_N \subset S^d$ ($d \ge 1$) is a spherical $L$-design, $q \in \mathbb{R}[X]$ has
degree at most $L$ with $q(t) \ge g(t)$ for all $t \in [-1, 1]$ and $q(t) = g(t)$ for all
$t \in A$. Then for every $\mathbf{y} \in S^d$ satisfying $D(\mathbf{y}, \omega_N) \subseteq A$,
the zonal potential $p^g(\cdot, \omega_N)$ attains its global maximum over $S^d$ at $\mathbf{y}$. -/
theorem zonalPotential_le_of_poly_majorant {d L N : ℕ} (hd : 1 ≤ d)
    {ω : Fin N → UnitSphere d} (hω : IsSphericalDesign d L ω)
    {g : ℝ → ℝ} {q : ℝ[X]} (hq_deg : q.natDegree ≤ L)
    (hq_ge : ∀ t ∈ Icc (-1 : ℝ) 1, g t ≤ q.eval t)
    {A : Finset ℝ} (hq_eq : ∀ t ∈ A, q.eval t = g t)
    {y : UnitSphere d} (hy : dotProductSet y ω ⊆ A) (x : UnitSphere d) :
    zonalPotential g ω x ≤ zonalPotential g ω y := by
  have h1 : zonalPotential g ω x ≤ zonalPotential (fun t ↦ q.eval t) ω x := by
    simp only [zonalPotential_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact hq_ge _ (inner_unitSphere_mem_Icc x (ω i))
  have h2 : zonalPotential (fun t ↦ q.eval t) ω x = zonalPotential (fun t ↦ q.eval t) ω y :=
    zonalPotential_poly_eq_const hd hω hq_deg x y
  have h3 : zonalPotential (fun t ↦ q.eval t) ω y = zonalPotential g ω y := by
    simp only [zonalPotential_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hq_eq _ (hy (mem_dotProductSet_iff.mpr ⟨i, rfl⟩))
  linarith

/-- **Strict Non-Maximality Criterion**:
If in addition $q(t) > g(t)$ for every $t \in [-1, 1] \setminus A$, then any point
$\mathbf{z} \in S^d$ with $D(\mathbf{z}, \omega_N) \not\subseteq A$ satisfies
$p^g(\mathbf{z}, \omega_N) < p^g(\mathbf{y}, \omega_N)$ whenever
$D(\mathbf{y}, \omega_N) \subseteq A$, and hence $\mathbf{z}$ is not a global maximizer of
$p^g(\cdot, \omega_N)$ on $S^d$. -/
theorem zonalPotential_lt_of_poly_majorant_of_not_subset {d L N : ℕ} (hd : 1 ≤ d)
    {ω : Fin N → UnitSphere d} (hω : IsSphericalDesign d L ω)
    {g : ℝ → ℝ} {q : ℝ[X]} (hq_deg : q.natDegree ≤ L)
    (hq_ge : ∀ t ∈ Icc (-1 : ℝ) 1, g t ≤ q.eval t)
    {A : Finset ℝ} (hq_eq : ∀ t ∈ A, q.eval t = g t)
    (hq_gt : ∀ t ∈ Icc (-1 : ℝ) 1, t ∉ A → g t < q.eval t)
    {y z : UnitSphere d} (hy : dotProductSet y ω ⊆ A) (hz : ¬ dotProductSet z ω ⊆ A) :
    zonalPotential g ω z < zonalPotential g ω y := by
  obtain ⟨t, htD, htA⟩ := Finset.not_subset.mp hz
  obtain ⟨k, rfl⟩ := mem_dotProductSet_iff.mp htD
  have h1 : zonalPotential g ω z < zonalPotential (fun s ↦ q.eval s) ω z := by
    simp only [zonalPotential_def]
    refine Finset.sum_lt_sum (fun i _ ↦ hq_ge _ (inner_unitSphere_mem_Icc z (ω i))) ?_
    refine ⟨k, Finset.mem_univ k, ?_⟩
    exact hq_gt _ (inner_unitSphere_mem_Icc z (ω k)) htA
  have h2 : zonalPotential (fun s ↦ q.eval s) ω z = zonalPotential (fun s ↦ q.eval s) ω y :=
    zonalPotential_poly_eq_const hd hω hq_deg z y
  have h3 : zonalPotential (fun s ↦ q.eval s) ω y = zonalPotential g ω y := by
    simp only [zonalPotential_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hq_eq _ (hy (mem_dotProductSet_iff.mpr ⟨i, rfl⟩))
  linarith

end Papers.arxiv_2203_13756

end
