module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Some Estimate for the
   Norm of an Interpolation Projector", arXiv:2205.03658, https://arxiv.org/abs/2205.03658, DOI:
   https://doi.org/10.18255/1818-1015-2022-2-92-103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03658.Defs
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Convex.Hull
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Interpolation Projector Norm, Affine Invariance, and Simplex Volume (`arxiv-2205.03658`)

This module defines the linear interpolation projector $P : C(K) \to C(K)$ (Equation 1) and
proves:

- Equation (2): $\|P\|_K = \max_{x \in K} \sum_{j=1}^{n+1} |\lambda_j(x)| =
  \max_{x \in K} \sum_{j=1}^{n+1} |\Delta_j(x)| / |\Delta|$.
- Reduction to the vertex set on any convex polytope $K = \mathrm{conv}(V)$, in particular
  $Q_n$ and $Q_n'$.
- Invariance of Lagrange polynomials and projector norms under invertible affine maps and
  vertex reindexing.
- Definitions of $\theta_n$ (`minProjectorNorm`) and $\mu$-vertices (`IsMuVertex`).
- Exact simplex volume formula $\mathrm{vol}(S) = |\det(\mathbf{S})| / n!$.
-/

namespace Papers.arxiv_2205_03658

public section

open scoped BigOperators Matrix RealInnerProductSpace

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (t : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Interpolation Projector and Exact Operator Norm Formula (Equation 2) -/

/-- The linear interpolation projector $P : C(K) \to C(K)$ with range in $\Pi_1(\mathbb{R}^n)$
whose nodes are the vertices of simplex $S \subset K$:
$(Pf)(x) = \sum_{j=1}^{n+1} f(x^{(j)}) \lambda_j(x)$. -/
noncomputable def interpProjector {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K) :
    C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  let basisC : Fin (n + 1) → C(K, ℝ) := fun j ↦
    ⟨fun y : K ↦ lagrangePoly s j y.1,
      (lagrangePoly s j).continuous_of_finiteDimensional.comp continuous_subtype_val⟩
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun x ↦ ∑ j : Fin (n + 1), f ⟨s.points j, hs j⟩ * lagrangePoly s j x.1,
          continuous_sum_finset _ _ fun j _ ↦
            continuous_const.mul (basisC j).continuous⟩
      map_add' := fun f g ↦ by
        ext x
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        ext x
        simp [Finset.mul_sum, mul_assoc] }
    (∑ j : Fin (n + 1), ‖basisC j‖)
    (fun f ↦ by
      have : Nonempty K := ⟨⟨s.points 0, hs 0⟩⟩
      rw [ContinuousMap.norm_le_of_nonempty]
      intro x
      calc ‖∑ j : Fin (n + 1), f ⟨s.points j, hs j⟩ * lagrangePoly s j x.1‖
          ≤ ∑ j : Fin (n + 1), ‖f ⟨s.points j, hs j⟩ * lagrangePoly s j x.1‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin (n + 1), ‖f ⟨s.points j, hs j⟩‖ * ‖basisC j x‖ := by
            simp_rw [norm_mul]; rfl
        _ ≤ ∑ j : Fin (n + 1), ‖f‖ * ‖basisC j‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul (ContinuousMap.norm_coe_le_norm f ⟨s.points j, hs j⟩)
              (ContinuousMap.norm_coe_le_norm (basisC j) x) (norm_nonneg _) (norm_nonneg _)
        _ = (∑ j : Fin (n + 1), ‖basisC j‖) * ‖f‖ := by
            rw [← Finset.mul_sum, mul_comm])

@[simp]
theorem interpProjector_apply {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K)
    (f : C(K, ℝ)) (x : K) :
    interpProjector s hs f x =
      ∑ j : Fin (n + 1), f ⟨s.points j, hs j⟩ * lagrangePoly s j x.1 := by
  rfl

/-- Interpolation property: $(Pf)(x^{(k)}) = f(x^{(k)})$ at every vertex of $S$. -/
theorem interpProjector_vertex {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K)
    (f : C(K, ℝ)) (k : Fin (n + 1)) :
    interpProjector s hs f ⟨s.points k, hs k⟩ = f ⟨s.points k, hs k⟩ := by
  simp [interpProjector_apply]

/-- Projection property: $P$ is idempotent ($P^2 = P$). -/
theorem interpProjector_idem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K)
    (f : C(K, ℝ)) :
    interpProjector s hs (interpProjector s hs f) = interpProjector s hs f := by
  ext x
  simp [interpProjector_apply]

/-- $P$ fixes every affine function $L \in \Pi_1(\mathbb{R}^n)$ restricted to $K$. -/
theorem interpProjector_of_affine {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K)
    (L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ) :
    interpProjector s hs
      ⟨fun x : K ↦ L x.1, L.continuous_of_finiteDimensional.comp continuous_subtype_val⟩ =
      ⟨fun x : K ↦ L x.1, L.continuous_of_finiteDimensional.comp continuous_subtype_val⟩ := by
  ext x
  exact (affineMap_eq_sum_lagrangePoly s L x.1).symm

/-- Equation (2): $\|P\|_K = \max_{x \in K} \sum_{j=1}^{n+1} |\lambda_j(x)|$. -/
theorem norm_interpProjector_eq_iSup {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K) :
    ‖interpProjector s hs‖ = ⨆ x : K, ∑ j : Fin (n + 1), |lagrangePoly s j x.1| := by
  have : Nonempty K := ⟨⟨s.points 0, hs 0⟩⟩
  have hcont : Continuous (fun x : K ↦ ∑ j : Fin (n + 1), |lagrangePoly s j x.1|) :=
    continuous_sum_finset _ _ fun j _ ↦
      ((lagrangePoly s j).continuous_of_finiteDimensional.comp continuous_subtype_val).abs
  have hbdd : BddAbove (Set.range fun x : K ↦ ∑ j : Fin (n + 1), |lagrangePoly s j x.1|) :=
    (isCompact_range hcont).bddAbove
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_ciSup_of_le hbdd ⟨s.points 0, hs 0⟩
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) fun f ↦ ?_
    rw [ContinuousMap.norm_le_of_nonempty]
    intro x
    calc ‖interpProjector s hs f x‖
        = ‖∑ j : Fin (n + 1), f ⟨s.points j, hs j⟩ * lagrangePoly s j x.1‖ := rfl
      _ ≤ ∑ j : Fin (n + 1), ‖f ⟨s.points j, hs j⟩ * lagrangePoly s j x.1‖ := norm_sum_le _ _
      _ = ∑ j : Fin (n + 1), |f ⟨s.points j, hs j⟩| * |lagrangePoly s j x.1| := by
          simp_rw [norm_mul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin (n + 1), ‖f‖ * |lagrangePoly s j x.1| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨s.points j, hs j⟩)
            (abs_nonneg _)
      _ = (∑ j : Fin (n + 1), |lagrangePoly s j x.1|) * ‖f‖ := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ (⨆ y : K, ∑ j : Fin (n + 1), |lagrangePoly s j y.1|) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (le_ciSup hbdd x) (norm_nonneg f)
  · refine ciSup_le fun x ↦ ?_
    let δ : ℝ :=
      if h : (Finset.univ.offDiag : Finset (Fin (n + 1) × Fin (n + 1))).Nonempty then
        (Finset.univ.offDiag.inf' h fun p ↦ dist (s.points p.1) (s.points p.2)) / 2
      else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hne
      · apply half_pos
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact dist_pos.mpr (s.independent.injective.ne (Finset.mem_offDiag.mp hp).2.2)
      · norm_num
    have hδ_sep : ∀ j k : Fin (n + 1), j ≠ k → 2 * δ ≤ dist (s.points j) (s.points k) := by
      intro j k hjk
      have hmem : (j, k) ∈ (Finset.univ.offDiag : Finset (Fin (n + 1) × Fin (n + 1))) :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hjk⟩
      have hne : (Finset.univ.offDiag : Finset (Fin (n + 1) × Fin (n + 1))).Nonempty :=
        ⟨(j, k), hmem⟩
      dsimp only [δ]
      simp only [hne, ↓reduceDIte]
      have hle := Finset.inf'_le (f := fun p : Fin (n + 1) × Fin (n + 1) ↦
        dist (s.points p.1) (s.points p.2)) hmem
      linarith
    let tent : Fin (n + 1) → K → ℝ :=
      fun j y ↦ max 0 (1 - dist y.1 (s.points j) / δ)
    let sg : Fin (n + 1) → ℝ :=
      fun j ↦ if 0 ≤ lagrangePoly s j x.1 then 1 else -1
    let f : C(K, ℝ) :=
      ⟨fun y ↦ ∑ j : Fin (n + 1), sg j * tent j y,
        continuous_sum_finset _ _ fun j _ ↦
          continuous_const.mul (continuous_const.max (continuous_const.sub
            ((continuous_subtype_val.dist continuous_const).div_const δ)))⟩
    have hf_norm : ‖f‖ ≤ 1 := by
      rw [ContinuousMap.norm_le_of_nonempty]
      intro y
      rw [Real.norm_eq_abs]
      have hdisj : ∀ j k : Fin (n + 1), j ≠ k → tent j y = 0 ∨ tent k y = 0 := by
        intro j k hjk
        by_contra h
        have h' := not_or.mp h
        have hj : 0 < 1 - dist y.1 (s.points j) / δ := by
          by_contra hle; exact h'.1 (max_eq_left (not_lt.mp hle))
        have hk : 0 < 1 - dist y.1 (s.points k) / δ := by
          by_contra hle; exact h'.2 (max_eq_left (not_lt.mp hle))
        have hdj : dist y.1 (s.points j) < δ := by rwa [sub_pos, div_lt_one hδ_pos] at hj
        have hdk : dist y.1 (s.points k) < δ := by rwa [sub_pos, div_lt_one hδ_pos] at hk
        have hmin := hδ_sep j k hjk
        have htri : dist (s.points j) (s.points k) ≤
            dist (s.points j) y.1 + dist y.1 (s.points k) := dist_triangle _ _ _
        rw [dist_comm (s.points j) y.1] at htri
        linarith
      by_cases hex : ∃ j : Fin (n + 1), tent j y ≠ 0
      · rcases hex with ⟨j₀, hj₀⟩
        have hsum : f y = sg j₀ * tent j₀ y := by
          change ∑ j : Fin (n + 1), sg j * tent j y = sg j₀ * tent j₀ y
          rw [Finset.sum_eq_single j₀]
          · intro j _ hne
            rcases hdisj j j₀ hne with h0 | h0
            · simp [h0]
            · exact absurd h0 hj₀
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [hsum, abs_mul]
        have hsg : |sg j₀| = 1 := by dsimp only [sg]; split_ifs <;> norm_num
        have htent_nn : 0 ≤ tent j₀ y := le_max_left _ _
        have htent_le : tent j₀ y ≤ 1 := by
          refine max_le (by norm_num) ?_
          have : 0 ≤ dist y.1 (s.points j₀) / δ := div_nonneg dist_nonneg hδ_pos.le
          linarith
        rw [hsg, one_mul, abs_of_nonneg htent_nn]
        exact htent_le
      · have hzero_all : ∀ j : Fin (n + 1), tent j y = 0 := fun j ↦
          not_not.mp fun hj ↦ hex ⟨j, hj⟩
        have hzero : f y = 0 := by
          change ∑ j : Fin (n + 1), sg j * tent j y = 0
          simp [hzero_all]
        simp [hzero]
    have hf_vert : ∀ j : Fin (n + 1), f ⟨s.points j, hs j⟩ = sg j := by
      intro j
      change ∑ k : Fin (n + 1), sg k * tent k ⟨s.points j, hs j⟩ = sg j
      rw [Finset.sum_eq_single j]
      · have h1 : tent j ⟨s.points j, hs j⟩ = 1 := by dsimp only [tent]; simp
        rw [h1, mul_one]
      · intro k _ hkj
        have hdk : δ ≤ dist (s.points j) (s.points k) := by
          have := hδ_sep j k (Ne.symm hkj); linarith
        have htent0 : tent k ⟨s.points j, hs j⟩ = 0 := by
          dsimp only [tent]
          apply max_eq_left
          have : 1 ≤ dist (s.points j) (s.points k) / δ := (one_le_div hδ_pos).mpr hdk
          linarith
        simp [htent0]
      · intro h; exact absurd (Finset.mem_univ j) h
    have heval : interpProjector s hs f x = ∑ j : Fin (n + 1), |lagrangePoly s j x.1| := by
      rw [interpProjector_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hf_vert j]
      dsimp only [sg]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
    calc ∑ j : Fin (n + 1), |lagrangePoly s j x.1|
        = |interpProjector s hs f x| := by
            rw [heval, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      _ = ‖interpProjector s hs f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖interpProjector s hs f‖ := ContinuousMap.norm_coe_le_norm _ x
      _ ≤ ‖interpProjector s hs‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ f
      _ ≤ ‖interpProjector s hs‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
      _ = ‖interpProjector s hs‖ := mul_one _

/-- Equation (2) determinant form:
$\|P\|_K = \max_{x \in K} \sum_{j=1}^{n+1} |\Delta_j(x)| / |\Delta|$. -/
theorem norm_interpProjector_eq_iSup_det {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    [CompactSpace K] (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ K) :
    ‖interpProjector s hs‖ =
      ⨆ x : K, ∑ j : Fin (n + 1), |detReplaceRow s j x.1| / |(vertexMatrix s).det| := by
  rw [norm_interpProjector_eq_iSup]
  congr 1
  ext x
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lagrangePoly_eq_div_det, abs_div]

theorem sum_abs_lagrangePoly_le_norm {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    ∑ j : Fin (n + 1), |lagrangePoly s j x| ≤ ‖interpProjector s hs‖ := by
  rw [norm_interpProjector_eq_iSup]
  have hcont : Continuous (fun y : K ↦ ∑ j : Fin (n + 1), |lagrangePoly s j y.1|) :=
    continuous_sum_finset _ _ fun j _ ↦
      ((lagrangePoly s j).continuous_of_finiteDimensional.comp continuous_subtype_val).abs
  exact le_ciSup (isCompact_range hcont).bddAbove ⟨x, hx⟩

theorem one_le_norm_interpProjector {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K) :
    1 ≤ ‖interpProjector s hs‖ := by
  have h1 : (1 : ℝ) = ∑ j : Fin (n + 1), |lagrangePoly s j (s.points 0)| := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [h1]
  exact sum_abs_lagrangePoly_le_norm s hs (hs 0)

/-- Convexity of $x \mapsto \sum_{j=1}^{n+1} |\lambda_j(x)|$ implies that on a convex polytope
$K = \mathrm{conv}(V)$, $\|P\|_K = \max_{x \in V} \sum_{j=1}^{n+1} |\lambda_j(x)|$. -/
theorem norm_interpProjector_eq_sup'_vertices {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    [CompactSpace K] (V : Finset (EuclideanSpace ℝ (Fin n))) (hV : V.Nonempty)
    (hK : K = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K) :
    ‖interpProjector s hs‖ = V.sup' hV (fun x ↦ ∑ j : Fin (n + 1), |lagrangePoly s j x|) := by
  have : Nonempty K := ⟨⟨s.points 0, hs 0⟩⟩
  rw [norm_interpProjector_eq_iSup]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ ∑ j : Fin (n + 1), |lagrangePoly s j u|
  change (⨆ x : K, g x.1) = V.sup' hV g
  apply le_antisymm
  · refine ciSup_le fun x ↦ ?_
    have hx : x.1 ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) := hK ▸ x.2
    rw [convexHull_eq] at hx
    rcases hx with ⟨ι, t, w, z, hw0, hw1, hzV, hcm⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    have hval : ∀ j : Fin (n + 1),
        lagrangePoly s j x.1 = ∑ k ∈ t, w k * lagrangePoly s j (z k) := by
      intro j
      rw [← hcm]
      have haff : t.affineCombination ℝ z w = ∑ k ∈ t, w k • z k :=
        Finset.affineCombination_eq_linear_combination t z w hw1
      rw [← haff, Finset.map_affineCombination t z w hw1 (lagrangePoly s j),
        Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]
    calc g x.1
        = ∑ j : Fin (n + 1), |∑ k ∈ t, w k * lagrangePoly s j (z k)| := by simp_rw [g, hval]
      _ ≤ ∑ j : Fin (n + 1), ∑ k ∈ t, |w k * lagrangePoly s j (z k)| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simpa [Real.norm_eq_abs] using norm_sum_le t (fun k ↦ w k * lagrangePoly s j (z k))
      _ = ∑ k ∈ t, w k * g (z k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw0 k hk)]
      _ ≤ ∑ k ∈ t, w k * V.sup' hV g := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' g (Finset.mem_coe.mp (hzV k hk))) (hw0 k hk)
      _ = (∑ k ∈ t, w k) * V.sup' hV g := by rw [← Finset.sum_mul]
      _ = V.sup' hV g := by rw [hw1, one_mul]
  · rw [Finset.sup'_le_iff]
    intro v hv
    have hvK : v ∈ K := by
      rw [hK]
      exact subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) (Finset.mem_coe.mpr hv)
    have hcont : Continuous (fun y : K ↦ g y.1) :=
      continuous_sum_finset _ _ fun j _ ↦
        ((lagrangePoly s j).continuous_of_finiteDimensional.comp continuous_subtype_val).abs
    exact le_ciSup (isCompact_range hcont).bddAbove ⟨v, hvK⟩

theorem norm_interpProjector_unitCube_eq_sup' {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ unitCube n) :
    ‖interpProjector s hs‖ =
      (unitCubeVertices n).sup' (unitCubeVertices_nonempty n)
        (fun x ↦ ∑ j : Fin (n + 1), |lagrangePoly s j x|) :=
  norm_interpProjector_eq_sup'_vertices (unitCubeVertices n) (unitCubeVertices_nonempty n)
    (convexHull_unitCubeVertices n).symm s hs

theorem norm_interpProjector_symmCube_eq_sup' {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ symmCube n) :
    ‖interpProjector s hs‖ =
      (symmCubeVertices n).sup' (symmCubeVertices_nonempty n)
        (fun x ↦ ∑ j : Fin (n + 1), |lagrangePoly s j x|) :=
  norm_interpProjector_eq_sup'_vertices (symmCubeVertices n) (symmCubeVertices_nonempty n)
    (convexHull_symmCubeVertices n).symm s hs

/-- Basic Lagrange polynomials are invariant under invertible affine maps. -/
theorem lagrangePoly_map_affineEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly (s.map e.toAffineMap e.injective) j (e x) = lagrangePoly s j x := by
  let L : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
    (lagrangePoly (s.map e.toAffineMap e.injective) j).comp e.toAffineMap
  have h := affineMap_eq_sum_lagrangePoly s L x
  change L x = lagrangePoly s j x
  rw [h]
  have hvert : ∀ k : Fin (n + 1), L (s.points k) = if k = j then 1 else 0 := by
    intro k
    change lagrangePoly (s.map e.toAffineMap e.injective) j
      ((s.map e.toAffineMap e.injective).points k) = if k = j then 1 else 0
    exact lagrangePoly_vertex _ j k
  simp [hvert]

/-- Reindexing vertices permutes basic Lagrange polynomials. -/
theorem lagrangePoly_reindex {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (e : Fin (n + 1) ≃ Fin (n + 1)) (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly (s.reindex e) j x = lagrangePoly s (e.symm j) x := by
  have h := affineMap_eq_sum_lagrangePoly s (lagrangePoly (s.reindex e) j) x
  rw [h]
  have hvert : ∀ k : Fin (n + 1),
      lagrangePoly (s.reindex e) j (s.points k) = if k = e.symm j then 1 else 0 := by
    intro k
    have hk : s.points k = (s.reindex e).points (e k) := by simp
    rw [hk, lagrangePoly_vertex]
    by_cases hkj : e k = j
    · have : k = e.symm j := (Equiv.eq_symm_apply e).mpr hkj
      simp [this]
    · have : k ≠ e.symm j := fun hc ↦ hkj ((Equiv.eq_symm_apply e).mp hc)
      simp [hkj, this]
  simp [hvert]

/-- Invertible affine equivalences preserve the interpolation projector norm. -/
theorem norm_interpProjector_map_affineEquiv {n : ℕ}
    {K K' : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K] [CompactSpace K']
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (hK : e '' K = K')
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K) :
    ‖interpProjector (K := K') (s.map e.toAffineMap e.injective)
      (fun j ↦ hK ▸ Set.mem_image_of_mem e (hs j))‖ = ‖interpProjector s hs‖ := by
  have : Nonempty K := ⟨⟨s.points 0, hs 0⟩⟩
  have : Nonempty K' := ⟨⟨e (s.points 0), hK ▸ Set.mem_image_of_mem e (hs 0)⟩⟩
  rw [norm_interpProjector_eq_iSup, norm_interpProjector_eq_iSup]
  have hcont : Continuous (fun x : K ↦ ∑ j : Fin (n + 1), |lagrangePoly s j x.1|) :=
    continuous_sum_finset _ _ fun j _ ↦
      ((lagrangePoly s j).continuous_of_finiteDimensional.comp continuous_subtype_val).abs
  have hcont' : Continuous (fun y : K' ↦
      ∑ j : Fin (n + 1), |lagrangePoly (s.map e.toAffineMap e.injective) j y.1|) :=
    continuous_sum_finset _ _ fun j _ ↦
      ((lagrangePoly _ j).continuous_of_finiteDimensional.comp continuous_subtype_val).abs
  apply le_antisymm
  · refine ciSup_le fun y ↦ ?_
    have hy : y.1 ∈ e '' K := hK ▸ y.2
    rcases hy with ⟨x, hx, hxy⟩
    rw [← hxy]
    simp_rw [lagrangePoly_map_affineEquiv]
    exact le_ciSup (isCompact_range hcont).bddAbove ⟨x, hx⟩
  · refine ciSup_le fun x ↦ ?_
    have hx' : e x.1 ∈ K' := hK ▸ Set.mem_image_of_mem e x.2
    have hle := le_ciSup (isCompact_range hcont').bddAbove ⟨e x.1, hx'⟩
    simpa only [lagrangePoly_map_affineEquiv] using hle

/-- Reindexing vertices of a simplex preserves its interpolation projector norm. -/
theorem norm_interpProjector_reindex {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K)
    (e : Fin (n + 1) ≃ Fin (n + 1)) :
    ‖interpProjector (K := K) (s.reindex e) (fun j ↦ by simpa using hs (e.symm j))‖ =
      ‖interpProjector s hs‖ := by
  rw [norm_interpProjector_eq_iSup, norm_interpProjector_eq_iSup]
  congr 1
  ext x
  simp_rw [lagrangePoly_reindex]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-! ### Minimal Projector Norm $\theta_n$ and $\mu$-Vertices -/

/-- The minimal operator norm $\theta_n$ of an interpolation projector on $Q_n$ over all
nondegenerate $n$-simplices contained in $Q_n$. -/
noncomputable def minProjectorNorm (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (hs : ∀ j, s.points j ∈ unitCube n), ‖interpProjector s hs‖ = r}

theorem minProjectorNorm_def (n : ℕ) :
    minProjectorNorm n =
      sInf {r : ℝ | ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
        (hs : ∀ j, s.points j ∈ unitCube n), ‖interpProjector s hs‖ = r} := by
  rfl

theorem minProjectorNorm_le {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ unitCube n) :
    minProjectorNorm n ≤ ‖interpProjector s hs‖ := by
  rw [minProjectorNorm_def]
  refine csInf_le ⟨1, ?_⟩ ⟨s, hs, rfl⟩
  rintro r ⟨s', hs', rfl⟩
  exact one_le_norm_interpProjector s' hs'

theorem le_minProjectorNorm {n : ℕ} {c : ℝ}
    (h : ∀ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
      (hs : ∀ j, s.points j ∈ unitCube n), c ≤ ‖interpProjector s hs‖) :
    c ≤ minProjectorNorm n := by
  rw [minProjectorNorm_def]
  refine le_csInf ⟨‖interpProjector (stdCornerSimplex n) (stdCornerSimplex_mem_unitCube n)‖,
    ⟨stdCornerSimplex n, stdCornerSimplex_mem_unitCube n, rfl⟩⟩ ?_
  rintro r ⟨s, hs, rfl⟩
  exact h s hs

/-- A vertex $x \in V$ of a cube $Q$ is a *$\mu$-vertex* with respect to simplex $S \subset Q$
if $\sum_{j=1}^{n+1} |\lambda_j(x)| = \|P\|_Q$ and exactly $\mu$ values $\lambda_j(x)$ are
strictly negative (Section 3, lines 536–544). -/
def IsMuVertex {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (V : Finset (EuclideanSpace ℝ (Fin n)))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K)
    (μ : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ V ∧ (∑ j : Fin (n + 1), |lagrangePoly s j x|) = ‖interpProjector s hs‖ ∧
    (Finset.univ.filter fun j : Fin (n + 1) ↦ lagrangePoly s j x < 0).card = μ

theorem isMuVertex_def {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    (V : Finset (EuclideanSpace ℝ (Fin n)))
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (hs : ∀ j, s.points j ∈ K)
    (μ : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsMuVertex V s hs μ x =
      (x ∈ V ∧ (∑ j : Fin (n + 1), |lagrangePoly s j x|) = ‖interpProjector s hs‖ ∧
        (Finset.univ.filter fun j : Fin (n + 1) ↦ lagrangePoly s j x < 0).card = μ) := by
  rfl

/-! ### Exact Simplex Volume Formula: $\mathrm{vol}(S) = |\det(\mathbf{S})| / n!$ -/

/-- Volume of the standard corner simplex $\mathrm{conv}(0, e_1, \dots, e_n)$ equals $1 / n!$. -/
theorem stdCornerSimplex_volume (n : ℕ) :
    (stdCornerSimplex n).volume = (n.factorial : ℝ)⁻¹ := by
  induction n with
  | zero =>
    simp [Affine.Simplex.volume_eq_one]
  | succ m ih =>
    have hvol := Affine.Simplex.volume_eq (stdCornerSimplex (m + 1)) (Fin.castSucc (Fin.last m))
    let emb : EuclideanSpace ℝ (Fin m) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      { toFun := fun x ↦ WithLp.toLp 2 (Fin.lastCases (motive := fun _ ↦ ℝ) 0 (fun i : Fin m ↦ x i))
        linear :=
          { toFun := fun x ↦ WithLp.toLp 2
              (Fin.lastCases (motive := fun _ ↦ ℝ) 0 (fun i : Fin m ↦ x i))
            map_add' := fun x y ↦ by
              ext i
              refine Fin.lastCases ?_ ?_ i <;> simp
            map_smul' := fun r x ↦ by
              ext i
              refine Fin.lastCases ?_ ?_ i <;> simp }
        map_vadd' := fun p v ↦ by
          ext i
          refine Fin.lastCases ?_ ?_ i <;> simp [vadd_eq_add]
        norm_map := fun x ↦ by
          simp only [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
          simp }
    have hemb_apply : ∀ (x : EuclideanSpace ℝ (Fin m)) (i : Fin (m + 1)),
        (emb x).ofLp i = Fin.lastCases (motive := fun _ ↦ ℝ) 0 (fun r : Fin m ↦ x.ofLp r) i :=
      fun _ _ ↦ rfl
    have hemb_zero : emb 0 = 0 := by
      ext i
      rw [hemb_apply]
      refine Fin.lastCases ?_ ?_ i <;> simp
    have hface : (stdCornerSimplex (m + 1)).faceOpposite (Fin.castSucc (Fin.last m)) =
        (stdCornerSimplex m).map emb.toAffineMap emb.injective := by
      refine Affine.Simplex.ext fun j ↦ ?_
      rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove, Affine.Simplex.map_points]
      change (stdCornerSimplex (m + 1)).points ((Fin.castSucc (Fin.last m)).succAbove j) =
        emb ((stdCornerSimplex m).points j)
      refine Fin.lastCases (n := m) ?_ ?_ j
      · have hsucc : (Fin.castSucc (Fin.last m)).succAbove (Fin.last m) = Fin.last (m + 1) := by
          ext; simp [Fin.succAbove]
        rw [hsucc, stdCornerSimplex_points_last, stdCornerSimplex_points_last, hemb_zero]
      · intro k
        have hsucc : (Fin.castSucc (Fin.last m)).succAbove k.castSucc = k.castSucc.castSucc := by
          ext; simp [Fin.succAbove, Fin.lt_def]
        rw [hsucc, stdCornerSimplex_points_castSucc, stdCornerSimplex_points_castSucc]
        ext i
        rw [hemb_apply]
        refine Fin.lastCases ?_ ?_ i
        · have hne : Fin.last m ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
          simp [EuclideanSpace.single, hne]
        · intro r
          by_cases hrk : r = k
          · subst hrk; simp [EuclideanSpace.single]
          · have hne : r.castSucc ≠ k.castSucc := fun hc ↦ hrk (Fin.castSucc_injective _ hc)
            simp [EuclideanSpace.single, hrk, hne]
    have hface_vol : ((stdCornerSimplex (m + 1)).faceOpposite (Fin.castSucc (Fin.last m))).volume =
        (m.factorial : ℝ)⁻¹ := by
      rw [hface, Affine.Simplex.volume_map, ih]
    let F := (stdCornerSimplex (m + 1)).faceOpposite (Fin.castSucc (Fin.last m))
    let foot := (stdCornerSimplex (m + 1)).altitudeFoot (Fin.castSucc (Fin.last m))
    have h0mem : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ affineSpan ℝ (Set.range F.points) := by
      have h0eq : (0 : EuclideanSpace ℝ (Fin (m + 1))) = F.points (Fin.last m) := by
        rw [show F = (stdCornerSimplex m).map emb.toAffineMap emb.injective from hface,
          Affine.Simplex.map_points]
        change (0 : EuclideanSpace ℝ (Fin (m + 1))) = emb ((stdCornerSimplex m).points (Fin.last m))
        rw [stdCornerSimplex_points_last, hemb_zero]
      rw [h0eq]
      exact subset_affineSpan ℝ _ (Set.mem_range_self _)
    have hfoot_mem : foot ∈ affineSpan ℝ (Set.range F.points) :=
      Affine.Simplex.altitudeFoot_mem_affineSpan_faceOpposite _ _
    have hdir_last : ∀ u ∈ (affineSpan ℝ (Set.range F.points)).direction, u (Fin.last m) = 0 := by
      intro u hu
      rw [direction_affineSpan] at hu
      have hsub : vectorSpan ℝ (Set.range F.points) ≤
          LinearMap.ker (EuclideanSpace.proj (Fin.last m)).toLinearMap := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
        change (F.points j - F.points k) (Fin.last m) = 0
        rw [show F = (stdCornerSimplex m).map emb.toAffineMap emb.injective from hface]
        simp [emb]
      exact hsub hu
    have hfoot_dir : (0 : EuclideanSpace ℝ (Fin (m + 1))) - foot ∈
        (affineSpan ℝ (Set.range F.points)).direction :=
      AffineSubspace.vsub_mem_direction h0mem hfoot_mem
    have hfoot_orth : (stdCornerSimplex (m + 1)).points (Fin.castSucc (Fin.last m)) - foot ∈
        (affineSpan ℝ (Set.range F.points)).directionᗮ :=
      EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ _
    have hem_orth : (stdCornerSimplex (m + 1)).points (Fin.castSucc (Fin.last m)) - 0 ∈
        (affineSpan ℝ (Set.range F.points)).directionᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hul := hdir_last u hu
      rw [sub_zero, stdCornerSimplex_points_castSucc, PiLp.inner_apply,
        Finset.sum_eq_single (Fin.last m)]
      · simp [hul]
      · intro i _ hi
        simp [EuclideanSpace.single, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdiff_orth : (0 : EuclideanSpace ℝ (Fin (m + 1))) - foot ∈
        (affineSpan ℝ (Set.range F.points)).directionᗮ := by
      have heq : (0 : EuclideanSpace ℝ (Fin (m + 1))) - foot =
          ((stdCornerSimplex (m + 1)).points (Fin.castSucc (Fin.last m)) - foot) -
            ((stdCornerSimplex (m + 1)).points (Fin.castSucc (Fin.last m)) - 0) := by abel
      rw [heq]
      exact Submodule.sub_mem _ hfoot_orth hem_orth
    have hfoot_eq : foot = 0 := by
      have hinner : ⟪(0 : EuclideanSpace ℝ (Fin (m + 1))) - foot,
          (0 : EuclideanSpace ℝ (Fin (m + 1))) - foot⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hdiff_orth _ hfoot_dir
      have hzero : (0 : EuclideanSpace ℝ (Fin (m + 1))) - foot = 0 :=
        inner_self_eq_zero.mp hinner
      exact (sub_eq_zero.mp hzero).symm
    have hheight : (stdCornerSimplex (m + 1)).height (Fin.castSucc (Fin.last m)) = 1 := by
      rw [Affine.Simplex.height]
      change dist ((stdCornerSimplex (m + 1)).points (Fin.castSucc (Fin.last m))) foot = 1
      rw [hfoot_eq, stdCornerSimplex_points_castSucc, dist_zero_right, EuclideanSpace.norm_eq,
        Finset.sum_eq_single (Fin.last m)]
      · simp [EuclideanSpace.single]
      · intro i _ hi; simp [EuclideanSpace.single, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hvol, hheight, hface_vol, Nat.factorial_succ]
    push_cast
    rw [mul_one, ← mul_inv]

/-- The volume of any nondegenerate $n$-simplex $S$ in $\mathbb{R}^n$ equals
$|\det(\mathbf{S})| / n!$. -/
theorem simplex_volume_eq_abs_det_div_factorial {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    s.volume = |(vertexMatrix s).det| / (n.factorial : ℝ) := by
  let p₀ : EuclideanSpace ℝ (Fin n) := s.points (Fin.last n)
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (s.points j.castSucc - p₀) i
  let eLp : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    eLp.symm.toLinearMap.comp ((Matrix.toLin' M).comp eLp.toLinearMap)
  have hT_single : ∀ j : Fin n, T (EuclideanSpace.single j (1 : ℝ)) = s.points j.castSucc - p₀ := by
    intro j
    ext i
    change (M *ᵥ (fun k : Fin n ↦ EuclideanSpace.single j (1 : ℝ) k)) i =
      (s.points j.castSucc - p₀) i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [M, EuclideanSpace.single]
    · intro k _ hkj
      simp [EuclideanSpace.single, hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hdet_T : LinearMap.det T = M.det := by
    rw [show T = (eLp.symm : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
      (Matrix.toLin' M) ∘ₗ (eLp.symm.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ)) from rfl,
      LinearMap.det_conj (Matrix.toLin' M) eLp.symm, LinearMap.det_toLin']
  have hdet_eq : |(vertexMatrix s).det| = |M.det| := by
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun r c ↦
        if r = Fin.last n then vertexMatrix s (Fin.last n) c
        else vertexMatrix s r c - vertexMatrix s (Fin.last n) c
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun r k ↦
        (if r = k then 1 else 0) + (if r ≠ Fin.last n ∧ k = Fin.last n then 1 else 0)
    have hLB : L * B = vertexMatrix s := by
      ext r c
      rw [Matrix.mul_apply]
      by_cases hr : r = Fin.last n
      · subst hr
        rw [Finset.sum_eq_single (Fin.last n)]
        · simp [L, B]
        · intro k _ hk; simp [L, hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_add r (Fin.last n)]
        · simp [L, B, hr]
        · exact hr
        · intro k _ hkr
          simp [L, Ne.symm hkr.1, hkr.2]
        · intro h; exact absurd (Finset.mem_univ r) h
        · intro h; exact absurd (Finset.mem_univ _) h
    have hL_tri : L.BlockTriangular id := by
      intro r k hk
      have hne : r ≠ k := ne_of_gt hk
      have hk_last : k ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hk (Fin.le_last r))
      simp [L, hne, hk_last]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hL_tri]
      refine Finset.prod_eq_one fun r _ ↦ ?_
      by_cases hr : r = Fin.last n <;> simp [L, hr]
    have hrow : (vertexMatrix s).det = B.det := by
      rw [← hLB, Matrix.det_mul, hL_det, one_mul]
    rw [hrow]
    have hB_det : B.det = Mᵀ.det := by
      have hexp := Matrix.det_succ_column (n := n) B (Fin.last n)
      rw [hexp, Finset.sum_eq_single (Fin.last n)]
      · simp only [Fin.val_last, Fin.succAbove_last]
        have hsign : (-1 : ℝ) ^ (n + n) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        have hlast : B (Fin.last n) (Fin.last n) = 1 := by simp [B]
        rw [hsign, hlast, one_mul, one_mul]
        congr 1
        ext i j
        simp [B, M, p₀, Fin.ne_of_lt (Fin.castSucc_lt_last i)]
      · intro r _ hr
        have hzero : B r (Fin.last n) = 0 := by simp [B, hr]
        simp [hzero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hB_det, Matrix.det_transpose]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    have := vertexMatrix_det_ne_zero s
    rw [← abs_eq_zero, ← hdet_eq, abs_eq_zero] at h0
    exact this h0
  let M_equiv : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.toLin' M |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
  let T_equiv : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    eLp.trans (M_equiv.trans eLp.symm)
  let aff : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    T_equiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) p₀)
  have haff_apply : ∀ x, aff x = T x + p₀ := fun x ↦ by
    simp [aff, T_equiv, M_equiv, T, vadd_eq_add, add_comm]
  have hs_eq : s = (stdCornerSimplex n).map aff.toAffineMap aff.injective := by
    refine Affine.Simplex.ext fun j ↦ ?_
    change s.points j = aff ((stdCornerSimplex n).points j)
    rw [haff_apply]
    refine Fin.lastCases ?_ ?_ j
    · simp [stdCornerSimplex_points_last, p₀]
    · intro k; simp [stdCornerSimplex_points_castSucc, hT_single k]
  have himage : s.closedInterior = (fun x ↦ T x + p₀) '' (stdCornerSimplex n).closedInterior := by
    ext y
    constructor
    · intro hy
      refine ⟨aff.symm y, ?_, ?_⟩
      · rw [mem_closedInterior_iff_lagrangePoly_nonneg] at hy ⊢
        intro j
        have hj := hy j
        rw [hs_eq] at hj
        have hlp := lagrangePoly_map_affineEquiv aff (stdCornerSimplex n) j (aff.symm y)
        rw [AffineEquiv.apply_symm_apply] at hlp
        rwa [hlp] at hj
      · dsimp only
        rw [← haff_apply, AffineEquiv.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      dsimp only
      rw [← haff_apply, mem_closedInterior_iff_lagrangePoly_nonneg]
      rw [mem_closedInterior_iff_lagrangePoly_nonneg] at hx
      intro j
      rw [hs_eq, lagrangePoly_map_affineEquiv]
      exact hx j
  rw [Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
    himage, MeasureTheory.Measure.real_def]
  have hmeas_trans :
      MeasureTheory.volume ((fun x ↦ T x + p₀) '' (stdCornerSimplex n).closedInterior) =
        MeasureTheory.volume (T '' (stdCornerSimplex n).closedInterior) := by
    have hset : (fun x ↦ T x + p₀) '' (stdCornerSimplex n).closedInterior =
        (fun x ↦ x + (-p₀)) ⁻¹' (T '' (stdCornerSimplex n).closedInterior) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by abel⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, by rw [hxy]; abel⟩
    rw [hset, MeasureTheory.measure_preimage_add_right]
  rw [hmeas_trans, MeasureTheory.Measure.addHaar_image_linearMap, hdet_T,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← MeasureTheory.Measure.real_def,
    ← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
    stdCornerSimplex_volume, hdet_eq, div_eq_mul_inv]

end

end Papers.arxiv_2205_03658
