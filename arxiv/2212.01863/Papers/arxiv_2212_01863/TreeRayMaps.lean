module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Manuilov,
"Inverse semigroups of metrics on doubles related to certain subsets",
arXiv:2212.01863 (v1), https://arxiv.org/abs/2212.01863. Original paper
copyright (c) 2022 V. Manuilov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_01863.TreeRays
public import Papers.arxiv_2212_01863.LocallyBiLipschitz

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Boundary Bi-Lipschitz Control and Branch Maps on Rooted Trees

Formalization of Lemma 6.1 and nested Lemma 6.3 of V. Manuilov,
*Inverse semigroups of metrics on doubles related to certain subsets* (`arXiv:2212.01863v1`,
standard Lean axioms):

- `treeBoundary_biLipschitz_of_rayDoubleMetricSemigroup`: Lemma 6.1 establishing uniform
  bi-Lipschitz control on the visual boundary ultrametric
  $d_{\partial X}(r_1, r_2) = e^{-|\gamma|}$ for ray-pairs induced by $s \in M(X)_r$.
- `Papers.arxiv_2212_01863.treeBranchSubset`,
  `Papers.arxiv_2212_01863.treeRayPush`,
  `Papers.arxiv_2212_01863.treeRayMap_almostIsometric_on_branch`: nested Lemma 6.3 proving
  almost-isometric displacement $|d_X(f(x), f(y)) - d_X(x, y)| \le 2 C_m$ and ray-choice
  independence $d_X(f(x), f'(x)) \le 2 C_m$ on the branch union $E_{m+1} \subseteq X$.

## Main declarations

- `Papers.arxiv_2212_01863.treeBoundary_biLipschitz_of_rayDoubleMetricSemigroup`
- `Papers.arxiv_2212_01863.treeBranchSubset`
- `Papers.arxiv_2212_01863.treeRayPush`
- `Papers.arxiv_2212_01863.treeRayMap_almostIsometric_on_branch`

## Source correspondence

- `main.tex`, Section 6 (lines 457–502: Lemma `\label{rays}`
  and nested Lemma 6.3 inside the proof of Theorem 6.2).
-/

public section

namespace Papers.arxiv_2212_01863

/-! ### 1. Lemma 6.1: Bi-Lipschitz Control on Tree Boundary -/

section Lemma61

theorem dist_toGeodesicRay_nat_of_ne {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) {r₁ r₂ : TreeVertexRay hG o} (hne : r₁ ≠ r₂)
    {R : ℕ} (hR : commonPrefixLen r₁ r₂ < R) :
    dist (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) (r₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) =
      2 * ((R : ℝ) - (commonPrefixLen r₁ r₂ : ℝ)) := by
  let L := commonPrefixLen r₁ r₂
  have hR_pos : 0 < R := lt_of_le_of_lt (Nat.zero_le L) hR
  have h1_ne : r₁ R ≠ o := r₁.ne_root_of_pos hR_pos
  have h2_ne : r₂ R ≠ o := r₂.ne_root_of_pos hR_pos
  have hnot_anc₁₂ : ¬ hG.IsAncestor o (r₁ R) (r₂ R) := by
    intro hanc
    have hq := r₂.eq_of_isAncestor hanc
    rw [r₁.vertexLength_apply] at hq
    have hle := (le_commonPrefixLen_iff_apply_eq hne R).mpr hq
    omega
  have hnot_anc₂₁ : ¬ hG.IsAncestor o (r₂ R) (r₁ R) := by
    intro hanc
    have hq := r₁.eq_of_isAncestor hanc
    rw [r₂.vertexLength_apply] at hq
    have hle := (le_commonPrefixLen_iff_apply_eq hne R).mpr hq.symm
    omega
  have hlca_eq : treeLCA hG o (r₁ R) (r₂ R) = r₁ L := by
    have hL_le : L ≤ R := Nat.le_of_lt hR
    have hanc1 : hG.IsAncestor o (r₁ L) (r₁ R) := r₁.isAncestor_of_le hL_le
    have hanc2 : hG.IsAncestor o (r₁ L) (r₂ R) :=
      apply_commonPrefixLen_eq hne ▸ r₂.isAncestor_of_le hL_le
    have hanc_lca : hG.IsAncestor o (r₁ L) (treeLCA hG o (r₁ R) (r₂ R)) :=
      ((treeLCA_spec hG o (r₁ R) (r₂ R)).2.2 (r₁ L)).mp ⟨hanc1, hanc2⟩
    have hq := r₁.eq_of_isAncestor (treeLCA_spec hG o (r₁ R) (r₂ R)).1
    have hlen_le : L ≤ G.vertexLength o (treeLCA hG o (r₁ R) (r₂ R)) := by
      simpa [r₁.vertexLength_apply] using hG.vertexLength_le_of_isAncestor hanc_lca
    have hlen_lt : G.vertexLength o (treeLCA hG o (r₁ R) (r₂ R)) < L + 1 := by
      by_contra hge
      push Not at hge
      have hanc_lca2 :
          hG.IsAncestor o (r₁ (G.vertexLength o (treeLCA hG o (r₁ R) (r₂ R)))) (r₂ R) := by
        have htmp := (treeLCA_spec hG o (r₁ R) (r₂ R)).2.1
        rwa [hq] at htmp
      have h2 := r₂.eq_of_isAncestor (hG.isAncestor_trans (r₁.isAncestor_of_le hge) hanc_lca2)
      rw [r₁.vertexLength_apply] at h2
      exact apply_commonPrefixLen_add_one_ne hne h2
    have hlen_eq : G.vertexLength o (treeLCA hG o (r₁ R) (r₂ R)) = L := by omega
    rw [hq, hlen_eq]
  rw [r₁.toGeodesicRay_nat, r₂.toGeodesicRay_nat, RootedTreeSpace.vertex_of_ne hG h1_ne,
    RootedTreeSpace.vertex_of_ne hG h2_ne,
    dist_branch_branch_of_not_isAncestor hG o hnot_anc₁₂ hnot_anc₂₁,
    RootedTreeSpace.depth_branch, RootedTreeSpace.depth_branch,
    r₁.vertexLength_apply, r₂.vertexLength_apply, hlca_eq, r₁.vertexLength_apply]
  ring

theorem treeBoundary_biLipschitz_of_cross_le {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (ρ : CompatibleDoubleMetric (RootedTreeSpace hG o))
    {r₁ r₂ t₁ t₂ : TreeVertexRay hG o} {C : ℝ}
    (hcross₁ : ∀ R : ℕ, ρ.cross (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (t₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) ≤ C)
    (hcross₂ : ∀ R : ℕ, ρ.cross (r₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (t₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) ≤ C) :
    Real.exp (-C) * dist r₁ r₂ ≤ dist t₁ t₂ ∧ dist t₁ t₂ ≤ Real.exp C * dist r₁ r₂ := by
  have heq_iff : r₁ = r₂ ↔ t₁ = t₂ := by
    constructor
    · rintro rfl
      by_contra ht
      set M := commonPrefixLen t₁ t₂
      set R := M + Nat.ceil C + 2 with hR
      have hMR : M < R := by omega
      have hd_r : dist (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
          (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) = 0 := dist_self _
      have hd_t : dist (t₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
          (t₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) = 2 * ((R : ℝ) - (M : ℝ)) :=
        dist_toGeodesicRay_nat_of_ne hG o ht hMR
      have htri := ρ.dist_le_cross_add_cross_right
        (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
        (t₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
        (t₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      have hc1 := hcross₁ R; have hc2 := hcross₂ R
      have hceil := Nat.le_ceil C
      have hR_real : (R : ℝ) = (M : ℝ) + (Nat.ceil C : ℝ) + 2 := by rw [hR]; push_cast; ring
      linarith
    · intro ht_eq
      by_contra hr
      set L := commonPrefixLen r₁ r₂
      set R := L + Nat.ceil C + 2 with hR
      have hLR : L < R := by omega
      have hd_t : dist (t₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
          (t₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) = 0 := by rw [ht_eq, dist_self]
      have hd_r : dist (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
          (r₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) = 2 * ((R : ℝ) - (L : ℝ)) :=
        dist_toGeodesicRay_nat_of_ne hG o hr hLR
      have htri := ρ.dist_le_cross_add_cross_left
        (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
        (r₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
        (t₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      have hc1 := hcross₁ R; have hc2 := hcross₂ R
      have hc2' : ρ.cross (r₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
          (t₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) ≤ C := by rw [ht_eq]; exact hc2
      have hceil := Nat.le_ceil C
      have hR_real : (R : ℝ) = (L : ℝ) + (Nat.ceil C : ℝ) + 2 := by rw [hR]; push_cast; ring
      linarith
  by_cases hr : r₁ = r₂
  · have ht := heq_iff.mp hr
    subst hr; subst ht; simp
  · have ht : t₁ ≠ t₂ := fun h ↦ hr (heq_iff.mpr h)
    set L := commonPrefixLen r₁ r₂
    set M := commonPrefixLen t₁ t₂
    set R := max L M + 1 with hR
    have hLR : L < R := lt_of_le_of_lt (le_max_left L M) (by omega)
    have hMR : M < R := lt_of_le_of_lt (le_max_right L M) (by omega)
    have hd_r : dist (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
        (r₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) = 2 * ((R : ℝ) - (L : ℝ)) :=
      dist_toGeodesicRay_nat_of_ne hG o hr hLR
    have hd_t : dist (t₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
        (t₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩) = 2 * ((R : ℝ) - (M : ℝ)) :=
      dist_toGeodesicRay_nat_of_ne hG o ht hMR
    have hRL : (L : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (by omega)
    have hRM : (M : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (by omega)
    have h1 := ρ.dist_le_cross_add_cross_left
      (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (r₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (t₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
    have h2 := ρ.cross_le_cross_add_dist
      (r₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (t₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (t₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
    rw [dist_comm (t₂.toGeodesicRay _) (t₁.toGeodesicRay _)] at h2
    have h3 := ρ.dist_le_cross_add_cross_right
      (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (t₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (t₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
    have h4 := ρ.cross_le_dist_add_cross
      (r₁.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (r₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
      (t₂.toGeodesicRay ⟨R, Nat.cast_nonneg R⟩)
    have hc1 := hcross₁ R; have hc2 := hcross₂ R
    have hLM : |(M : ℝ) - (L : ℝ)| ≤ C := by rw [abs_le]; constructor <;> linarith
    rw [treeBoundary_dist_of_ne hr, treeBoundary_dist_of_ne ht]
    rw [abs_le] at hLM
    refine ⟨?_, ?_⟩
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

/-- If a ray element $s = [\rho] \in M(X)_r$ maps geodesic ray $\gamma_1$ to $\gamma_2$ in a
metric space $(X, x_0)$ with unique ray representatives, then $\rho(\gamma_1(u), \gamma_2(u)')$ is
uniformly bounded for all $u \ge 0$. -/
theorem exists_cross_geodesicRay_lt_of_action {X : Type*} [MetricSpace X] [Nonempty X] (x₀ : X)
    (huniq : UniqueRayRepresentatives X x₀)
    (s : RayDoubleMetricSubsemigroup X x₀)
    (ρ : CompatibleDoubleMetric X)
    (hρ : Quotient.mk (doubleCoarseSetoid X) ρ = s.1)
    (γ₁ γ₂ : Metric.GeodesicRay x₀)
    (hne : raySubsetDoubleMetricClass x₀ γ₁ * star s.1 * s.1 ≠ 0)
    (hse : s.1 * raySubsetDoubleMetricClass x₀ γ₁ =
      raySubsetDoubleMetricClass x₀ γ₂ * s.1)
    (hfs : raySubsetDoubleMetricClass x₀ γ₂ * s.1 * star s.1 =
      raySubsetDoubleMetricClass x₀ γ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Set.Ici (0 : ℝ),
      ρ.cross (γ₁ u) (γ₂ u) < C := by
  let Ψ : Set (Set.Ici (0 : ℝ) → X) :=
    Set.range fun γ : Metric.GeodesicRay x₀ ↦ (γ : Set.Ici (0 : ℝ) → X)
  have hΦ_eq : rayIdempotentFamily X x₀ = subsetFamily Ψ := by
    ext e; rw [mem_rayIdempotentFamily_iff, mem_subsetFamily_iff]
    exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨_, ⟨γ, rfl⟩, Set.range_nonempty γ, hγ.symm⟩,
      fun ⟨_, ⟨γ, rfl⟩, _, hγ⟩ ↦ ⟨γ, hγ.symm⟩⟩
  have hΦ : IsIdempotentFamily (subsetFamily Ψ) := by
    rw [← hΦ_eq]
    exact isIdempotentFamily_rayIdempotentFamily X x₀
  have hsΦ : s.1 ∈ idempotentSubsemigroup (subsetFamily Ψ) hΦ := by
    rw [mem_idempotentSubsemigroup_iff, ← hΦ_eq]
    exact mem_rayDoubleMetricSemigroup_iff.mp s.2
  obtain ⟨_, ⟨t', rfl⟩, _, hse', hfs', hex⟩ :=
    exists_almostIsometry_of_mul_star_ne_zero (Ψ := Ψ) (hΦ := hΦ)
      (ψ := (γ₁ : Set.Ici (0 : ℝ) → X))
      ⟨γ₁, rfl⟩ (Set.range_nonempty γ₁) ⟨s.1, hsΦ⟩ hne
  obtain ⟨C₁, f, _, hC₁, hf_ai, _, hcross_f, _⟩ := hex ρ hρ
  have hse'' : s.1 * raySubsetDoubleMetricClass x₀ γ₁ =
      raySubsetDoubleMetricClass x₀ t' * s.1 := hse'
  have hfs'' : raySubsetDoubleMetricClass x₀ t' * s.1 * star s.1 =
      raySubsetDoubleMetricClass x₀ t' := hfs'
  have ht'_eq_t : t' = γ₂ :=
    huniq t' γ₂
      (rayEquiv_iff_raySubsetDoubleMetricClass_eq.mpr
        (eq_of_mul_idempotent_eq (raySubsetDoubleMetricClass_mem_idempotents x₀ t')
          (raySubsetDoubleMetricClass_mem_idempotents x₀ γ₂)
          ⟨hse'', hfs''⟩ ⟨hse, hfs⟩))
  subst ht'_eq_t
  obtain ⟨φ, hφ⟩ : ∃ φ : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ),
      ∀ u : Set.Ici (0 : ℝ), (φ u : ℝ) = dist x₀ (f ⟨γ₁ u, ⟨u, rfl⟩⟩).1 :=
    ⟨fun u ↦ ⟨dist x₀ (f ⟨γ₁ u, ⟨u, rfl⟩⟩).1, dist_nonneg⟩, fun _ ↦ rfl⟩
  have hφ_ai : IsAlmostIsometric φ := by
    obtain ⟨C₂, hC₂, hf_ai⟩ := isAlmostIsometric_iff.mp hf_ai
    refine isAlmostIsometric_iff.mpr ⟨C₂, hC₂, fun u₁ u₂ ↦ ?_⟩
    obtain ⟨w₁, hw₁⟩ := (f ⟨γ₁ u₁, ⟨u₁, rfl⟩⟩).2
    obtain ⟨w₂, hw₂⟩ := (f ⟨γ₁ u₂, ⟨u₂, rfl⟩⟩).2
    have hd1 : dist (f ⟨γ₁ u₁, ⟨u₁, rfl⟩⟩).1 (f ⟨γ₁ u₂, ⟨u₂, rfl⟩⟩).1 = |w₁.1 - w₂.1| := by
      rw [← hw₁, ← hw₂, t'.dist_apply]
    have hφ1 : (φ u₁ : ℝ) = w₁.1 := by rw [hφ u₁, ← hw₁, t'.dist_base_apply w₁]
    have hφ2 : (φ u₂ : ℝ) = w₂.1 := by rw [hφ u₂, ← hw₂, t'.dist_base_apply w₂]
    have h_orig : |dist (f ⟨γ₁ u₁, ⟨u₁, rfl⟩⟩).1 (f ⟨γ₁ u₂, ⟨u₂, rfl⟩⟩).1 -
        dist (γ₁ u₁) (γ₁ u₂)| < C₂ :=
      hf_ai ⟨γ₁ u₁, ⟨u₁, rfl⟩⟩ ⟨γ₁ u₂, ⟨u₂, rfl⟩⟩
    rw [hd1, γ₁.dist_apply] at h_orig
    rw [Subtype.dist_eq, Real.dist_eq, hφ1, hφ2]
    exact h_orig
  obtain ⟨C₂, hC₂, hφ_close⟩ := hφ_ai.exists_dist_apply_lt_of_Ici
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun u ↦ ?_⟩
  obtain ⟨w, hw⟩ := (f ⟨γ₁ u, ⟨u, rfl⟩⟩).2
  have hφu : (φ u : ℝ) = w.1 := by rw [hφ u, ← hw, t'.dist_base_apply w]
  have hdist_ft : dist (f ⟨γ₁ u, ⟨u, rfl⟩⟩).1 (t' u) < C₂ := by
    have hclose_u : dist (φ u) u < C₂ := hφ_close u
    rw [Subtype.dist_eq, Real.dist_eq] at hclose_u
    rw [← hw, t'.dist_apply, ← hφu]
    exact hclose_u
  exact (ρ.cross_le_cross_add_dist (γ₁ u) (f ⟨γ₁ u, ⟨u, rfl⟩⟩).1 (t' u)).trans_lt
    (add_lt_add (hcross_f ⟨γ₁ u, ⟨u, rfl⟩⟩) hdist_ft)

theorem exists_cross_ray_lt_of_action {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V)
    (s : RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root)
    (ρ : CompatibleDoubleMetric (RootedTreeSpace hG o))
    (hρ : Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) ρ = s.1)
    (r t : TreeVertexRay hG o)
    (hne : raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
      r.toGeodesicRay * star s.1 * s.1 ≠ 0)
    (hse : s.1 * raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
      r.toGeodesicRay =
      raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
        t.toGeodesicRay * s.1)
    (hfs : raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
      t.toGeodesicRay * s.1 * star s.1 =
      raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
        t.toGeodesicRay) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Set.Ici (0 : ℝ),
      ρ.cross (r.toGeodesicRay u) (t.toGeodesicRay u) < C := by
  let γ₁ : Metric.GeodesicRay (RootedTreeSpace.root : RootedTreeSpace hG o) := r.toGeodesicRay
  let γ₂ : Metric.GeodesicRay (RootedTreeSpace.root : RootedTreeSpace hG o) := t.toGeodesicRay
  exact exists_cross_geodesicRay_lt_of_action
    (X := RootedTreeSpace hG o) (x₀ := (RootedTreeSpace.root : RootedTreeSpace hG o))
    (uniqueRayRepresentatives_rootedTreeSpace hG o) s ρ hρ γ₁ γ₂ hne hse hfs

/-- **Lemma 6.1**: For $s = [\rho] \in M(X)_r$ on a rooted tree $X$ and two
distinct rays $r_1 \neq r_2$ mapped to $t_1, t_2 \in \partial X$, there exists $K > 1$ such that
$K^{-1} < d_{\partial X}(t_1, t_2) / d_{\partial X}(r_1, r_2) < K$ (and
$K^{-1} d_{\partial X}(r_1, r_2) \le d_{\partial X}(t_1, t_2) \le K d_{\partial X}(r_1, r_2)$ for
all $r_1, r_2 \in \partial X$). -/
theorem treeBoundary_biLipschitz_of_rayDoubleMetricSemigroup {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) [Nonempty (RootedTreeSpace hG o)]
    (s : RayDoubleMetricSubsemigroup (RootedTreeSpace hG o) .root)
    (ρ : CompatibleDoubleMetric (RootedTreeSpace hG o))
    (hρ : Quotient.mk (doubleCoarseSetoid (RootedTreeSpace hG o)) ρ = s.1)
    (r₁ r₂ t₁ t₂ : TreeBoundary hG o)
    (hne₁ : raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
      r₁.toGeodesicRay * star s.1 * s.1 ≠ 0)
    (hne₂ : raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
      r₂.toGeodesicRay * star s.1 * s.1 ≠ 0)
    (hse₁ : s.1 * raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
      r₁.toGeodesicRay =
      raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
        t₁.toGeodesicRay * s.1)
    (hfs₁ : raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
      t₁.toGeodesicRay * s.1 * star s.1 =
      raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
        t₁.toGeodesicRay)
    (hse₂ : s.1 * raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
      r₂.toGeodesicRay =
      raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
        t₂.toGeodesicRay * s.1)
    (hfs₂ : raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
      t₂.toGeodesicRay * s.1 * star s.1 =
      raySubsetDoubleMetricClass (RootedTreeSpace.root : RootedTreeSpace hG o)
        t₂.toGeodesicRay) :
    ∃ K : ℝ, 1 < K ∧
      K⁻¹ * dist r₁ r₂ ≤ dist t₁ t₂ ∧ dist t₁ t₂ ≤ K * dist r₁ r₂ ∧
      (r₁ ≠ r₂ → K⁻¹ < dist t₁ t₂ / dist r₁ r₂ ∧ dist t₁ t₂ / dist r₁ r₂ < K) := by
  obtain ⟨C₁, hC₁, hc1⟩ := exists_cross_ray_lt_of_action hG o s ρ hρ r₁ t₁ hne₁ hse₁ hfs₁
  obtain ⟨C₂, hC₂, hc2⟩ := exists_cross_ray_lt_of_action hG o s ρ hρ r₂ t₂ hne₂ hse₂ hfs₂
  let C : ℝ := max C₁ C₂
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left C₁ C₂)
  obtain ⟨hlo, hhi⟩ := treeBoundary_biLipschitz_of_cross_le hG o ρ
    (fun R ↦ (hc1 ⟨R, Nat.cast_nonneg R⟩).le.trans (le_max_left C₁ C₂))
    (fun R ↦ (hc2 ⟨R, Nat.cast_nonneg R⟩).le.trans (le_max_right C₁ C₂))
  let K : ℝ := Real.exp (C + 1)
  have hK : 1 < K := Real.one_lt_exp_iff.mpr (by linarith)
  have hK_pos : 0 < K := by linarith
  have hexp_le : Real.exp C ≤ K := Real.exp_le_exp.mpr (by linarith)
  have hexp_lt : Real.exp C < K := Real.exp_lt_exp.mpr (by linarith)
  have hinv_le : K⁻¹ ≤ Real.exp (-C) := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
  have hinv_lt : K⁻¹ < Real.exp (-C) := by
    rw [← Real.exp_neg]; exact Real.exp_lt_exp.mpr (by linarith)
  refine ⟨K, hK,
    (mul_le_mul_of_nonneg_right hinv_le dist_nonneg).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hexp_le dist_nonneg),
    fun hr ↦ ?_⟩
  have hdist_pos : 0 < dist r₁ r₂ := dist_pos.mpr hr
  refine ⟨(lt_div_iff₀ hdist_pos).mpr
      ((mul_lt_mul_of_pos_right hinv_lt hdist_pos).trans_le hlo),
    (div_lt_iff₀ hdist_pos).mpr
      (hhi.trans_lt (mul_lt_mul_of_pos_right hexp_lt hdist_pos))⟩

end Lemma61

/-! ### 2. Nested Lemma 6.3: Almost-Isometric Branch Maps on Trees -/

section Lemma63

theorem dist_toGeodesicRay_universal {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) {r₁ r₂ : TreeVertexRay hG o} (hne : r₁ ≠ r₂)
    (a b : Set.Ici (0 : ℝ)) :
    dist (r₁.toGeodesicRay a) (r₂.toGeodesicRay b) =
      a.1 + b.1 - 2 * min a.1 (min b.1 (commonPrefixLen r₁ r₂ : ℝ)) := by
  let c : ℕ := commonPrefixLen r₁ r₂
  have hprefix_eq : ∀ {t : Set.Ici (0 : ℝ)}, t.1 ≤ (c : ℝ) →
      r₁.toGeodesicRay t = r₂.toGeodesicRay t := fun {t} ht ↦
    TreeVertexRay.toGeodesicRay_eq_of_apply_ceil_eq
      ((le_commonPrefixLen_iff_apply_eq hne _).mp (Nat.ceil_le.mpr ht))
  by_cases ha_le : a.1 ≤ (c : ℝ)
  · rw [hprefix_eq ha_le, r₂.toGeodesicRay.dist_apply]
    by_cases hab : a.1 ≤ b.1
    · have hmin2 : min a.1 (min b.1 (c : ℝ)) = a.1 := min_eq_left (le_min hab ha_le)
      rw [abs_of_nonpos (by linarith), hmin2]; ring
    · have hmin2 : min a.1 (min b.1 (c : ℝ)) = b.1 := by
        rw [min_eq_left (by linarith : b.1 ≤ (c : ℝ)), min_eq_right (by linarith)]
      rw [abs_of_nonneg (by linarith), hmin2]; ring
  · by_cases hb_le : b.1 ≤ (c : ℝ)
    · rw [← hprefix_eq hb_le, r₁.toGeodesicRay.dist_apply]
      by_cases hab : a.1 ≤ b.1
      · linarith
      · have hmin2 : min a.1 (min b.1 (c : ℝ)) = b.1 := by
          rw [min_eq_left hb_le, min_eq_right (by linarith)]
        rw [abs_of_nonneg (by linarith), hmin2]; ring
    · push Not at ha_le hb_le
      have ha_pos : a.1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) c]
      have hb_pos : b.1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) c]
      set n₁ : ℕ := Nat.ceil a.1
      set n₂ : ℕ := Nat.ceil b.1
      have hc_lt_n₁ : c < n₁ := by
        by_contra hle; have h1 : (n₁ : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr (by omega)
        linarith [Nat.le_ceil a.1]
      have hc_lt_n₂ : c < n₂ := by
        by_contra hle; have h1 : (n₂ : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr (by omega)
        linarith [Nat.le_ceil b.1]
      have hnot_anc₁₂ : ¬ hG.IsAncestor o (r₁ n₁) (r₂ n₂) := by
        intro hanc
        have hq := r₂.eq_of_isAncestor hanc
        rw [r₁.vertexLength_apply] at hq
        have hle := (le_commonPrefixLen_iff_apply_eq hne n₁).mpr hq
        omega
      have hnot_anc₂₁ : ¬ hG.IsAncestor o (r₂ n₂) (r₁ n₁) := by
        intro hanc
        have hq := r₁.eq_of_isAncestor hanc
        rw [r₂.vertexLength_apply] at hq
        have hle := (le_commonPrefixLen_iff_apply_eq hne n₂).mpr hq.symm
        omega
      have hlca_eq : treeLCA hG o (r₁ n₁) (r₂ n₂) = r₁ c := by
        have hanc1 : hG.IsAncestor o (r₁ c) (r₁ n₁) := r₁.isAncestor_of_le (by omega)
        have hanc2 : hG.IsAncestor o (r₁ c) (r₂ n₂) :=
          apply_commonPrefixLen_eq hne ▸ r₂.isAncestor_of_le (by omega)
        have hanc_lca : hG.IsAncestor o (r₁ c) (treeLCA hG o (r₁ n₁) (r₂ n₂)) :=
          ((treeLCA_spec hG o (r₁ n₁) (r₂ n₂)).2.2 (r₁ c)).mp ⟨hanc1, hanc2⟩
        have hq := r₁.eq_of_isAncestor (treeLCA_spec hG o (r₁ n₁) (r₂ n₂)).1
        have hlen_le : c ≤ G.vertexLength o (treeLCA hG o (r₁ n₁) (r₂ n₂)) := by
          simpa [r₁.vertexLength_apply] using hG.vertexLength_le_of_isAncestor hanc_lca
        have hlen_lt : G.vertexLength o (treeLCA hG o (r₁ n₁) (r₂ n₂)) < c + 1 := by
          by_contra hge
          push Not at hge
          have hanc_lca2 :
              hG.IsAncestor o (r₁ (G.vertexLength o (treeLCA hG o (r₁ n₁) (r₂ n₂)))) (r₂ n₂) := by
            have htmp := (treeLCA_spec hG o (r₁ n₁) (r₂ n₂)).2.1
            rwa [hq] at htmp
          have h2 := r₂.eq_of_isAncestor (hG.isAncestor_trans (r₁.isAncestor_of_le hge) hanc_lca2)
          rw [r₁.vertexLength_apply] at h2
          exact apply_commonPrefixLen_add_one_ne hne h2
        have hlen_eq : G.vertexLength o (treeLCA hG o (r₁ n₁) (r₂ n₂)) = c := by omega
        rw [hq, hlen_eq]
      obtain ⟨_, _, ha_br⟩ := r₁.toGeodesicRay_eq_branch ha_pos
      obtain ⟨_, _, hb_br⟩ := r₂.toGeodesicRay_eq_branch hb_pos
      have hd_a : (r₁.toGeodesicRay a).depth = a.1 := by
        rw [← dist_root_eq_depth, r₁.toGeodesicRay.dist_base_apply a]
      have hd_b : (r₂.toGeodesicRay b).depth = b.1 := by
        rw [← dist_root_eq_depth, r₂.toGeodesicRay.dist_base_apply b]
      rw [ha_br, hb_br,
        dist_branch_branch_of_not_isAncestor hG o hnot_anc₁₂ hnot_anc₂₁,
        ← ha_br, ← hb_br, hd_a, hd_b, hlca_eq, r₁.vertexLength_apply]
      have hmin_eq : min a.1 (min b.1 (c : ℝ)) = (c : ℝ) := by
        rw [min_eq_right hb_le.le, min_eq_right ha_le.le]
      rw [hmin_eq]

/-- Subset $E_m \subseteq X$ of tree points lying on at least one ray in $A_m \subseteq \partial X$
(with $E_0 = \{\mathrm{root}\}$). -/
@[expose] def treeBranchSubset {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (A : ℕ → Set (TreeBoundary hG o)) :
    ℕ → Set (RootedTreeSpace hG o)
  | 0 => {.root}
  | m + 1 => insert .root {x | ∃ r ∈ A m, x ∈ rayRange r.toGeodesicRay}

/-- Pushforward map $f : X \to X$ induced by a boundary map $F : \partial X \to \partial X$ and a
choice $x \mapsto r_x$ of geodesic rays through points of $X$: sends $x$ to the point on $F(r_x)$
at depth $d_X(x_0, x)$. -/
noncomputable def treeRayPush {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V}
    (F : TreeBoundary hG o → TreeBoundary hG o)
    (choice : RootedTreeSpace hG o → TreeBoundary hG o)
    (x : RootedTreeSpace hG o) : RootedTreeSpace hG o :=
  (F (choice x)).toGeodesicRay ⟨x.depth, x.depth_nonneg⟩

/-- Definitional evaluation formula for `treeRayPush`. -/
theorem treeRayPush_def {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V}
    (F : TreeBoundary hG o → TreeBoundary hG o)
    (choice : RootedTreeSpace hG o → TreeBoundary hG o)
    (x : RootedTreeSpace hG o) :
    treeRayPush F choice x = (F (choice x)).toGeodesicRay ⟨x.depth, x.depth_nonneg⟩ := by
  unfold treeRayPush; rfl

@[simp]
theorem treeRayPush_root {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V}
    (F : TreeBoundary hG o → TreeBoundary hG o)
    (choice : RootedTreeSpace hG o → TreeBoundary hG o) :
    treeRayPush F choice .root = .root := by
  rw [treeRayPush_def]
  exact (F (choice .root)).toGeodesicRay.apply_zero

theorem eq_toGeodesicRay_depth_of_mem_rayRange {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} {r : TreeVertexRay hG o} {x : RootedTreeSpace hG o}
    (hx : x ∈ rayRange r.toGeodesicRay) :
    r.toGeodesicRay ⟨x.depth, x.depth_nonneg⟩ = x := by
  obtain ⟨t, rfl⟩ := hx
  have hd : (r.toGeodesicRay t).depth = t.1 := by
    rw [← dist_root_eq_depth, r.toGeodesicRay.dist_base_apply t]
  have ht_eq : (⟨(r.toGeodesicRay t).depth, (r.toGeodesicRay t).depth_nonneg⟩ :
      Set.Ici (0 : ℝ)) = t := Subtype.ext hd
  rw [ht_eq]

private lemma commonPrefixLen_ge_of_mem_rayRange {V : Type*} {G : SimpleGraph V}
    {hG : G.IsTree} {o : V} {r₁ r₂ : TreeVertexRay hG o} (hne : r₁ ≠ r₂)
    {x : RootedTreeSpace hG o} (hx_ne : x ≠ .root)
    (hx₁ : x ∈ rayRange r₁.toGeodesicRay) (hx₂ : x ∈ rayRange r₂.toGeodesicRay) :
    x.depth ≤ (commonPrefixLen r₁ r₂ : ℝ) := by
  have hd_pos : 0 < x.depth := by
    cases x with
    | root => exact absurd rfl hx_ne
    | branch v s =>
      rw [RootedTreeSpace.depth_branch]
      have hpos : (1 : ℝ) ≤ (G.vertexLength o v.1 : ℝ) := by
        exact_mod_cast hG.vertexLength_pos_of_ne v.2
      linarith [s.2.1]
  have h1 := eq_toGeodesicRay_depth_of_mem_rayRange hx₁
  have h2 := eq_toGeodesicRay_depth_of_mem_rayRange hx₂
  have hd_ne : (⟨x.depth, x.depth_nonneg⟩ : Set.Ici (0 : ℝ)).1 ≠ 0 := hd_pos.ne'
  obtain ⟨hn₁, s₁, hb1⟩ := r₁.toGeodesicRay_eq_branch hd_ne
  obtain ⟨hn₂, s₂, hb2⟩ := r₂.toGeodesicRay_eq_branch hd_ne
  have heq : (RootedTreeSpace.branch ⟨r₁ (Nat.ceil x.depth), r₁.ne_root_of_pos hn₁⟩ s₁ :
      RootedTreeSpace hG o) =
      .branch ⟨r₂ (Nat.ceil x.depth), r₂.ne_root_of_pos hn₂⟩ s₂ :=
    hb1.symm.trans (h1.trans (h2.symm.trans hb2))
  injection heq with hsub _
  have hv_eq : r₁ (Nat.ceil x.depth) = r₂ (Nat.ceil x.depth) := congrArg Subtype.val hsub
  have hceil_le : Nat.ceil x.depth ≤ commonPrefixLen r₁ r₂ :=
    (le_commonPrefixLen_iff_apply_eq hne _).mpr hv_eq
  exact (Nat.le_ceil x.depth).trans (Nat.cast_le.mpr hceil_le)

/-- **Nested Lemma 6.3**: Let $F : A \to \partial X$ be bi-Lipschitz on $A_m$ with constant
$K_m = e^{C_m}$ ($C_m > 0$), and let $f, f'$ be the branch maps induced by two ray selectors
$x \mapsto r_x$ and $x \mapsto r'_x$ compatible with $A_m$. Then for all $x, y \in E_{m+1}$:
1. $|d_X(f(x), f(y)) - d_X(x, y)| \le 2 C_m$;
2. $d_X(f(x), f'(x)) \le 2 C_m$. -/
theorem treeRayMap_almostIsometric_on_branch {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (A : ℕ → Set (TreeBoundary hG o))
    (F : TreeBoundary hG o → TreeBoundary hG o) (m : ℕ) {C : ℝ} (hC : 0 < C)
    (hF : ∀ r₁ ∈ A m, ∀ r₂ ∈ A m,
      Real.exp (-C) * dist r₁ r₂ ≤ dist (F r₁) (F r₂) ∧
        dist (F r₁) (F r₂) ≤ Real.exp C * dist r₁ r₂)
    (choice choice' : RootedTreeSpace hG o → TreeBoundary hG o)
    (hchoice : ∀ x ∈ treeBranchSubset hG o A (m + 1), x ≠ .root →
      choice x ∈ A m ∧ x ∈ rayRange (choice x).toGeodesicRay)
    (hchoice' : ∀ x ∈ treeBranchSubset hG o A (m + 1), x ≠ .root →
      choice' x ∈ A m ∧ x ∈ rayRange (choice' x).toGeodesicRay) :
    (∀ x ∈ treeBranchSubset hG o A (m + 1), ∀ y ∈ treeBranchSubset hG o A (m + 1),
      |dist (treeRayPush F choice x) (treeRayPush F choice y) - dist x y| ≤ 2 * C) ∧
    (∀ x ∈ treeBranchSubset hG o A (m + 1),
      dist (treeRayPush F choice x) (treeRayPush F choice' x) ≤ 2 * C) := by
  have hpush_root : ∀ ch : RootedTreeSpace hG o → TreeBoundary hG o,
      treeRayPush F ch .root = .root := fun ch ↦ by
    dsimp [treeRayPush]
    exact (F (ch .root)).toGeodesicRay.apply_zero
  refine ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx0 : x = .root
    · subst hx0
      rw [hpush_root choice, dist_root_eq_depth, dist_root_eq_depth]
      dsimp [treeRayPush]
      rw [← dist_root_eq_depth, (F (choice y)).toGeodesicRay.dist_base_apply, sub_self, abs_zero]
      linarith
    · by_cases hy0 : y = .root
      · subst hy0
        rw [hpush_root choice, dist_comm (treeRayPush F choice x) .root,
          dist_comm x .root, dist_root_eq_depth, dist_root_eq_depth]
        dsimp [treeRayPush]
        rw [← dist_root_eq_depth, (F (choice x)).toGeodesicRay.dist_base_apply, sub_self, abs_zero]
        linarith
      · obtain ⟨hrxA, hxr⟩ := hchoice x hx hx0
        obtain ⟨hryA, hyr⟩ := hchoice y hy hy0
        have hx_eq := eq_toGeodesicRay_depth_of_mem_rayRange hxr
        have hy_eq := eq_toGeodesicRay_depth_of_mem_rayRange hyr
        by_cases hreq : choice x = choice y
        · have hfeq : F (choice x) = F (choice y) := congrArg F hreq
          dsimp [treeRayPush]
          rw [← hfeq, (F (choice x)).toGeodesicRay.dist_apply]
          have hd_xy : dist x y = |x.depth - y.depth| := by
            have hy_eq' : (choice x).toGeodesicRay ⟨y.depth, y.depth_nonneg⟩ = y := by
              rw [hreq]; exact hy_eq
            calc dist x y
                = dist ((choice x).toGeodesicRay ⟨x.depth, x.depth_nonneg⟩)
                    ((choice x).toGeodesicRay ⟨y.depth, y.depth_nonneg⟩) := by
                  rw [hx_eq, hy_eq']
              _ = |x.depth - y.depth| := (choice x).toGeodesicRay.dist_apply _ _
          rw [hd_xy, sub_self, abs_zero]
          linarith
        · have hfeq_ne : F (choice x) ≠ F (choice y) := by
            intro hfeq
            have hlo := (hF (choice x) hrxA (choice y) hryA).1
            rw [hfeq, dist_self] at hlo
            have hpos : 0 < Real.exp (-C) * dist (choice x) (choice y) :=
              mul_pos (Real.exp_pos _) (dist_pos.mpr hreq)
            linarith
          obtain ⟨hlo, hhi⟩ := hF (choice x) hrxA (choice y) hryA
          rw [treeBoundary_dist_of_ne hreq, treeBoundary_dist_of_ne hfeq_ne,
            ← Real.exp_add, Real.exp_le_exp] at hlo hhi
          let c : ℝ := (commonPrefixLen (choice x) (choice y) : ℝ)
          let d : ℝ := (commonPrefixLen (F (choice x)) (F (choice y)) : ℝ)
          have hcd : |d - c| ≤ C := by rw [abs_le]; constructor <;> linarith
          have hd_orig : dist x y = x.depth + y.depth - 2 * min x.depth (min y.depth c) := by
            conv_lhs => rw [← hx_eq, ← hy_eq]
            exact dist_toGeodesicRay_universal hG o hreq _ _
          have hd_push : dist (treeRayPush F choice x) (treeRayPush F choice y) =
              x.depth + y.depth - 2 * min x.depth (min y.depth d) :=
            dist_toGeodesicRay_universal hG o hfeq_ne _ _
          rw [hd_orig, hd_push]
          have hmin_lip : |min x.depth (min y.depth d) - min x.depth (min y.depth c)| ≤ C := by
            obtain ⟨hcd1, hcd2⟩ := abs_le.mp hcd
            rw [abs_le]
            refine ⟨?_, sub_le_iff_le_add.mpr ?_⟩
            · have h1 : min y.depth c - C ≤ min y.depth d :=
                le_min (by linarith [min_le_left y.depth c])
                  (by linarith [min_le_right y.depth c])
              have h2 : min x.depth (min y.depth c) - C ≤ min x.depth (min y.depth d) :=
                le_min (by linarith [min_le_left x.depth (min y.depth c)])
                  (by linarith [min_le_right x.depth (min y.depth c), h1])
              linarith
            · have h1 : min y.depth d ≤ min y.depth c + C := by
                have ha : min y.depth d ≤ y.depth := min_le_left _ _
                have hb : min y.depth d ≤ d := min_le_right _ _
                rcases le_total y.depth c with h | h
                · rw [min_eq_left h]; linarith [hC.le]
                · rw [min_eq_right h]; linarith
              rcases le_total x.depth (min y.depth c) with h | h
              · rw [min_eq_left h]; linarith [min_le_left x.depth (min y.depth d), hC.le]
              · rw [min_eq_right h]; linarith [min_le_right x.depth (min y.depth d)]
          have habs_eq :
              |(x.depth + y.depth - 2 * min x.depth (min y.depth d)) -
                (x.depth + y.depth - 2 * min x.depth (min y.depth c))| =
              2 * |min x.depth (min y.depth d) - min x.depth (min y.depth c)| := by
            have : (x.depth + y.depth - 2 * min x.depth (min y.depth d)) -
                (x.depth + y.depth - 2 * min x.depth (min y.depth c)) =
              (-2) * (min x.depth (min y.depth d) - min x.depth (min y.depth c)) := by ring
            rw [this, abs_mul]; norm_num
          rw [habs_eq]
          exact mul_le_mul_of_nonneg_left hmin_lip zero_le_two
  · by_cases hx0 : x = .root
    · subst hx0; rw [hpush_root choice, hpush_root choice', dist_self]; linarith
    · obtain ⟨hr1A, hxr1⟩ := hchoice x hx hx0
      obtain ⟨hr2A, hxr2⟩ := hchoice' x hx hx0
      by_cases hreq : choice x = choice' x
      · dsimp [treeRayPush]; rw [hreq, dist_self]; linarith
      · by_cases hfeq : F (choice x) = F (choice' x)
        · dsimp [treeRayPush]; rw [hfeq, dist_self]; linarith
        · have hc_ge := commonPrefixLen_ge_of_mem_rayRange hreq hx0 hxr1 hxr2
          have hhi := (hF (choice x) hr1A (choice' x) hr2A).2
          rw [treeBoundary_dist_of_ne hreq, treeBoundary_dist_of_ne hfeq,
            ← Real.exp_add, Real.exp_le_exp] at hhi
          rw [treeRayPush, treeRayPush, dist_toGeodesicRay_universal hG o hfeq]
          let d : ℝ := (commonPrefixLen (F (choice x)) (F (choice' x)) : ℝ)
          have hle_min : x.depth - C ≤ min x.depth (min x.depth d) :=
            le_min (by linarith) (le_min (by linarith) (by linarith))
          linarith

end Lemma63

end Papers.arxiv_2212_01863
