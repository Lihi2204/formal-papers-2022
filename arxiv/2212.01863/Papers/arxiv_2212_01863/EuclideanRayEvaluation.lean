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

public import Papers.arxiv_2212_01863.EuclideanRays

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Split Surjection $M(\mathbb{R}^n)_r \to PI(\mathbb{S}^{n-1})$ via Closed Exhaustions

Formalization of the second half of Section 5 (`\label{Rn}`, lines 381–426) of V. Manuilov,
*Inverse semigroups of metrics on doubles related to certain subsets* (`arXiv:2212.01863v1`,
standard Lean axioms):

- Formula (5.1) constructing a compatible double metric $\rho$ on $\mathbb{R}^n$ from an
  orthogonal operator $u \in O(n)$ and a nested exhaustion $(A_m)_{m \in \mathbb{N}}$ of an
  $F_\sigma$ subset of $\mathbb{S}^{n-1}$ by closed subsets.
- Theorem 5.2: explicit right-inverse section $\chi : PI(\mathbb{S}^{n-1}) \to M(\mathbb{R}^n)_r$
  satisfying $\psi(\chi(p)) = p$, proving surjectivity of
  $\psi : M(\mathbb{R}^n)_r \to PI(\mathbb{S}^{n-1})$.
- Counterexample (`exhaustion_not_coarseEquiv_counterexample`): distinct nested closed exhaustions
  of the same compact $F_\sigma$ subset of $\mathbb{S}^1$ need not yield coarsely equivalent
  double metrics.

## Main declarations

- `Papers.arxiv_2212_01863.euclideanExhaustionDoubleMetric`: formula (5.1) compatible double
  metric on $\mathbb{R}^n$.
- `Papers.arxiv_2212_01863.euclideanRaySection`: right inverse
  $\chi : PI(\mathbb{S}^{n-1}) \to M(\mathbb{R}^n)_r$ (Theorem 5.2).
- `Papers.arxiv_2212_01863.euclideanRayForwardHom_comp_section`: splitting identity
  $\psi(\chi(p)) = p$ (Theorem 5.2).
- `Papers.arxiv_2212_01863.euclideanRayForwardHom_surjective`: surjectivity of
  $\psi : M(\mathbb{R}^n)_r \to PI(\mathbb{S}^{n-1})$ (Theorem 5.2).
- `Papers.arxiv_2212_01863.exhaustion_not_coarseEquiv_counterexample`: counterexample showing
  non-uniqueness up to coarse equivalence of exhaustion metrics.

## Source correspondence

- `main.tex`, Section 5 (`\label{Rn}`, lines 381–426, Theorem 5.2).
-/

public section

namespace Papers.arxiv_2212_01863

section Theorem52Evaluation

private def coneOfSphere {n : ℕ}
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ ∃ v ∈ K, x = t • v.1}

private lemma isClosed_coneOfSphere {n : ℕ}
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hK : IsClosed K) :
    IsClosed (coneOfSphere K) := by
  rw [← isSeqClosed_iff_isClosed]; intro seq x hseq htend
  have hseq' : ∀ k, ∃ p : ℝ × K, 0 ≤ p.1 ∧ seq k = p.1 • p.2.1.1 := fun k ↦
    let ⟨t, ht, v, hv, heq⟩ := hseq k; ⟨⟨t, ⟨v, hv⟩⟩, ht, heq⟩
  choose p hp0 hseq_eq using hseq'
  obtain ⟨v₀, hv₀K, φ, hφ_mono, hφ_tend⟩ := hK.isCompact.tendsto_subseq (fun k ↦ (p k).2.2)
  have ht_eq : ∀ k : ℕ, (p k).1 = ‖seq k‖ := fun k ↦ by
    have hv_norm : ‖(p k).2.1.1‖ = 1 := by simp
    rw [hseq_eq k, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp0 k), hv_norm, mul_one]
  have ht_tend : Filter.Tendsto (fun k ↦ (p (φ k)).1) Filter.atTop (nhds ‖x‖) := by
    have h1 := (htend.comp hφ_mono.tendsto_atTop).norm
    simpa only [Function.comp_apply, ht_eq] using h1
  have hprod_tend : Filter.Tendsto (fun k ↦ (p (φ k)).1 • (p (φ k)).2.1.1) Filter.atTop
      (nhds (‖x‖ • v₀.1)) :=
    ht_tend.smul (continuous_subtype_val.continuousAt.tendsto.comp hφ_tend)
  have hseq_sub : (fun k ↦ (p (φ k)).1 • (p (φ k)).2.1.1) = seq ∘ φ := by
    funext k; exact (hseq_eq (φ k)).symm
  rw [hseq_sub] at hprod_tend
  exact ⟨‖x‖, norm_nonneg x, v₀, hv₀K,
    tendsto_nhds_unique (htend.comp hφ_mono.tendsto_atTop) hprod_tend⟩

private def exhaustionConeSeq {n : ℕ}
    (A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ℕ → Set (EuclideanSpace ℝ (Fin n))
  | 0 => {0}
  | m + 1 => insert 0 (coneOfSphere (A m))

private lemma zero_mem_exhaustionConeSeq {n : ℕ}
    (A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (m : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ exhaustionConeSeq A m := by
  cases m <;> simp [exhaustionConeSeq]

private lemma exhaustionConeSeq_nonempty {n : ℕ}
    (A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (m : ℕ) :
    (exhaustionConeSeq A m).Nonempty := ⟨0, zero_mem_exhaustionConeSeq A m⟩

private lemma monotone_exhaustionConeSeq {n : ℕ}
    {A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hA : Monotone A) :
    Monotone (exhaustionConeSeq A) :=
  monotone_nat_of_le_succ fun m ↦ by
    cases m with
    | zero => intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact zero_mem_exhaustionConeSeq A 1
    | succ m =>
      rintro x (rfl | ⟨t, ht, v, hv, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨t, ht, v, hA (Nat.le_succ m) hv, rfl⟩

private lemma isClosed_exhaustionConeSeq {n : ℕ}
    {A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hA : ∀ m, IsClosed (A m)) (m : ℕ) : IsClosed (exhaustionConeSeq A m) := by
  cases m with
  | zero => exact isClosed_singleton
  | succ m =>
    rw [exhaustionConeSeq, ← Set.singleton_union]
    exact isClosed_singleton.union (isClosed_coneOfSphere (hA m))

private lemma inv_smul_mem_exhaustionConeSeq {n : ℕ}
    (A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (m : ℕ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ exhaustionConeSeq A m)
    {t : ℝ} (ht : 0 < t) : t⁻¹ • z ∈ exhaustionConeSeq A m := by
  cases m with
  | zero => rw [Set.mem_singleton_iff.mp hz, smul_zero]; exact zero_mem_exhaustionConeSeq A 0
  | succ m =>
    rcases hz with rfl | ⟨s, hs, v, hv, rfl⟩
    · rw [smul_zero]; exact Or.inl rfl
    · exact Or.inr ⟨t⁻¹ * s, mul_nonneg (inv_nonneg.mpr ht.le) hs, v, hv, by rw [mul_smul]⟩

private lemma notMem_exhaustionConeSeq_of_notMem {n : ℕ}
    (A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hv : ∀ m, v ∉ A m) (m : ℕ) : v.1 ∉ exhaustionConeSeq A m := by
  have hv_norm : ‖v.1‖ = 1 := by simp
  cases m with
  | zero =>
    intro h0; rw [exhaustionConeSeq, Set.mem_singleton_iff] at h0
    rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  | succ m =>
    rintro (h0 | ⟨t, ht, w, hw, hvw⟩)
    · rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
    · have hw_norm : ‖w.1‖ = 1 := by simp
      have ht1 : t = 1 := by
        have := congrArg norm hvw
        rw [hv_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hw_norm, mul_one] at this
        exact this.symm
      rw [ht1, one_smul] at hvw; exact hv m ((Subtype.ext hvw : v = w) ▸ hw)

private noncomputable def exhaustionCross {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E_seq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf (Set.range fun p : Σ m : ℕ, E_seq m ↦ dist x p.2.1 + (p.1 : ℝ) + 1 + dist (u p.2.1) y)

private lemma exhaustionCross_bddBelow {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (E_seq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) :
    BddBelow (Set.range fun p : Σ m : ℕ, E_seq m ↦
      dist x p.2.1 + (p.1 : ℝ) + 1 + dist (u p.2.1) y) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; dsimp only; linarith [dist_nonneg (x := x) (y := p.2.1),
    dist_nonneg (x := u p.2.1) (y := y), Nat.cast_nonneg (α := ℝ) p.1]⟩

/-- Compatible double metric $\rho$ on $\mathbb{R}^n$ defined by formula (5.1) from an orthogonal
operator $u \in O(n)$ and a sequence $A_m \subseteq \mathbb{S}^{n-1}$ via
$E_0 = \{0\}$, $E_{m+1} = \{0\} \cup [0, \infty) A_m$. -/
noncomputable def euclideanExhaustionDoubleMetric (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    CompatibleDoubleMetric (EuclideanSpace ℝ (Fin n)) :=
  let E_seq := exhaustionConeSeq A
  let _ : Nonempty (Σ m : ℕ, E_seq m) := ⟨⟨0, ⟨0, zero_mem_exhaustionConeSeq A 0⟩⟩⟩
  CompatibleDoubleMetric.ofCross (exhaustionCross u E_seq)
    (fun x y ↦ by
      have h1 : 1 ≤ exhaustionCross u E_seq x y :=
        le_csInf (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ by
          rw [← hp]; dsimp only; linarith [dist_nonneg (x := x) (y := p.2.1),
            dist_nonneg (x := u p.2.1) (y := y), Nat.cast_nonneg (α := ℝ) p.1]
      linarith)
    (fun x w y ↦ sub_le_iff_le_add'.mp <| le_csInf (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ by
      rw [← hp]; have hcs := csInf_le (exhaustionCross_bddBelow u E_seq x y) ⟨p, rfl⟩
      dsimp only [exhaustionCross] at hcs ⊢; linarith [dist_triangle x w p.2.1])
    (fun x w y ↦ sub_le_iff_le_add.mp <| le_csInf (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ by
      rw [← hp]; have hcs := csInf_le (exhaustionCross_bddBelow u E_seq x y) ⟨p, rfl⟩
      dsimp only [exhaustionCross] at hcs ⊢; linarith [dist_triangle (u p.2.1) w y])
    (fun x y w ↦ by
      have h1 : ∀ p q : Σ m : ℕ, E_seq m,
          dist x y ≤ (dist x p.2.1 + (p.1 : ℝ) + 1 + dist (u p.2.1) w) +
            (dist y q.2.1 + (q.1 : ℝ) + 1 + dist (u q.2.1) w) := fun p q ↦ by
        have h1 := dist_triangle x p.2.1 q.2.1; have h2 := dist_triangle x q.2.1 y
        have hu_dist : dist p.2.1 q.2.1 = dist (u p.2.1) (u q.2.1) := (u.dist_map _ _).symm
        have huw := dist_triangle (u p.2.1) w (u q.2.1)
        rw [dist_comm q.2.1 y] at h2; rw [dist_comm w (u q.2.1)] at huw
        linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) q.1]
      have h2 : ∀ p : Σ m : ℕ, E_seq m,
          dist x y - (dist x p.2.1 + (p.1 : ℝ) + 1 + dist (u p.2.1) w) ≤
            exhaustionCross u E_seq y w :=
        fun p ↦ le_csInf (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦ by rw [← hq]; linarith [h1 p q]
      exact sub_le_iff_le_add.mp (le_csInf (Set.range_nonempty _)
        fun _ ⟨p, hp⟩ ↦ by rw [← hp]; dsimp only; linarith [h2 p]))
    (fun w x y ↦ by
      have h1 : ∀ p q : Σ m : ℕ, E_seq m,
          dist x y ≤ (dist w p.2.1 + (p.1 : ℝ) + 1 + dist (u p.2.1) x) +
            (dist w q.2.1 + (q.1 : ℝ) + 1 + dist (u q.2.1) y) := fun p q ↦ by
        have h1 := dist_triangle x (u p.2.1) (u q.2.1); have h2 := dist_triangle x (u q.2.1) y
        have hu_dist : dist (u p.2.1) (u q.2.1) = dist p.2.1 q.2.1 := u.dist_map _ _
        have hpq := dist_triangle p.2.1 w q.2.1
        rw [dist_comm x (u p.2.1)] at h1; rw [dist_comm p.2.1 w] at hpq
        linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) q.1]
      have h2 : ∀ p : Σ m : ℕ, E_seq m,
          dist x y - (dist w p.2.1 + (p.1 : ℝ) + 1 + dist (u p.2.1) x) ≤
            exhaustionCross u E_seq w y :=
        fun p ↦ le_csInf (Set.range_nonempty _) fun _ ⟨q, hq⟩ ↦ by rw [← hq]; linarith [h1 p q]
      exact sub_le_iff_le_add.mp (le_csInf (Set.range_nonempty _)
        fun _ ⟨p, hp⟩ ↦ by rw [← hp]; dsimp only; linarith [h2 p]))

private lemma cross_euclideanExhaustionDoubleMetric (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (x y : EuclideanSpace ℝ (Fin n)) :
    (euclideanExhaustionDoubleMetric n u A).cross x y =
      exhaustionCross u (exhaustionConeSeq A) x y := rfl

private lemma bddBelow_subsetCross {X : Type*} [MetricSpace X] (A : Set X) (x y : X) :
    BddBelow (Set.range fun a : A ↦ dist x a + 1 + dist (a : X) y) :=
  ⟨1, by rintro _ ⟨a, rfl⟩; dsimp only; linarith [dist_nonneg (x := x) (y := (a : X)),
    dist_nonneg (x := (a : X)) (y := y)]⟩

private lemma cross_ray_le_of_mem_exhaustion {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hw : w.1 = u v.1) {k : ℕ} (hvk : v ∈ A k) (t : Set.Ici (0 : ℝ)) :
    (euclideanExhaustionDoubleMetric n u A).cross
      (Metric.GeodesicRay.ofSphere 0 v t) (Metric.GeodesicRay.ofSphere 0 w t) ≤ (k : ℝ) + 2 := by
  have hmem : Metric.GeodesicRay.ofSphere (0 : EuclideanSpace ℝ (Fin n)) v t ∈
      exhaustionConeSeq A (k + 1) := by
    rw [ofSphere_euclidean_apply]; exact Or.inr ⟨t.1, t.2, v, hvk, rfl⟩
  have hcs := csInf_le (exhaustionCross_bddBelow u (exhaustionConeSeq A)
    (Metric.GeodesicRay.ofSphere 0 v t) (Metric.GeodesicRay.ofSphere 0 w t))
    ⟨⟨k + 1, _, hmem⟩, rfl⟩
  rw [cross_euclideanExhaustionDoubleMetric]; dsimp only [exhaustionCross] at hcs ⊢
  have hur : u (Metric.GeodesicRay.ofSphere (0 : EuclideanSpace ℝ (Fin n)) v t) =
      Metric.GeodesicRay.ofSphere 0 w t := by
    rw [ofSphere_euclidean_apply, ofSphere_euclidean_apply, map_smul, ← hw]
  rw [hur, dist_self, dist_self] at hcs; push_cast at hcs; linarith

private lemma inv_euclideanExhaustionDoubleMetric (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    (euclideanExhaustionDoubleMetric n u A).inv =
      euclideanExhaustionDoubleMetric n u.symm
        (fun m ↦ PartialSphereIsometry.sphereHomeomorphOfLinearIsometryEquiv u '' A m) := by
  let E₁ := exhaustionConeSeq A
  let E₂ := exhaustionConeSeq
    (fun m ↦ PartialSphereIsometry.sphereHomeomorphOfLinearIsometryEquiv u '' A m)
  have hE₂_eq : ∀ m, E₂ m = u '' E₁ m := fun m ↦ by
    cases m with
    | zero => ext z; simp [E₁, E₂, exhaustionConeSeq]
    | succ m =>
      ext z; simp only [E₁, E₂, exhaustionConeSeq, coneOfSphere, Set.mem_insert_iff,
        Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨t, ht, w, ⟨v, hv, rfl⟩, rfl⟩)
        · exact ⟨0, Or.inl rfl, map_zero u⟩
        · exact ⟨t • v.1, Or.inr ⟨t, ht, v, hv, rfl⟩, by
            simp [PartialSphereIsometry.sphereHomeomorphOfLinearIsometryEquiv_apply]⟩
      · rintro ⟨x, rfl | ⟨t, ht, v, hv, rfl⟩, rfl⟩
        · exact Or.inl (map_zero u)
        · exact Or.inr ⟨t, ht, PartialSphereIsometry.sphereHomeomorphOfLinearIsometryEquiv u v,
            ⟨v, hv, rfl⟩, by
              simp [PartialSphereIsometry.sphereHomeomorphOfLinearIsometryEquiv_apply]⟩
  apply CompatibleDoubleMetric.ext; intro x y
  rw [CompatibleDoubleMetric.cross_inv, cross_euclideanExhaustionDoubleMetric,
    cross_euclideanExhaustionDoubleMetric]
  apply le_antisymm
  · refine le_csInf (by
      let _ : Nonempty (Σ m : ℕ, E₂ m) := ⟨⟨0, ⟨0, zero_mem_exhaustionConeSeq _ 0⟩⟩⟩
      exact Set.range_nonempty _) fun _ ⟨⟨m, w, hw⟩, hEq⟩ ↦ ?_
    rw [← hEq]; obtain ⟨z, hz, rfl⟩ := (Set.ext_iff.mp (hE₂_eq m) w).mp hw
    have hcs := csInf_le (exhaustionCross_bddBelow u E₁ y x) ⟨⟨m, z, hz⟩, rfl⟩
    dsimp only [exhaustionCross] at hcs ⊢
    rw [u.symm_apply_apply]; rw [dist_comm y z, dist_comm (u z) x] at hcs; linarith
  · refine le_csInf (by
      let _ : Nonempty (Σ m : ℕ, E₁ m) := ⟨⟨0, ⟨0, zero_mem_exhaustionConeSeq _ 0⟩⟩⟩
      exact Set.range_nonempty _) fun _ ⟨⟨m, z, hz⟩, hEq⟩ ↦ ?_
    rw [← hEq]; have hw : u z ∈ E₂ m := (Set.ext_iff.mp (hE₂_eq m) (u z)).mpr ⟨z, hz, rfl⟩
    have hcs := csInf_le (exhaustionCross_bddBelow u.symm E₂ x y) ⟨⟨m, u z, hw⟩, rfl⟩
    dsimp only [exhaustionCross] at hcs ⊢
    rw [u.symm_apply_apply] at hcs; rw [dist_comm x (u z), dist_comm z y] at hcs; linarith

private lemma ray_conj_self_eq_of_cross_ray_le {n : ℕ}
    (ρ : CompatibleDoubleMetric (EuclideanSpace ℝ (Fin n)))
    (r r' : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n)))
    {C : ℝ} (hcross : ∀ t : Set.Ici (0 : ℝ), ρ.cross (r t) (r' t) ≤ C) :
    raySubsetDoubleMetricClass 0 r *
      star (Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ) *
        Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ =
      raySubsetDoubleMetricClass 0 r := by
  let _ : Nonempty (rayRange r) := (rayRange_nonempty r).to_subtype
  let ρ_r := subsetDoubleMetric (rayRange r) (rayRange_nonempty r)
  rw [mul_assoc]
  change Quotient.mk (doubleCoarseSetoid _) (ρ_r.comp (ρ.inv.comp ρ)) =
    Quotient.mk (doubleCoarseSetoid _) ρ_r
  refine Quotient.sound ?_; change DoubleCoarseEquiv (ρ_r.comp (ρ.inv.comp ρ)) ρ_r
  rw [doubleCoarseEquiv_iff_cross]
  have hC0 : 0 ≤ C := by
    linarith [ρ.cross_pos (r ⟨0, le_rfl⟩) (r' ⟨0, le_rfl⟩), hcross ⟨0, le_rfl⟩]
  refine ⟨fun u ↦ u + 2 * C + 2, fun _ _ hab ↦ by linarith, fun x y ↦ ⟨?_, ?_⟩⟩
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_; rw [cross_subsetDoubleMetric]
    obtain ⟨_, ⟨⟨_, t, rfl⟩, rfl⟩, ht⟩ := (csInf_lt_iff
      (bddBelow_subsetCross (rayRange r) x y) (Set.range_nonempty _)).mp (lt_add_of_pos_right _ hε)
    dsimp only at ht
    have h1 := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ_r (ρ.inv.comp ρ) x y) ⟨r t, rfl⟩
    have h2 := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ.inv ρ x (r t)) ⟨r' t, rfl⟩
    have h3 : ρ_r.cross (r t) y ≤ dist (r t) y + 1 := by
      rw [cross_subsetDoubleMetric]
      have hcs := csInf_le (bddBelow_subsetCross (rayRange r) (r t) y) ⟨⟨r t, t, rfl⟩, rfl⟩
      dsimp only at hcs; linarith [dist_self (r t)]
    rw [CompatibleDoubleMetric.cross_comp]; dsimp only at h1 h2 ⊢
    rw [CompatibleDoubleMetric.cross_comp] at h1
    have h4 : ρ.cross x (r' t) ≤ dist x (r t) + C :=
      (ρ.cross_le_dist_add_cross x (r t) (r' t)).trans (by linarith [hcross t])
    have h5 : ρ.inv.cross (r' t) (r t) ≤ C := hcross t
    linarith
  · have hle : ρ_r.cross x y ≤ (ρ_r.comp (ρ.inv.comp ρ)).cross x y := by
      rw [CompatibleDoubleMetric.cross_comp]
      refine le_csInf (Set.range_nonempty _) fun _ ⟨w, hw⟩ ↦ ?_
      rw [← hw]; dsimp only
      rw [CompatibleDoubleMetric.cross_comp]
      have hle2 : ρ_r.cross x y -
          sInf (Set.range fun u ↦ ρ.cross x u + 1 + ρ.inv.cross u w) ≤
          ρ_r.cross w y := by
        rw [cross_subsetDoubleMetric, cross_subsetDoubleMetric]
        refine le_csInf (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦ ?_; rw [← ha]
        have hcs := csInf_le (bddBelow_subsetCross (rayRange r) x y) ⟨a, rfl⟩
        dsimp only at hcs ⊢
        have hxw : dist x w ≤ sInf (Set.range fun u ↦ ρ.cross x u + 1 + ρ.inv.cross u w) :=
          le_csInf (Set.range_nonempty _) fun _ ⟨z, hz⟩ ↦ by
            rw [← hz]; dsimp only; have htri := ρ.dist_le_cross_add_cross_left x w z
            have hinv : ρ.inv.cross z w = ρ.cross w z := rfl; linarith
        linarith [dist_triangle x w a.1]
      linarith
    dsimp only; linarith

private lemma cross_comp_ray_le_of_cross_ray_le {n : ℕ}
    (ρ : CompatibleDoubleMetric (EuclideanSpace ℝ (Fin n)))
    (r r' : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n)))
    {C : ℝ} (hcross : ∀ t : Set.Ici (0 : ℝ), ρ.cross (r t) (r' t) ≤ C)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (ρ.comp (subsetDoubleMetric (rayRange r) (rayRange_nonempty r))).cross x y ≤
      ((subsetDoubleMetric (rayRange r') (rayRange_nonempty r')).comp ρ).cross x y +
        2 * C + 2 := by
  let _ : Nonempty (EuclideanSpace ℝ (Fin n)) := ⟨0⟩
  let _ : Nonempty (rayRange r) := (rayRange_nonempty r).to_subtype
  let _ : Nonempty (rayRange r') := (rayRange_nonempty r').to_subtype
  let ρ_r := subsetDoubleMetric (rayRange r) (rayRange_nonempty r)
  let ρ_r' := subsetDoubleMetric (rayRange r') (rayRange_nonempty r')
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_; rw [CompatibleDoubleMetric.cross_comp]
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (csInf_lt_iff
    (CompatibleDoubleMetric.comp_bddBelow ρ_r' ρ x y) (Set.range_nonempty _)).mp
    (lt_add_of_pos_right _ (half_pos hε))
  dsimp only at hw; rw [cross_subsetDoubleMetric] at hw
  obtain ⟨_, ⟨⟨_, t, rfl⟩, rfl⟩, ht⟩ := (csInf_lt_iff
    (bddBelow_subsetCross (rayRange r') w y) (Set.range_nonempty _)).mp
    (by linarith :
      sInf (Set.range fun b : rayRange r' ↦
        dist w b + 1 + dist (b : EuclideanSpace ℝ (Fin n)) y) <
      sInf (Set.range fun b : rayRange r' ↦
        dist w b + 1 + dist (b : EuclideanSpace ℝ (Fin n)) y) + ε / 2)
  dsimp only at ht
  have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow ρ ρ_r x y) ⟨r t, rfl⟩
  rw [CompatibleDoubleMetric.cross_comp]; dsimp only at hcs
  have h1 : ρ_r.cross x (r t) ≤ dist x (r t) + 1 := by
    rw [cross_subsetDoubleMetric]
    have hcs1 := csInf_le (bddBelow_subsetCross (rayRange r) x (r t)) ⟨⟨r t, t, rfl⟩, rfl⟩
    dsimp only at hcs1; linarith [dist_self (r t)]
  have h2 : dist x (r t) ≤ ρ.cross x w + dist w (r' t) + C := by
    have ha := ρ.dist_le_cross_add_cross_left x (r t) (r' t)
    have hb := ρ.cross_le_cross_add_dist x w (r' t); linarith [hcross t]
  have h3 : ρ.cross (r t) y ≤ C + dist (r' t) y :=
    (ρ.cross_le_cross_add_dist (r t) (r' t) y).trans (by linarith [hcross t])
  linarith

private lemma ray_intertwine_of_cross_ray_le {n : ℕ}
    (ρ : CompatibleDoubleMetric (EuclideanSpace ℝ (Fin n)))
    (r r' : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n)))
    {C : ℝ} (hcross : ∀ t : Set.Ici (0 : ℝ), ρ.cross (r t) (r' t) ≤ C) :
    Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ *
      raySubsetDoubleMetricClass 0 r =
    raySubsetDoubleMetricClass 0 r' *
      Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ := by
  let _ : Nonempty (EuclideanSpace ℝ (Fin n)) := ⟨0⟩
  let ρ_r := subsetDoubleMetric (rayRange r) (rayRange_nonempty r)
  let ρ_r' := subsetDoubleMetric (rayRange r') (rayRange_nonempty r')
  change Quotient.mk (doubleCoarseSetoid _) (ρ.comp ρ_r) =
    Quotient.mk (doubleCoarseSetoid _) (ρ_r'.comp ρ)
  refine Quotient.sound ?_; change DoubleCoarseEquiv (ρ.comp ρ_r) (ρ_r'.comp ρ)
  rw [doubleCoarseEquiv_iff_cross]
  refine ⟨fun u ↦ u + 2 * C + 2, fun _ _ hab ↦ by linarith, fun x y ↦
    ⟨cross_comp_ray_le_of_cross_ray_le ρ r r' hcross x y, ?_⟩⟩
  have hinv := cross_comp_ray_le_of_cross_ray_le ρ.inv r' r hcross y x
  have h1 : (ρ.inv.comp ρ_r').cross y x = (ρ_r'.comp ρ).cross x y := by
    rw [← CompatibleDoubleMetric.cross_inv, CompatibleDoubleMetric.inv_comp,
      CompatibleDoubleMetric.inv_inv, subsetDoubleMetric_inv]
  have h2 : (ρ_r.comp ρ.inv).cross y x = (ρ.comp ρ_r).cross x y := by
    rw [← CompatibleDoubleMetric.cross_inv, CompatibleDoubleMetric.inv_comp,
      CompatibleDoubleMetric.inv_inv, subsetDoubleMetric_inv]
  rw [h1, h2] at hinv; exact hinv

private def incStepSeq (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => max 1 (f 0)
  | m + 1 => max (incStepSeq f m) (f (m + 1))

private lemma monotone_incStepSeq (f : ℕ → ℝ) : Monotone (incStepSeq f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma le_incStepSeq (f : ℕ → ℝ) : ∀ m : ℕ, f m ≤ incStepSeq f m
  | 0 => le_max_right _ _
  | _ + 1 => le_max_right _ _

private lemma exhaustion_notMem_mul_star_mul_eq_zero {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hA_mono : Monotone A) (hA_closed : ∀ m, IsClosed (A m))
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hv_not : ∀ m, v ∉ A m) :
    raySubsetDoubleMetricClass 0 (Metric.GeodesicRay.ofSphere 0 v) *
      star (Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n)))
        (euclideanExhaustionDoubleMetric n u A)) *
        Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n)))
          (euclideanExhaustionDoubleMetric n u A) = 0 := by
  let _ : Nonempty (EuclideanSpace ℝ (Fin n)) := ⟨0⟩
  let ρ := euclideanExhaustionDoubleMetric n u A
  let r := Metric.GeodesicRay.ofSphere (0 : EuclideanSpace ℝ (Fin n)) v
  let _ : Nonempty (rayRange r) := (rayRange_nonempty r).to_subtype
  let δ : ℕ → ℝ := fun m ↦ Metric.infDist v.1 (exhaustionConeSeq A m)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦
    ((isClosed_exhaustionConeSeq hA_closed m).notMem_iff_infDist_pos
      (exhaustionConeSeq_nonempty A m)).mp (notMem_exhaustionConeSeq_of_notMem A hv_not m)
  let R_seq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) / δ m + 1
  have hR_pos : ∀ m, 0 < R_seq m := fun m ↦
    add_pos (div_pos (by positivity) (hδ_pos m)) zero_lt_one
  have hcross_ge : ∀ (m : ℕ) {t : ℝ}, R_seq m ≤ t → ∀ y : EuclideanSpace ℝ (Fin n),
      (m : ℝ) + 1 ≤ ρ.cross (t • v.1) y := by
    intro m t ht y; have ht_pos : 0 < t := lt_of_lt_of_le (hR_pos m) ht
    rw [cross_euclideanExhaustionDoubleMetric]
    let _ : Nonempty (Σ k : ℕ, exhaustionConeSeq A k) :=
      ⟨⟨0, ⟨0, zero_mem_exhaustionConeSeq A 0⟩⟩⟩
    refine le_csInf (Set.range_nonempty _) fun _ ⟨⟨k, z, hz⟩, hEq⟩ ↦ ?_
    rw [← hEq]; dsimp only
    by_cases hkm : k ≤ m
    · have hinv_z := inv_smul_mem_exhaustionConeSeq A m
        (monotone_exhaustionConeSeq hA_mono hkm hz) ht_pos
      have hδ_le : δ m ≤ dist v.1 (t⁻¹ • z) := Metric.infDist_le_dist_of_mem hinv_z
      have hdist_eq : dist (t • v.1) z = t * dist v.1 (t⁻¹ • z) := by
        calc dist (t • v.1) z = dist (t • v.1) (t • (t⁻¹ • z)) := by
              rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
          _ = t * dist v.1 (t⁻¹ • z) := by
              rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ht_pos]
      have hprod : (m : ℝ) + 1 ≤ t * δ m := by
        have h1 : R_seq m * δ m = (m : ℝ) + 1 + δ m := by
          dsimp [R_seq]; field_simp [(hδ_pos m).ne']
        nlinarith [hδ_pos m]
      nlinarith [dist_nonneg (x := u z) (y := y), Nat.cast_nonneg (α := ℝ) k]
    · push Not at hkm
      have hk_ge : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm
      linarith [dist_nonneg (x := t • v.1) (y := z), dist_nonneg (x := u z) (y := y)]
  let ρ_r := subsetDoubleMetric (rayRange r) (rayRange_nonempty r)
  rw [mul_assoc]
  change Quotient.mk (doubleCoarseSetoid _) ρ_r *
    Quotient.mk (doubleCoarseSetoid _) (ρ.inv.comp ρ) = 0
  rw [doubleMetricSemigroup_mul_eq_zero_iff (x₀ := 0)]
  refine ⟨fun u₀ ↦ 3 * max u₀ 0 + 2 * incStepSeq R_seq ⌊2 * max u₀ 0⌋₊ + 2,
    fun a b hab ↦ by
      have hmax : max a 0 ≤ max b 0 := max_le_max hab le_rfl
      have hstep := monotone_incStepSeq R_seq
        (Nat.floor_mono (by linarith : 2 * max a 0 ≤ 2 * max b 0))
      linarith,
    fun x y w ↦ ?_⟩
  let M : ℝ := (ρ.inv.comp ρ).cross x w + ρ_r.cross w y
  have hM_def : M = (ρ.inv.comp ρ).cross x w + ρ_r.cross w y := rfl
  have hM_nonneg : 0 ≤ M := by linarith [(ρ.inv.comp ρ).cross_pos x w, ρ_r.cross_pos w y]
  have hM_eq : max M 0 = M := max_eq_left hM_nonneg
  have hlt1 : sInf (Set.range fun u ↦ ρ.cross x u + 1 + ρ.inv.cross u w) <
      (ρ.inv.comp ρ).cross x w + 1 / 2 := by
    rw [← CompatibleDoubleMetric.cross_comp]; linarith
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (csInf_lt_iff
    (CompatibleDoubleMetric.comp_bddBelow ρ.inv ρ x w) (Set.range_nonempty _)).mp hlt1
  dsimp only at hz
  have hlt2 : sInf (Set.range fun a : rayRange r ↦
      dist w a + 1 + dist (a : EuclideanSpace ℝ (Fin n)) y) < ρ_r.cross w y + 1 / 2 := by
    change sInf (Set.range fun a : rayRange r ↦
      dist w a + 1 + dist (a : EuclideanSpace ℝ (Fin n)) y) <
      (subsetDoubleMetric (rayRange r) (rayRange_nonempty r)).cross w y + 1 / 2
    rw [cross_subsetDoubleMetric]; linarith
  obtain ⟨_, ⟨⟨_, t, rfl⟩, rfl⟩, ht⟩ := (csInf_lt_iff
    (bddBelow_subsetCross (rayRange r) w y) (Set.range_nonempty _)).mp hlt2
  dsimp only at ht
  have hinv_eq : ρ.inv.cross z w = ρ.cross w z := rfl
  rw [hinv_eq] at hz
  have hxw : dist x w ≤ M := by
    have := ρ.dist_le_cross_add_cross_left x w z
    linarith [hM_def, ρ_r.cross_pos w y]
  have hwr : dist w (r t) ≤ M := by
    linarith [hM_def, (ρ.inv.comp ρ).cross_pos x w, dist_nonneg (x := r t) (y := y)]
  have hry : dist (r t) y ≤ M := by
    linarith [hM_def, (ρ.inv.comp ρ).cross_pos x w, dist_nonneg (x := w) (y := r t)]
  have hcross_rz : ρ.cross (r t) z ≤ 2 * M := by
    have := ρ.cross_le_dist_add_cross (r t) w z; rw [dist_comm (r t) w] at this
    linarith [hM_def, ρ.cross_pos x z, ρ_r.cross_pos w y]
  let m : ℕ := ⌊2 * M⌋₊
  have ht_lt : (t : ℝ) < R_seq m := by
    by_contra hge; push Not at hge
    have hlow := hcross_ge m hge z; rw [ofSphere_euclidean_apply] at hcross_rz
    have hfloor : 2 * M < (m : ℝ) + 1 := Nat.lt_floor_add_one (2 * M); linarith
  have ht_le : (t : ℝ) ≤ incStepSeq R_seq ⌊2 * max M 0⌋₊ := by
    rw [hM_eq]; exact ht_lt.le.trans (le_incStepSeq R_seq m)
  have hx0 : dist x 0 ≤ 2 * M + (t : ℝ) := by
    have h1 := dist_triangle x w (r t); have h2 := dist_triangle x (r t) 0
    rw [r.dist_apply_base t] at h2; linarith
  have hy0 : dist 0 y ≤ M + (t : ℝ) := by
    have h1 := dist_triangle 0 (r t) y; rw [r.dist_base_apply t] at h1; linarith
  dsimp only; rw [← hM_def, hM_eq]; rw [hM_eq] at ht_le; linarith

private lemma exhaustionDoubleMetric_mem_rightIdealizer {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hA_mono : Monotone A) (hA_closed : ∀ m, IsClosed (A m)) :
    Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n)))
      (euclideanExhaustionDoubleMetric n u A) ∈
      rightIdealizer (rayIdempotentFamily (EuclideanSpace ℝ (Fin n)) 0) := by
  let _ : Nonempty (EuclideanSpace ℝ (Fin n)) := ⟨0⟩
  let ρ := euclideanExhaustionDoubleMetric n u A
  let s : DoubleMetricSemigroup (EuclideanSpace ℝ (Fin n)) := Quotient.mk (doubleCoarseSetoid _) ρ
  rintro e ⟨r, rfl⟩
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨r ⟨1, zero_le_one⟩, r.apply_one_mem_sphere⟩
  have hr_eq : r = Metric.GeodesicRay.ofSphere 0 v := (Metric.GeodesicRay.ofSphere_evalOne r).symm
  by_cases hv : v ∈ ⋃ m, A m
  · obtain ⟨k, hvk⟩ := Set.mem_iUnion.mp hv
    let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨u v.1, by simp [norm_map]⟩
    let r' := Metric.GeodesicRay.ofSphere 0 w
    have hcross : ∀ t : Set.Ici (0 : ℝ), ρ.cross (r t) (r' t) ≤ (k : ℝ) + 2 := fun t ↦ by
      rw [hr_eq]; exact cross_ray_le_of_mem_exhaustion u rfl hvk t
    have h3_raw := ray_conj_self_eq_of_cross_ray_le ρ.inv r' r hcross
    have h3 : raySubsetDoubleMetricClass 0 r' * s * star s = raySubsetDoubleMetricClass 0 r' := by
      have hstar_inv : star (Quotient.mk (doubleCoarseSetoid _) ρ.inv) = s := star_star s
      rwa [hstar_inv] at h3_raw
    exact Or.inr ⟨ray_conj_self_eq_of_cross_ray_le ρ r r' hcross,
      raySubsetDoubleMetricClass 0 r',
      raySubsetDoubleMetricClass_mem_rayIdempotentFamily 0 r',
      ray_intertwine_of_cross_ray_le ρ r r' hcross, h3⟩
  · left; rw [hr_eq]
    exact exhaustion_notMem_mul_star_mul_eq_zero u hA_mono hA_closed
      fun m hm ↦ hv (Set.mem_iUnion.mpr ⟨m, hm⟩)

private lemma exhaustionDoubleMetric_mem_rayDoubleMetricSemigroup {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hA_mono : Monotone A) (hA_closed : ∀ m, IsClosed (A m)) :
    Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n)))
      (euclideanExhaustionDoubleMetric n u A) ∈
      rayDoubleMetricSemigroup (EuclideanSpace ℝ (Fin n)) 0 := by
  let _ : Nonempty (EuclideanSpace ℝ (Fin n)) := ⟨0⟩
  rw [mem_rayDoubleMetricSemigroup_iff]
  refine ⟨exhaustionDoubleMetric_mem_rightIdealizer u hA_mono hA_closed, ?_⟩
  rw [doubleMetricSemigroup_star_mk, inv_euclideanExhaustionDoubleMetric]
  let e_u := PartialSphereIsometry.sphereHomeomorphOfLinearIsometryEquiv u
  exact exhaustionDoubleMetric_mem_rightIdealizer u.symm
    (fun m k hmk ↦ Set.image_mono (hA_mono hmk)) (fun m ↦ e_u.isClosedMap _ (hA_closed m))

/-- **Theorem 5.2 (right inverse section)**: explicit right inverse
$\chi : PI(\mathbb{S}^{n-1}) \to M(\mathbb{R}^n)_r$ constructed via formula (5.1) from a nested
closed exhaustion of the $F_\sigma$ domain. -/
noncomputable def euclideanRaySection (n : ℕ) (p : PartialSphereIsometry n) :
    RayDoubleMetricSubsemigroup (EuclideanSpace ℝ (Fin n)) 0 := by
  classical
  let hexA := p.2.1.exists_monotone_closed_iUnion
  exact ⟨Quotient.mk (doubleCoarseSetoid _)
    (euclideanExhaustionDoubleMetric n (Classical.choose p.2.2) (Classical.choose hexA)),
    exhaustionDoubleMetric_mem_rayDoubleMetricSemigroup _
      (Classical.choose_spec hexA).1 (Classical.choose_spec hexA).2.1⟩

/-- **Theorem 5.2 (splitting identity)**: $\psi(\chi(p)) = p$ for every
$p \in PI(\mathbb{S}^{n-1})$. -/
theorem euclideanRayForwardHom_comp_section (n : ℕ) (p : PartialSphereIsometry n) :
    euclideanRayForwardHom n (euclideanRaySection n p) = p := by
  classical
  let _ : Nonempty (EuclideanSpace ℝ (Fin n)) := ⟨0⟩
  let hexA := p.2.1.exists_monotone_closed_iUnion
  let A := Classical.choose hexA; let hA := Classical.choose_spec hexA
  let u := Classical.choose p.2.2; let hu := Classical.choose_spec p.2.2
  let ρ := euclideanExhaustionDoubleMetric n u A
  have hs_val : (euclideanRaySection n p).1 = Quotient.mk (doubleCoarseSetoid _) ρ := rfl
  apply PartialSphereIsometry.ext_mem_iff; intro v w
  rw [coe_euclideanRayForwardHom, mem_toPEquiv_euclideanRayToPartialBijection_iff, hs_val]
  let r_v := Metric.GeodesicRay.ofSphere (0 : EuclideanSpace ℝ (Fin n)) v
  let r_w := Metric.GeodesicRay.ofSphere (0 : EuclideanSpace ℝ (Fin n)) w
  constructor
  · rintro ⟨hv_act, hse, hfs⟩
    have hv_dom : v ∈ p.1.dom := by
      by_contra hv_not_dom
      have h0 := exhaustion_notMem_mul_star_mul_eq_zero u hA.1 hA.2.1
        (fun m hm ↦ hv_not_dom (hA.2.2 ▸ Set.mem_iUnion.mpr ⟨m, hm⟩))
      exact raySubsetDoubleMetricClass_ne_zero 0 r_v (hv_act.symm.trans h0)
    obtain ⟨w₀, hw₀⟩ := PartialBijection.mem_dom_iff.mp hv_dom
    obtain ⟨k, hvk⟩ := Set.mem_iUnion.mp (hA.2.2 ▸ hv_dom)
    let r_w₀ := Metric.GeodesicRay.ofSphere (0 : EuclideanSpace ℝ (Fin n)) w₀
    have hcross₀ : ∀ t : Set.Ici (0 : ℝ), ρ.cross (r_v t) (r_w₀ t) ≤ (k : ℝ) + 2 :=
      cross_ray_le_of_mem_exhaustion u (hu v hv_dom w₀ hw₀) hvk
    have hfs₀_raw := ray_conj_self_eq_of_cross_ray_le ρ.inv r_w₀ r_v hcross₀
    have hstar_inv : star (Quotient.mk (doubleCoarseSetoid _) ρ.inv) =
        Quotient.mk (doubleCoarseSetoid _) ρ :=
      star_star (Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ)
    rw [hstar_inv] at hfs₀_raw
    have hr_eq : r_w = r_w₀ := uniqueRayRepresentatives_euclidean n r_w r_w₀
      (rayEquiv_iff_raySubsetDoubleMetricClass_eq.mpr
        (eq_of_mul_idempotent_eq (raySubsetDoubleMetricClass_mem_idempotents 0 r_w)
          (raySubsetDoubleMetricClass_mem_idempotents 0 r_w₀) ⟨hse, hfs⟩
          ⟨ray_intertwine_of_cross_ray_le ρ r_v r_w₀ hcross₀, hfs₀_raw⟩))
    have hw_eq : w = w₀ := Subtype.ext <| by
      have h1 := congrArg (fun r : Metric.GeodesicRay (0 : EuclideanSpace ℝ (Fin n)) ↦
        r ⟨1, zero_le_one⟩) hr_eq
      rwa [Metric.GeodesicRay.ofSphere_apply_one, Metric.GeodesicRay.ofSphere_apply_one] at h1
    rwa [hw_eq]
  · intro hvw
    have hv_dom : v ∈ p.1.dom := PartialBijection.mem_dom_iff.mpr ⟨w, hvw⟩
    obtain ⟨k, hvk⟩ := Set.mem_iUnion.mp (hA.2.2 ▸ hv_dom)
    have hcross : ∀ t : Set.Ici (0 : ℝ), ρ.cross (r_v t) (r_w t) ≤ (k : ℝ) + 2 :=
      cross_ray_le_of_mem_exhaustion u (hu v hv_dom w hvw) hvk
    refine ⟨ray_conj_self_eq_of_cross_ray_le ρ r_v r_w hcross,
      ray_intertwine_of_cross_ray_le ρ r_v r_w hcross, ?_⟩
    have hfs_raw := ray_conj_self_eq_of_cross_ray_le ρ.inv r_w r_v hcross
    have hstar_inv : star (Quotient.mk (doubleCoarseSetoid _) ρ.inv) =
        Quotient.mk (doubleCoarseSetoid _) ρ :=
      star_star (Quotient.mk (doubleCoarseSetoid (EuclideanSpace ℝ (Fin n))) ρ)
    rwa [hstar_inv] at hfs_raw

/-- **Theorem 5.2 (surjectivity)**: the semigroup homomorphism
$\psi : M(\mathbb{R}^n)_r \to PI(\mathbb{S}^{n-1})$ is surjective. -/
theorem euclideanRayForwardHom_surjective (n : ℕ) :
    Function.Surjective (euclideanRayForwardHom n) :=
  fun p ↦ ⟨euclideanRaySection n p, euclideanRayForwardHom_comp_section n p⟩

private noncomputable def unitVec2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma norm_unitVec2 (θ : ℝ) : ‖unitVec2 θ‖ = 1 := by
  have hsq : ‖unitVec2 θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [unitVec2, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVec2 θ)]

private noncomputable def sphereVec2 (θ : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨unitVec2 θ, by simp [norm_unitVec2]⟩

private lemma continuous_sphereVec2 : Continuous sphereVec2 := by
  refine Continuous.subtype_mk ?_ _
  have hpi : Continuous (fun θ : ℝ ↦ (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ)) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hpi

private lemma dist_unitVec2_bounds {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    |α - β| / 2 ≤ dist (unitVec2 α) (unitVec2 β) ∧ dist (unitVec2 α) (unitVec2 β) ^ 2 ≤ 2 := by
  have habs : |α - β| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hsq : dist (unitVec2 α) (unitVec2 β) ^ 2 = 2 - 2 * Real.cos (α - β) := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [unitVec2, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcs1 := Real.cos_sq_add_sin_sq α; have hcs2 := Real.cos_sq_add_sin_sq β
    rw [Real.cos_sub]; nlinarith
  have hcos := Real.cos_bound habs; rw [abs_le] at hcos
  have hsq_abs : (α - β) ^ 2 = |α - β| ^ 2 := (sq_abs (α - β)).symm
  rw [hsq_abs] at hcos
  have h1 : |α - β| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (α - β)]
  have hpow : |α - β| ^ 4 ≤ |α - β| ^ 2 := by nlinarith [sq_nonneg (|α - β|)]
  have hcos_hi : Real.cos (α - β) ≤ 1 - |α - β| ^ 2 / 4 := by linarith
  have hcos_lo : 0 ≤ Real.cos (α - β) := by linarith
  refine ⟨?_, by linarith⟩
  have hsq_ge : (|α - β| / 2) ^ 2 ≤ dist (unitVec2 α) (unitVec2 β) ^ 2 := by linarith
  nlinarith [dist_nonneg (x := unitVec2 α) (y := unitVec2 β), abs_nonneg (α - β)]

private lemma dist_smul_unitVec2_ge {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd2 : dist a b ^ 2 ≤ 2) {R t : ℝ} (hR : 0 ≤ R) :
    R * dist a b / 2 ≤ dist (R • a) (t • b) := by
  have hinner_eq : inner ℝ a b = 1 - dist a b ^ 2 / 2 := by
    have hsq : dist a b ^ 2 = 2 - 2 * inner ℝ a b := by
      rw [dist_eq_norm, norm_sub_sq_real, ha, hb]; ring
    linarith
  have hsq_proj : dist (R • a) (t • b) ^ 2 =
      (t - R * inner ℝ a b) ^ 2 + R ^ 2 * (1 - inner ℝ a b ^ 2) := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hR, ha, hb, mul_one, mul_one, sq_abs, real_inner_smul_left,
      real_inner_smul_right]; ring
  have h1_sub : 1 - inner ℝ a b ^ 2 = dist a b ^ 2 * (1 - dist a b ^ 2 / 4) := by
    rw [hinner_eq]; ring
  have hquarter : 1 / 4 ≤ 1 - dist a b ^ 2 / 4 := by linarith
  have hsq_ge : (R * dist a b / 2) ^ 2 ≤ dist (R • a) (t • b) ^ 2 := by
    have h1 : R ^ 2 * (dist a b ^ 2 * (1 / 4)) ≤ R ^ 2 * (1 - inner ℝ a b ^ 2) := by
      rw [h1_sub]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hquarter (sq_nonneg _)) (sq_nonneg R)
    nlinarith [sq_nonneg (t - R * inner ℝ a b)]
  nlinarith [dist_nonneg (x := R • a) (y := t • b), dist_nonneg (x := a) (y := b)]

private noncomputable def ceSphereVec (j : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  sphereVec2 (1 / ((j : ℝ) + 1))

private noncomputable def ceExhaustion2 (m : ℕ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  insert (sphereVec2 0) (ceSphereVec '' Set.Iic m)

private lemma ce_cross_ge (j : ℕ) : (j : ℝ) + 1 ≤
    (euclideanExhaustionDoubleMetric 2 (LinearIsometryEquiv.refl ℝ _) ceExhaustion2).cross
      ((4 * ((j : ℝ) + 1) ^ 3) • (ceSphereVec j).1)
      ((4 * ((j : ℝ) + 1) ^ 3) • (ceSphereVec j).1) := by
  set Rj : ℝ := 4 * ((j : ℝ) + 1) ^ 3 with hRj_def
  have hRj : 0 < Rj := by rw [hRj_def]; positivity
  have hdist0 : dist (Rj • (ceSphereVec j).1) 0 = Rj := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hRj]
    change Rj * ‖unitVec2 (1 / ((j : ℝ) + 1))‖ = Rj; rw [norm_unitVec2, mul_one]
  have hRj_ge : (j : ℝ) + 1 ≤ Rj := by
    rw [hRj_def]; nlinarith [Nat.cast_nonneg (α := ℝ) j, sq_nonneg ((j : ℝ) + 1)]
  rw [cross_euclideanExhaustionDoubleMetric]
  let _ : Nonempty (Σ m : ℕ, exhaustionConeSeq ceExhaustion2 m) :=
    ⟨⟨0, ⟨0, zero_mem_exhaustionConeSeq ceExhaustion2 0⟩⟩⟩
  refine le_csInf (Set.range_nonempty _) fun _ ⟨⟨m, z, hz⟩, hEq⟩ ↦ ?_
  rw [← hEq]; dsimp only
  by_cases hmj : m ≤ j
  · cases m with
    | zero =>
      rw [Set.mem_singleton_iff.mp hz]
      have hd0 := dist_nonneg (x := (LinearIsometryEquiv.refl ℝ _) 0) (y := Rj • (ceSphereVec j).1)
      linarith only [hdist0, hRj_ge, hd0]
    | succ k =>
      have hkj : k < j := Nat.lt_of_succ_le hmj
      rcases hz with rfl | ⟨t, _, w, hw, rfl⟩
      · have hd0 := dist_nonneg (x := (LinearIsometryEquiv.refl ℝ _) 0)
          (y := Rj • (ceSphereVec j).1)
        linarith only [hdist0, hRj_ge, hd0]
      · have hθj0 : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
        have hθj1 : 1 / ((j : ℝ) + 1) ≤ 1 :=
          div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) j])
        have hangle_sep : 1 / ((j : ℝ) + 1) ^ 2 ≤ dist (ceSphereVec j).1 w.1 * 2 ∧
            dist (ceSphereVec j).1 w.1 ^ 2 ≤ 2 ∧ ‖w.1‖ = 1 := by
          rcases hw with rfl | ⟨i, hik, rfl⟩
          · obtain ⟨hd_lo, hd_hi⟩ := dist_unitVec2_bounds hθj0 hθj1 le_rfl zero_le_one
            change |1 / ((j : ℝ) + 1) - 0| / 2 ≤ dist (ceSphereVec j).1 (sphereVec2 0).1 at hd_lo
            have hdiff : 1 / ((j : ℝ) + 1) ^ 2 ≤ |1 / ((j : ℝ) + 1) - 0| := by
              rw [sub_zero, abs_of_nonneg hθj0]
              exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
            exact ⟨by linarith only [hd_lo, hdiff], hd_hi, norm_unitVec2 0⟩
          · have hij : i < j := lt_of_le_of_lt hik hkj
            have hi1_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
            have hθi0 : (0 : ℝ) ≤ 1 / ((i : ℝ) + 1) := by positivity
            have hθi1 : 1 / ((i : ℝ) + 1) ≤ 1 :=
              div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) i])
            obtain ⟨hd_lo, hd_hi⟩ := dist_unitVec2_bounds hθj0 hθj1 hθi0 hθi1
            change |1 / ((j : ℝ) + 1) - 1 / ((i : ℝ) + 1)| / 2 ≤
              dist (ceSphereVec j).1 (ceSphereVec i).1 at hd_lo
            have hsub_pos : 0 ≤ 1 / ((i : ℝ) + 1) - 1 / ((j : ℝ) + 1) :=
              sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
            have hdiff : 1 / ((j : ℝ) + 1) ^ 2 ≤ |1 / ((j : ℝ) + 1) - 1 / ((i : ℝ) + 1)| := by
              rw [abs_sub_comm, abs_of_nonneg hsub_pos]
              have h1 : 1 / (j : ℝ) ≤ 1 / ((i : ℝ) + 1) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) hi1_le
              have hj_pos : (0 : ℝ) < (j : ℝ) := by
                have : 0 < j := lt_of_le_of_lt (Nat.zero_le i) hij; exact_mod_cast this
              have h2 : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) := by
                rw [div_sub_div _ _ hj_pos.ne' (by positivity), one_mul, mul_one,
                  add_sub_cancel_left]
                exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                  (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
              linarith only [h1, h2]
            exact ⟨by linarith only [hd_lo, hdiff], hd_hi, norm_unitVec2 (1 / ((i : ℝ) + 1))⟩
        have hcone := dist_smul_unitVec2_ge (t := t) (norm_unitVec2 (1 / ((j : ℝ) + 1)))
          hangle_sep.2.2 hangle_sep.2.1 hRj.le
        have hprod : (j : ℝ) + 1 ≤ Rj * dist (ceSphereVec j).1 w.1 / 2 := by
          have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
          have h1 : Rj * (1 / ((j : ℝ) + 1) ^ 2) / 4 = (j : ℝ) + 1 := by
            rw [hRj_def]
            calc 4 * ((j : ℝ) + 1) ^ 3 * (1 / ((j : ℝ) + 1) ^ 2) / 4
                = ((j : ℝ) + 1) * (((j : ℝ) + 1) ^ 2 / ((j : ℝ) + 1) ^ 2) := by ring
              _ = (j : ℝ) + 1 := by rw [div_self (pow_ne_zero 2 hj1_ne), mul_one]
          have h2 := mul_le_mul_of_nonneg_left hangle_sep.1 hRj.le
          linarith only [h1, h2]
        have hd2 := dist_nonneg (x := (LinearIsometryEquiv.refl ℝ _) (t • w.1))
          (y := Rj • (ceSphereVec j).1)
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        dsimp only [ceSphereVec, sphereVec2] at hprod hd2 ⊢
        push_cast
        linarith only [hcone, hprod, hd2, hk0]
  · push Not at hmj
    have hm_ge : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmj
    have hd1 := dist_nonneg (x := Rj • (ceSphereVec j).1) (y := z)
    have hd2 := dist_nonneg (x := (LinearIsometryEquiv.refl ℝ _) z) (y := Rj • (ceSphereVec j).1)
    linarith only [hm_ge, hd1, hd2]

/-- **Errata counterexample (`README.md#formalization-notes`)**: on $\mathbb{R}^2$ with
$u = \mathrm{id}$, two nested
closed exhaustions of the same compact $F_\sigma$ subset
$A = \{v_0\} \cup \{v_j \mid j \in \mathbb{N}\}$
($v_j = (\cos \frac{1}{j+1}, \sin \frac{1}{j+1}) \to v_0 = (1, 0)$)—namely the constant exhaustion
$A_m = A$ and the finite exhaustion $A'_m = \{v_0\} \cup \{v_j \mid j \le m\}$—produce compatible
double metrics $\rho, \rho'$ that are **not** coarsely equivalent (`¬ DoubleCoarseEquiv ρ ρ'`),
even though $[\rho] = [\rho']$ in $M(\mathbb{R}^2)_r$ by Theorem 5.2. -/
theorem exhaustion_not_coarseEquiv_counterexample :
    ∃ (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (A₁ A₂ : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
      IsCompact A ∧ IsFσSubset A ∧
      Monotone A₁ ∧ (∀ m, IsClosed (A₁ m)) ∧ A = ⋃ m, A₁ m ∧
      Monotone A₂ ∧ (∀ m, IsClosed (A₂ m)) ∧ A = ⋃ m, A₂ m ∧
      ¬ DoubleCoarseEquiv
        (euclideanExhaustionDoubleMetric 2 (LinearIsometryEquiv.refl ℝ _) A₁)
        (euclideanExhaustionDoubleMetric 2 (LinearIsometryEquiv.refl ℝ _) A₂) := by
  let A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    insert (sphereVec2 0) (Set.range ceSphereVec)
  have htend_v : Filter.Tendsto ceSphereVec Filter.atTop (nhds (sphereVec2 0)) :=
    (continuous_sphereVec2.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hA_comp : IsCompact A := htend_v.isCompact_insert_range
  have hA_closed : IsClosed A := hA_comp.isClosed
  let A₁ : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun _ ↦ A
  refine ⟨A, A₁, ceExhaustion2, hA_comp, isFσSubset_of_isClosed hA_closed,
    fun _ _ _ ↦ Set.Subset.rfl, fun _ ↦ hA_closed, (Set.iUnion_const A).symm,
    monotone_nat_of_le_succ fun m ↦
      Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ m))),
    fun m ↦ ((Set.finite_le_nat m).image ceSphereVec).insert (sphereVec2 0) |>.isClosed, ?_, ?_⟩
  · ext x
    simp only [A, ceExhaustion2, Set.mem_insert_iff, Set.mem_range, Set.mem_iUnion, Set.mem_image,
      Set.mem_Iic]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨j, Or.inr ⟨j, le_rfl, rfl⟩⟩
    · rintro ⟨m, rfl | ⟨j, _, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, rfl⟩
  · intro hce; rw [doubleCoarseEquiv_iff_cross] at hce
    rcases hce with ⟨φ, hφ_mono, hbd⟩
    let ρ := euclideanExhaustionDoubleMetric 2 (LinearIsometryEquiv.refl ℝ _) A₁
    have hρ_le : ∀ (j : ℕ) {R : ℝ}, 0 ≤ R →
        ρ.cross (R • (ceSphereVec j).1) (R • (ceSphereVec j).1) ≤ 2 := by
      intro j R hR
      have hmem : R • (ceSphereVec j).1 ∈ exhaustionConeSeq A₁ 1 :=
        Or.inr ⟨R, hR, ceSphereVec j, Or.inr ⟨j, rfl⟩, rfl⟩
      have hcs := csInf_le (exhaustionCross_bddBelow (LinearIsometryEquiv.refl ℝ _)
        (exhaustionConeSeq A₁) (R • (ceSphereVec j).1) (R • (ceSphereVec j).1))
        ⟨⟨1, R • (ceSphereVec j).1, hmem⟩, rfl⟩
      rw [cross_euclideanExhaustionDoubleMetric]; dsimp only [exhaustionCross] at hcs ⊢
      simp only [LinearIsometryEquiv.coe_refl, id_eq, dist_self] at hcs ⊢
      push_cast at hcs; linarith only [hcs]
    obtain ⟨N, hN⟩ := exists_nat_gt (φ 2)
    let xN : EuclideanSpace ℝ (Fin 2) := (4 * ((N : ℝ) + 1) ^ 3) • (ceSphereVec N).1
    have hRN : (0 : ℝ) ≤ 4 * ((N : ℝ) + 1) ^ 3 := by positivity
    have h1 := ce_cross_ge N; have h2 := (hbd xN xN).2; have h3 := hφ_mono (hρ_le N hRN)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith only [h1, h2, h3, hN, hN0]

end Theorem52Evaluation
end Papers.arxiv_2212_01863
