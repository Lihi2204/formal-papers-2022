module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05250.CompositeProblem

import PaperLib.Optimization.VariationalStability.EpiTightness

/-!
# Multiplier Optimality Mapping and Consistent Approximations

This module formalizes the composite multiplier optimality mapping `S` and the qualitative theory
of consistent and weakly consistent approximations for Johannes O. Royset,
*Consistent approximations in composite optimization* (`arXiv:2201.05250`, Section 2a):

1. **Multiplier optimality mapping (`compositeOptMap`)**: definition of `S(x, y, z)` (`(2.1)`),
   characterization of `0 ∈ S(x, y, z)`, coordinatewise Clarke subgradient compactness, closedness
   of `setValuedGraph (compositeOptMap X h F)`, and `IsCompositeStationary`.
2. **Consistent and weakly consistent approximations**: `IsConsistentApprox`,
   `IsWeaklyConsistentApprox`, outer `epsArgmin` stability, sublevel inclusions, outer/inner and
   Painlevé–Kuratowski convergence of `approxSolSet`, composite cluster-point guarantees, and
   `[Nontrivial]` benchmark witnesses.

## Main declarations

- `Papers.arxiv_2201_05250.compositeOptMap`, `Papers.arxiv_2201_05250.IsCompositeStationary`,
  `Papers.arxiv_2201_05250.isClosed_setValuedGraph_compositeOptMap`.
- `Papers.arxiv_2201_05250.IsConsistentApprox`,
  `Papers.arxiv_2201_05250.IsWeaklyConsistentApprox`,
  `Papers.arxiv_2201_05250.IsWeaklyConsistentApprox.seqSetLimsup_epsArgmin_subset`,
  `Papers.arxiv_2201_05250.IsWeaklyConsistentApprox.seqSetLimsup_approxSolSet_subset`,
  `Papers.arxiv_2201_05250.IsConsistentApprox.exists_tendsto_zero_tendstoPK_approxSolSet`,
  `Papers.arxiv_2201_05250.IsWeaklyConsistentApprox.cluster_point_compositeOptMap_and_le_liminf`.

## Source correspondence

Read against `Royset_consistency_approx_rev.tex`:

- Section 2 (`(2.1)`, lines 131–139): `compositeOptMap`, `zero_mem_compositeOptMap_iff`,
  `exists_subseq_coord_clarke_tendsto`, `isClosed_setValuedGraph_compositeOptMap`,
  `IsCompositeStationary`.
- Section 2 (Definition 2.2 & Proposition 2.3 `tconvConAlgo`, lines 191–255): `IsConsistentApprox`,
  `IsWeaklyConsistentApprox`, `IsConsistentApprox.isWeaklyConsistentApprox`,
  `IsWeaklyConsistentApprox.seqSetLimsup_epsArgmin_subset`,
  `IsWeaklyConsistentApprox.sublevel_inclusions_of_lt`,
  `IsWeaklyConsistentApprox.seqSetLimsup_approxSolSet_subset`,
  `IsConsistentApprox.exists_tendsto_zero_subset_seqSetLiminf_approxSolSet`,
  `IsConsistentApprox.exists_tendsto_zero_tendstoPK_approxSolSet`,
  `IsWeaklyConsistentApprox.cluster_point_compositeOptMap_and_le_liminf`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### Multiplier Optimality Mapping and Closedness of Its Graph -/

section OptimalityMapping

variable {n m : ℕ}

/-- The multiplier optimality set-valued mapping `S(x, y, z)` for the composite problem:
`q = (u, v, w) ∈ compositeOptMap X h F (x, y, z)` iff `u = F x - z`, `v + y ∈ ∂h(z)`, and
`w ∈ ∑ i, y_i • conv ∂f_i(x) + ∂(charIndicator X)(x)`. -/
def compositeOptMap (X : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  {q | q.1 = F p.1 - p.2.2 ∧
    q.2.1 + p.2.1 ∈ innerLimitingSubdiff h p.2.2 ∧
    ∃ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
      (∀ i, a i ∈ convexHull ℝ
        (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) p.1)) ∧
      b ∈ innerLimitingSubdiff (charIndicator X) p.1 ∧
      q.2.2 = ∑ i, p.2.1.ofLp i • a i + b}

/-- Definitional unfolding of `compositeOptMap`. -/
theorem compositeOptMap_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    compositeOptMap X h F p =
      {q | q.1 = F p.1 - p.2.2 ∧
        q.2.1 + p.2.1 ∈ innerLimitingSubdiff h p.2.2 ∧
        ∃ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
          (∀ i, a i ∈ convexHull ℝ
            (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) p.1)) ∧
          b ∈ innerLimitingSubdiff (charIndicator X) p.1 ∧
          q.2.2 = ∑ i, p.2.1.ofLp i • a i + b} := rfl

@[simp, grind =] theorem mem_compositeOptMap_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} :
    q ∈ compositeOptMap X h F p ↔
      q.1 = F p.1 - p.2.2 ∧ q.2.1 + p.2.1 ∈ innerLimitingSubdiff h p.2.2 ∧
      ∃ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
        (∀ i, a i ∈ convexHull ℝ
          (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) p.1)) ∧
        b ∈ innerLimitingSubdiff (charIndicator X) p.1 ∧
        q.2.2 = ∑ i, p.2.1.ofLp i • a i + b := Iff.rfl

/-- Characterization of `0 ∈ compositeOptMap X h F (x, y, z)`. -/
theorem zero_mem_compositeOptMap_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {y z : EuclideanSpace ℝ (Fin m)} :
    0 ∈ compositeOptMap X h F (x, y, z) ↔
      z = F x ∧ y ∈ innerLimitingSubdiff h z ∧
      ∃ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
        (∀ i, a i ∈ convexHull ℝ
          (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) x)) ∧
        b ∈ innerLimitingSubdiff (charIndicator X) x ∧
        ∑ i, y.ofLp i • a i + b = 0 := by
  simp only [mem_compositeOptMap_iff, Prod.fst_zero, Prod.snd_zero, zero_add]
  refine and_congr ⟨fun h0 ↦ (sub_eq_zero.1 h0.symm).symm, fun hz ↦ (sub_eq_zero.2 hz.symm).symm⟩
    (and_congr_right fun _ ↦ exists₂_congr fun a b ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ eq_comm)

/-- Compactness and upper semicontinuity extraction for coordinatewise Clarke subgradients
under `IsCompositeProblem`. -/
theorem exists_subseq_coord_clarke_tendsto
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : Tendsto xSeq atTop (𝓝 x))
    {aSeq : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ k i, aSeq k i ∈ convexHull ℝ
      (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) (xSeq k))) :
    ∃ (φ : ℕ → ℕ) (a : Fin m → EuclideanSpace ℝ (Fin n)),
      StrictMono φ ∧ (∀ i, Tendsto (fun j ↦ aSeq (φ j) i) atTop (𝓝 (a i))) ∧
      ∀ i, a i ∈ convexHull ℝ
        (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) x) := by
  have hlip : ∀ i : Fin m, ∃ K : ℝ, IsLocallyLipschitzWithAt K (fun x' ↦ (F x').ofLp i) x :=
    fun i ↦ hp.isLocallyLipschitzAt_coord i x
  choose K hK using hlip
  have hev_bd : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ∀ᶠ k in atTop, aSeq k i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (K i) := by
    intro i _
    obtain ⟨hK_nn, U, hU, hU_lip⟩ := hK i
    filter_upwards [hx.eventually (interior_mem_nhds.2 hU)] with k hk
    have hK_xk : IsLocallyLipschitzWithAt (K i) (fun x' ↦ (F x').ofLp i) (xSeq k) :=
      ⟨hK_nn, U, mem_interior_iff_mem_nhds.1 hk, hU_lip⟩
    have hclarke : aSeq k i ∈ clarkeGradSubdiff (fun x' ↦ (F x').ofLp i) (xSeq k) := by
      rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hK_xk.isLocallyLipschitzAt]
      exact ha k i
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hK_xk.norm_le_of_mem_clarkeGradSubdiff hclarke
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Filter.eventually_all_finset Finset.univ).2 hev_bd)
  let B : Set (Fin m → EuclideanSpace ℝ (Fin n)) := Set.univ.pi fun i ↦ Metric.closedBall 0 (K i)
  have hB_cpt : IsCompact B := isCompact_univ_pi fun i ↦ isCompact_closedBall 0 (K i)
  obtain ⟨a, _, ψ, hψ, ha_lim⟩ :=
    hB_cpt.tendsto_subseq fun k i _ ↦ hN (k + N) (Nat.le_add_left N k) i (Finset.mem_univ i)
  let φ : ℕ → ℕ := fun j ↦ ψ j + N
  have hφ : StrictMono φ := fun j₁ j₂ hj ↦ Nat.add_lt_add_right (hψ hj) N
  have ha_coord : ∀ i, Tendsto (fun j ↦ aSeq (φ j) i) atTop (𝓝 (a i)) := tendsto_pi_nhds.1 ha_lim
  refine ⟨φ, a, hφ, ha_coord, fun i ↦ ?_⟩
  rw [← clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff (hp.isLocallyLipschitzAt_coord i x)]
  refine mem_clarkeGradSubdiff_of_tendsto (hp.isLocallyLipschitzAt_coord i x)
    (hx.comp hφ.tendsto_atTop) (ha_coord i) (Eventually.of_forall fun j ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
    (hp.isLocallyLipschitzAt_coord i (xSeq (φ j)))]
  exact ha (φ j) i

/-- Under `IsCompositeProblem X h F`, the graph `setValuedGraph (compositeOptMap X h F)` is
closed. -/
theorem isClosed_setValuedGraph_compositeOptMap
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hp : IsCompositeProblem X h F) :
    IsClosed (setValuedGraph (compositeOptMap X h F)) := by
  rw [← isSeqClosed_iff_isClosed]
  rintro seq ⟨⟨x, y, z⟩, ⟨u, v, w⟩⟩ hseq hlim
  have hx := (continuous_fst.comp continuous_fst |>.tendsto _).comp hlim
  have hy := (continuous_fst.comp (continuous_snd.comp continuous_fst) |>.tendsto _).comp hlim
  have hz := (continuous_snd.comp (continuous_snd.comp continuous_fst) |>.tendsto _).comp hlim
  have hu := (continuous_fst.comp continuous_snd |>.tendsto _).comp hlim
  have hv := (continuous_fst.comp (continuous_snd.comp continuous_snd) |>.tendsto _).comp hlim
  have hw := (continuous_snd.comp (continuous_snd.comp continuous_snd) |>.tendsto _).comp hlim
  have hu_eq : u = F x - z := tendsto_nhds_unique hu
    (((hp.locallyLipschitz.continuous.tendsto x).comp hx).sub hz |>.congr fun k ↦ ((hseq k).1).symm)
  have hvy : v + y ∈ innerLimitingSubdiff h z :=
    mem_innerLimitingSubdiff_of_tendsto_inGamma0 hp.inGamma0 hz (hv.add hy) fun k ↦ (hseq k).2.1
  choose aSeq bSeq haSeq hbSeq hwSeq using fun k ↦ (hseq k).2.2
  obtain ⟨φ, a, hφ, ha_lim, ha_mem⟩ := exists_subseq_coord_clarke_tendsto hp hx haSeq
  let b : EuclideanSpace ℝ (Fin n) := w - ∑ i, y.ofLp i • a i
  have hsum_lim : Tendsto (fun j ↦ ∑ i, ((seq (φ j)).1.2.1).ofLp i • aSeq (φ j) i) atTop
      (𝓝 (∑ i, y.ofLp i • a i)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).tendsto y).comp
        (hy.comp hφ.tendsto_atTop)).smul (ha_lim i)
  have hb_lim : Tendsto (fun j ↦ bSeq (φ j)) atTop (𝓝 b) :=
    ((hw.comp hφ.tendsto_atTop).sub hsum_lim).congr fun j ↦ by
      dsimp only [Function.comp_apply]; rw [hwSeq (φ j), add_sub_cancel_left]
  have hx_mem_seq : ∀ j, (seq (φ j)).1.1 ∈ X := fun j ↦ by
    by_contra hnot
    have hmem_b := hbSeq (φ j)
    rw [mem_innerLimitingSubdiff_iff,
      limitingSubdiff_eq_empty_of_eq_top (charIndicator_of_notMem hnot)] at hmem_b
    exact hmem_b
  have hx_mem : x ∈ X :=
    hp.isClosed.mem_of_tendsto (hx.comp hφ.tendsto_atTop) (Eventually.of_forall hx_mem_seq)
  have hb_mem : b ∈ innerLimitingSubdiff (charIndicator X) x := by
    rw [mem_innerLimitingSubdiff_iff]
    refine mem_limitingSubdiff_of_tendsto (charIndicator_ne_bot X x) (by simp [hx_mem])
      (fun j ↦ hbSeq (φ j)) (hx.comp hφ.tendsto_atTop) ?_
      (((innerSL ℝ).continuous.tendsto b).comp hb_lim)
    simp only [charIndicator_of_mem hx_mem]
    exact tendsto_const_nhds.congr fun j ↦ by simp [charIndicator_of_mem (hx_mem_seq j)]
  exact ⟨hu_eq, hvy, a, b, ha_mem, hb_mem, by simp [b]⟩

/-- A point `x` is *composite-stationary* for `(X, h, F)` if `0 ∈ compositeOptMap X h F (x, y, z)`
for some multiplier vectors `y, z`. -/
def IsCompositeStationary (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ y z, 0 ∈ compositeOptMap X h F (x, y, z)

/-- Definitional unfolding of `IsCompositeStationary`. -/
theorem isCompositeStationary_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsCompositeStationary X h F x = (∃ y z, 0 ∈ compositeOptMap X h F (x, y, z)) := rfl

@[simp, grind =] theorem isCompositeStationary_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsCompositeStationary X h F x ↔ ∃ y z, 0 ∈ compositeOptMap X h F (x, y, z) := Iff.rfl

/-- Positive and negative `[Nontrivial]` witnesses for `IsCompositeStationary` (`n ≥ 1`, `m ≥ 1`):
for `X = univ`, `h = halfNormSq`, and `F(x) = (x_0, 0, ...)`, `0` is stationary while `e_0` is
not. -/
theorem exists_nontrivial_isCompositeStationary_and_not (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ (X : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin m) → EReal)
      (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (x₀ x₁ : EuclideanSpace ℝ (Fin n)),
      IsCompositeProblem X h F ∧ x₀ ≠ x₁ ∧
      IsCompositeStationary X h F x₀ ∧ ¬ IsCompositeStationary X h F x₁ := by
  let i₀ : Fin n := ⟨0, hn⟩; let j₀ : Fin m := ⟨0, hm⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let u₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j₀ 1
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := fun x ↦ (x.ofLp i₀) • u₀
  have hF_lip : LocallyLipschitz F :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      change ‖(x.ofLp i₀) • u₀ - (y.ofLp i₀) • u₀‖ ≤ ‖x - y‖
      rw [← sub_smul, norm_smul, show ‖u₀‖ = 1 by simp [u₀], mul_one]
      exact PiLp.norm_apply_le (x - y) i₀).locallyLipschitz
  have hprob : IsCompositeProblem Set.univ halfNormSq F :=
    ⟨Set.univ_nonempty, isClosed_univ, inGamma0_halfNormSq, hF_lip⟩
  have hne : (0 : EuclideanSpace ℝ (Fin n)) ≠ e₀ := fun heq ↦ by
    have hn1 := congrArg (‖·‖) heq; simp [e₀] at hn1
  have hsub_h : ∀ z : EuclideanSpace ℝ (Fin m),
      innerLimitingSubdiff halfNormSq z = {z} := fun z ↦ by
    ext g
    rw [mem_innerLimitingSubdiff_iff_of_inGamma0 inGamma0_halfNormSq, mem_singleton_iff]
    have htau := Set.ext_iff.1 (subdifferential_halfNormSq z) g
    rw [TauCeti.mem_subdifferential_iff, mem_singleton_iff] at htau
    refine ⟨fun ⟨_, h⟩ ↦ htau.1 ⟨halfNormSq_ne_bot z, halfNormSq_ne_top z, fun x' ↦ ?_⟩,
      fun hgz ↦ ⟨halfNormSq_ne_top z, fun z' ↦ ?_⟩⟩
    · rw [innerₗ_apply_apply, real_inner_comm]; exact h x'
    · have h2 := (htau.2 hgz).2.2 z'
      rwa [innerₗ_apply_apply, real_inner_comm] at h2
  have hcoord_sub : ∀ (x : EuclideanSpace ℝ (Fin n)) (j : Fin m),
      convexHull ℝ (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp j : EReal)) x) =
        {(u₀.ofLp j) • e₀} := fun x j ↦ by
    have hlin : (fun x' : EuclideanSpace ℝ (Fin n) ↦ (F x').ofLp j) =
        fun x' ↦ ⟪(u₀.ofLp j) • e₀, x'⟫_ℝ := by
      ext x'; rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
      · simp [F, e₀]
      · intro i _ hii₀; simp [e₀, hii₀]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    have hstrict : HasStrictFDerivAt (fun x' : EuclideanSpace ℝ (Fin n) ↦ (F x').ofLp j)
        (innerSL ℝ ((u₀.ofLp j) • e₀)) x := by
      rw [hlin]; exact (innerSL ℝ ((u₀.ofLp j) • e₀)).hasStrictFDerivAt
    rw [← clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
      (hprob.isLocallyLipschitzAt_coord j x), hstrict.clarkeGradSubdiff_eq_singleton]
  have hstat0 : IsCompositeStationary Set.univ halfNormSq F 0 := by
    refine ⟨0, 0, zero_mem_compositeOptMap_iff.2 ⟨by simp [F], ?_,
      fun j ↦ (u₀.ofLp j) • e₀, 0, fun j ↦ ?_, ?_, by simp⟩⟩
    · rw [hsub_h 0]; exact rfl
    · rw [hcoord_sub 0 j]; exact rfl
    · rw [innerLimitingSubdiff_charIndicator_eq_of_isClosed isClosed_univ,
        innerLimitingNormalCone_univ]; exact rfl
  have hnot1 : ¬ IsCompositeStationary Set.univ halfNormSq F e₀ := by
    rintro ⟨y, z, hmem⟩
    obtain ⟨hz, hy, a, b, ha, hb, hsum⟩ := zero_mem_compositeOptMap_iff.1 hmem
    have hFe₀ : F e₀ = u₀ := by simp [F, e₀]
    rw [hz, hFe₀, hsub_h u₀, mem_singleton_iff] at hy; subst hy
    rw [innerLimitingSubdiff_charIndicator_eq_of_isClosed isClosed_univ,
      innerLimitingNormalCone_univ, mem_singleton_iff] at hb; subst hb
    have ha_eq : ∀ j, a j = (u₀.ofLp j) • e₀ := fun j ↦ by
      have hj := ha j; rwa [hcoord_sub e₀ j, mem_singleton_iff] at hj
    have hsum_eq : ∑ j : Fin m, u₀.ofLp j • a j + 0 = e₀ := by
      rw [add_zero, Finset.sum_eq_single j₀]
      · simp [ha_eq j₀, u₀]
      · intro j _ hjj₀; simp [ha_eq j, u₀, hjj₀]
      · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
    exact hne (hsum.symm.trans hsum_eq)
  exact ⟨Set.univ, halfNormSq, F, 0, e₀, hprob, hne, hstat0, hnot1⟩

end OptimalityMapping

/-! ### Consistent Approximations and Qualitative Consequences -/

section ConsistentApproximations

section Defs

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

/-- Approximating pairs `(φSeq ν, SSeq ν)` are *consistent approximations* of `(φ, S)` when `φSeq`
epi-converges (`TauCeti.TendstoGamma`) to `φ` and `SSeq` converges graphically to `S`. -/
def IsConsistentApprox (φSeq : ℕ → α → EReal) (SSeq : ℕ → β → Set γ)
    (φ : α → EReal) (S : β → Set γ) : Prop :=
  TauCeti.TendstoGamma φSeq φ ∧ TendstoGraphical SSeq S

/-- Definitional unfolding of `IsConsistentApprox`. -/
theorem isConsistentApprox_def (φSeq : ℕ → α → EReal) (SSeq : ℕ → β → Set γ)
    (φ : α → EReal) (S : β → Set γ) :
    IsConsistentApprox φSeq SSeq φ S =
      (TauCeti.TendstoGamma φSeq φ ∧ TendstoGraphical SSeq S) := rfl

@[simp, grind =] theorem isConsistentApprox_iff {φSeq : ℕ → α → EReal} {SSeq : ℕ → β → Set γ}
    {φ : α → EReal} {S : β → Set γ} :
    IsConsistentApprox φSeq SSeq φ S ↔
      TauCeti.TendstoGamma φSeq φ ∧ TendstoGraphical SSeq S := Iff.rfl

/-- Objective epi-convergence component of `IsConsistentApprox`. -/
theorem IsConsistentApprox.tendstoGamma {φSeq : ℕ → α → EReal} {SSeq : ℕ → β → Set γ}
    {φ : α → EReal} {S : β → Set γ} (h : IsConsistentApprox φSeq SSeq φ S) :
    TauCeti.TendstoGamma φSeq φ := h.1

/-- Optimality-mapping graphical convergence component of `IsConsistentApprox`. -/
theorem IsConsistentApprox.tendstoGraphical {φSeq : ℕ → α → EReal} {SSeq : ℕ → β → Set γ}
    {φ : α → EReal} {S : β → Set γ} (h : IsConsistentApprox φSeq SSeq φ S) :
    TendstoGraphical SSeq S := h.2

/-- Approximating pairs `(φSeq ν, SSeq ν)` are *weakly consistent approximations* of `(φ, S)` when
`φSeq` epi-converges to `φ` and `seqSetLimsup (setValuedGraph (SSeq ν)) ⊆ setValuedGraph S`. -/
def IsWeaklyConsistentApprox (φSeq : ℕ → α → EReal) (SSeq : ℕ → β → Set γ)
    (φ : α → EReal) (S : β → Set γ) : Prop :=
  TauCeti.TendstoGamma φSeq φ ∧
    TopologicalSpace.seqSetLimsup (fun ν ↦ setValuedGraph (SSeq ν)) ⊆ setValuedGraph S

/-- Definitional unfolding of `IsWeaklyConsistentApprox`. -/
theorem isWeaklyConsistentApprox_def (φSeq : ℕ → α → EReal) (SSeq : ℕ → β → Set γ)
    (φ : α → EReal) (S : β → Set γ) :
    IsWeaklyConsistentApprox φSeq SSeq φ S =
      (TauCeti.TendstoGamma φSeq φ ∧
        TopologicalSpace.seqSetLimsup (fun ν ↦ setValuedGraph (SSeq ν)) ⊆ setValuedGraph S) := rfl

@[simp, grind =] theorem isWeaklyConsistentApprox_iff {φSeq : ℕ → α → EReal}
    {SSeq : ℕ → β → Set γ} {φ : α → EReal} {S : β → Set γ} :
    IsWeaklyConsistentApprox φSeq SSeq φ S ↔
      TauCeti.TendstoGamma φSeq φ ∧
        TopologicalSpace.seqSetLimsup (fun ν ↦ setValuedGraph (SSeq ν)) ⊆ setValuedGraph S :=
  Iff.rfl

/-- Objective epi-convergence component of `IsWeaklyConsistentApprox`. -/
theorem IsWeaklyConsistentApprox.tendstoGamma {φSeq : ℕ → α → EReal} {SSeq : ℕ → β → Set γ}
    {φ : α → EReal} {S : β → Set γ} (h : IsWeaklyConsistentApprox φSeq SSeq φ S) :
    TauCeti.TendstoGamma φSeq φ := h.1

/-- Outer graphical inclusion component of `IsWeaklyConsistentApprox`. -/
theorem IsWeaklyConsistentApprox.seqSetLimsup_graph_subset {φSeq : ℕ → α → EReal}
    {SSeq : ℕ → β → Set γ} {φ : α → EReal} {S : β → Set γ}
    (h : IsWeaklyConsistentApprox φSeq SSeq φ S) :
    TopologicalSpace.seqSetLimsup (fun ν ↦ setValuedGraph (SSeq ν)) ⊆ setValuedGraph S := h.2

/-- Every consistent approximation is a weakly consistent approximation. -/
theorem IsConsistentApprox.isWeaklyConsistentApprox {φSeq : ℕ → α → EReal}
    {SSeq : ℕ → β → Set γ} {φ : α → EReal} {S : β → Set γ}
    (h : IsConsistentApprox φSeq SSeq φ S) :
    IsWeaklyConsistentApprox φSeq SSeq φ S :=
  ⟨h.1, h.2.1⟩

end Defs

/-- Outer stability of `ε ν`-minimizers under weak consistency: if `ε ν → 0` and `φ` has nonempty
effective domain, every cluster point of `epsArgmin (φSeq ν) (ε ν)` belongs to `epsArgmin φ 0`. -/
theorem IsWeaklyConsistentApprox.seqSetLimsup_epsArgmin_subset {α β γ : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] [TopologicalSpace β] [TopologicalSpace γ]
    {φSeq : ℕ → α → EReal} {SSeq : ℕ → β → Set γ} {φ : α → EReal} {S : β → Set γ}
    (h : IsWeaklyConsistentApprox φSeq SSeq φ S) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hdom : ∃ x, φ x < ⊤) :
    TopologicalSpace.seqSetLimsup (fun ν ↦ epsArgmin (φSeq ν) (ε ν)) ⊆ epsArgmin φ 0 := by
  rw [epsArgmin_zero_of_exists_lt_top hdom]
  intro x hx
  obtain ⟨ψ, u, hψ, hu, hu_mem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hx
  exact (h.tendstoGamma.comp hψ.tendsto_atTop).isMinOn_of_tendsto_of_tendsto_zero
    (ε := fun k ↦ ε (ψ k)) tendsto_id hu (Eventually.of_forall fun k ↦ (hu_mem k).2)
    (hε.comp hψ.tendsto_atTop)

/-- Outer and inner sublevel stability under weak consistency for `a < b` in `EReal`. -/
theorem IsWeaklyConsistentApprox.sublevel_inclusions_of_lt {α β γ : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] [TopologicalSpace β] [TopologicalSpace γ]
    {φSeq : ℕ → α → EReal} {SSeq : ℕ → β → Set γ} {φ : α → EReal} {S : β → Set γ}
    (h : IsWeaklyConsistentApprox φSeq SSeq φ S) {a b : EReal} (hab : a < b) :
    TopologicalSpace.seqSetLimsup (fun ν ↦ {x | φSeq ν x ≤ a}) ⊆ {x | φ x ≤ a} ∧
      {x | φ x ≤ a} ⊆ TopologicalSpace.seqSetLiminf (fun ν ↦ {x | φSeq ν x ≤ b}) :=
  ⟨h.tendstoGamma.seqSetLimsup_sublevel_const_subset a,
    h.tendstoGamma.sublevel_subset_seqSetLiminf_of_lt hab⟩

/-- Real-threshold specialization of `IsWeaklyConsistentApprox.sublevel_inclusions_of_lt`. -/
theorem IsWeaklyConsistentApprox.realSublevel_inclusions_of_lt {α β γ : Type*}
    [TopologicalSpace α] [FirstCountableTopology α] [TopologicalSpace β] [TopologicalSpace γ]
    {φSeq : ℕ → α → EReal} {SSeq : ℕ → β → Set γ} {φ : α → EReal} {S : β → Set γ}
    (h : IsWeaklyConsistentApprox φSeq SSeq φ S) {a b : ℝ} (hab : a < b) :
    TopologicalSpace.seqSetLimsup (fun ν ↦ {x | φSeq ν x ≤ (a : EReal)}) ⊆
        {x | φ x ≤ (a : EReal)} ∧
      {x | φ x ≤ (a : EReal)} ⊆
        TopologicalSpace.seqSetLiminf (fun ν ↦ {x | φSeq ν x ≤ (b : EReal)}) :=
  h.sublevel_inclusions_of_lt (EReal.coe_lt_coe_iff.2 hab)

/-- Outer stability of `δ ν`-approximate generalized-equation solutions under weak consistency:
when `δ ν → 0`, `seqSetLimsup (approxSolSet (SSeq ν) (δ ν)) ⊆ {z | 0 ∈ S z}`. -/
theorem IsWeaklyConsistentApprox.seqSetLimsup_approxSolSet_subset {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [PseudoMetricSpace γ] [Zero γ]
    {φSeq : ℕ → α → EReal} {SSeq : ℕ → β → Set γ} {φ : α → EReal} {S : β → Set γ}
    (h : IsWeaklyConsistentApprox φSeq SSeq φ S) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    TopologicalSpace.seqSetLimsup (fun ν ↦ approxSolSet (SSeq ν) (δ ν)) ⊆ {z | 0 ∈ S z} := by
  intro z hz
  suffices hmem : (z, (0 : γ)) ∈
      TopologicalSpace.seqSetLimsup (fun ν ↦ setValuedGraph (SSeq ν)) from h.2 hmem
  rw [TopologicalSpace.mem_seqSetLimsup_iff] at hz ⊢
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ((hz U hU).and_eventually (hδ.eventually (Iio_mem_nhds hε))).mono
    fun ν ⟨⟨z', hz'U, v, hvS, hvδ⟩, hν_lt⟩ ↦ ?_
  exact ⟨(z', v), hUV ⟨hz'U, hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hvδ) hν_lt)⟩, hvS⟩

/-- Inner recovery of exact generalized-equation solutions under full consistency on a separable
pseudometric domain `β` with seminormed codomain `γ`. -/
theorem IsConsistentApprox.exists_tendsto_zero_subset_seqSetLiminf_approxSolSet {α β γ : Type*}
    [TopologicalSpace α] [PseudoMetricSpace β] [TopologicalSpace.SeparableSpace β]
    [SeminormedAddCommGroup γ] {φSeq : ℕ → α → EReal} {SSeq : ℕ → β → Set γ}
    {φ : α → EReal} {S : β → Set γ} (h : IsConsistentApprox φSeq SSeq φ S) :
    ∃ γSeq : ℕ → ℝ, (∀ ν, 0 ≤ γSeq ν) ∧ Tendsto γSeq atTop (𝓝 0) ∧
      {z | 0 ∈ S z} ⊆
        TopologicalSpace.seqSetLiminf (fun ν ↦ approxSolSet (SSeq ν) (γSeq ν)) := by
  obtain ⟨γSeq, hnn, hlim, hsub⟩ := h.tendstoGraphical.exists_tendsto_zero_subset_seqSetLiminf
  refine ⟨γSeq, hnn, hlim, hsub.trans ?_⟩
  refine TopologicalSpace.seqSetLiminf_mono (Eventually.of_forall fun ν z hz ↦ ?_)
  rwa [mem_approxSolSet_iff_norm]

/-- Full Painlevé–Kuratowski convergence of `approxSolSet (SSeq ν) (γSeq ν)` to `{z | 0 ∈ S z}`
for vanishing nonnegative tolerances `γSeq ν → 0` under full consistency. -/
theorem IsConsistentApprox.exists_tendsto_zero_tendstoPK_approxSolSet {α β γ : Type*}
    [TopologicalSpace α] [PseudoMetricSpace β] [TopologicalSpace.SeparableSpace β]
    [SeminormedAddCommGroup γ] {φSeq : ℕ → α → EReal} {SSeq : ℕ → β → Set γ}
    {φ : α → EReal} {S : β → Set γ} (h : IsConsistentApprox φSeq SSeq φ S) :
    ∃ γSeq : ℕ → ℝ, (∀ ν, 0 ≤ γSeq ν) ∧ Tendsto γSeq atTop (𝓝 0) ∧
      TopologicalSpace.TendstoPK (fun ν ↦ approxSolSet (SSeq ν) (γSeq ν)) {z | 0 ∈ S z} := by
  obtain ⟨γSeq, hnn, hlim, hsub⟩ := h.exists_tendsto_zero_subset_seqSetLiminf_approxSolSet
  exact ⟨γSeq, hnn, hlim, h.isWeaklyConsistentApprox.seqSetLimsup_approxSolSet_subset hlim, hsub⟩

/-- Combined subsequential cluster-point guarantee for weakly consistent composite approximations:
any cluster point `(xBar, yBar, zBar)` along `StrictMono ψ` of `δ (ψ k)`-solutions to
`compositeOptMap (XSeq (ψ k)) (hSeq (ψ k)) (FSeq (ψ k))` with `δ ν → 0` satisfies
`0 ∈ compositeOptMap X h F (xBar, yBar, zBar)` (hence `IsCompositeStationary X h F xBar`) and
`compositeObj X h F xBar ≤ liminf_{k → ∞} compositeObj ... (xSeq (ψ k))`. -/
theorem IsWeaklyConsistentApprox.cluster_point_compositeOptMap_and_le_liminf {n m : ℕ}
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {hSeq : ℕ → EuclideanSpace ℝ (Fin m) → EReal}
    {FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (happrox : IsWeaklyConsistentApprox
      (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) (compositeOptMap X h F))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {ySeq zSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {xBar : EuclideanSpace ℝ (Fin n)} {yBar zBar : EuclideanSpace ℝ (Fin m)}
    (hsol : ∀ k, (xSeq (ψ k), ySeq (ψ k), zSeq (ψ k)) ∈
      approxSolSet (compositeOptMap (XSeq (ψ k)) (hSeq (ψ k)) (FSeq (ψ k))) (δ (ψ k)))
    (hlim : Tendsto (fun k ↦ (xSeq (ψ k), ySeq (ψ k), zSeq (ψ k))) atTop
      (𝓝 (xBar, yBar, zBar))) :
    0 ∈ compositeOptMap X h F (xBar, yBar, zBar) ∧
      IsCompositeStationary X h F xBar ∧
      compositeObj X h F xBar ≤ liminf
        (fun k ↦ compositeObj (XSeq (ψ k)) (hSeq (ψ k)) (FSeq (ψ k)) (xSeq (ψ k))) atTop := by
  have hmem_sup : (xBar, yBar, zBar) ∈ TopologicalSpace.seqSetLimsup
      (fun ν ↦ approxSolSet (compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν)) (δ ν)) :=
    TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2
      ⟨ψ, fun k ↦ (xSeq (ψ k), ySeq (ψ k), zSeq (ψ k)), hψ, hlim, hsol⟩
  have h0 : 0 ∈ compositeOptMap X h F (xBar, yBar, zBar) :=
    happrox.seqSetLimsup_approxSolSet_subset hδ hmem_sup
  have hx_lim : Tendsto (fun k ↦ xSeq (ψ k)) atTop (𝓝 xBar) :=
    (continuous_fst.tendsto (xBar, yBar, zBar)).comp hlim
  exact ⟨h0, ⟨yBar, zBar, h0⟩, (happrox.tendstoGamma.comp hψ.tendsto_atTop).le_liminf hx_lim⟩

/-- Positive, sharpness, and negative `[Nontrivial]` witnesses on `ℝ` for `IsConsistentApprox` and
`IsWeaklyConsistentApprox`. -/
theorem exists_nontrivial_consistentApprox_witnesses :
    (∃ (φSeq : ℕ → ℝ → EReal) (SSeq : ℕ → ℝ → Set ℝ) (φ : ℝ → EReal) (S : ℝ → Set ℝ),
      φSeq 0 ≠ φ ∧ SSeq 0 ≠ S ∧ IsConsistentApprox φSeq SSeq φ S) ∧
    (∃ (φSeq : ℕ → ℝ → EReal) (SSeq : ℕ → ℝ → Set ℝ) (φ : ℝ → EReal) (S : ℝ → Set ℝ),
      IsWeaklyConsistentApprox φSeq SSeq φ S ∧ ¬ IsConsistentApprox φSeq SSeq φ S) ∧
    (∃ (φSeq : ℕ → ℝ → EReal) (SSeq : ℕ → ℝ → Set ℝ) (φ : ℝ → EReal) (S : ℝ → Set ℝ),
      TauCeti.TendstoGamma φSeq φ ∧ ¬ IsWeaklyConsistentApprox φSeq SSeq φ S) := by
  obtain ⟨φSeq, φ, hGamma, _, _, hinf_conv, hinf_zero⟩ :=
    TauCeti.exists_tight_tendstoGamma_real_witness
  obtain ⟨SSeq, S, hGraph, hS0_ne, _⟩ := exists_tendstoGraphical_real_witness
  refine ⟨⟨fun ν x ↦ ((x ^ 2 + 1 / ((ν : ℝ) + 1) : ℝ) : EReal), SSeq,
    fun x ↦ ((x ^ 2 : ℝ) : EReal), S, ?_, hS0_ne, ?_, hGraph⟩,
    ⟨φSeq, fun _ _ ↦ ∅, φ, fun x ↦ {x}, ⟨hGamma, ?_⟩, ?_⟩,
    ⟨φSeq, fun _ _ ↦ {0}, φ, fun _ ↦ ∅, hGamma, ?_⟩⟩
  · intro heq
    have h0 := congrFun heq 0
    simp at h0
  · have h0 : TauCeti.TendstoGamma (fun _ (_ : ℝ) ↦ (0 : EReal)) (fun _ ↦ 0) :=
      lowerSemicontinuous_const.tendstoGamma_const
    simpa only [zero_add] using h0.add_tendsto fun x u hu ↦ by
      simpa only [add_zero] using
        (hu.pow 2).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · simp [setValuedGraph_empty]
  · intro hcons
    have hmem : ((0 : ℝ), (0 : ℝ)) ∈ setValuedGraph (fun x : ℝ ↦ ({x} : Set ℝ)) := rfl
    have hinf := hcons.2.2 hmem
    simp [setValuedGraph_empty] at hinf
  · intro hweak
    have hsup : ((0 : ℝ), (0 : ℝ)) ∈
        TopologicalSpace.seqSetLimsup (fun _ : ℕ ↦ setValuedGraph (fun _ : ℝ ↦ ({0} : Set ℝ))) :=
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2
        ⟨id, fun _ ↦ (0, 0), strictMono_id, tendsto_const_nhds, fun _ ↦ rfl⟩
    exact hweak.2 hsup

end ConsistentApproximations

end Papers.arxiv_2201_05250
