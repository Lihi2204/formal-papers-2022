module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10100.PerimeterBound

import PaperLib.Geometry.Convex.Blaschke
import Papers.arxiv_2201_10100.Scaling

/-!
# Subsequential Translational Compactness, Semicontinuity, and Existence of Minimizers

Direct-method existence theory for `penalizedAvgDistEnergy` over `planarAdmissibleSet`:
subsequential compactness of minimizing sequences modulo translations, continuity of area and
`averageDistTerm` together with lower semicontinuity of perimeter, `perimeterAreaRatio`, and
`penalizedAvgDistEnergy` under `symmDiffDist` convergence, and existence of energy minimizers
satisfying the uniform area and perimeter bounds (`ratio.tex`,
`arXiv:2201.10100`).

## Main declarations

- `exists_subseq_vadd_tendsto_symmDiffDist_of_isMinimizingSeq`
- `tendsto_hausdorffDist_iff_tendsto_symmDiffDist`, `tendsto_area_of_tendsto_symmDiffDist`,
  `perimeter_le_liminf_of_tendsto_symmDiffDist`,
  `toReal_perimeter_le_liminf_of_tendsto_symmDiffDist`,
  `perimeterAreaRatio_le_liminf_of_tendsto_symmDiffDist`,
  `tendsto_averageDistTerm_of_tendsto_symmDiffDist`,
  `penalizedAvgDistEnergy_le_liminf_of_tendsto_symmDiffDist`,
  `tendsto_area_and_perimeter_liminf_and_averageDistTerm_of_isMinimizingSeq`
- `exists_isEnergyMinimizer`

## Source correspondence

- Section 1 (Theorem (1), line 309)
- Section 3 (repaired Lemma , lines 748–821; Lemma
  , `\eqref{con1}`–`\eqref{con3}`, lines 829–892; Lemma ,
  `\eqref{AreaC0}`–`\eqref{enC0}`, lines 896–949)

## Formalization Notes

- Lemma 3.3 (, lines 748–752) requires passing to a
  subsequence `φ` before translational convergence holds (repaired here in
  `exists_subseq_vadd_tendsto_symmDiffDist_of_isMinimizingSeq`; see `DiskComparison` and
  `README.md#formalization-notes`, Item 2).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

private lemma euclideanHausdorffMeasure_two_eq_volume (s : Set (EuclideanSpace ℝ (Fin 2))) :
    μHE[2] s = volume s := by
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-! ### 1. Subsequential Compactness Modulo Translations -/

/-- Translating each term of a subsequence of a minimizing sequence yields a minimizing sequence. -/
theorem IsMinimizingSeq.vadd_subseq {p lam : ℝ} {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hseq : IsMinimizingSeq p lam Ωseq) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) :
    IsMinimizingSeq p lam (fun k ↦ x k +ᵥ Ωseq (φ k)) := by
  rw [isMinimizingSeq_iff]
  refine ⟨fun k ↦ (vadd_mem_planarAdmissibleSet (x k)).mpr
    (hseq.mem_planarAdmissibleSet (φ k)), ?_⟩
  simp_rw [penalizedAvgDistEnergy_vadd]
  exact hseq.tendsto_energy.comp hφ.tendsto_atTop

/-- **Subsequential compactness of minimizing sequences modulo translations**: for `0 ≤ p`,
`0 < lam`, and any minimizing sequence `Ωseq` of `penalizedAvgDistEnergy p lam`, there exist a
strictly increasing index map `φ : ℕ → ℕ`, translation vectors `x : ℕ → EuclideanSpace ℝ (Fin 2)`,
and an admissible limit set `Ω ∈ planarAdmissibleSet` such that `x k +ᵥ Ωseq (φ k)` converges to
`Ω` both in `symmDiffDist` and in `Metric.hausdorffDist`. -/
theorem exists_subseq_vadd_tendsto_symmDiffDist_of_isMinimizingSeq {p lam : ℝ}
    (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : IsMinimizingSeq p lam Ωseq) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → EuclideanSpace ℝ (Fin 2)) (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      StrictMono φ ∧ Ω ∈ planarAdmissibleSet ∧
        Filter.Tendsto (fun k ↦ symmDiffDist (x k +ᵥ Ωseq (φ k)) Ω) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun k ↦ Metric.hausdorffDist (x k +ᵥ Ωseq (φ k)) Ω) Filter.atTop (𝓝 0) := by
  choose c hc using fun n ↦
    exists_closedBall_subset_of_mem_planarAdmissibleSet (hseq.mem_planarAdmissibleSet n)
  set C₁ : ℝ := areaLowerBoundConst p lam
  set C₃ : ℝ := perimeterUpperBoundConst p lam
  have hC₁_pos : 0 < C₁ := areaLowerBoundConst_pos hp hlam
  have hC₃_pos : 0 < C₃ := perimeterUpperBoundConst_pos hp hlam
  set r₀ : ℝ := C₁ / (6 * C₃)
  have hr₀_pos : 0 < r₀ := div_pos hC₁_pos (by positivity)
  have hev : ∀ᶠ n in atTop,
      C₁ ≤ (μHE[2] (Ωseq n)).toReal ∧ (μHE[1] (frontier (Ωseq n))).toReal ≤ C₃ := by
    filter_upwards [eventually_area_ge_and_ratio_le_of_isMinimizingSeq hp hlam hseq,
      eventually_perimeter_le_of_isMinimizingSeq hp hlam hseq] with n h1 h2
    exact ⟨h1.1, h2⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have hball_shift : ∀ m : ℕ,
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀ ⊆ -c (m + N₀) +ᵥ Ωseq (m + N₀) := by
    intro m z hz
    obtain ⟨hA_ge, hP_le⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
    have hΩm : Ωseq (m + N₀) ∈ planarAdmissibleSet := hseq.mem_planarAdmissibleSet (m + N₀)
    have hP_pos : 0 < (μHE[1] (frontier (Ωseq (m + N₀)))).toReal :=
      perimeter_pos_of_mem_planarAdmissibleSet hΩm
    have hr_le : r₀ ≤ (μHE[2] (Ωseq (m + N₀))).toReal /
        (6 * (μHE[1] (frontier (Ωseq (m + N₀)))).toReal) :=
      div_le_div₀ (area_pos_of_mem_planarAdmissibleSet hΩm).le hA_ge (by positivity) (by linarith)
    have hcz : c (m + N₀) + z ∈ closedBall (c (m + N₀)) r₀ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp hz
    have hmem : c (m + N₀) + z ∈ Ωseq (m + N₀) :=
      hc (m + N₀) (closedBall_subset_closedBall hr_le hcz)
    exact ⟨c (m + N₀) + z, hmem, by dsimp only; rw [vadd_eq_add]; abel⟩
  have hbdd_shift : ∀ (m : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      z ∈ -c (m + N₀) +ᵥ Ωseq (m + N₀) → ‖z‖ ≤ C₃ := by
    intro m z hz
    obtain ⟨_, hP_le⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
    have hΩm : Ωseq (m + N₀) ∈ planarAdmissibleSet := hseq.mem_planarAdmissibleSet (m + N₀)
    have hc_mem : c (m + N₀) ∈ Ωseq (m + N₀) :=
      hc (m + N₀) (mem_closedBall_self (div_nonneg ENNReal.toReal_nonneg (by positivity)))
    rcases hz with ⟨y, hy, rfl⟩
    have hdist_le : dist y (c (m + N₀)) ≤ Metric.diam (Ωseq (m + N₀)) :=
      dist_le_diam_of_mem (isBounded_of_mem_planarAdmissibleSet hΩm) hy hc_mem
    have h2diam := two_mul_diam_le_perimeter_of_mem_planarAdmissibleSet hΩm
    have hdiam_nn : 0 ≤ Metric.diam (Ωseq (m + N₀)) := Metric.diam_nonneg
    dsimp only
    rw [vadd_eq_add, show ‖-c (m + N₀) + y‖ = dist y (c (m + N₀)) by
      rw [dist_eq_norm, add_comm, ← sub_eq_add_neg]]
    linarith
  let K : ℕ → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun m ↦
    toPlanarConvexBody
      ((vadd_mem_planarAdmissibleSet (-c (m + N₀))).mpr (hseq.mem_planarAdmissibleSet (m + N₀)))
  obtain ⟨L, ψ, hψ, hlim⟩ := ConvexBody.blaschke_selection (K := K) hC₃_pos.le fun m z hz ↦
    hbdd_shift m z ((mem_toPlanarConvexBody _).mp hz)
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) := (L : Set (EuclideanSpace ℝ (Fin 2)))
  let φ : ℕ → ℕ := fun k ↦ ψ k + N₀
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ -c (φ k)
  have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N₀
  have hhd : Tendsto (fun k ↦ Metric.hausdorffDist (x k +ᵥ Ωseq (φ k)) Ω) atTop (𝓝 0) := by
    have hdist0 : Tendsto (fun k ↦ dist (K (ψ k)) L) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hlim
    refine hdist0.congr fun k ↦ ?_
    rw [← ConvexBody.hausdorffDist_coe, coe_toPlanarConvexBody]
  have hball_Ω : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀ ⊆ Ω := by
    intro z hz
    rw [L.isClosed.mem_iff_infDist_zero L.nonempty]
    refine le_antisymm ?_ infDist_nonneg
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hhd (Eventually.of_forall fun k ↦ ?_)
    have hz_k : z ∈ x k +ᵥ Ωseq (φ k) := hball_shift (ψ k) hz
    have hfin : hausdorffEDist (x k +ᵥ Ωseq (φ k)) Ω ≠ ⊤ := by
      have hk_mem : x k +ᵥ Ωseq (φ k) ∈ planarAdmissibleSet :=
        (vadd_mem_planarAdmissibleSet (x k)).mpr (hseq.mem_planarAdmissibleSet (φ k))
      exact hausdorffEDist_ne_top_of_nonempty_of_bounded
        (nonempty_of_mem_planarAdmissibleSet hk_mem) L.nonempty
        (isBounded_of_mem_planarAdmissibleSet hk_mem) L.isBounded
    exact infDist_le_hausdorffDist_of_mem hz_k hfin
  have hΩ_body : IsConvexBody Ω :=
    ⟨L.convex, L.isCompact, ⟨0, mem_interior.mpr ⟨ball 0 r₀,
      ball_subset_closedBall.trans hball_Ω, isOpen_ball, mem_ball_self hr₀_pos⟩⟩⟩
  have hΩ_mem : Ω ∈ planarAdmissibleSet := mem_planarAdmissibleSet_iff_isConvexBody.mpr hΩ_body
  have h_ev : ∀ᶠ k in atTop, Convex ℝ (x k +ᵥ Ωseq (φ k)) ∧
      IsCompact (x k +ᵥ Ωseq (φ k)) ∧ (x k +ᵥ Ωseq (φ k)).Nonempty := by
    refine Eventually.of_forall fun k ↦ ?_
    have hk_mem : x k +ᵥ Ωseq (φ k) ∈ planarAdmissibleSet :=
      (vadd_mem_planarAdmissibleSet (x k)).mpr (hseq.mem_planarAdmissibleSet (φ k))
    exact ⟨convex_of_mem_planarAdmissibleSet hk_mem,
      isCompact_of_mem_planarAdmissibleSet hk_mem,
      nonempty_of_mem_planarAdmissibleSet hk_mem⟩
  have hsymm : Tendsto (fun k ↦ symmDiffDist (x k +ᵥ Ωseq (φ k)) Ω) atTop (𝓝 0) := by
    simp_rw [symmDiffDist_eq_volume_real]
    exact (tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hΩ_body h_ev hhd).2
  exact ⟨φ, x, Ω, hφ, hΩ_mem, hsymm, hhd⟩

/-! ### 2. Continuity and Lower Semicontinuity under Symmetric-Difference Convergence -/

section SymmDiffSemicontinuity

private lemma eventually_subset_closedBall_of_tendsto_symmDiffDist
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : ∀ n, Ωseq n ∈ planarAdmissibleSet)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet)
    (hd : Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0)) :
    ∃ R > 0, ∀ᶠ n in Filter.atTop, Ωseq n ⊆ Metric.closedBall 0 R := by
  obtain ⟨x₀, hx₀⟩ := nonempty_interior_of_mem_planarAdmissibleSet hΩ
  obtain ⟨r₀, hr₀_pos, hball_Ω⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  obtain ⟨M₀, hΩ_M₀⟩ := (isBounded_of_mem_planarAdmissibleSet hΩ).subset_closedBall x₀
  set M : ℝ := max M₀ r₀
  have hM_pos : 0 < M := hr₀_pos.trans_le (le_max_right M₀ r₀)
  have hΩ_M : Ω ⊆ closedBall x₀ M :=
    hΩ_M₀.trans (closedBall_subset_closedBall (le_max_left M₀ r₀))
  set ρ : ℝ := r₀ / 4
  have hρ_pos : 0 < ρ := by positivity
  set v₀ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) ρ)
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hρ_pos)).ne'
      measure_ball_lt_top.ne
  have hvol_ball : ∀ q : EuclideanSpace ℝ (Fin 2), volume.real (ball q ρ) = v₀ := fun q ↦ by
    have hset : ball q ρ = q +ᵥ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := by
      ext y
      simp only [mem_ball, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, dist_eq_norm, sub_zero]
      rw [show y - q = -q + y by abel]
    rw [hset, measureReal_def, measure_vadd, ← measureReal_def]
  set R : ℝ := ‖x₀‖ + 2 * M + r₀
  have hR_pos : 0 < R := by positivity
  refine ⟨R, hR_pos, ?_⟩
  have hd_vol : Tendsto (fun n ↦ volume.real (symmDiff (Ωseq n) Ω)) atTop (𝓝 0) := by
    simpa only [symmDiffDist_eq_volume_real] using hd
  filter_upwards [hd_vol.eventually (gt_mem_nhds hv₀_pos)] with n hdn
  have hfin_symm : volume (symmDiff (Ωseq n) Ω) ≠ ⊤ := by
    rw [← euclideanHausdorffMeasure_two_eq_volume]
    exact symmDiff_measure_ne_top_of_isBounded
      (isBounded_of_mem_planarAdmissibleSet (hseq n))
      (isBounded_of_mem_planarAdmissibleSet hΩ)
  have hcomp_n : IsCompact (Ωseq n) := isCompact_of_mem_planarAdmissibleSet (hseq n)
  have hconv_n : Convex ℝ (Ωseq n) := convex_of_mem_planarAdmissibleSet (hseq n)
  have hne_n : (Ωseq n).Nonempty := nonempty_of_mem_planarAdmissibleSet (hseq n)
  have hinner_n : closedBall x₀ (r₀ / 2) ⊆ Ωseq n := by
    intro z hz
    by_contra hz_not
    obtain ⟨p, hp_mem, hzp_eq⟩ := hcomp_n.exists_infDist_eq_dist hne_n z
    set v : EuclideanSpace ℝ (Fin 2) := z - p
    have hv_pos : 0 < ‖v‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz_not (h ▸ hp_mem))
    have hv_sep : ∀ y ∈ Ωseq n, ⟪v, y⟫ ≤ ⟪v, p⟫ := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have hyp_ne : y - p ≠ 0 := fun h0 ↦ lt_irrefl _ (by rwa [sub_eq_zero.mp h0] at hlt)
      have hyp_pos : 0 < ‖y - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyp_ne)
      have hv_yp : 0 < ⟪v, y - p⟫ := by rw [inner_sub_right]; linarith
      set s : ℝ := min 1 (⟪v, y - p⟫ / ‖y - p‖ ^ 2)
      have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hv_yp hyp_pos)
      have hs_le1 : s ≤ 1 := min_le_left _ _
      have hs_le2 : s * ‖y - p‖ ^ 2 ≤ ⟪v, y - p⟫ := (le_div_iff₀ hyp_pos).mp (min_le_right _ _)
      have hp' : (1 - s) • p + s • y ∈ Ωseq n :=
        hconv_n hp_mem hy (sub_nonneg.mpr hs_le1) hs_pos.le (sub_add_cancel 1 s)
      have hdist_le : ‖z - p‖ ≤ ‖z - ((1 - s) • p + s • y)‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, ← hzp_eq]
        exact infDist_le_dist_of_mem hp'
      have hsq_le : ‖v‖ ^ 2 ≤ ‖v - s • (y - p)‖ ^ 2 := by
        have heq : z - ((1 - s) • p + s • y) = v - s • (y - p) := by dsimp [v]; module
        rw [← heq]
        exact sq_le_sq' (by linarith [norm_nonneg (z - p)]) hdist_le
      have hsq_exp : ‖v - s • (y - p)‖ ^ 2 =
          ‖v‖ ^ 2 - 2 * (s * ⟪v, y - p⟫) + s ^ 2 * ‖y - p‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow,
          real_inner_smul_right]
      rw [hsq_exp] at hsq_le
      have hle0 : s * (2 * ⟪v, y - p⟫ - s * ‖y - p‖ ^ 2) ≤ 0 := by linarith
      have hpos2 : 0 < s * (2 * ⟪v, y - p⟫ - s * ‖y - p‖ ^ 2) := mul_pos hs_pos (by linarith)
      linarith
    set u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hu_sep : ∀ y ∈ Ωseq n, ⟪u, y⟫ ≤ ⟪u, z⟫ := by
      intro y hy
      have h1 : ⟪v, y⟫ ≤ ⟪v, z⟫ := by
        have hv2 : ⟪v, z - p⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
        rw [inner_sub_right] at hv2
        linarith [hv_sep y hy, sq_pos_of_pos hv_pos]
      dsimp [u]
      rw [real_inner_smul_left, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hv_pos.le)
    set q : EuclideanSpace ℝ (Fin 2) := z + ρ • u
    have hball_sub : ball q ρ ⊆ symmDiff (Ωseq n) Ω := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      have hw_Ω : w ∈ Ω := by
        refine interior_subset (hball_Ω ?_)
        rw [mem_ball, dist_eq_norm]
        have hzx₀ : ‖z - x₀‖ ≤ r₀ / 2 := dist_eq_norm z x₀ ▸ mem_closedBall.mp hz
        have htri : ‖w - x₀‖ ≤ ‖w - q‖ + ‖ρ • u‖ + ‖z - x₀‖ := by
          calc ‖w - x₀‖ = ‖(w - q) + ρ • u + (z - x₀)‖ := by dsimp [q]; abel_nf
            _ ≤ ‖(w - q) + ρ • u‖ + ‖z - x₀‖ := norm_add_le _ _
            _ ≤ ‖w - q‖ + ‖ρ • u‖ + ‖z - x₀‖ := by gcongr; exact norm_add_le _ _
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, hu_norm, mul_one] at htri
        dsimp [ρ] at hw htri
        linarith
      have hw_not_n : w ∉ Ωseq n := by
        intro hw_n
        have hle := hu_sep w hw_n
        have hgt : 0 < ⟪u, w - z⟫ := by
          have hwz : w - z = ρ • u + (w - q) := by dsimp [q]; abel
          have hcs : -‖w - q‖ ≤ ⟪u, w - q⟫ := by
            have := abs_real_inner_le_norm u (w - q)
            rw [hu_norm, one_mul] at this
            linarith [(abs_le.mp this).1]
          rw [hwz, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
          linarith
        rw [inner_sub_right] at hgt
        linarith
      exact Or.inr ⟨hw_Ω, hw_not_n⟩
    have hv_le : v₀ ≤ volume.real (symmDiff (Ωseq n) Ω) := by
      rw [← hvol_ball q]
      exact measureReal_mono hball_sub hfin_symm
    linarith
  intro y hy
  rw [mem_closedBall_zero_iff]
  by_contra hy_gt
  push Not at hy_gt
  have hyx₀ : 2 * M + r₀ < ‖y - x₀‖ := by
    have htri : ‖y‖ ≤ ‖x₀‖ + ‖y - x₀‖ := by
      calc ‖y‖ = ‖x₀ + (y - x₀)‖ := by abel_nf
        _ ≤ ‖x₀‖ + ‖y - x₀‖ := norm_add_le _ _
    dsimp [R] at hy_gt
    linarith
  set m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y
  have hball_m_sub : ball m ρ ⊆ symmDiff (Ωseq n) Ω := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hw_n : w ∈ Ωseq n := by
      let p : EuclideanSpace ℝ (Fin 2) := x₀ + (2 : ℝ) • (w - m)
      have hp_ball : p ∈ closedBall x₀ (r₀ / 2) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg zero_le_two]
        dsimp [ρ] at hw
        linarith
      have hw_eq : w = (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • y := by dsimp [p, m]; module
      rw [hw_eq]
      exact hconv_n (hinner_n hp_ball) hy (by norm_num) (by norm_num) (by norm_num)
    have hw_not_Ω : w ∉ Ω := by
      intro hw_Ω
      have hwx₀_le : ‖w - x₀‖ ≤ M := dist_eq_norm w x₀ ▸ mem_closedBall.mp (hΩ_M hw_Ω)
      have hmx₀ : ‖m - x₀‖ = (1 / 2 : ℝ) * ‖y - x₀‖ := by
        have hsub : m - x₀ = (1 / 2 : ℝ) • (y - x₀) := by dsimp [m]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have htri : ‖m - x₀‖ ≤ ‖w - m‖ + ‖w - x₀‖ := by
        calc ‖m - x₀‖ = ‖(m - w) + (w - x₀)‖ := by abel_nf
          _ ≤ ‖m - w‖ + ‖w - x₀‖ := norm_add_le _ _
          _ = ‖w - m‖ + ‖w - x₀‖ := by rw [norm_sub_rev]
      dsimp [ρ] at hw
      linarith
    exact Or.inl ⟨hw_n, hw_not_Ω⟩
  have hv_le : v₀ ≤ volume.real (symmDiff (Ωseq n) Ω) := by
    rw [← hvol_ball m]
    exact measureReal_mono hball_m_sub hfin_symm
  linarith

/-- For any sequence `Ωseq` in `planarAdmissibleSet` and any limit `Ω ∈ planarAdmissibleSet`,
convergence in `Metric.hausdorffDist` to `Ω` is equivalent to convergence in `symmDiffDist` to
`Ω`. -/
theorem tendsto_hausdorffDist_iff_tendsto_symmDiffDist
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : ∀ n, Ωseq n ∈ planarAdmissibleSet)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet) :
    Filter.Tendsto (fun n ↦ Metric.hausdorffDist (Ωseq n) Ω) Filter.atTop (𝓝 0) ↔
      Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0) := by
  have hΩ_body : IsConvexBody Ω := isConvexBody_of_mem_planarAdmissibleSet hΩ
  constructor
  · intro hhd
    simp_rw [symmDiffDist_eq_volume_real]
    exact (tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hΩ_body
      (Eventually.of_forall fun n ↦ ⟨convex_of_mem_planarAdmissibleSet (hseq n),
        isCompact_of_mem_planarAdmissibleSet (hseq n),
        nonempty_of_mem_planarAdmissibleSet (hseq n)⟩) hhd).2
  · intro hd
    obtain ⟨R, _, hR⟩ := eventually_subset_closedBall_of_tendsto_symmDiffDist hseq hΩ hd
    refine (tendsto_hausdorffDist_iff_tendsto_volume_real_symmDiff (R := R) hΩ_body ?_).mpr ?_
    · filter_upwards [hR] with n hn
      exact ⟨convex_of_mem_planarAdmissibleSet (hseq n),
        isCompact_of_mem_planarAdmissibleSet (hseq n),
        nonempty_of_mem_planarAdmissibleSet (hseq n), hn⟩
    · simpa only [symmDiffDist_eq_volume_real] using hd

/-- **Continuity of planar area under `symmDiffDist` convergence**: if
`Ωseq n ∈ planarAdmissibleSet` converges in `symmDiffDist` to `Ω ∈ planarAdmissibleSet`, then
`(μHE[2] (Ωseq n)).toReal` converges to `(μHE[2] Ω).toReal`. -/
theorem tendsto_area_of_tendsto_symmDiffDist
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : ∀ n, Ωseq n ∈ planarAdmissibleSet)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet)
    (hd : Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ (μHE[2] (Ωseq n)).toReal) Filter.atTop (𝓝 (μHE[2] Ω).toReal) := by
  simp_rw [euclideanHausdorffMeasure_two_eq_volume, ← measureReal_def]
  refine tendsto_volume_real_of_tendsto_volume_real_symmDiff
    (measurableSet_of_mem_planarAdmissibleSet hΩ)
    (by rw [← euclideanHausdorffMeasure_two_eq_volume]
        exact area_ne_top_of_mem_planarAdmissibleSet hΩ)
    (Eventually.of_forall fun n ↦ ⟨measurableSet_of_mem_planarAdmissibleSet (hseq n),
      by rw [← euclideanHausdorffMeasure_two_eq_volume]
         exact area_ne_top_of_mem_planarAdmissibleSet (hseq n)⟩) ?_
  simpa only [symmDiffDist_eq_volume_real] using hd

/-- **Lower semicontinuity of boundary perimeter in `ℝ≥0∞` under `symmDiffDist` convergence**: if
`Ωseq n ∈ planarAdmissibleSet` converges in `symmDiffDist` to `Ω ∈ planarAdmissibleSet`, then
`μHE[1] (frontier Ω) ≤ Filter.liminf (fun n ↦ μHE[1] (frontier (Ωseq n))) Filter.atTop`. -/
theorem perimeter_le_liminf_of_tendsto_symmDiffDist
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : ∀ n, Ωseq n ∈ planarAdmissibleSet)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet)
    (hd : Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0)) :
    μHE[1] (frontier Ω) ≤ Filter.liminf (fun n ↦ μHE[1] (frontier (Ωseq n))) Filter.atTop := by
  obtain ⟨R, _, hR⟩ := eventually_subset_closedBall_of_tendsto_symmDiffDist hseq hΩ hd
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace_fin]
  rw [← hfin]
  refine euclideanHausdorffMeasure_frontier_le_liminf_of_tendsto_volume_real_symmDiff (R := R)
    (isConvexBody_of_mem_planarAdmissibleSet hΩ) ?_ ?_
  · filter_upwards [hR] with n hn
    exact ⟨convex_of_mem_planarAdmissibleSet (hseq n),
      isCompact_of_mem_planarAdmissibleSet (hseq n),
      nonempty_of_mem_planarAdmissibleSet (hseq n), hn⟩
  · simpa only [symmDiffDist_eq_volume_real] using hd

private lemma eventually_perimeter_le_of_tendsto_symmDiffDist
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : ∀ n, Ωseq n ∈ planarAdmissibleSet)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet)
    (hd : Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0)) :
    ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∀ᶠ n in Filter.atTop, μHE[1] (frontier (Ωseq n)) ≤ b := by
  obtain ⟨R, hR_pos, hR⟩ := eventually_subset_closedBall_of_tendsto_symmDiffDist hseq hΩ hd
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
    rw [finrank_euclideanSpace_fin]
  refine ⟨μHE[1] (frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)),
    (perimeter_lt_top_of_mem_planarAdmissibleSet
      (closedBall_mem_planarAdmissibleSet 0 hR_pos)).ne, ?_⟩
  filter_upwards [hR] with n hn
  rw [← hfin]
  exact (convex_of_mem_planarAdmissibleSet
    (hseq n)).euclideanHausdorffMeasure_frontier_le_of_subset
    (convex_closedBall 0 R) (nonempty_interior_of_mem_planarAdmissibleSet (hseq n))
    isBounded_closedBall hn

/-- **Lower semicontinuity of real boundary perimeter under `symmDiffDist` convergence** (with
explicit `Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder` guards ensuring `Filter.liminf` is
well-behaved in `ℝ`). -/
theorem toReal_perimeter_le_liminf_of_tendsto_symmDiffDist
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : ∀ n, Ωseq n ∈ planarAdmissibleSet)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet)
    (hd : Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0)) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ (μHE[1] (frontier (Ωseq n))).toReal) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ (μHE[1] (frontier (Ωseq n))).toReal) ∧
      (μHE[1] (frontier Ω)).toReal ≤
        Filter.liminf (fun n ↦ (μHE[1] (frontier (Ωseq n))).toReal) Filter.atTop := by
  obtain ⟨b, hb_ne_top, hev_le_b⟩ := eventually_perimeter_le_of_tendsto_symmDiffDist hseq hΩ hd
  have hev_real_le : ∀ᶠ n in atTop, (μHE[1] (frontier (Ωseq n))).toReal ≤ b.toReal :=
    hev_le_b.mono fun _ hn ↦ ENNReal.toReal_mono hb_ne_top hn
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (μHE[1] (frontier (Ωseq n))).toReal) :=
    isBoundedUnder_of ⟨0, fun _ ↦ ENNReal.toReal_nonneg⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ (μHE[1] (frontier (Ωseq n))).toReal) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨b.toReal, by simpa only [eventually_map] using hev_real_le⟩
  have hliminf_enn := perimeter_le_liminf_of_tendsto_symmDiffDist hseq hΩ hd
  have hliminf_le_b : liminf (fun n ↦ μHE[1] (frontier (Ωseq n))) atTop ≤ b := by
    refine liminf_le_of_le ⟨0, by simp⟩ fun y hy ↦ ?_
    obtain ⟨n, hn⟩ := (hy.and hev_le_b).exists
    exact hn.1.trans hn.2
  refine ⟨hbdd, hcobdd, ?_⟩
  rw [ENNReal.liminf_toReal_eq hb_ne_top hev_le_b]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hb_ne_top hliminf_le_b) hliminf_enn

/-- **Lower semicontinuity of `perimeterAreaRatio` under `symmDiffDist` convergence** (with explicit
`Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder` guards). -/
theorem perimeterAreaRatio_le_liminf_of_tendsto_symmDiffDist
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : ∀ n, Ωseq n ∈ planarAdmissibleSet)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet)
    (hd : Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0)) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ perimeterAreaRatio (Ωseq n)) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ perimeterAreaRatio (Ωseq n)) ∧
      perimeterAreaRatio Ω ≤ Filter.liminf (fun n ↦ perimeterAreaRatio (Ωseq n)) Filter.atTop := by
  have harea := tendsto_area_of_tendsto_symmDiffDist hseq hΩ hd
  obtain ⟨hper_bdd, _, hper_liminf⟩ :=
    toReal_perimeter_le_liminf_of_tendsto_symmDiffDist hseq hΩ hd
  obtain ⟨b, hb_ne_top, hev_le_b⟩ := eventually_perimeter_le_of_tendsto_symmDiffDist hseq hΩ hd
  set M_per : ℝ := b.toReal
  have hev_per_le : ∀ᶠ n in atTop, (μHE[1] (frontier (Ωseq n))).toReal ≤ M_per :=
    hev_le_b.mono fun _ hn ↦ ENNReal.toReal_mono hb_ne_top hn
  have hA_pos : 0 < (μHE[2] Ω).toReal := area_pos_of_mem_planarAdmissibleSet hΩ
  have hP_pos : 0 < (μHE[1] (frontier Ω)).toReal := perimeter_pos_of_mem_planarAdmissibleSet hΩ
  set a : ℝ := ((μHE[2] Ω).toReal)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr hA_pos
  let u : ℕ → ℝ := fun n ↦ ((μHE[2] (Ωseq n)).toReal)⁻¹
  let v : ℕ → ℝ := fun n ↦ (μHE[1] (frontier (Ωseq n))).toReal
  have hu_tend : Tendsto u atTop (𝓝 a) := harea.inv₀ hA_pos.ne'
  have hev_rat_le : ∀ᶠ n in atTop, perimeterAreaRatio (Ωseq n) ≤ (a + 1) * M_per := by
    filter_upwards [hu_tend.eventually (gt_mem_nhds (lt_add_one a)), hev_per_le] with n hun hvn
    rw [perimeterAreaRatio_def, div_eq_inv_mul]
    exact mul_le_mul hun.le hvn ENNReal.toReal_nonneg (by positivity)
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ perimeterAreaRatio (Ωseq n)) :=
    isBoundedUnder_of ⟨0, fun n ↦ perimeterAreaRatio_nonneg (Ωseq n)⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ perimeterAreaRatio (Ωseq n)) :=
    IsBoundedUnder.isCoboundedUnder_ge
      ⟨(a + 1) * M_per, by simpa only [eventually_map] using hev_rat_le⟩
  refine ⟨hbdd, hcobdd, ?_⟩
  rw [perimeterAreaRatio_def, div_eq_inv_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  set δ₁ : ℝ := min (a / 2) (ε / (2 * P))
  set δ₂ : ℝ := min (P / 2) (ε / (2 * a))
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos ha_pos) (div_pos hε (by positivity))
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hP_pos) (div_pos hε (by positivity))
  have ha_sub : 0 < a - δ₁ := by linarith [min_le_left (a / 2) (ε / (2 * P))]
  have hP_sub : 0 < P - δ₂ := by linarith [min_le_left (P / 2) (ε / (2 * a))]
  have hev_u : ∀ᶠ n in atTop, a - δ₁ < u n :=
    hu_tend.eventually (lt_mem_nhds (sub_lt_self a hδ₁_pos))
  have hev_v : ∀ᶠ n in atTop, P - δ₂ < v n :=
    eventually_lt_of_lt_liminf ((sub_lt_self P hδ₂_pos).trans_le hper_liminf) hper_bdd
  have hprod_ge : a * P - ε ≤ (a - δ₁) * (P - δ₂) := by
    have h1 : δ₁ * P ≤ ε / 2 := by
      calc δ₁ * P ≤ (ε / (2 * P)) * P := mul_le_mul_of_nonneg_right (min_le_right _ _) hP_pos.le
        _ = ε / 2 := by have := hP_pos.ne'; field_simp
    have h2 : a * δ₂ ≤ ε / 2 := by
      calc a * δ₂ ≤ a * (ε / (2 * a)) := mul_le_mul_of_nonneg_left (min_le_right _ _) ha_pos.le
        _ = ε / 2 := by have := ha_pos.ne'; field_simp
    nlinarith [mul_nonneg hδ₁_pos.le hδ₂_pos.le]
  have hle_liminf : a * P - ε ≤ liminf (fun n ↦ perimeterAreaRatio (Ωseq n)) atTop := by
    refine le_liminf_of_le hcobdd ?_
    filter_upwards [hev_u, hev_v] with n hun hvn
    rw [perimeterAreaRatio_def, div_eq_inv_mul]
    exact hprod_ge.trans (mul_le_mul hun.le hvn.le hP_sub.le (ha_sub.trans hun).le)
  linarith

/-- **Continuity of `averageDistTerm p` under `symmDiffDist` convergence**: for every `0 ≤ p`, if
`Ωseq n ∈ planarAdmissibleSet` converges in `symmDiffDist` to `Ω ∈ planarAdmissibleSet`, then
`averageDistTerm p (Ωseq n)` converges to `averageDistTerm p Ω`. -/
theorem tendsto_averageDistTerm_of_tendsto_symmDiffDist {p : ℝ} (hp : 0 ≤ p)
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : ∀ n, Ωseq n ∈ planarAdmissibleSet)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet)
    (hd : Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ averageDistTerm p (Ωseq n)) Filter.atTop
      (𝓝 (averageDistTerm p Ω)) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · have h0 : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), averageDistTerm 0 S = (μHE[2] S).toReal := by
      intro S
      rw [averageDistTerm_def, euclideanHausdorffMeasure_two_eq_volume]; simp [measureReal_def]
    simp_rw [h0]
    exact tendsto_area_of_tendsto_symmDiffDist hseq hΩ hd
  · obtain ⟨R, _, hR⟩ := eventually_subset_closedBall_of_tendsto_symmDiffDist hseq hΩ hd
    simp_rw [averageDistTerm_def]
    refine tendsto_setIntegral_infDist_frontier_rpow_of_tendsto_volume_real_symmDiff (R := R)
      (isConvexBody_of_mem_planarAdmissibleSet hΩ) hp_pos ?_ ?_
    · filter_upwards [hR] with n hn
      exact ⟨convex_of_mem_planarAdmissibleSet (hseq n),
        isCompact_of_mem_planarAdmissibleSet (hseq n),
        nonempty_of_mem_planarAdmissibleSet (hseq n), hn⟩
    · simpa only [symmDiffDist_eq_volume_real] using hd

/-- **Lower semicontinuity of `penalizedAvgDistEnergy p lam` under `symmDiffDist` convergence**: for
`0 ≤ p` and `0 ≤ lam`, if `Ωseq n ∈ planarAdmissibleSet` converges in `symmDiffDist` to
`Ω ∈ planarAdmissibleSet`, then `penalizedAvgDistEnergy p lam` is lower semicontinuous along `Ωseq`
with explicit `Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder` guards. -/
theorem penalizedAvgDistEnergy_le_liminf_of_tendsto_symmDiffDist {p lam : ℝ}
    (hp : 0 ≤ p) (hlam : 0 ≤ lam)
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : ∀ n, Ωseq n ∈ planarAdmissibleSet)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet)
    (hd : Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0)) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ penalizedAvgDistEnergy p lam (Ωseq n)) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun n ↦ penalizedAvgDistEnergy p lam (Ωseq n)) ∧
      penalizedAvgDistEnergy p lam Ω ≤
        Filter.liminf (fun n ↦ penalizedAvgDistEnergy p lam (Ωseq n)) Filter.atTop := by
  have havg := tendsto_averageDistTerm_of_tendsto_symmDiffDist hp hseq hΩ hd
  have harea := tendsto_area_of_tendsto_symmDiffDist hseq hΩ hd
  obtain ⟨hrat_bdd, _, hrat_liminf⟩ :=
    perimeterAreaRatio_le_liminf_of_tendsto_symmDiffDist hseq hΩ hd
  obtain ⟨b, hb_ne_top, hev_le_b⟩ := eventually_perimeter_le_of_tendsto_symmDiffDist hseq hΩ hd
  set M_per : ℝ := b.toReal
  have hev_per_le : ∀ᶠ n in atTop, (μHE[1] (frontier (Ωseq n))).toReal ≤ M_per :=
    hev_le_b.mono fun _ hn ↦ ENNReal.toReal_mono hb_ne_top hn
  have hA_pos : 0 < (μHE[2] Ω).toReal := area_pos_of_mem_planarAdmissibleSet hΩ
  have hu_tend : Tendsto (fun n ↦ ((μHE[2] (Ωseq n)).toReal)⁻¹) atTop
      (𝓝 (((μHE[2] Ω).toReal)⁻¹)) := harea.inv₀ hA_pos.ne'
  set M_E : ℝ := averageDistTerm p Ω + 1 + lam * ((((μHE[2] Ω).toReal)⁻¹ + 1) * M_per)
  have hev_E_le : ∀ᶠ n in atTop, penalizedAvgDistEnergy p lam (Ωseq n) ≤ M_E := by
    filter_upwards [havg.eventually (gt_mem_nhds (lt_add_one (averageDistTerm p Ω))),
      hu_tend.eventually (gt_mem_nhds (lt_add_one (((μHE[2] Ω).toReal)⁻¹))),
      hev_per_le] with n havg_n hu_n hper_n
    rw [penalizedAvgDistEnergy_def, perimeterAreaRatio_def, div_eq_inv_mul]
    have hrat_n : ((μHE[2] (Ωseq n)).toReal)⁻¹ * (μHE[1] (frontier (Ωseq n))).toReal ≤
        (((μHE[2] Ω).toReal)⁻¹ + 1) * M_per :=
      mul_le_mul hu_n.le hper_n ENNReal.toReal_nonneg (by positivity)
    dsimp [M_E]
    linarith [mul_le_mul_of_nonneg_left hrat_n hlam]
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ penalizedAvgDistEnergy p lam (Ωseq n)) :=
    isBoundedUnder_of ⟨0, fun n ↦ penalizedAvgDistEnergy_nonneg hlam p (Ωseq n)⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ penalizedAvgDistEnergy p lam (Ωseq n)) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨M_E, by simpa only [eventually_map] using hev_E_le⟩
  refine ⟨hbdd, hcobdd, ?_⟩
  rw [penalizedAvgDistEnergy_def]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hle_liminf : averageDistTerm p Ω - ε ≤
        liminf (fun n ↦ penalizedAvgDistEnergy p 0 (Ωseq n)) atTop := by
      refine le_liminf_of_le hcobdd ?_
      filter_upwards [havg.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn
      rw [penalizedAvgDistEnergy_def, zero_mul, add_zero]
      exact hn.le
    linarith
  · have hev1 : ∀ᶠ n in atTop, averageDistTerm p Ω - ε / 2 < averageDistTerm p (Ωseq n) :=
      havg.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))
    have hδ_pos : 0 < ε / (2 * lam) := div_pos hε (by positivity)
    have hev2 : ∀ᶠ n in atTop, perimeterAreaRatio Ω - ε / (2 * lam) < perimeterAreaRatio (Ωseq n) :=
      eventually_lt_of_lt_liminf
        ((sub_lt_self (perimeterAreaRatio Ω) hδ_pos).trans_le hrat_liminf) hrat_bdd
    have hle_liminf : averageDistTerm p Ω + lam * perimeterAreaRatio Ω - ε ≤
        liminf (fun n ↦ penalizedAvgDistEnergy p lam (Ωseq n)) atTop := by
      refine le_liminf_of_le hcobdd ?_
      filter_upwards [hev1, hev2] with n hn1 hn2
      rw [penalizedAvgDistEnergy_def]
      have hmul : lam * (perimeterAreaRatio Ω - ε / (2 * lam)) <
          lam * perimeterAreaRatio (Ωseq n) := mul_lt_mul_of_pos_left hn2 hlam_pos
      have hexp : lam * (perimeterAreaRatio Ω - ε / (2 * lam)) =
          lam * perimeterAreaRatio Ω - ε / 2 := by
        have := hlam_pos.ne'; field_simp
      linarith
    linarith

/-- **Combined convergence, lower semicontinuity, and minimality for minimizing sequences**: for
`0 ≤ p`, `0 < lam`, and any minimizing sequence `Ωseq` of `penalizedAvgDistEnergy p lam` converging
in `symmDiffDist` to `Ω ∈ planarAdmissibleSet`, planar area and `averageDistTerm p` converge to
those of `Ω`, boundary perimeter and `perimeterAreaRatio` are lower semicontinuous (with explicit
`Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder` guards), and `Ω` is an energy minimizer
satisfying the uniform area and perimeter bounds `areaLowerBoundConst p lam` and
`perimeterUpperBoundConst p lam`. -/
theorem tendsto_area_and_perimeter_liminf_and_averageDistTerm_of_isMinimizingSeq {p lam : ℝ}
    (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ωseq : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hseq : IsMinimizingSeq p lam Ωseq)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet)
    (hd : Filter.Tendsto (fun n ↦ symmDiffDist (Ωseq n) Ω) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ (μHE[2] (Ωseq n)).toReal) Filter.atTop (𝓝 (μHE[2] Ω).toReal) ∧
      μHE[1] (frontier Ω) ≤ Filter.liminf (fun n ↦ μHE[1] (frontier (Ωseq n))) Filter.atTop ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun n ↦ (μHE[1] (frontier (Ωseq n))).toReal) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun n ↦ (μHE[1] (frontier (Ωseq n))).toReal) ∧
      (μHE[1] (frontier Ω)).toReal ≤
        Filter.liminf (fun n ↦ (μHE[1] (frontier (Ωseq n))).toReal) Filter.atTop ∧
      Filter.Tendsto (fun n ↦ averageDistTerm p (Ωseq n)) Filter.atTop
        (𝓝 (averageDistTerm p Ω)) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n ↦ perimeterAreaRatio (Ωseq n)) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ perimeterAreaRatio (Ωseq n)) ∧
      perimeterAreaRatio Ω ≤
        Filter.liminf (fun n ↦ perimeterAreaRatio (Ωseq n)) Filter.atTop ∧
      IsEnergyMinimizer p lam Ω ∧
      areaLowerBoundConst p lam ≤ (μHE[2] Ω).toReal ∧
      (μHE[1] (frontier Ω)).toReal ≤ perimeterUpperBoundConst p lam := by
  have hmem := hseq.mem_planarAdmissibleSet
  have harea := tendsto_area_of_tendsto_symmDiffDist hmem hΩ hd
  have hper_enn := perimeter_le_liminf_of_tendsto_symmDiffDist hmem hΩ hd
  obtain ⟨hper_bdd, hper_cobdd, hper_real⟩ :=
    toReal_perimeter_le_liminf_of_tendsto_symmDiffDist hmem hΩ hd
  have havg := tendsto_averageDistTerm_of_tendsto_symmDiffDist hp hmem hΩ hd
  obtain ⟨hrat_bdd, hrat_cobdd, hrat_real⟩ :=
    perimeterAreaRatio_le_liminf_of_tendsto_symmDiffDist hmem hΩ hd
  obtain ⟨_, _, hE_liminf⟩ :=
    penalizedAvgDistEnergy_le_liminf_of_tendsto_symmDiffDist hp hlam.le hmem hΩ hd
  rw [hseq.tendsto_energy.liminf_eq] at hE_liminf
  have hE_eq : penalizedAvgDistEnergy p lam Ω = minPenalizedAvgDistEnergy p lam :=
    le_antisymm hE_liminf (minPenalizedAvgDistEnergy_le_of_mem hp hlam.le hΩ)
  have hmin : IsEnergyMinimizer p lam Ω :=
    (isEnergyMinimizer_iff_energy_eq_min hp hlam.le).mpr ⟨hΩ, hE_eq⟩
  exact ⟨harea, hper_enn, hper_bdd, hper_cobdd, hper_real, havg, hrat_bdd, hrat_cobdd, hrat_real,
    hmin, area_ge_of_isEnergyMinimizer hp hlam hmin,
    perimeter_le_of_isEnergyMinimizer hp hlam hmin⟩

end SymmDiffSemicontinuity

/-! ### 3. Existence of Energy Minimizers -/

/-- **Existence of energy minimizers**: for all `0 ≤ p` and `0 < lam`, the
penalized average-distance energy `penalizedAvgDistEnergy p lam` admits a minimizer `Ω` in
`planarAdmissibleSet` satisfying `areaLowerBoundConst p lam ≤ (μHE[2] Ω).toReal` and
`(μHE[1] (frontier Ω)).toReal ≤ perimeterUpperBoundConst p lam`. -/
theorem exists_isEnergyMinimizer {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam) :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 2)),
      IsEnergyMinimizer p lam Ω ∧
        areaLowerBoundConst p lam ≤ (μHE[2] Ω).toReal ∧
        (μHE[1] (frontier Ω)).toReal ≤ perimeterUpperBoundConst p lam := by
  obtain ⟨Ωseq, hseq⟩ := exists_isMinimizingSeq hp hlam.le
  obtain ⟨φ, x, Ω, hφ, hΩ, hd, -⟩ :=
    exists_subseq_vadd_tendsto_symmDiffDist_of_isMinimizingSeq hp hlam hseq
  have hseq' : IsMinimizingSeq p lam (fun k ↦ x k +ᵥ Ωseq (φ k)) := hseq.vadd_subseq hφ x
  obtain ⟨-, -, -, -, -, -, -, -, -, hmin, hA, hP⟩ :=
    tendsto_area_and_perimeter_liminf_and_averageDistTerm_of_isMinimizingSeq hp hlam hseq' hΩ hd
  exact ⟨Ω, hmin, hA, hP⟩

end Papers.arxiv_2201_10100
