module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shusen Ding, Dylan Helliwell, Gavin Pandya,
   Arya Yae, "Further Study on Domains and Quasihyperbolic Distances", arXiv:2207.08039v1,
   https://arxiv.org/abs/2207.08039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08039.UnitCubeWhitney

/-!
# Section 4 Measure-Zero Base Piece Erratum Witness

Concrete counterexample witness showing that the layer-sum integral bound in Section 4
(, `domains.tex`, `arXiv:2207.08039v1`) requires $0 < \mathrm{volume}(S_0)$ (or
uniqueness of $S_0$ at $z_0$), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.exists_counterexample_kestlemma_of_measure_zero`: inserting the
  singleton `{unitCubeCenter 2}` into `unitCubeSubdivision 2` yields a generalized Whitney
  subdivision of `unitCube 2` with distance factor $2\sqrt{2}$ for which every layer has measure
  $0$ while the quasihyperbolic integral is strictly positive.

## Formalization Notes

* In Section 4 (, `domains.tex`, `arXiv:2207.08039v1`), the valid-subdivision
  chain condition only requires connecting points using *some* subdivision piece containing $z_0$,
  so a measure-zero piece $S_0$ inside another element produces empty positive-index layers.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_08039

/-- Adding a singleton base piece `{unitCubeCenter 2}` to `unitCubeSubdivision 2` yields a
generalized Whitney subdivision of `unitCube 2` with distance factor `2 * √2` in which every
layer `SubdivisionLayer 𝒮 {unitCubeCenter 2} j` has Lebesgue measure `0`, so the integral bound of
the layer-sum estimate fails unless `0 < volume S₀` (or uniqueness of `S₀` at `z₀`) is assumed. -/
theorem exists_counterexample_kestlemma_of_measure_zero :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (𝒮 : Set (Set (EuclideanSpace ℝ (Fin 2)))) (M : ℝ)
      (S₀ : Set (EuclideanSpace ℝ (Fin 2))) (z₀ : EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ IsConnected Ω ∧ Ωᶜ.Nonempty ∧ Bornology.IsBounded Ω ∧
      IsGeneralizedWhitneySubdivision Ω 𝒮 M ∧ S₀ ∈ 𝒮 ∧ z₀ ∈ S₀ ∧
      ENNReal.ofReal ((2 * M) ^ (1 : ℝ)) *
        ∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) ^ (1 : ℝ)) * volume (SubdivisionLayer 𝒮 S₀ j) <
        ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ (1 : ℝ) ∂volume := by
  let Ω := unitCube 2
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := {unitCubeCenter 2}
  let 𝒮 : Set (Set (EuclideanSpace ℝ (Fin 2))) := insert S₀ (unitCubeSubdivision 2)
  let M : ℝ := 2 * √2
  let z₀ : EuclideanSpace ℝ (Fin 2) := unitCubeCenter 2
  have hbase := isGeneralizedWhitneySubdivision_unitCube (n := 2) (by omega)
  have hS₀_cl : IsClosed S₀ := isClosed_singleton
  have hS₀_sub : S₀ ⊆ Ω := by
    rintro x rfl
    exact unitCubeCenter_mem 2
  have hS₀_zero : (volume : Measure (EuclideanSpace ℝ (Fin 2))) S₀ = 0 := by
    simp [S₀]
  have hS₀_fr : frontier S₀ = S₀ := by
    rw [hS₀_cl.frontier_eq]
    have hint : interior S₀ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      let y : EuclideanSpace ℝ (Fin 2) := x + WithLp.toLp 2 (fun _ ↦ r / 4)
      have hy_dist : dist y x < r := by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin 2, dist (y i) (x i) ^ 2 = 2 * (r / 4) ^ 2 := by
          simp only [y, PiLp.add_apply, Real.dist_eq, add_sub_cancel_left, Fin.sum_univ_two,
            abs_of_pos (div_pos hr (by norm_num : (0 : ℝ) < 4))]
          ring
        rw [hsum]
        have hr_nn : 0 ≤ r := hr.le
        have hlt : 2 * (r / 4) ^ 2 < r ^ 2 := by nlinarith
        calc √(2 * (r / 4) ^ 2) < √(r ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
          _ = r := Real.sqrt_sq hr_nn
      have hy_mem : y ∈ S₀ := interior_subset (hball hy_dist)
      have hy_eq : y = x := by
        have hx_eq : x = z₀ := hx |> interior_subset
        have hy_eq' : y = z₀ := hy_mem
        exact hy_eq'.trans hx_eq.symm
      have hdiff : WithLp.toLp 2 (fun _ : Fin 2 ↦ r / 4) = 0 := by
        have := congrArg (fun u ↦ u - x) hy_eq
        simpa [y] using this
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hdiff
      simp at h0
      linarith
    simp [hint]
  have hno_front : ∀ T ∈ unitCubeSubdivision 2, (frontier S₀ ∩ frontier T).Nonempty → False := by
    intro T hT ⟨x, hxS, hxT⟩
    have hxz : x = z₀ := by
      rw [hS₀_fr] at hxS
      exact hxS
    subst hxz
    obtain ⟨j, κ, hsh, rfl⟩ := hT
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [unitCubeCell_zero_eq] at hxT
      have hz₀_int : z₀ ∈ interior (unitCubeCenterBox 2) := by
        refine mem_interior.mpr ⟨ball z₀ (1 / 8), fun y hy i ↦ ?_, isOpen_ball,
          mem_ball_self (by norm_num)⟩
        rw [mem_ball] at hy
        have hcoord : |y i - z₀ i| ≤ dist y z₀ := by
          have hsq : (y i - z₀ i) ^ 2 ≤ ∑ k : Fin 2, dist (y k) (z₀ k) ^ 2 := by
            simpa only [Real.dist_eq, sq_abs] using
              Finset.single_le_sum (fun k _ ↦ sq_nonneg (dist (y k) (z₀ k))) (Finset.mem_univ i)
          rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (abs_nonneg (y i - z₀ i)), sq_abs]
          exact Real.sqrt_le_sqrt hsq
        have hlt : |y i - z₀ i| < 1 / 8 := hcoord.trans_lt hy
        rw [abs_lt] at hlt
        have hzi : z₀ i = 1 / 2 := unitCubeCenter_apply 2 i
        change 1 / 4 ≤ y i ∧ y i ≤ 3 / 4
        constructor <;> linarith
      rw [unitCubeCenterBox_def, (isClosed_closedBox _ _).frontier_eq] at hxT
      exact hxT.2 hz₀_int
    · have hz₀_T : z₀ ∈ unitCubeCell j κ := by
        rw [unitCubeCell_def] at hxT ⊢
        exact (isClosed_isoBox _ _).frontier_subset hxT
      rcases eq_or_ne j 1 with rfl | hj1
      · rcases hsh with h0 | ⟨i₀, hi₀ | hi₀⟩
        · exact absurd h0 hj0
        · have h0 := (mem_unitCubeCell.mp hz₀_T i₀).2
          have htop : triadicCoord 1 (κ i₀).1 + triadicSide 1 = triadicOffset 0 := by
            rw [hi₀, triadicCoord_def]
            simp only [Nat.cast_zero, zero_mul, add_zero]
            exact triadicOffset_succ_add_side 0
          have hval : z₀ i₀ = 1 / 2 := unitCubeCenter_apply 2 i₀
          norm_num [triadicOffset_def] at h0 htop
          linarith
        · have h0 := (mem_unitCubeCell.mp hz₀_T i₀).1
          have he_pos : 1 ≤ triadicEdgeCount 1 := triadicEdgeCount_pos 1
          have hbot : triadicCoord 1 (κ i₀).1 = 1 - triadicOffset 0 := by
            have h1 : triadicCoord 1 (κ i₀).1 + triadicSide 1 =
                triadicCoord 1 (triadicEdgeCount 1) := by
              rw [hi₀, triadicCoord_def, triadicCoord_def, Nat.cast_sub he_pos, Nat.cast_one]
              ring
            rw [triadicCoord_last] at h1
            linarith [triadicOffset_succ_add_side 0]
          have hval : z₀ i₀ = 1 / 2 := unitCubeCenter_apply 2 i₀
          norm_num [triadicOffset_def] at h0 hbot
          linarith
      · let κ₀ : Fin 2 → Fin (triadicEdgeCount 0) := fun _ ↦ ⟨0, triadicEdgeCount_pos 0⟩
        have hdisj := unitCubeCell_disjoint_of_add_two_le (j := 0) (m := j) (by omega)
          (κ₁ := κ₀) hsh
        have hz₀_0 : z₀ ∈ unitCubeCell 0 κ₀ := by
          rw [unitCubeCell_zero_eq]; exact unitCubeCenter_mem_unitCubeCenterBox 2
        exact (Set.disjoint_left.mp hdisj) hz₀_0 hz₀_T
  have hS₀_only : ∀ (j : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))),
      HasSubdivisionChain 𝒮 S₀ S j → S = S₀ := by
    intro j
    induction j with
    | zero =>
      intro S ⟨C, _, h0, hlast, _⟩
      exact hlast.symm.trans (by simpa using h0)
    | succ j ih =>
      intro S ⟨C, hmem, h0, hlast, hstep⟩
      have hprev : C (Fin.last j).castSucc = S₀ := ih (C (Fin.last j).castSucc)
        ⟨fun i ↦ C i.castSucc, fun i ↦ hmem i.castSucc, by simpa using h0, rfl,
          fun i ↦ hstep i.castSucc⟩
      have hfront : (frontier S₀ ∩ frontier (C (Fin.last (j + 1)))).Nonempty := by
        have hsucc : (Fin.last j : Fin (j + 1)).succ = Fin.last (j + 1) := Fin.succ_last j
        rw [← hprev, ← hsucc]
        exact hstep (Fin.last j)
      have hS_mem : C (Fin.last (j + 1)) ∈ 𝒮 := hmem (Fin.last (j + 1))
      rcases mem_insert_iff.mp hS_mem with hS_eq | hS_sub
      · exact hlast.symm.trans hS_eq
      · exact False.elim (hno_front _ hS_sub hfront)
  have hlayer_zero_vol : ∀ j : ℕ,
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (SubdivisionLayer 𝒮 S₀ j) = 0 := fun j ↦ by
    have hsub : SubdivisionLayer 𝒮 S₀ j ⊆ S₀ := by
      intro x hx
      rw [mem_subdivisionLayer_iff] at hx
      obtain ⟨S, _, ⟨hch, _⟩, hxS⟩ := hx
      exact (hS₀_only j S hch) ▸ hxS
    exact measure_mono_null hsub hS₀_zero
  have hvalid : IsValidSubdivision Ω 𝒮 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro S hS
      rcases mem_insert_iff.mp hS with rfl | hS_sub
      · exact ⟨hS₀_cl, hS₀_sub⟩
      · exact hbase.1.1 S hS_sub
    · intro S hS
      rcases mem_insert_iff.mp hS with rfl | hS_sub
      · exact ⟨z₀, mem_singleton z₀, starConvex_singleton z₀⟩
      · exact hbase.1.2.1 S hS_sub
    · intro S hS T hT hne
      rcases mem_insert_iff.mp hS with rfl | hS_sub
      · exact measure_mono_null inter_subset_left hS₀_zero
      · rcases mem_insert_iff.mp hT with rfl | hT_sub
        · exact measure_mono_null inter_subset_right hS₀_zero
        · exact hbase.1.2.2.1 S hS_sub T hT_sub hne
    · have hsUnion : ⋃₀ unitCubeSubdivision 2 ⊆ ⋃₀ 𝒮 :=
        sUnion_mono (subset_insert S₀ (unitCubeSubdivision 2))
      have hdiff : Ω \ ⋃₀ 𝒮 ⊆ Ω \ ⋃₀ unitCubeSubdivision 2 :=
        sdiff_subset_sdiff_right hsUnion
      exact measure_mono_null hdiff hbase.1.2.2.2.1
    · intro a ha b hb
      have ha_sub : a ∈ ⋃₀ unitCubeSubdivision 2 := by
        rcases mem_sUnion.mp ha with ⟨S, hS, haS⟩
        rcases mem_insert_iff.mp hS with rfl | hS_sub
        · have ha_eq : a = z₀ := haS
          rw [ha_eq]
          exact mem_sUnion_of_mem (unitCubeCenter_mem_unitCubeCenterBox 2)
            (unitCubeCenterBox_mem_unitCubeSubdivision 2)
        · exact mem_sUnion_of_mem haS hS_sub
      have hb_sub : b ∈ ⋃₀ unitCubeSubdivision 2 := by
        rcases mem_sUnion.mp hb with ⟨S, hS, hbS⟩
        rcases mem_insert_iff.mp hS with rfl | hS_sub
        · have hb_eq : b = z₀ := hbS
          rw [hb_eq]
          exact mem_sUnion_of_mem (unitCubeCenter_mem_unitCubeCenterBox 2)
            (unitCubeCenterBox_mem_unitCubeSubdivision 2)
        · exact mem_sUnion_of_mem hbS hS_sub
      obtain ⟨k, C, hC_mem, haC, hbC, hCstep⟩ := hbase.1.2.2.2.2 a ha_sub b hb_sub
      exact ⟨k, C, fun i ↦ subset_insert S₀ _ (hC_mem i), haC, hbC, hCstep⟩
  have hGW : IsGeneralizedWhitneySubdivision Ω 𝒮 M := by
    refine ⟨hvalid, by positivity, fun S hS ↦ ?_⟩
    rcases mem_insert_iff.mp hS with rfl | hS_sub
    · rw [subdivisionDiam_def, Metric.diam_singleton]
      exact mul_nonneg (by positivity) (subdivisionBoundaryDist_nonneg _ _)
    · exact hbase.2.2 S hS_sub
  have hrhs_zero : ENNReal.ofReal ((2 * M) ^ (1 : ℝ)) *
      ∑' j : ℕ, ENNReal.ofReal ((j + 1 : ℝ) ^ (1 : ℝ)) * volume (SubdivisionLayer 𝒮 S₀ j) = 0 := by
    simp [hlayer_zero_vol]
  have hlhs_pos : 0 < ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ (1 : ℝ) ∂volume := by
    have hcont : ContinuousOn (fun z ↦ quasihyperbolicDist Ω z z₀) Ω :=
      continuousOn_quasihyperbolicDist_right (isOpen_unitCube 2) (isConnected_unitCube 2)
        (unitCube_compl_nonempty (by omega)) (unitCubeCenter_mem 2)
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1 / 4)
    have hp_mem : p ∈ Ω := fun i ↦ by dsimp [p]; constructor <;> norm_num
    have hp_ne : p ≠ z₀ := fun heq ↦ by
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
      dsimp [p, z₀] at h0
      norm_num at h0
    have hp_pos : 0 < quasihyperbolicDist Ω p z₀ := by
      have hdist_pos : 0 < dist p z₀ := dist_pos.mpr hp_ne
      have hj_pos : 0 < distRatio Ω p z₀ := by
        rw [distRatio_def]
        refine Real.log_pos (lt_add_of_pos_right 1 (div_pos hdist_pos ?_))
        exact lt_min (boundaryDist_pos_of_isOpen (isOpen_unitCube 2)
            (unitCube_compl_nonempty (by omega)) hp_mem)
          (boundaryDist_pos_of_isOpen (isOpen_unitCube 2)
            (unitCube_compl_nonempty (by omega)) (unitCubeCenter_mem 2))
      exact hj_pos.trans_le (distRatio_le_quasihyperbolicDist (isOpen_unitCube 2)
        (isConnected_unitCube 2) (unitCube_compl_nonempty (by omega)) hp_mem (unitCubeCenter_mem 2))
    let c : ℝ := quasihyperbolicDist Ω p z₀ / 2
    have hc_pos : 0 < c := half_pos hp_pos
    have hnhds : ∃ r > 0, ball p r ⊆ Ω ∧ ∀ z ∈ ball p r, c ≤ quasihyperbolicDist Ω z z₀ := by
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_unitCube 2) p hp_mem
      have htend : ContinuousWithinAt (fun z ↦ quasihyperbolicDist Ω z z₀) Ω p := hcont p hp_mem
      have hev : ∀ᶠ z in 𝓝[Ω] p, c < quasihyperbolicDist Ω z z₀ :=
        htend.tendsto.eventually (lt_mem_nhds (by dsimp [c]; linarith))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r₂, hr₂, hr₂_spec⟩ := hev
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_left _ _)).trans hball₁,
        fun z hz ↦ (hr₂_spec (mem_ball.mp hz |>.trans_le (min_le_right _ _))
          (hball₁ (ball_subset_ball (min_le_left _ _) hz))).le⟩
    obtain ⟨r, hr, hball_sub, hball_ge⟩ := hnhds
    have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))) (ball p r) :=
      measure_ball_pos volume p hr
    have hint_pos : 0 < ENNReal.ofReal c * volume (ball p r) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hball_pos.ne'
    refine hint_pos.trans_le ?_
    calc ENNReal.ofReal c * volume (ball p r)
      _ = ∫⁻ _ in ball p r, ENNReal.ofReal c ∂volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in ball p r, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ (1 : ℝ) ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun z hz ↦ ?_)
          simpa using ENNReal.ofReal_le_ofReal (hball_ge z hz)
      _ ≤ ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ (1 : ℝ) ∂volume :=
          lintegral_mono_set hball_sub
  refine ⟨Ω, 𝒮, M, S₀, z₀, isOpen_unitCube 2, isConnected_unitCube 2,
    unitCube_compl_nonempty (by omega), isBounded_unitCube 2, hGW, mem_insert _ _,
    mem_singleton z₀, ?_⟩
  rw [hrhs_zero]
  exact hlhs_pos

end Papers.arxiv_2207_08039

end
