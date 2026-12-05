module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Illanes, Benjamin Vejnar, "The
   hyperspace of non-blockers of singletons, all the possible examples", arXiv:2212.07077,
   https://arxiv.org/abs/2212.07077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07077.ChainSpace

/-!
# Topological Properties, Tail Closures, and Escaping Subcontinua of `ChainSpace`

This module establishes the topological properties of `ChainSpace e he he0` required to analyze
non-blockers of singletons:

1. **Connectedness of piece intervals and ray/chain closures**: connected finite/half-infinite/full
   pseudo-arc chain unions, endpoint limit closures (`qEmbed_image_subset_closure_of_pieceLeft`,
   `fst_mem_isClosed_of_tail_zero`), and closures of `oneEndChainSub`, `twoEndPosRaySub`,
   `twoEndNegRaySub`, and `twoEndChainSub` (`closure_oneEndChainSub`, `closure_twoEndPosRaySub`,
   `closure_twoEndNegRaySub`, `closure_twoEndChainSub_subset`, `closure_twoEndChainSub`).
2. **Global connectedness**: `instConnectedSpaceChainSpace`.
3. **Open chains, piece interiors, boundaries, and boundary-bumping escape**:
   `isOpen_oneEndChainSub`, `frontier_oneEndChainSub`, `isOpen_oneEndPiece_interior`,
   `frontier_oneEndPiece_subset`, `isOpen_twoEndChainSub`, `frontier_twoEndChainSub`,
   `isOpen_twoEndPiece_interior`, `frontier_twoEndPiece`, `oneEndChainSub_escape`, and
   `twoEndChainSub_escape`.

## Main declarations

- `closure_oneEndChainSub`, `isContinuum_closure_oneEndChainSub`, `isOpen_oneEndChainSub`,
  `frontier_oneEndChainSub`.
- `closure_twoEndPosRaySub`, `isContinuum_closure_twoEndPosRaySub`.
- `closure_twoEndNegRaySub`, `isContinuum_closure_twoEndNegRaySub`.
- `isContinuum_closure_twoEndChainSub`, `qSub_image_closure_left_subset_closure_twoEndChainSub`,
  `qSub_image_closure_right_subset_closure_twoEndChainSub`, `closure_twoEndChainSub_subset`,
  `closure_twoEndChainSub`, `isOpen_twoEndChainSub`, `frontier_twoEndChainSub`.
- `instConnectedSpaceChainSpace`.
- `isOpen_oneEndPiece_interior`, `frontier_oneEndPiece_subset`, `isOpen_twoEndPiece_interior`,
  `frontier_twoEndPiece`, `oneEndChainSub_escape`, `twoEndChainSub_escape`.

## Source correspondence

- Specification file: `main.tex`
- Section 2 (Properties (1), (2), and (3) of the continuum $X$):
  `instConnectedSpaceChainSpace`, `isOpen_oneEndPiece_interior`, `frontier_oneEndPiece_subset`,
  `isOpen_oneEndChainSub`, `frontier_oneEndChainSub`, `closure_oneEndChainSub`,
  `oneEndChainSub_escape`, `isOpen_twoEndPiece_interior`, `frontier_twoEndPiece`,
  `isOpen_twoEndChainSub`, `closure_twoEndChainSub`, `frontier_twoEndChainSub`,
  `closure_twoEndPosRaySub`, `closure_twoEndNegRaySub`, `twoEndChainSub_escape`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07077

open Filter Set Topology TopologicalSpace

section AmbientChainClosures

private lemma isClosed_range_of_compact {α β : Type*} [TopologicalSpace α] [CompactSpace α]
    [TopologicalSpace β] [T2Space β] {f : α → β} (hf : Continuous f) : IsClosed (range f) := by
  rw [← image_univ]
  exact (isCompact_univ.image hf).isClosed

private lemma isConnected_range_piece (m : ℕ) (seq : ℤ → HilbertCube) (n : ℤ) :
    IsConnected (range (chainPieceEmbed m seq n)) := by
  rw [← image_univ]
  exact isConnected_univ.image _ (continuous_chainPieceEmbed m seq n).continuousOn

private lemma isConnected_pieceRange_Icc (m : ℕ) (seq : ℤ → HilbertCube) (M N : ℤ)
    (hMN : M ≤ N) :
    IsConnected (⋃ n ∈ Set.Icc M N, range (chainPieceEmbed m seq n)) ∧
      chainPieceEmbed m seq M pseudoArcLeftBase ∈
        (⋃ n ∈ Set.Icc M N, range (chainPieceEmbed m seq n)) ∧
      chainPieceEmbed m seq N pseudoArcRightBase ∈
        (⋃ n ∈ Set.Icc M N, range (chainPieceEmbed m seq n)) := by
  have hd : ∀ d : ℕ,
      IsConnected (⋃ n ∈ Set.Icc M (M + (d : ℤ)), range (chainPieceEmbed m seq n)) ∧
        chainPieceEmbed m seq M pseudoArcLeftBase ∈
          (⋃ n ∈ Set.Icc M (M + (d : ℤ)), range (chainPieceEmbed m seq n)) ∧
        chainPieceEmbed m seq (M + (d : ℤ)) pseudoArcRightBase ∈
          (⋃ n ∈ Set.Icc M (M + (d : ℤ)), range (chainPieceEmbed m seq n)) := by
    intro d
    induction d with
    | zero =>
      have heq : (⋃ n ∈ Set.Icc M (M + ((0 : ℕ) : ℤ)), range (chainPieceEmbed m seq n)) =
          range (chainPieceEmbed m seq M) := by
        ext z
        simp only [Nat.cast_zero, add_zero, Set.Icc_self, mem_iUnion, mem_singleton_iff,
          exists_prop, exists_eq_left]
      rw [heq]
      refine ⟨isConnected_range_piece m seq M, mem_range_self _, ?_⟩
      simp
    | succ k ih =>
      have heq : (⋃ n ∈ Set.Icc M (M + ((k + 1 : ℕ) : ℤ)), range (chainPieceEmbed m seq n)) =
          (⋃ n ∈ Set.Icc M (M + (k : ℤ)), range (chainPieceEmbed m seq n)) ∪
            range (chainPieceEmbed m seq (M + ((k + 1 : ℕ) : ℤ))) := by
        ext z
        simp only [mem_iUnion, mem_Icc, exists_prop, mem_union]
        constructor
        · rintro ⟨n, ⟨h1, h2⟩, hz⟩
          by_cases hlast : n = M + ((k + 1 : ℕ) : ℤ)
          · exact Or.inr (hlast ▸ hz)
          · exact Or.inl ⟨n, ⟨h1, by omega⟩, hz⟩
        · rintro (⟨n, ⟨h1, h2⟩, hz⟩ | hz)
          · exact ⟨n, ⟨h1, by omega⟩, hz⟩
          · exact ⟨M + ((k + 1 : ℕ) : ℤ), ⟨by omega, le_rfl⟩, hz⟩
      rw [heq]
      have hseam : chainPieceEmbed m seq (M + (k : ℤ)) pseudoArcRightBase =
          chainPieceEmbed m seq (M + ((k + 1 : ℕ) : ℤ)) pseudoArcLeftBase := by
        simpa only [Nat.cast_succ, add_assoc] using
          chainPieceEmbed_right_eq_succ_left m seq (M + (k : ℤ))
      have hpiece : IsConnected (range (chainPieceEmbed m seq (M + ((k + 1 : ℕ) : ℤ)))) :=
        isConnected_range_piece m seq _
      have hconn : IsConnected
          ((⋃ n ∈ Set.Icc M (M + (k : ℤ)), range (chainPieceEmbed m seq n)) ∪
            range (chainPieceEmbed m seq (M + ((k + 1 : ℕ) : ℤ)))) :=
        ih.1.union ⟨_, ih.2.2, hseam ▸ mem_range_self pseudoArcLeftBase⟩ hpiece
      exact ⟨hconn, Or.inl ih.2.1, Or.inr (mem_range_self _)⟩
  have hN : M + ((N - M).toNat : ℤ) = N := by omega
  simpa only [hN] using hd (N - M).toNat

private lemma isConnected_pieceRange_Ici (m : ℕ) (seq : ℤ → HilbertCube) (a : ℤ) :
    IsConnected (⋃ n ∈ Set.Ici a, range (chainPieceEmbed m seq n)) := by
  let anchor := chainPieceEmbed m seq a pseudoArcLeftBase
  have hanc : anchor ∈ (⋃ n ∈ Set.Ici a, range (chainPieceEmbed m seq n)) :=
    mem_biUnion (mem_Ici.mpr le_rfl) (mem_range_self _)
  refine ⟨⟨anchor, hanc⟩, isPreconnected_of_forall anchor fun z hz ↦ ?_⟩
  rcases mem_iUnion₂.mp hz with ⟨n, hn, hzn⟩
  rw [mem_Ici] at hn
  obtain ⟨hconn, ha_mem, _⟩ := isConnected_pieceRange_Icc m seq a n hn
  refine ⟨⋃ j ∈ Set.Icc a n, range (chainPieceEmbed m seq j), ?_, ha_mem,
    mem_biUnion ⟨hn, le_rfl⟩ hzn, hconn.isPreconnected⟩
  exact iUnion₂_subset fun j hj ↦
    subset_biUnion_of_mem (u := fun k ↦ range (chainPieceEmbed m seq k)) (mem_Ici.mpr hj.1)

private lemma isConnected_pieceRange_Iio (m : ℕ) (seq : ℤ → HilbertCube) (a : ℤ) :
    IsConnected (⋃ n ∈ Set.Iio a, range (chainPieceEmbed m seq n)) := by
  let anchor := chainPieceEmbed m seq (a - 1) pseudoArcRightBase
  have hanc : anchor ∈ (⋃ n ∈ Set.Iio a, range (chainPieceEmbed m seq n)) :=
    mem_biUnion (mem_Iio.mpr (by omega)) (mem_range_self _)
  refine ⟨⟨anchor, hanc⟩, isPreconnected_of_forall anchor fun z hz ↦ ?_⟩
  rcases mem_iUnion₂.mp hz with ⟨n, hn, hzn⟩
  rw [mem_Iio] at hn
  obtain ⟨hconn, _, ha_mem⟩ := isConnected_pieceRange_Icc m seq n (a - 1) (by omega)
  refine ⟨⋃ j ∈ Set.Icc n (a - 1), range (chainPieceEmbed m seq j), ?_, ha_mem,
    mem_biUnion ⟨le_rfl, by omega⟩ hzn, hconn.isPreconnected⟩
  exact iUnion₂_subset fun j hj ↦
    subset_biUnion_of_mem (u := fun k ↦ range (chainPieceEmbed m seq k))
      (mem_Iio.mpr (by have := hj.2; omega))

private lemma isConnected_pieceRange_univ (m : ℕ) (seq : ℤ → HilbertCube) :
    IsConnected (⋃ n : ℤ, range (chainPieceEmbed m seq n)) := by
  let anchor := chainPieceEmbed m seq 0 pseudoArcLeftBase
  have hanc : anchor ∈ ⋃ n : ℤ, range (chainPieceEmbed m seq n) :=
    mem_iUnion.mpr ⟨0, mem_range_self _⟩
  refine ⟨⟨anchor, hanc⟩, isPreconnected_of_forall anchor fun z hz ↦ ?_⟩
  rcases mem_iUnion.mp hz with ⟨n, hzn⟩
  obtain ⟨hconn, _, _⟩ := isConnected_pieceRange_Icc m seq (min n 0) (max n 0) min_le_max
  refine ⟨⋃ j ∈ Set.Icc (min n 0) (max n 0), range (chainPieceEmbed m seq j),
    iUnion₂_subset fun j _ ↦ subset_iUnion (fun k ↦ range (chainPieceEmbed m seq k)) j,
    ?_, ?_, hconn.isPreconnected⟩
  · exact mem_biUnion ⟨min_le_right _ _, le_max_right _ _⟩ (mem_range_self _)
  · exact mem_biUnion ⟨min_le_left _ _, le_max_left _ _⟩ hzn

private lemma qEmbed_image_subset_closure_of_pieceLeft (m : ℕ) (seq : ℤ → HilbertCube)
    (idx : ℕ → ℤ) (c : ℕ → HilbertCube) (K : Set HilbertCube)
    (hseq : ∀ k : ℕ, seq (idx k) = c k)
    (habs : ∀ k : ℕ, (k : ℝ) ≤ |(idx k : ℝ)|)
    (hc_dense : ∀ N : ℕ, K ⊆ closure (c '' Set.Ici N)) :
    qEmbed '' K ⊆
      closure ((fun k : ℕ ↦ chainPieceEmbed m seq (idx k) pseudoArcLeftBase) '' univ) := by
  let f : ℕ → Ambient := fun k ↦ chainPieceEmbed m seq (idx k) pseudoArcLeftBase
  have hf_rad : Tendsto (fun k : ℕ ↦ ((f k).2.1 : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun k ↦ (radial_pos _ _).le) (fun k ↦ ?_)
    simp only [f, chainPieceEmbed_r, arcParam_left, Set.Icc.coe_zero, add_zero, coe_radial]
    have hden : (k : ℝ) + 1 ≤ (m : ℝ) + 1 + |(idx k : ℝ)| := by
      have := Nat.cast_nonneg (α := ℝ) m
      linarith [habs k]
    exact one_div_le_one_div_of_le (by positivity) hden
  rintro _ ⟨x, hxK, rfl⟩
  rw [mem_closure_iff]
  intro U hUo hxU
  rcases isOpen_prod_iff.mp hUo x (0, 0, hilbertCubeZero) hxU with
    ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hU₁₂⟩
  rcases isOpen_prod_iff.mp hU₂ (0 : unitInterval) (0, hilbertCubeZero) hx₂ with
    ⟨U_R, U₃, hUR, hU₃, h0R, h₃, hUR₃⟩
  rcases isOpen_prod_iff.mp hU₃ (0 : unitInterval) hilbertCubeZero h₃ with
    ⟨U_W, U_P, hUW, hUP, h0W, h0P, hUWP⟩
  obtain ⟨rR, hrR, hballR⟩ := Metric.isOpen_iff.mp hUR (0 : unitInterval) h0R
  obtain ⟨rW, hrW, hballW⟩ := Metric.isOpen_iff.mp hUW (0 : unitInterval) h0W
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf_rad (min rR rW) (lt_min hrR hrW)
  obtain ⟨y, hyU₁, k, hk_ge, hck⟩ := mem_closure_iff.mp (hc_dense N hxK) U₁ hU₁ hx₁
  have hk_lt : ((f k).2.1 : ℝ) < min rR rW := by
    have hk_dist := hN k hk_ge
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (unitInterval.nonneg _)] at hk_dist
  refine ⟨f k, hU₁₂ ⟨?_, hUR₃ ⟨hballR ?_, hUWP ⟨hballW ?_, ?_⟩⟩⟩, k, mem_univ k, rfl⟩
  · simpa [f, chainPieceEmbed_fst, arcParam_left, hseq k, hck] using hyU₁
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
      abs_of_nonneg (unitInterval.nonneg _)]
    exact hk_lt.trans_le (min_le_left _ _)
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
      abs_of_nonneg (unitInterval.nonneg _)]
    exact (chainPieceEmbed_w_le_r m seq (idx k) pseudoArcLeftBase).trans_lt
      (hk_lt.trans_le (min_le_right _ _))
  · simpa [f, chainPieceEmbed_p, chainWeight_left] using h0P

private lemma fst_mem_isClosed_of_tail_zero {S : Set Ambient} {K : Set HilbertCube}
    (hK : IsClosed K) {z : Ambient} (hz : z ∈ closure S) (hzr : (z.2.1 : ℝ) = 0)
    (htail : ∀ (bound : ℕ) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ w ∈ S, (w.2.1 : ℝ) < δ →
      ∃ c ∈ K, ∀ i : Fin bound, |(w.1 i : ℝ) - (c i : ℝ)| < ε) :
    z.1 ∈ K := by
  by_contra hzK
  obtain ⟨b, hzb, hb_disj⟩ := exists_cubeBox_closure_subset_of_mem_open z.1 hK.isOpen_compl hzK
  by_cases hbound : b.bound = 0
  · obtain ⟨δ, hδ, hstep⟩ := htail 0 1 one_pos
    let O : Set Ambient := {w : Ambient | (w.2.1 : ℝ) < δ}
    have hOo : IsOpen O := isOpen_lt
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const
    have hzO : z ∈ O := by
      change (z.2.1 : ℝ) < δ
      rw [hzr]
      exact hδ
    obtain ⟨w, hwO, hwS⟩ := mem_closure_iff.mp hz O hOo hzO
    obtain ⟨c, hcK, _⟩ := hstep w hwS hwO
    have hc_cl : c ∈ closure b.toSet := CubeBox.mem_closure_toSet_iff.mpr fun i ↦
      False.elim (by have := i.isLt; omega)
    exact hb_disj hc_cl hcK
  · have hpos : 0 < b.bound := Nat.pos_of_ne_zero hbound
    let fin0 : Finset (Fin b.bound) := Finset.univ
    have hne : fin0.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    let margin : Fin b.bound → ℝ := fun i ↦
      min ((z.1 i : ℝ) - (b.lower i : ℝ)) ((b.upper i : ℝ) - (z.1 i : ℝ))
    let ε₀ : ℝ := fin0.inf' hne margin
    have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ by
      have hi := (CubeBox.mem_toSet_iff.mp hzb) i
      exact lt_min (sub_pos.mpr hi.1) (sub_pos.mpr hi.2)
    obtain ⟨δ, hδ, hstep⟩ := htail b.bound (ε₀ / 2) (half_pos hε₀)
    let O : Set Ambient :=
      {w : Ambient | (w.2.1 : ℝ) < δ ∧
        ∀ i : Fin b.bound, |(w.1 i : ℝ) - (z.1 i : ℝ)| < ε₀ / 2}
    have hOo : IsOpen O := by
      have h1 : IsOpen {w : Ambient | (w.2.1 : ℝ) < δ} := isOpen_lt
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const
      have h2 : IsOpen {w : Ambient |
          ∀ i : Fin b.bound, |(w.1 i : ℝ) - (z.1 i : ℝ)| < ε₀ / 2} := by
        have heq : {w : Ambient | ∀ i : Fin b.bound, |(w.1 i : ℝ) - (z.1 i : ℝ)| < ε₀ / 2} =
            ⋂ i : Fin b.bound, {w : Ambient | |(w.1 i : ℝ) - (z.1 i : ℝ)| < ε₀ / 2} := by
          ext w; simp
        rw [heq]
        refine isOpen_iInter_of_finite fun i ↦ isOpen_lt ?_ continuous_const
        exact ((continuous_subtype_val.comp ((continuous_apply (i : ℕ)).comp continuous_fst)).sub
          continuous_const).abs
      exact h1.inter h2
    have hzO : z ∈ O := ⟨by rw [hzr]; exact hδ,
      fun i ↦ by simpa [sub_self, abs_zero] using half_pos hε₀⟩
    obtain ⟨w, hwO, hwS⟩ := mem_closure_iff.mp hz O hOo hzO
    obtain ⟨c, hcK, hwc⟩ := hstep w hwS hwO.1
    have hc_box : c ∈ b.toSet := by
      rw [CubeBox.mem_toSet_iff]
      intro i
      have hmargin : ε₀ ≤ margin i := Finset.inf'_le margin (Finset.mem_univ i)
      have hcz : |(c i : ℝ) - (z.1 i : ℝ)| < ε₀ := by
        calc |(c i : ℝ) - (z.1 i : ℝ)|
            ≤ |(w.1 i : ℝ) - (z.1 i : ℝ)| + |(w.1 i : ℝ) - (c i : ℝ)| := by
              have hid : (c i : ℝ) - (z.1 i : ℝ) =
                  ((w.1 i : ℝ) - (z.1 i : ℝ)) - ((w.1 i : ℝ) - (c i : ℝ)) := by ring
              rw [hid]
              exact abs_sub _ _
          _ < ε₀ / 2 + ε₀ / 2 := add_lt_add (hwO.2 i) (hwc i)
          _ = ε₀ := add_halves ε₀
      have hcz_m : |(c i : ℝ) - (z.1 i : ℝ)| < margin i := hcz.trans_le hmargin
      have h1 : (z.1 i : ℝ) - (c i : ℝ) < (z.1 i : ℝ) - (b.lower i : ℝ) := by
        have := (neg_le_abs ((c i : ℝ) - (z.1 i : ℝ))).trans_lt (hcz_m.trans_le (min_le_left _ _))
        linarith
      have h2 : (c i : ℝ) - (z.1 i : ℝ) < (b.upper i : ℝ) - (z.1 i : ℝ) :=
        (le_abs_self _).trans_lt (hcz_m.trans_le (min_le_right _ _))
      exact ⟨by linarith, by linarith⟩
    exact hb_disj (subset_closure hc_box) hcK

private lemma eventually_fin_bound_step {bound : ℕ} {ε : ℝ} (hε : 0 < ε) {g : ℕ → ℕ → ℝ}
    (hg : ∀ i : ℕ, Tendsto (fun n ↦ g n i) atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin bound, g n (i : ℕ) < ε := by
  have hEv : ∀ᶠ n in atTop, ∀ i : Fin bound, g n (i : ℕ) < ε := by
    rw [Filter.eventually_all]
    intro i
    exact (hg (i : ℕ)).eventually (gt_mem_nhds hε)
  exact Filter.eventually_atTop.mp hEv

private lemma radial_lt_implies_nat_gt {m N : ℕ} {t : ℝ}
    (ht : (radial m t : ℝ) < (radial m (N : ℝ) : ℝ)) : (N : ℝ) < |t| := by
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [coe_radial, coe_radial, hNabs] at ht
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ht_pos : 0 < (m : ℝ) + 1 + |t| := by positivity
  have hN_pos : 0 < (m : ℝ) + 1 + (N : ℝ) := by positivity
  rw [one_div_lt_one_div ht_pos hN_pos] at ht
  linarith

private lemma mem_closure_pieceRange_of_r_pos (m : ℕ) (seq : ℤ → HilbertCube) (P : ℤ → Prop)
    {z : Ambient} (hz : z ∈ closure (⋃ n ∈ {n : ℤ | P n}, range (chainPieceEmbed m seq n)))
    (hzr : 0 < (z.2.1 : ℝ))
    (hbound : ∃ M N : ℤ, ∀ n : ℤ, P n → ∀ y : PseudoArc,
      (z.2.1 : ℝ) / 2 < ((chainPieceEmbed m seq n y).2.1 : ℝ) → n ∈ Finset.Icc M N) :
    z ∈ ⋃ n ∈ {n : ℤ | P n}, range (chainPieceEmbed m seq n) := by
  classical
  let δ := (z.2.1 : ℝ)
  let O : Set Ambient := {w : Ambient | δ / 2 < (w.2.1 : ℝ)}
  have hOo : IsOpen O := isOpen_lt continuous_const
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hz_int : z ∈ closure ((⋃ n ∈ {n : ℤ | P n}, range (chainPieceEmbed m seq n)) ∩ O) := by
    rw [mem_closure_iff]
    intro U hUo hzU
    obtain ⟨w, hw, hwS⟩ := mem_closure_iff.mp hz (U ∩ O) (hUo.inter hOo) ⟨hzU, half_lt_self hzr⟩
    exact ⟨w, hw.1, hwS, hw.2⟩
  obtain ⟨M, N, hMN⟩ := hbound
  let F : Set Ambient := ⋃ n ∈ Finset.Icc M N,
    if P n then range (chainPieceEmbed m seq n) else ∅
  have hF_cl : IsClosed F := (Finset.finite_toSet _).isClosed_biUnion fun n _ ↦ by
    split_ifs
    · exact isClosed_range_piece m seq n
    · exact isClosed_empty
  have hsub_F : (⋃ n ∈ {n : ℤ | P n}, range (chainPieceEmbed m seq n)) ∩ O ⊆ F := by
    rintro w ⟨hwS, hwO⟩
    rcases mem_iUnion₂.mp hwS with ⟨n, hn, y, rfl⟩
    have hn_mem := hMN n hn y hwO
    exact mem_iUnion₂.mpr
      ⟨n, hn_mem, by simp only [show P n from hn, ↓reduceIte]; exact mem_range_self y⟩
  have hzF : z ∈ F := hF_cl.closure_subset_iff.mpr hsub_F hz_int
  rcases mem_iUnion₂.mp hzF with ⟨n, _, hzn⟩
  split_ifs at hzn with hn
  · exact mem_iUnion₂.mpr ⟨n, hn, hzn⟩
  · exact False.elim hzn

private lemma mem_closure_pieceRange_Ici_of_r_pos {m : ℕ} {seq : ℤ → HilbertCube} {a : ℤ}
    {z : Ambient} (hz : z ∈ closure (⋃ n ∈ Set.Ici a, range (chainPieceEmbed m seq n)))
    (hzr : 0 < (z.2.1 : ℝ)) :
    z ∈ ⋃ n ∈ Set.Ici a, range (chainPieceEmbed m seq n) := by
  refine mem_closure_pieceRange_of_r_pos m seq (fun n ↦ a ≤ n) hz hzr ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / (z.2.1 : ℝ) + 1)
  refine ⟨a, N, fun n hn y hw ↦ Finset.mem_Icc.mpr ⟨hn, ?_⟩⟩
  have hr_lt := abs_add_arcParam_lt_of_radial_gt hzr hw
  have hn_le : (n : ℝ) ≤ (N : ℝ) := by
    have := unitInterval.nonneg (arcParam y)
    have := le_abs_self ((n : ℝ) + (arcParam y : ℝ))
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  exact_mod_cast hn_le

private lemma mem_closure_pieceRange_Iio_of_r_pos {m : ℕ} {seq : ℤ → HilbertCube} {a : ℤ}
    {z : Ambient} (hz : z ∈ closure (⋃ n ∈ Set.Iio a, range (chainPieceEmbed m seq n)))
    (hzr : 0 < (z.2.1 : ℝ)) :
    z ∈ ⋃ n ∈ Set.Iio a, range (chainPieceEmbed m seq n) := by
  refine mem_closure_pieceRange_of_r_pos m seq (fun n ↦ n < a) hz hzr ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / (z.2.1 : ℝ) + 1)
  refine ⟨-(N : ℤ), a, fun n hn y hw ↦ Finset.mem_Icc.mpr ⟨?_, hn.le⟩⟩
  have hr_lt := abs_add_arcParam_lt_of_radial_gt hzr hw
  have hge : -(N : ℝ) ≤ (n : ℝ) := by
    have := unitInterval.le_one (arcParam y)
    have := neg_le_abs ((n : ℝ) + (arcParam y : ℝ))
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  exact_mod_cast hge

end AmbientChainClosures

section ChainTopologyAndBoundaries

variable {Z : Type*} [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
  (e : Z → HilbertCube) (he : IsEmbedding e) (he0 : ∀ z : Z, e z 0 = 0)

private lemma chainVal_image_preimage {S : Set Ambient} (hS : S ⊆ chainSpaceSet e he he0) :
    chainVal e he he0 '' (chainVal e he he0 ⁻¹' S) = S :=
  image_preimage_eq_iff.mpr fun z hz ↦ ⟨⟨z, hS hz⟩, rfl⟩

private lemma isContinuum_closure_preimage {S : Set Ambient} (hS : S ⊆ chainSpaceSet e he he0)
    (hconn : IsConnected S) :
    IsContinuum (closure (chainVal e he he0 ⁻¹' S)) := by
  refine IsContinuum.of_closure ?_
  have himg := chainVal_image_preimage e he he0 hS
  obtain ⟨z, hzS⟩ := hconn.nonempty
  have hpre_conn : IsPreconnected (chainVal e he he0 ⁻¹' S) := by
    rw [← (isClosedEmbedding_chainVal e he he0).isInducing.isPreconnected_image, himg]
    exact hconn.isPreconnected
  exact ⟨⟨⟨z, hS hzS⟩, hzS⟩, hpre_conn⟩

private lemma closure_preimage_eq_union_qSub {S : Set Ambient} (hS : S ⊆ chainSpaceSet e he he0)
    {K : Set HilbertCube} (hcl : closure S = S ∪ qEmbed '' K) :
    closure (chainVal e he he0 ⁻¹' S) = (chainVal e he he0 ⁻¹' S) ∪ qSub e he he0 '' K := by
  have himg := (isClosedEmbedding_chainVal e he he0).closure_image_eq (chainVal e he he0 ⁻¹' S)
  rw [chainVal_image_preimage e he he0 hS, hcl] at himg
  ext x
  have h1 : chainVal e he he0 x ∈ chainVal e he he0 '' closure (chainVal e he he0 ⁻¹' S) ↔
      x ∈ closure (chainVal e he he0 ⁻¹' S) :=
    ⟨fun ⟨y, hy, hyx⟩ ↦ chainVal_injective e he he0 hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have h2 : chainVal e he he0 x ∈ S ∪ qEmbed '' K ↔
      x ∈ (chainVal e he he0 ⁻¹' S) ∪ qSub e he he0 '' K :=
    or_congr Iff.rfl
      ⟨fun ⟨c, hc, hce⟩ ↦ ⟨c, hc, chainVal_injective e he he0 (by rw [chainVal_qSub]; exact hce)⟩,
       fun ⟨c, hc, hce⟩ ↦ ⟨c, hc, by rw [← chainVal_qSub e he he0 c, hce]⟩⟩
  rw [← h1, ← h2]
  exact (eq_iff_iff.mp (congrArg (fun T : Set Ambient ↦ chainVal e he he0 x ∈ T) himg)).symm

private lemma qSub_image_subset_of_pieceLeft {E : Set (ChainSpace e he he0)} (hE : IsClosed E)
    (m : ℕ) (seq : ℤ → HilbertCube) (idx : ℕ → ℤ) (c : ℕ → HilbertCube) (K : Set HilbertCube)
    (hmem : ∀ k : ℕ, chainPieceEmbed m seq (idx k) pseudoArcLeftBase ∈ chainSpaceSet e he he0)
    (hE_pts : ∀ k : ℕ, (⟨chainPieceEmbed m seq (idx k) pseudoArcLeftBase, hmem k⟩ :
      ChainSpace e he he0) ∈ E)
    (hseq : ∀ k : ℕ, seq (idx k) = c k)
    (habs : ∀ k : ℕ, (k : ℝ) ≤ |(idx k : ℝ)|)
    (hc_dense : ∀ N : ℕ, K ⊆ closure (c '' Set.Ici N)) :
    qSub e he he0 '' K ⊆ E := by
  let T : Set (ChainSpace e he he0) :=
    (fun k : ℕ ↦ (⟨chainPieceEmbed m seq (idx k) pseudoArcLeftBase, hmem k⟩ :
      ChainSpace e he he0)) '' univ
  have hT_sub_E : T ⊆ E := by
    rintro _ ⟨k, -, rfl⟩
    exact hE_pts k
  have hT_img : chainVal e he he0 '' T =
      (fun k : ℕ ↦ chainPieceEmbed m seq (idx k) pseudoArcLeftBase) '' univ := by
    ext z
    exact ⟨by rintro ⟨_, ⟨k, -, rfl⟩, rfl⟩; exact ⟨k, mem_univ k, rfl⟩,
      by rintro ⟨k, -, rfl⟩; exact ⟨_, ⟨k, mem_univ k, rfl⟩, rfl⟩⟩
  have hq := hT_img ▸ qEmbed_image_subset_closure_of_pieceLeft m seq idx c K hseq habs hc_dense
  have himg := (isClosedEmbedding_chainVal e he he0).closure_image_eq T
  rintro _ ⟨x, hx, rfl⟩
  have hx' : chainVal e he he0 (qSub e he he0 x) ∈ chainVal e he he0 '' closure T := by
    rw [← himg, chainVal_qSub]
    exact hq (mem_image_of_mem qEmbed hx)
  rcases hx' with ⟨w, hwT, hweq⟩
  exact closure_minimal hT_sub_E hE (chainVal_injective e he he0 hweq ▸ hwT)

private lemma dense_tail_shift {α : Type*} [TopologicalSpace α] {c : ℕ → α} {K : Set α}
    (hc : ∀ N : ℕ, K ⊆ closure (c '' Set.Ici N)) (offset : ℕ) :
    ∀ N : ℕ, K ⊆ closure ((fun k : ℕ ↦ c (k + offset)) '' Set.Ici N) := fun N ↦
  (hc (N + offset)).trans (closure_mono fun _ ⟨k, hk, hkeq⟩ ↦
    ⟨k - offset, mem_Ici.mpr (by rw [mem_Ici] at hk; omega), by
      simpa [Nat.sub_add_cancel (by rw [mem_Ici] at hk; omega : offset ≤ k)] using hkeq⟩)

/-- The closure of `oneEndChainSub e he he0 k` in `ChainSpace` equals
`oneEndChainSub k ∪ qSub '' chainCover k`. -/
theorem closure_oneEndChainSub (k : ℕ) :
    closure (oneEndChainSub e he he0 k) =
      oneEndChainSub e he he0 k ∪ qSub e he he0 '' chainCover e he he0 k := by
  rw [oneEndChainSub_eq_preimage]
  refine closure_preimage_eq_union_qSub e he he0 (oneEndSet_subset_chainSpaceSet e he he0 k) ?_
  refine Subset.antisymm ?_ (union_subset subset_closure ?_)
  · intro z hz
    by_cases hzr : (z.2.1 : ℝ) = 0
    · right
      have hzq := zero_coord_of_closure_chain (fun w hw ↦ by
        rcases (mem_oneEndSet_iff e he he0).mp hw with ⟨n, y, rfl⟩
        exact ⟨chainPieceEmbed_w_le_r _ _ _ _, fun i ↦ chainPieceEmbed_p_le_r _ _ _ _ i⟩) hz hzr
      rw [hzq]
      refine mem_image_of_mem qEmbed (fst_mem_isClosed_of_tail_zero
        (chainCover_isContinuum e he he0 k).isClosed hz hzr fun bound ε hε ↦ ?_)
      obtain ⟨N₀, hN₀⟩ := eventually_fin_bound_step hε (oneEndSeq_step e he he0 k)
      refine ⟨(radial (evenChainIdx k) ((N₀ : ℝ) + 1) : ℝ), radial_pos _ _, fun w hwS hwδ ↦ ?_⟩
      rcases (mem_oneEndSet_iff e he he0).mp hwS with ⟨n, y, rfl⟩
      rw [chainPieceEmbed_r] at hwδ
      have hwδ' : (radial (evenChainIdx k) (((n : ℤ) : ℝ) + (arcParam y : ℝ)) : ℝ) <
          (radial (evenChainIdx k) (((N₀ + 1 : ℕ) : ℝ)) : ℝ) := by
        push_cast
        exact hwδ
      have hgt := radial_lt_implies_nat_gt hwδ'
      push_cast at hgt
      have hn_ge : N₀ ≤ n := by
        have hnn : 0 ≤ (n : ℝ) + (arcParam y : ℝ) :=
          add_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg _)
        rw [abs_of_nonneg hnn] at hgt
        have hreal : (N₀ : ℝ) < (n : ℝ) := by linarith [unitInterval.le_one (arcParam y)]
        exact_mod_cast hreal.le
      refine ⟨oneEndSeq e he he0 k (n : ℤ), oneEndSeq_mem e he he0 k _, fun i ↦ ?_⟩
      rw [chainPieceEmbed_fst]
      calc |(hilbertCubeLerp (oneEndSeq e he he0 k (n : ℤ))
              (oneEndSeq e he he0 k ((n : ℤ) + 1)) (arcParam y) i : ℝ) -
            (oneEndSeq e he he0 k (n : ℤ) i : ℝ)|
          ≤ |(oneEndSeq e he he0 k ((n : ℤ) + 1) i : ℝ) -
              (oneEndSeq e he he0 k (n : ℤ) i : ℝ)| := abs_hilbertCubeLerp_sub_left _ _ _ _
        _ < ε := by simpa [Int.cast_add, Int.cast_one] using hN₀ n hn_ge i
    · left
      have hpos : 0 < (z.2.1 : ℝ) := lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hzr)
      rw [oneEndSet_eq_Ici] at hz ⊢
      exact mem_closure_pieceRange_Ici_of_r_pos hz hpos
  · refine (qEmbed_image_subset_closure_of_pieceLeft (evenChainIdx k) (oneEndSeq e he he0 k)
        (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ oneEndSeq e he he0 k (n : ℤ))
        (chainCover e he he0 k) (fun _ ↦ rfl)
        (fun n ↦ by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)])
        (oneEndSeq_dense e he he0 k)).trans (closure_mono ?_)
    rintro _ ⟨n, -, rfl⟩
    exact (mem_oneEndSet_iff e he he0).mpr ⟨n, mem_range_self _⟩

/-- `closure (oneEndChainSub e he he0 k)` is a continuum in `ChainSpace`. -/
theorem isContinuum_closure_oneEndChainSub (k : ℕ) :
    IsContinuum (closure (oneEndChainSub e he he0 k)) := by
  rw [oneEndChainSub_eq_preimage]
  exact isContinuum_closure_preimage e he he0 (oneEndSet_subset_chainSpaceSet e he he0 k)
    ((oneEndSet_eq_Ici e he he0 k).symm ▸ isConnected_pieceRange_Ici _ _ 0)

/-- The closure of `twoEndPosRaySub U V a` equals `twoEndPosRaySub U V a ∪ qSub '' closure U.toSet`
whenever `Disjoint (closure U.toSet) (closure V.toSet)`. -/
theorem closure_twoEndPosRaySub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (a : ℤ) :
    closure (twoEndPosRaySub e he he0 U V a) =
      twoEndPosRaySub e he he0 U V a ∪ qSub e he he0 '' closure U.toSet := by
  rw [twoEndPosRaySub_eq_preimage]
  refine closure_preimage_eq_union_qSub e he he0
    (twoEndPosRaySet_subset_chainSpaceSet e he he0 U V hUV a) ?_
  refine Subset.antisymm ?_ (union_subset subset_closure ?_)
  · intro z hz
    by_cases hzr : (z.2.1 : ℝ) = 0
    · right
      have hzq := zero_coord_of_closure_chain (fun w hw ↦ by
        rcases mem_twoEndPosRaySet_iff.mp hw with ⟨n, _, y, rfl⟩
        exact ⟨chainPieceEmbed_w_le_r _ _ _ _, fun i ↦ chainPieceEmbed_p_le_r _ _ _ _ i⟩) hz hzr
      rw [hzq]
      refine mem_image_of_mem qEmbed (fst_mem_isClosed_of_tail_zero
        isClosed_closure hz hzr fun bound ε hε ↦ ?_)
      obtain ⟨N₀, hN₀⟩ := eventually_fin_bound_step hε (boxPosSeq_step U)
      let N : ℕ := max N₀ a.natAbs + 1
      refine ⟨(radial (oddChainIdx U V) (N : ℝ) : ℝ), radial_pos _ _, fun w hwS hwδ ↦ ?_⟩
      rcases mem_twoEndPosRaySet_iff.mp hwS with ⟨n, hn, y, rfl⟩
      rw [mem_Ici] at hn
      rw [chainPieceEmbed_r] at hwδ
      have hgt := radial_lt_implies_nat_gt (N := N) hwδ
      have hn_nonneg : 0 ≤ n := by
        by_contra hneg
        have hna : -(a.natAbs : ℤ) ≤ n := by
          rcases Int.natAbs_eq a with ha | ha <;> omega
        have h1 : -((a.natAbs : ℕ) : ℝ) ≤ (n : ℝ) := by
          simpa using Int.cast_le (R := ℝ).mpr hna
        have h2 : (n : ℝ) + (arcParam y : ℝ) ≤ 1 := by
          have hn_neg : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hneg)
          linarith [unitInterval.le_one (arcParam y)]
        have h3 : |(n : ℝ) + (arcParam y : ℝ)| ≤ max ((a.natAbs : ℕ) : ℝ) 1 := by
          rw [abs_le]
          exact ⟨by linarith [unitInterval.nonneg (arcParam y), le_max_left ((a.natAbs : ℕ) : ℝ) 1],
            by linarith [le_max_right ((a.natAbs : ℕ) : ℝ) 1]⟩
        have hNa : a.natAbs ≤ N := by omega
        have hN1 : 1 ≤ N := by omega
        have h4 : max ((a.natAbs : ℕ) : ℝ) 1 ≤ (N : ℝ) :=
          max_le (Nat.cast_le.mpr hNa) (by exact_mod_cast hN1)
        linarith
      have hn_ge : N₀ ≤ n.toNat := by
        have hnn : 0 ≤ (n : ℝ) + (arcParam y : ℝ) :=
          add_nonneg (Int.cast_nonneg hn_nonneg) (unitInterval.nonneg _)
        rw [abs_of_nonneg hnn] at hgt
        have htoNat : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn_nonneg
        have hnat : (N : ℝ) ≤ (n.toNat : ℝ) + 1 := by
          linarith [unitInterval.le_one (arcParam y)]
        have : N ≤ n.toNat + 1 := by exact_mod_cast hnat
        omega
      refine ⟨boxPosSeq U n.toNat, boxPosSeq_mem U _, fun i ↦ ?_⟩
      have hseq0 : twoEndSeq U V n = boxPosSeq U n.toNat := by
        simpa [Int.toNat_of_nonneg hn_nonneg] using twoEndSeq_nonneg U V n.toNat
      have hseq1 : twoEndSeq U V (n + 1) = boxPosSeq U (n.toNat + 1) := by
        simpa [Int.toNat_of_nonneg hn_nonneg] using twoEndSeq_nonneg U V (n.toNat + 1)
      rw [chainPieceEmbed_fst]
      calc |(hilbertCubeLerp (twoEndSeq U V n) (twoEndSeq U V (n + 1)) (arcParam y) i : ℝ) -
            (boxPosSeq U n.toNat i : ℝ)|
          = |(hilbertCubeLerp (twoEndSeq U V n) (twoEndSeq U V (n + 1)) (arcParam y) i : ℝ) -
              (twoEndSeq U V n i : ℝ)| := by rw [← hseq0]
        _ ≤ |(twoEndSeq U V (n + 1) i : ℝ) - (twoEndSeq U V n i : ℝ)| :=
            abs_hilbertCubeLerp_sub_left _ _ _ _
        _ = |(boxPosSeq U (n.toNat + 1) i : ℝ) - (boxPosSeq U n.toNat i : ℝ)| := by
            rw [hseq0, hseq1]
        _ < ε := hN₀ n.toNat hn_ge i
    · left
      rw [twoEndPosRaySet_def] at hz ⊢
      exact mem_closure_pieceRange_Ici_of_r_pos hz
        (lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hzr))
  · let offset : ℕ := a.natAbs
    refine (qEmbed_image_subset_closure_of_pieceLeft (oddChainIdx U V) (twoEndSeq U V)
        (fun k : ℕ ↦ ((k + offset : ℕ) : ℤ)) (fun k : ℕ ↦ boxPosSeq U (k + offset))
        (closure U.toSet) (fun k ↦ twoEndSeq_nonneg U V (k + offset))
        (fun k ↦ by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast Nat.le_add_right k offset)
        (dense_tail_shift (boxPosSeq_dense U) offset)).trans (closure_mono ?_)
    rintro _ ⟨k, -, rfl⟩
    have hge : a ≤ ((k + offset : ℕ) : ℤ) := by
      rcases Int.natAbs_eq a with ha | ha <;> exact_mod_cast (by omega : a ≤ (k + offset : ℕ))
    exact mem_twoEndPosRaySet_iff.mpr
      ⟨((k + offset : ℕ) : ℤ), mem_Ici.mpr hge, mem_range_self _⟩

/-- `closure (twoEndPosRaySub U V a)` is a continuum in `ChainSpace`. -/
theorem isContinuum_closure_twoEndPosRaySub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (a : ℤ) :
    IsContinuum (closure (twoEndPosRaySub e he he0 U V a)) := by
  rw [twoEndPosRaySub_eq_preimage]
  exact isContinuum_closure_preimage e he he0
    (twoEndPosRaySet_subset_chainSpaceSet e he he0 U V hUV a)
    ((twoEndPosRaySet_def U V a).symm ▸ isConnected_pieceRange_Ici _ _ a)

/-- The closure of `twoEndNegRaySub U V a` equals `twoEndNegRaySub U V a ∪ qSub '' closure V.toSet`
whenever `Disjoint (closure U.toSet) (closure V.toSet)`. -/
theorem closure_twoEndNegRaySub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (a : ℤ) :
    closure (twoEndNegRaySub e he he0 U V a) =
      twoEndNegRaySub e he he0 U V a ∪ qSub e he he0 '' closure V.toSet := by
  rw [twoEndNegRaySub_eq_preimage]
  refine closure_preimage_eq_union_qSub e he he0
    (twoEndNegRaySet_subset_chainSpaceSet e he he0 U V hUV a) ?_
  refine Subset.antisymm ?_ (union_subset subset_closure ?_)
  · intro z hz
    by_cases hzr : (z.2.1 : ℝ) = 0
    · right
      have hzq := zero_coord_of_closure_chain (fun w hw ↦ by
        rcases mem_twoEndNegRaySet_iff.mp hw with ⟨n, _, y, rfl⟩
        exact ⟨chainPieceEmbed_w_le_r _ _ _ _, fun i ↦ chainPieceEmbed_p_le_r _ _ _ _ i⟩) hz hzr
      rw [hzq]
      refine mem_image_of_mem qEmbed (fst_mem_isClosed_of_tail_zero
        isClosed_closure hz hzr fun bound ε hε ↦ ?_)
      obtain ⟨N₀, hN₀⟩ := eventually_fin_bound_step hε (boxPosSeq_step V)
      let N : ℕ := max (N₀ + 1) a.natAbs + 1
      refine ⟨(radial (oddChainIdx U V) (N : ℝ) : ℝ), radial_pos _ _, fun w hwS hwδ ↦ ?_⟩
      rcases mem_twoEndNegRaySet_iff.mp hwS with ⟨n, hn, y, rfl⟩
      rw [mem_Iio] at hn
      rw [chainPieceEmbed_r] at hwδ
      have hgt := radial_lt_implies_nat_gt (N := N) hwδ
      have hn_lt_neg : n ≤ -2 := by
        by_contra hge
        have hge1 : -1 ≤ n := by omega
        have hna : n ≤ (a.natAbs : ℤ) := by
          rcases Int.natAbs_eq a with ha | ha <;> omega
        have h1 : (n : ℝ) ≤ ((a.natAbs : ℕ) : ℝ) := by
          simpa using Int.cast_le (R := ℝ).mpr hna
        have h2 : |(n : ℝ) + (arcParam y : ℝ)| ≤ max ((a.natAbs : ℕ) : ℝ) 1 + 1 := by
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have hge_r : (-1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge1
            linarith [unitInterval.nonneg (arcParam y), le_max_right ((a.natAbs : ℕ) : ℝ) 1]
          · linarith [unitInterval.le_one (arcParam y), le_max_left ((a.natAbs : ℕ) : ℝ) 1]
        have hNa : a.natAbs + 1 ≤ N := by omega
        have hN2 : 2 ≤ N := by omega
        have hNa_r : ((a.natAbs : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
          simpa using Nat.cast_le (α := ℝ).mpr hNa
        have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        have h3 : max ((a.natAbs : ℕ) : ℝ) 1 + 1 ≤ (N : ℝ) := by
          have hmax : max ((a.natAbs : ℕ) : ℝ) 1 ≤ (N : ℝ) - 1 :=
            max_le (by linarith) (by linarith)
          linarith
        linarith
      let k : ℕ := (-n - 1).toNat
      have hk_eq : n = -(k : ℤ) - 1 := by omega
      have hk_ge : N₀ + 1 ≤ k := by
        have habs : |(n : ℝ) + (arcParam y : ℝ)| ≤ (k : ℝ) + 1 := by
          rw [hk_eq, abs_le]
          refine ⟨?_, ?_⟩
          · push_cast; linarith [unitInterval.nonneg (arcParam y)]
          · push_cast; linarith [unitInterval.le_one (arcParam y)]
        have : (N : ℝ) < (k : ℝ) + 1 := hgt.trans_le habs
        have : N < k + 1 := by exact_mod_cast this
        omega
      let k' : ℕ := k - 1
      have hk'_ge : N₀ ≤ k' := by omega
      have hseq0 : twoEndSeq U V n = boxPosSeq V (k' + 1) := by
        rw [hk_eq, twoEndSeq_neg]
        congr 1
        omega
      have hseq1 : twoEndSeq U V (n + 1) = boxPosSeq V k' := by
        have hn1 : n + 1 = -(k' : ℤ) - 1 := by omega
        rw [hn1, twoEndSeq_neg]
      refine ⟨boxPosSeq V (k' + 1), boxPosSeq_mem V _, fun i ↦ ?_⟩
      rw [chainPieceEmbed_fst]
      calc |(hilbertCubeLerp (twoEndSeq U V n) (twoEndSeq U V (n + 1)) (arcParam y) i : ℝ) -
            (boxPosSeq V (k' + 1) i : ℝ)|
          = |(hilbertCubeLerp (twoEndSeq U V n) (twoEndSeq U V (n + 1)) (arcParam y) i : ℝ) -
              (twoEndSeq U V n i : ℝ)| := by rw [← hseq0]
        _ ≤ |(twoEndSeq U V (n + 1) i : ℝ) - (twoEndSeq U V n i : ℝ)| :=
            abs_hilbertCubeLerp_sub_left _ _ _ _
        _ = |(boxPosSeq V (k' + 1) i : ℝ) - (boxPosSeq V k' i : ℝ)| := by
            rw [hseq0, hseq1, abs_sub_comm]
        _ < ε := hN₀ k' hk'_ge i
    · left
      rw [twoEndNegRaySet_def] at hz ⊢
      exact mem_closure_pieceRange_Iio_of_r_pos hz
        (lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm hzr))
  · let offset : ℕ := a.natAbs + 1
    refine (qEmbed_image_subset_closure_of_pieceLeft (oddChainIdx U V) (twoEndSeq U V)
        (fun k : ℕ ↦ -((k + offset : ℕ) : ℤ) - 1) (fun k : ℕ ↦ boxPosSeq V (k + offset))
        (closure V.toSet) (fun k ↦ twoEndSeq_neg U V (k + offset))
        (fun k ↦ by
          have hid : ((-((k + offset : ℕ) : ℤ) - 1 : ℤ) : ℝ) =
              -(((k + offset : ℕ) : ℝ) + 1) := by
            push_cast
            ring
          rw [hid, abs_neg, abs_of_nonneg (by positivity)]
          have : (k : ℝ) ≤ (k + offset : ℕ) := by exact_mod_cast Nat.le_add_right k offset
          linarith)
        (dense_tail_shift (boxPosSeq_dense V) offset)).trans (closure_mono ?_)
    rintro _ ⟨k, -, rfl⟩
    have hlt : -((k + offset : ℕ) : ℤ) - 1 < a := by
      rcases Int.natAbs_eq a with ha | ha <;> omega
    exact mem_twoEndNegRaySet_iff.mpr
      ⟨-((k + offset : ℕ) : ℤ) - 1, mem_Iio.mpr hlt, mem_range_self _⟩

/-- `closure (twoEndNegRaySub U V a)` is a continuum in `ChainSpace`. -/
theorem isContinuum_closure_twoEndNegRaySub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (a : ℤ) :
    IsContinuum (closure (twoEndNegRaySub e he he0 U V a)) := by
  rw [twoEndNegRaySub_eq_preimage]
  exact isContinuum_closure_preimage e he he0
    (twoEndNegRaySet_subset_chainSpaceSet e he he0 U V hUV a)
    ((twoEndNegRaySet_def U V a).symm ▸ isConnected_pieceRange_Iio _ _ a)

/-- `closure (twoEndChainSub U V)` is a continuum in `ChainSpace` containing both
`qSub '' closure U.toSet` and `qSub '' closure V.toSet`. -/
theorem isContinuum_closure_twoEndChainSub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    IsContinuum (closure (twoEndChainSub e he he0 U V)) := by
  rw [twoEndChainSub_eq_preimage]
  exact isContinuum_closure_preimage e he he0 (twoEndSet_subset_chainSpaceSet e he he0 U V hUV)
    ((twoEndSet_def U V).symm ▸ isConnected_pieceRange_univ _ _)

/-- `qSub '' closure U.toSet` lies in `closure (twoEndChainSub U V)`. -/
lemma qSub_image_closure_left_subset_closure_twoEndChainSub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    qSub e he he0 '' closure U.toSet ⊆ closure (twoEndChainSub e he he0 U V) := by
  have hcl := (closure_twoEndPosRaySub e he he0 U V hUV 0) ▸
    (closure_mono (twoEndPosRaySub_subset e he he0 U V 0))
  exact subset_union_right.trans hcl

/-- `qSub '' closure V.toSet` lies in `closure (twoEndChainSub U V)`. -/
lemma qSub_image_closure_right_subset_closure_twoEndChainSub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    qSub e he he0 '' closure V.toSet ⊆ closure (twoEndChainSub e he he0 U V) := by
  have hcl := (closure_twoEndNegRaySub e he he0 U V hUV 0) ▸
    (closure_mono (twoEndNegRaySub_subset e he he0 U V 0))
  exact subset_union_right.trans hcl

/-- `twoEndChainSub U V ∪ qSub '' (closure U.toSet ∪ closure V.toSet)` contains
`closure (twoEndChainSub U V)`. -/
lemma closure_twoEndChainSub_subset (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    closure (twoEndChainSub e he he0 U V) ⊆
      twoEndChainSub e he he0 U V ∪ qSub e he he0 '' (closure U.toSet ∪ closure V.toSet) := by
  have hsub : closure (twoEndChainSub e he he0 U V) ⊆
      (twoEndPosRaySub e he he0 U V 0 ∪ qSub e he he0 '' closure U.toSet) ∪
        (twoEndNegRaySub e he he0 U V 0 ∪ qSub e he he0 '' closure V.toSet) := by
    conv_lhs =>
      rw [twoEndChainSub_eq_pos_union_neg e he he0 U V hUV, closure_union,
        closure_twoEndPosRaySub e he he0 U V hUV 0, closure_twoEndNegRaySub e he he0 U V hUV 0]
  intro x hx
  rcases hsub hx with (hpos | ⟨u, hu, rfl⟩) | (hneg | ⟨v, hv, rfl⟩)
  · exact Or.inl (twoEndPosRaySub_subset e he he0 U V 0 hpos)
  · exact Or.inr ⟨u, Or.inl hu, rfl⟩
  · exact Or.inl (twoEndNegRaySub_subset e he he0 U V 0 hneg)
  · exact Or.inr ⟨v, Or.inr hv, rfl⟩

/-- The closure of `twoEndChainSub e he he0 U V` equals
`twoEndChainSub U V ∪ qSub '' (closure U.toSet ∪ closure V.toSet)` whenever
`Disjoint (closure U.toSet) (closure V.toSet)`. -/
theorem closure_twoEndChainSub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    closure (twoEndChainSub e he he0 U V) =
      twoEndChainSub e he he0 U V ∪ qSub e he he0 '' (closure U.toSet ∪ closure V.toSet) := by
  refine Subset.antisymm (closure_twoEndChainSub_subset e he he0 U V hUV)
    (union_subset subset_closure ?_)
  rw [image_union]
  exact union_subset
    (qSub_image_closure_left_subset_closure_twoEndChainSub e he he0 U V hUV)
    (qSub_image_closure_right_subset_closure_twoEndChainSub e he he0 U V hUV)

/-- `ChainSpace e he he0` is connected. -/
instance instConnectedSpaceChainSpace : ConnectedSpace (ChainSpace e he he0) := by
  refine connectedSpace_iff_univ.mpr ?_
  let x₀ : ChainSpace e he he0 := qSub e he he0 hilbertCubeZero
  refine ⟨⟨x₀, mem_univ x₀⟩, isPreconnected_of_forall x₀ fun y _ ↦ ?_⟩
  have hQ : IsConnected (qBaseSub e he he0) := isConnected_qBaseSub e he he0
  have hx₀Q : x₀ ∈ qBaseSub e he he0 := mem_range_self hilbertCubeZero
  rcases mem_qBaseSub_or_exists_piece e he he0 y with hyQ | ⟨k, n, hyA⟩ | ⟨U, V, hUV, n, hyB⟩
  · exact ⟨qBaseSub e he he0, subset_univ _, hx₀Q, hyQ, hQ.isPreconnected⟩
  · obtain ⟨c, hc⟩ := (chainCover_isContinuum e he he0 k).nonempty
    have hc_mem : qSub e he he0 c ∈ closure (oneEndChainSub e he he0 k) ∩ qBaseSub e he he0 :=
      ⟨(closure_oneEndChainSub e he he0 k).symm ▸ Or.inr (mem_image_of_mem _ hc), mem_range_self c⟩
    have hconn := (isContinuum_closure_oneEndChainSub e he he0 k).isConnected.union
      ⟨qSub e he he0 c, hc_mem⟩ hQ
    exact ⟨closure (oneEndChainSub e he he0 k) ∪ qBaseSub e he he0, subset_univ _,
      Or.inr hx₀Q, Or.inl (subset_closure (range_oneEndPieceMap_subset_oneEndChainSub
        e he he0 k n hyA)), hconn.isPreconnected⟩
  · obtain ⟨u, hu⟩ := U.isContinuum_closure_toSet.nonempty
    have hu_mem :
        qSub e he he0 u ∈ closure (twoEndChainSub e he he0 U V) ∩ qBaseSub e he he0 :=
      ⟨qSub_image_closure_left_subset_closure_twoEndChainSub e he he0 U V hUV
        (mem_image_of_mem _ hu), mem_range_self u⟩
    have hconn := (isContinuum_closure_twoEndChainSub e he he0 U V hUV).isConnected.union
      ⟨qSub e he he0 u, hu_mem⟩ hQ
    exact ⟨closure (twoEndChainSub e he he0 U V) ∪ qBaseSub e he he0, subset_univ _,
      Or.inr hx₀Q, Or.inl (subset_closure (range_twoEndPieceMap_subset_twoEndChainSub
        e he he0 U V hUV n hyB)), hconn.isPreconnected⟩

private lemma oneEnd_strip_eq_interior (k n : ℕ) :
    chainVal e he he0 ⁻¹' openPieceStrip (evenChainIdx k) (n : ℤ) =
      range (oneEndPieceMap e he he0 k n) \
        {oneEndPieceMap e he he0 k n pseudoArcLeftBase,
          oneEndPieceMap e he he0 k n pseudoArcRightBase} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases mem_qBaseSub_or_exists_piece e he he0 x with ⟨q, rfl⟩ | ⟨k', n', y, rfl⟩ |
        ⟨U, V, _, n', y, rfl⟩
    · rw [Set.mem_preimage, chainVal_qSub] at hx
      have hr := r_pos_of_mem_openPieceStrip hx
      rw [qEmbed_r] at hr
      exact False.elim (by simp at hr)
    · rw [Set.mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openPieceStrip_iff] at hx
      obtain ⟨hm, hn, hnp, hnq⟩ := hx
      obtain rfl := evenChainIdx_injective hm
      obtain rfl : n' = n := by exact_mod_cast hn
      refine ⟨mem_range_self y, fun hmem ↦ ?_⟩
      rcases hmem with h1 | h2
      · exact hnp (oneEndPieceMap_injective e he he0 k' n' h1)
      · exact hnq (oneEndPieceMap_injective e he he0 k' n' h2)
    · rw [Set.mem_preimage, chainVal_twoEndPieceMap, chainPieceEmbed_mem_openPieceStrip_iff] at hx
      exact False.elim (evenChainIdx_ne_oddChainIdx k U V hx.1.symm)
  · rcases hx with ⟨⟨y, rfl⟩, hnot⟩
    rw [Set.mem_preimage, chainVal_oneEndPieceMap]
    refine chainPieceEmbed_mem_openPieceStrip_iff.mpr ⟨rfl, rfl, fun hp ↦ hnot ?_, fun hq ↦ hnot ?_⟩
    · exact Or.inl (congrArg _ hp)
    · exact Or.inr (congrArg _ hq)

/-- The interior of each pseudo-arc piece in `oneEndChainSub` (removing its two gluing points)
is open in `ChainSpace`. -/
theorem isOpen_oneEndPiece_interior (k n : ℕ) :
    IsOpen (range (oneEndPieceMap e he he0 k n) \
      {oneEndPieceMap e he he0 k n pseudoArcLeftBase,
        oneEndPieceMap e he he0 k n pseudoArcRightBase}) := by
  rw [← oneEnd_strip_eq_interior]
  exact (isOpen_openPieceStrip _ _).preimage (continuous_chainVal e he he0)

/-- The frontier in `ChainSpace` of `range (oneEndPieceMap e he he0 k n)` is contained in its
two gluing points. -/
theorem frontier_oneEndPiece_subset (k n : ℕ) :
    frontier (range (oneEndPieceMap e he he0 k n)) ⊆
      {oneEndPieceMap e he he0 k n pseudoArcLeftBase,
        oneEndPieceMap e he he0 k n pseudoArcRightBase} := by
  have hcl : IsClosed (range (oneEndPieceMap e he he0 k n)) :=
    isClosed_range_of_compact (continuous_oneEndPieceMap e he he0 k n)
  have hint := interior_maximal Set.sdiff_subset (isOpen_oneEndPiece_interior e he he0 k n)
  intro x ⟨hxcl, hxint⟩
  rw [hcl.closure_eq] at hxcl
  by_contra hnot
  exact hxint (hint ⟨hxcl, hnot⟩)

private lemma oneEnd_strip_eq_chain (k : ℕ) :
    chainVal e he he0 ⁻¹' openChainStrip (evenChainIdx k) = oneEndChainSub e he he0 k := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases mem_qBaseSub_or_exists_piece e he he0 x with ⟨q, rfl⟩ | ⟨k', n', y, rfl⟩ |
        ⟨U, V, _, n', y, rfl⟩
    · rw [Set.mem_preimage, chainVal_qSub] at hx
      have hr := r_pos_of_mem_openChainStrip hx
      rw [qEmbed_r] at hr
      exact False.elim (by simp at hr)
    · rw [Set.mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openChainStrip_iff] at hx
      obtain rfl := evenChainIdx_injective hx
      exact range_oneEndPieceMap_subset_oneEndChainSub e he he0 k' n' (mem_range_self y)
    · rw [Set.mem_preimage, chainVal_twoEndPieceMap, chainPieceEmbed_mem_openChainStrip_iff] at hx
      exact False.elim (evenChainIdx_ne_oddChainIdx k U V hx.symm)
  · rcases (mem_oneEndChainSub_iff e he he0).mp hx with ⟨n, y, rfl⟩
    rw [Set.mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openChainStrip_iff]

/-- Each one-ended chain `oneEndChainSub e he he0 k` is open in `ChainSpace`. -/
theorem isOpen_oneEndChainSub (k : ℕ) : IsOpen (oneEndChainSub e he he0 k) := by
  rw [← oneEnd_strip_eq_chain]
  exact (isOpen_openChainStrip (evenChainIdx k)).preimage (continuous_chainVal e he he0)

/-- The frontier in `ChainSpace` of `oneEndChainSub e he he0 k` equals
`qSub e he he0 '' chainCover e he he0 k`. -/
theorem frontier_oneEndChainSub (k : ℕ) :
    frontier (oneEndChainSub e he he0 k) = qSub e he he0 '' chainCover e he he0 k := by
  rw [frontier, (isOpen_oneEndChainSub e he he0 k).interior_eq,
    closure_oneEndChainSub e he he0 k, union_sdiff_left]
  exact ((oneEndChainSub_disjoint_qBaseSub e he he0 k).symm.mono_left
    (image_subset_range _ _)).sdiff_eq_left

private lemma twoEnd_strip_eq_interior (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ) :
    chainVal e he he0 ⁻¹' openPieceStrip (oddChainIdx U V) n =
      range (twoEndPieceMap e he he0 U V hUV n) \
        {twoEndPieceMap e he he0 U V hUV n pseudoArcLeftBase,
          twoEndPieceMap e he he0 U V hUV n pseudoArcRightBase} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases mem_qBaseSub_or_exists_piece e he he0 x with ⟨q, rfl⟩ | ⟨k', n', y, rfl⟩ |
        ⟨U', V', hUV', n', y, rfl⟩
    · rw [Set.mem_preimage, chainVal_qSub] at hx
      have hr := r_pos_of_mem_openPieceStrip hx
      rw [qEmbed_r] at hr
      exact False.elim (by simp at hr)
    · rw [Set.mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openPieceStrip_iff] at hx
      exact False.elim (evenChainIdx_ne_oddChainIdx k' U V hx.1)
    · rw [Set.mem_preimage, chainVal_twoEndPieceMap, chainPieceEmbed_mem_openPieceStrip_iff] at hx
      obtain ⟨hm, rfl, hnp, hnq⟩ := hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (oddChainIdx_injective hm)
      refine ⟨mem_range_self y, fun hmem ↦ ?_⟩
      rcases hmem with h1 | h2
      · exact hnp (twoEndPieceMap_injective e he he0 U' V' hUV' n' h1)
      · exact hnq (twoEndPieceMap_injective e he he0 U' V' hUV' n' h2)
  · rcases hx with ⟨⟨y, rfl⟩, hnot⟩
    rw [Set.mem_preimage, chainVal_twoEndPieceMap]
    refine chainPieceEmbed_mem_openPieceStrip_iff.mpr ⟨rfl, rfl, fun hp ↦ hnot ?_, fun hq ↦ hnot ?_⟩
    · exact Or.inl (congrArg _ hp)
    · exact Or.inr (congrArg _ hq)

/-- The interior of each pseudo-arc piece in `twoEndChainSub` (removing its two gluing points)
is open in `ChainSpace`. -/
theorem isOpen_twoEndPiece_interior (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ) :
    IsOpen (range (twoEndPieceMap e he he0 U V hUV n) \
      {twoEndPieceMap e he he0 U V hUV n pseudoArcLeftBase,
        twoEndPieceMap e he he0 U V hUV n pseudoArcRightBase}) := by
  rw [← twoEnd_strip_eq_interior]
  exact (isOpen_openPieceStrip _ _).preimage (continuous_chainVal e he he0)

private lemma frontier_twoEndPiece_subset (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ) :
    frontier (range (twoEndPieceMap e he he0 U V hUV n)) ⊆
      {twoEndPieceMap e he he0 U V hUV n pseudoArcLeftBase,
        twoEndPieceMap e he he0 U V hUV n pseudoArcRightBase} := by
  have hcl : IsClosed (range (twoEndPieceMap e he he0 U V hUV n)) :=
    isClosed_range_of_compact (continuous_twoEndPieceMap e he he0 U V hUV n)
  have hint := interior_maximal Set.sdiff_subset (isOpen_twoEndPiece_interior e he he0 U V hUV n)
  intro x ⟨hxcl, hxint⟩
  rw [hcl.closure_eq] at hxcl
  by_contra hnot
  exact hxint (hint ⟨hxcl, hnot⟩)

private lemma not_isOpen_singleton_pseudoArc (p : PseudoArc) :
    ¬ IsOpen ({p} : Set PseudoArc) := by
  intro hopen
  have hclopen : IsClopen ({p} : Set PseudoArc) := ⟨isClosed_singleton, hopen⟩
  have huniv : ({p} : Set PseudoArc) = univ :=
    (isClopen_iff.mp hclopen).resolve_left (singleton_ne_empty p)
  obtain ⟨q, hq⟩ := exists_ne p
  exact hq (mem_singleton_iff.mp (huniv.symm ▸ mem_univ q))

private lemma not_mem_interior_piece_of_preimage_eq_singleton
    {f : PseudoArc → ChainSpace e he he0} (hf : Continuous f)
    {S : Set (ChainSpace e he he0)} {p₀ : PseudoArc}
    (hpre : f ⁻¹' S = {p₀}) :
    f p₀ ∉ interior S := by
  intro hint
  have hopen : IsOpen ({p₀} : Set PseudoArc) := by
    have heq : f ⁻¹' interior S = {p₀} := by
      refine Subset.antisymm (subset_trans (preimage_mono interior_subset) hpre.subset) ?_
      intro x hx
      rw [mem_singleton_iff.mp hx]
      exact hint
    exact heq ▸ isOpen_interior.preimage hf
  exact not_isOpen_singleton_pseudoArc p₀ hopen

/-- The frontier in `ChainSpace` of `range (twoEndPieceMap e he he0 U V hUV n)` equals its two
gluing points. -/
theorem frontier_twoEndPiece (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) (n : ℤ) :
    frontier (range (twoEndPieceMap e he he0 U V hUV n)) =
      {twoEndPieceMap e he he0 U V hUV n pseudoArcLeftBase,
        twoEndPieceMap e he he0 U V hUV n pseudoArcRightBase} := by
  refine Subset.antisymm (frontier_twoEndPiece_subset e he he0 U V hUV n) ?_
  have hleft : twoEndPieceMap e he he0 U V hUV n pseudoArcLeftBase =
      twoEndPieceMap e he he0 U V hUV (n - 1) pseudoArcRightBase := by
    simpa [sub_add_cancel] using (twoEndPieceMap_right_eq_succ_left e he he0 U V hUV (n - 1)).symm
  have hpre_left : twoEndPieceMap e he he0 U V hUV (n - 1) ⁻¹'
      range (twoEndPieceMap e he he0 U V hUV n) = {pseudoArcRightBase} := by
    ext y
    constructor
    · rintro ⟨z, hz⟩
      have hcz : chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n z =
          chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) (n - 1) y := congrArg Subtype.val hz
      rcases (chainPieceEmbed_eq_iff hcz).2 with ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, hy, _⟩
      · omega
      · omega
      · exact mem_singleton_iff.mpr hy
    · intro hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨pseudoArcLeftBase, hleft⟩
  have hleft_not_int :
      twoEndPieceMap e he he0 U V hUV n pseudoArcLeftBase ∉
        interior (range (twoEndPieceMap e he he0 U V hUV n)) := by
    rw [hleft]
    exact not_mem_interior_piece_of_preimage_eq_singleton e he he0
      (continuous_twoEndPieceMap e he he0 U V hUV (n - 1)) hpre_left
  have hright : twoEndPieceMap e he he0 U V hUV n pseudoArcRightBase =
      twoEndPieceMap e he he0 U V hUV (n + 1) pseudoArcLeftBase :=
    twoEndPieceMap_right_eq_succ_left e he he0 U V hUV n
  have hpre_right : twoEndPieceMap e he he0 U V hUV (n + 1) ⁻¹'
      range (twoEndPieceMap e he he0 U V hUV n) = {pseudoArcLeftBase} := by
    ext y
    constructor
    · rintro ⟨z, hz⟩
      have hcz : chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) n z =
          chainPieceEmbed (oddChainIdx U V) (twoEndSeq U V) (n + 1) y := congrArg Subtype.val hz
      rcases (chainPieceEmbed_eq_iff hcz).2 with ⟨hbad, _⟩ | ⟨_, _, hy⟩ | ⟨hbad, _⟩
      · omega
      · exact mem_singleton_iff.mpr hy
      · omega
    · intro hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨pseudoArcRightBase, hright⟩
  have hright_not_int :
      twoEndPieceMap e he he0 U V hUV n pseudoArcRightBase ∉
        interior (range (twoEndPieceMap e he he0 U V hUV n)) := by
    rw [hright]
    exact not_mem_interior_piece_of_preimage_eq_singleton e he he0
      (continuous_twoEndPieceMap e he he0 U V hUV (n + 1)) hpre_right
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨subset_closure (mem_range_self _), hleft_not_int⟩
  · exact ⟨subset_closure (mem_range_self _), hright_not_int⟩

private lemma twoEnd_strip_eq_chain (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    chainVal e he he0 ⁻¹' openChainStrip (oddChainIdx U V) = twoEndChainSub e he he0 U V := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases mem_qBaseSub_or_exists_piece e he he0 x with ⟨q, rfl⟩ | ⟨k', n', y, rfl⟩ |
        ⟨U', V', hU'V', n', y, rfl⟩
    · rw [Set.mem_preimage, chainVal_qSub] at hx
      have hr := r_pos_of_mem_openChainStrip hx
      rw [qEmbed_r] at hr
      exact False.elim (by simp at hr)
    · rw [Set.mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openChainStrip_iff] at hx
      exact False.elim (evenChainIdx_ne_oddChainIdx k' U V hx)
    · rw [Set.mem_preimage, chainVal_twoEndPieceMap, chainPieceEmbed_mem_openChainStrip_iff] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (oddChainIdx_injective hx)
      exact range_twoEndPieceMap_subset_twoEndChainSub e he he0 U' V' hU'V' n' (mem_range_self y)
  · rcases (mem_twoEndChainSub_iff e he he0 hUV).mp hx with ⟨n, y, rfl⟩
    rw [Set.mem_preimage, chainVal_twoEndPieceMap, chainPieceEmbed_mem_openChainStrip_iff]

/-- Each two-ended chain `twoEndChainSub e he he0 U V` is open in `ChainSpace` when
`Disjoint (closure U.toSet) (closure V.toSet)`. -/
theorem isOpen_twoEndChainSub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    IsOpen (twoEndChainSub e he he0 U V) := by
  rw [← twoEnd_strip_eq_chain e he he0 U V hUV]
  exact (isOpen_openChainStrip (oddChainIdx U V)).preimage (continuous_chainVal e he he0)

/-- The frontier in `ChainSpace` of `twoEndChainSub e he he0 U V` equals
`qSub e he he0 '' (closure U.toSet ∪ closure V.toSet)` when
`Disjoint (closure U.toSet) (closure V.toSet)`. -/
theorem frontier_twoEndChainSub (U V : CubeBox)
    (hUV : Disjoint (closure U.toSet) (closure V.toSet)) :
    frontier (twoEndChainSub e he he0 U V) =
      qSub e he he0 '' (closure U.toSet ∪ closure V.toSet) := by
  rw [frontier, (isOpen_twoEndChainSub e he he0 U V hUV).interior_eq,
    closure_twoEndChainSub e he he0 U V hUV, union_sdiff_left]
  exact ((twoEndChainSub_disjoint_qBaseSub e he he0 U V).symm.mono_left
    (image_subset_range _ _)).sdiff_eq_left

/-- Every subcontinuum of `ChainSpace e he he0` meeting both `oneEndChainSub k` and its
complement contains all of `qSub '' chainCover k`. -/
theorem oneEndChainSub_escape {k : ℕ} {E : Set (ChainSpace e he he0)} (hE : IsContinuum E)
    (hinter : (E ∩ oneEndChainSub e he he0 k).Nonempty)
    (hcompl : (E ∩ (oneEndChainSub e he he0 k)ᶜ).Nonempty) :
    qSub e he he0 '' chainCover e he he0 k ⊆ E := by
  obtain ⟨w, hwE, hwA⟩ := hinter
  obtain ⟨n₀, y₀, hy₀⟩ := (mem_oneEndChainSub_iff e he he0).mp hwA
  have hstep : ∀ n ≥ n₀ + 1, oneEndPieceMap e he he0 k n pseudoArcLeftBase ∈ E := by
    intro n hn
    by_cases hweq : w = oneEndPieceMap e he he0 k n pseudoArcLeftBase
    · exact hweq ▸ hwE
    · let F : Set (ChainSpace e he he0) :=
        ⋃ j ∈ Finset.range n, range (oneEndPieceMap e he he0 k j)
      let U : Set (ChainSpace e he he0) :=
        chainVal e he he0 ⁻¹' openLeftRay (evenChainIdx k) (n : ℤ)
      have hUo : IsOpen U := (isOpen_openLeftRay _ _).preimage (continuous_chainVal e he he0)
      have hFcl : IsClosed F := (Finset.finite_toSet _).isClosed_biUnion fun j _ ↦
        isClosed_range_of_compact (continuous_oneEndPieceMap e he he0 k j)
      have hU_sub : U ⊆ F := by
        intro x hxU
        rcases mem_qBaseSub_or_exists_piece e he he0 x with ⟨q, rfl⟩ | ⟨k', j', y', rfl⟩ |
            ⟨U', V', _, j', y', rfl⟩
        · rw [Set.mem_preimage, chainVal_qSub] at hxU
          have hr := r_pos_of_mem_openLeftRay hxU
          rw [qEmbed_r] at hr
          exact False.elim (by simp at hr)
        · rw [Set.mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openLeftRay_iff]
            at hxU
          obtain ⟨hm, hlt⟩ := hxU
          obtain rfl := evenChainIdx_injective hm
          push_cast at hlt
          have hj_lt : j' < n := by
            have := unitInterval.nonneg (arcParam y')
            have hreal : (j' : ℝ) < (n : ℝ) := by linarith
            exact_mod_cast hreal
          exact mem_iUnion₂.mpr ⟨j', Finset.mem_range.mpr hj_lt, y', rfl⟩
        · rw [Set.mem_preimage, chainVal_twoEndPieceMap, chainPieceEmbed_mem_openLeftRay_iff]
            at hxU
          exact False.elim (evenChainIdx_ne_oddChainIdx k U' V' hxU.1.symm)
      have hwU : w ∈ U := by
        rw [← hy₀, Set.mem_preimage, chainVal_oneEndPieceMap]
        refine chainPieceEmbed_mem_openLeftRay_iff.mpr ⟨rfl, ?_⟩
        push_cast
        by_cases hlast : n₀ = n - 1
        · have hy_ne : y₀ ≠ pseudoArcRightBase := fun hq ↦ hweq (by
            rw [← hy₀, hlast, hq]
            simpa [show n - 1 + 1 = n by omega] using
              oneEndPieceMap_right_eq_succ_left e he he0 k (n - 1))
          have h1 : (arcParam y₀ : ℝ) < 1 :=
            lt_of_le_of_ne (unitInterval.le_one _) fun h ↦
              hy_ne (arcParam_eq_one_iff.mp (Subtype.ext h))
          have : (n₀ : ℝ) + 1 = (n : ℝ) := by exact_mod_cast show n₀ + 1 = n by omega
          linarith
        · have hn₀_lt : (n₀ : ℝ) + 1 < (n : ℝ) := by
            exact_mod_cast show n₀ + 1 < n by omega
          linarith [unitInterval.le_one (arcParam y₀)]
      have hU_in_A : U ⊆ oneEndChainSub e he he0 k := fun _ hx ↦
        (mem_oneEndChainSub_iff e he he0).mpr <|
          let ⟨j, _, hj⟩ := mem_iUnion₂.mp (hU_sub hx)
          ⟨j, hj⟩
      obtain ⟨v, hvE, hvA⟩ := hcompl
      have hnot : ¬ E ⊆ U := fun hsub ↦ hvA (hU_in_A (hsub hvE))
      obtain ⟨z, hzC, hzF, hzU⟩ := exists_mem_sdiff_connectedComponentIn_of_isClosed
        hE.isClosed hE.isConnected hUo hFcl hU_sub ⟨hwE, hwU⟩ hnot
      have hzE : z ∈ E := (connectedComponentIn_subset _ _ hzC).1
      rcases mem_iUnion₂.mp hzF with ⟨j, hj, y', hy'⟩
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hge : (n : ℝ) ≤ (j : ℝ) + (arcParam y' : ℝ) := by
        by_contra hlt
        apply hzU
        rw [← hy', Set.mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openLeftRay_iff]
        refine ⟨rfl, ?_⟩
        push_cast
        exact not_le.mp hlt
      have hj_eq : j = n - 1 := by
        have h1 : (j : ℝ) + 1 ≥ (n : ℝ) := by linarith [unitInterval.le_one (arcParam y')]
        have : n ≤ j + 1 := by exact_mod_cast h1
        omega
      have hy'_eq : y' = pseudoArcRightBase := by
        have hval : (arcParam y' : ℝ) = 1 := by
          have : (j : ℝ) + 1 = (n : ℝ) := by exact_mod_cast show j + 1 = n by omega
          linarith [unitInterval.le_one (arcParam y')]
        exact arcParam_eq_one_iff.mp (Subtype.ext hval)
      have hz_eq : z = oneEndPieceMap e he he0 k n pseudoArcLeftBase := by
        rw [← hy', hj_eq, hy'_eq]
        simpa [show n - 1 + 1 = n by omega] using
          oneEndPieceMap_right_eq_succ_left e he he0 k (n - 1)
      exact hz_eq ▸ hzE
  exact qSub_image_subset_of_pieceLeft e he he0 hE.isClosed (evenChainIdx k)
    (oneEndSeq e he he0 k) (fun m : ℕ ↦ ((m + (n₀ + 1) : ℕ) : ℤ))
    (fun m : ℕ ↦ oneEndSeq e he he0 k ((m + (n₀ + 1) : ℕ) : ℤ)) (chainCover e he he0 k)
    (fun m ↦ oneEndSet_subset_chainSpaceSet e he he0 k
      ((mem_oneEndSet_iff e he he0).mpr ⟨m + (n₀ + 1), mem_range_self _⟩))
    (fun m ↦ hstep (m + (n₀ + 1)) (by omega))
    (fun _ ↦ rfl)
    (fun m ↦ by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.le_add_right m (n₀ + 1))
    (dense_tail_shift (oneEndSeq_dense e he he0 k) (n₀ + 1))

/-- Every subcontinuum of `ChainSpace e he he0` meeting both `twoEndChainSub U V` and its
complement contains either `qSub '' closure U.toSet` or `qSub '' closure V.toSet`. -/
theorem twoEndChainSub_escape {U V : CubeBox}
    (hUV : Disjoint (closure U.toSet) (closure V.toSet))
    {E : Set (ChainSpace e he he0)} (hE : IsContinuum E)
    (hinter : (E ∩ twoEndChainSub e he he0 U V).Nonempty)
    (hcompl : (E ∩ (twoEndChainSub e he he0 U V)ᶜ).Nonempty) :
    qSub e he he0 '' closure U.toSet ⊆ E ∨ qSub e he he0 '' closure V.toSet ⊆ E := by
  obtain ⟨w, hwE, hwB⟩ := hinter
  obtain ⟨n₀, y₀, hy₀⟩ := (mem_twoEndChainSub_iff e he he0 hUV).mp hwB
  by_cases hpos_ray : ∀ n : ℤ, n₀ + 1 ≤ n → twoEndPieceMap e he he0 U V hUV n pseudoArcLeftBase ∈ E
  · left
    let offset : ℕ := (n₀ + 1).natAbs
    refine qSub_image_subset_of_pieceLeft e he he0 hE.isClosed (oddChainIdx U V)
      (twoEndSeq U V) (fun k : ℕ ↦ ((k + offset : ℕ) : ℤ)) (fun k : ℕ ↦ boxPosSeq U (k + offset))
      (closure U.toSet)
      (fun k ↦ twoEndSet_subset_chainSpaceSet e he he0 U V hUV
        (mem_twoEndSet_iff.mpr ⟨((k + offset : ℕ) : ℤ), mem_range_self _⟩))
      (fun k ↦ hpos_ray ((k + offset : ℕ) : ℤ) (by
        rcases Int.natAbs_eq (n₀ + 1) with ha | ha <;>
          exact_mod_cast (by omega : n₀ + 1 ≤ k + offset)))
      (fun k ↦ twoEndSeq_nonneg U V (k + offset))
      (fun k ↦ by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.le_add_right k offset)
      (dense_tail_shift (boxPosSeq_dense U) offset)
  · right
    push Not at hpos_ray
    obtain ⟨N, hN_ge, hN_notMem⟩ := hpos_ray
    have hneg_ray : ∀ M : ℤ, M ≤ n₀ →
        twoEndPieceMap e he he0 U V hUV M pseudoArcLeftBase ∈ E := by
      intro M hMn
      by_cases hweq : w = twoEndPieceMap e he he0 U V hUV M pseudoArcLeftBase
      · exact hweq ▸ hwE
      · let F : Set (ChainSpace e he he0) :=
          ⋃ j ∈ Finset.Ico M N, range (twoEndPieceMap e he he0 U V hUV j)
        let B : Set (ChainSpace e he he0) :=
          chainVal e he he0 ⁻¹' openBand (oddChainIdx U V) M N
        have hBo : IsOpen B := (isOpen_openBand _ _ _).preimage (continuous_chainVal e he he0)
        have hFcl : IsClosed F := (Finset.finite_toSet _).isClosed_biUnion fun j _ ↦
          isClosed_range_of_compact (continuous_twoEndPieceMap e he he0 U V hUV j)
        have hB_sub : B ⊆ F := by
          intro x hxB
          rcases mem_qBaseSub_or_exists_piece e he he0 x with ⟨q, rfl⟩ | ⟨k', j', y', rfl⟩ |
              ⟨U', V', _, j', y', rfl⟩
          · rw [Set.mem_preimage, chainVal_qSub] at hxB
            have hr := r_pos_of_mem_openBand hxB
            rw [qEmbed_r] at hr
            exact False.elim (by simp at hr)
          · rw [Set.mem_preimage, chainVal_oneEndPieceMap, chainPieceEmbed_mem_openBand_iff]
              at hxB
            exact False.elim (evenChainIdx_ne_oddChainIdx k' U V hxB.1)
          · rw [Set.mem_preimage, chainVal_twoEndPieceMap, chainPieceEmbed_mem_openBand_iff]
              at hxB
            obtain ⟨hm, hgt, hlt⟩ := hxB
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (oddChainIdx_injective hm)
            have hj_ge : M ≤ j' := by
              have := unitInterval.le_one (arcParam y')
              by_contra hbad
              have hle : (j' : ℝ) + 1 ≤ (M : ℝ) := by
                exact_mod_cast Int.lt_iff_add_one_le.mp (not_le.mp hbad)
              linarith
            have hj_lt : j' < N := by
              have := unitInterval.nonneg (arcParam y')
              have hreal : (j' : ℝ) < (N : ℝ) := by linarith
              exact_mod_cast hreal
            exact mem_iUnion₂.mpr ⟨j', Finset.mem_Ico.mpr ⟨hj_ge, hj_lt⟩, y', rfl⟩
        have hwB' : w ∈ B := by
          rw [← hy₀, Set.mem_preimage, chainVal_twoEndPieceMap]
          refine chainPieceEmbed_mem_openBand_iff.mpr ⟨rfl, ?_, ?_⟩
          · by_cases hMn_eq : M = n₀
            · subst hMn_eq
              have hy_ne : y₀ ≠ pseudoArcLeftBase := fun hp ↦ hweq (by rw [← hy₀, hp])
              have h0 : 0 < (arcParam y₀ : ℝ) :=
                lt_of_le_of_ne (unitInterval.nonneg _) fun h ↦
                  hy_ne (arcParam_eq_zero_iff.mp (Subtype.ext h.symm))
              linarith
            · have : (M : ℝ) < (n₀ : ℝ) := by exact_mod_cast lt_of_le_of_ne hMn hMn_eq
              linarith [unitInterval.nonneg (arcParam y₀)]
          · by_cases hNn_eq : N = n₀ + 1
            · have hy_ne : y₀ ≠ pseudoArcRightBase := fun hq ↦ hN_notMem (by
                have hsucc : twoEndPieceMap e he he0 U V hUV n₀ pseudoArcRightBase =
                    twoEndPieceMap e he he0 U V hUV N pseudoArcLeftBase := by
                  simpa [hNn_eq] using twoEndPieceMap_right_eq_succ_left e he he0 U V hUV n₀
                rwa [← hsucc, ← hq, hy₀])
              have h1 : (arcParam y₀ : ℝ) < 1 :=
                lt_of_le_of_ne (unitInterval.le_one _) fun h ↦
                  hy_ne (arcParam_eq_one_iff.mp (Subtype.ext h))
              have : (n₀ : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hNn_eq.symm
              linarith
            · have : (n₀ : ℝ) + 1 < (N : ℝ) := by
                exact_mod_cast lt_of_le_of_ne hN_ge (Ne.symm hNn_eq)
              linarith [unitInterval.le_one (arcParam y₀)]
        have hB_in_B : B ⊆ twoEndChainSub e he he0 U V := fun _ hx ↦
          (mem_twoEndChainSub_iff e he he0 hUV).mpr <|
            let ⟨j, _, hj⟩ := mem_iUnion₂.mp (hB_sub hx)
            ⟨j, hj⟩
        obtain ⟨v, hvE, hvB⟩ := hcompl
        have hnot : ¬ E ⊆ B := fun hsub ↦ hvB (hB_in_B (hsub hvE))
        obtain ⟨z, hzC, hzF, hzB⟩ := exists_mem_sdiff_connectedComponentIn_of_isClosed
          hE.isClosed hE.isConnected hBo hFcl hB_sub ⟨hwE, hwB'⟩ hnot
        have hzE : z ∈ E := (connectedComponentIn_subset _ _ hzC).1
        rcases mem_iUnion₂.mp hzF with ⟨j, hj, y', hy'⟩
        have hj_ge : M ≤ j := (Finset.mem_Ico.mp hj).1
        have hj_lt : j < N := (Finset.mem_Ico.mp hj).2
        have h_or : (j : ℝ) + (arcParam y' : ℝ) ≤ (M : ℝ) ∨
            (N : ℝ) ≤ (j : ℝ) + (arcParam y' : ℝ) := by
          by_contra hmid
          rw [not_or, not_le, not_le] at hmid
          apply hzB
          rw [← hy', Set.mem_preimage, chainVal_twoEndPieceMap]
          exact chainPieceEmbed_mem_openBand_iff.mpr ⟨rfl, hmid.1, hmid.2⟩
        rcases h_or with hleft | hright
        · have hjM : j = M := by
            have : (j : ℝ) ≤ (M : ℝ) := by linarith [unitInterval.nonneg (arcParam y')]
            have : j ≤ M := by exact_mod_cast this
            omega
          have hy'_eq : y' = pseudoArcLeftBase := by
            have h0 : (arcParam y' : ℝ) = 0 := by
              have : (j : ℝ) = (M : ℝ) := by exact_mod_cast hjM
              linarith [unitInterval.nonneg (arcParam y')]
            exact arcParam_eq_zero_iff.mp (Subtype.ext h0)
          have hzeq : z = twoEndPieceMap e he he0 U V hUV M pseudoArcLeftBase := by
            rw [← hy', hjM, hy'_eq]
          exact hzeq ▸ hzE
        · have hjN : j = N - 1 := by
            have : (N : ℝ) ≤ (j : ℝ) + 1 := by linarith [unitInterval.le_one (arcParam y')]
            have : N ≤ j + 1 := by exact_mod_cast this
            omega
          have hy'_eq : y' = pseudoArcRightBase := by
            have h1 : (arcParam y' : ℝ) = 1 := by
              have : (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast show j + 1 = N by omega
              linarith [unitInterval.le_one (arcParam y')]
            exact arcParam_eq_one_iff.mp (Subtype.ext h1)
          have hzeq : z = twoEndPieceMap e he he0 U V hUV N pseudoArcLeftBase := by
            rw [← hy', hjN, hy'_eq]
            simpa [show (N - 1) + 1 = N by omega] using
              twoEndPieceMap_right_eq_succ_left e he he0 U V hUV (N - 1)
          exact False.elim (hN_notMem (hzeq ▸ hzE))
    let offset : ℕ := n₀.natAbs + 1
    exact qSub_image_subset_of_pieceLeft e he he0 hE.isClosed (oddChainIdx U V)
      (twoEndSeq U V) (fun k : ℕ ↦ -((k + offset : ℕ) : ℤ) - 1)
      (fun k : ℕ ↦ boxPosSeq V (k + offset)) (closure V.toSet)
      (fun k ↦ twoEndSet_subset_chainSpaceSet e he he0 U V hUV
        (mem_twoEndSet_iff.mpr ⟨-((k + offset : ℕ) : ℤ) - 1, mem_range_self _⟩))
      (fun k ↦ hneg_ray (-((k + offset : ℕ) : ℤ) - 1) (by
        rcases Int.natAbs_eq n₀ with ha | ha <;>
          exact_mod_cast (by omega : -((k + offset : ℕ) : ℤ) - 1 ≤ n₀)))
      (fun k ↦ twoEndSeq_neg U V (k + offset))
      (fun k ↦ by
        have hid : ((-((k + offset : ℕ) : ℤ) - 1 : ℤ) : ℝ) =
            -(((k + offset : ℕ) : ℝ) + 1) := by
          push_cast
          ring
        rw [hid, abs_neg, abs_of_nonneg (by positivity)]
        have : (k : ℝ) ≤ (k + offset : ℕ) := by exact_mod_cast Nat.le_add_right k offset
        linarith)
      (dense_tail_shift (boxPosSeq_dense V) offset)

end ChainTopologyAndBoundaries

end Papers.arxiv_2212_07077
