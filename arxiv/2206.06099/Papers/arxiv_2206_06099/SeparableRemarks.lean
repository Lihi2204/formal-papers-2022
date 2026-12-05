module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Mitrofanov, "Total orders on compact
   metric spaces and covering dimension", arXiv:2206.06099, https://arxiv.org/abs/2206.06099v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2206_06099.Defs
import PaperLib.Topology.Dimension.InductiveDimension
import PaperLib.Topology.Dimension.MetricCompactification
import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.PiLex
import Papers.arxiv_2206_06099.TheoremB

/-! # Separable Metric Remarks and Totally Separated Spaces

Formalizes Section 5 (Subsections 5.1 and 5.2) of `arXiv:2206.06099v1`, extending Theorem B to
arbitrary separable metric spaces via Hurewicz's dimension-preserving compactification and proving
that every totally separated separable metric space admits a total order with snake number at most
`1` via countable clopen separation and the lexicographic order on binary sequences. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2206_06099.theoremB_separable`: extension of Theorem B to separable metric
  spaces satisfying `HasCoveringDimLE M s`.
- `Papers.arxiv_2206_06099.theoremB_separable_coveringDim`: formulation in terms of
  `coveringDim M ≤ s`.
- `Papers.arxiv_2206_06099.coveringDim_eq_zero_and_snakeNumber_of_compact_totallySeparated`:
  nonempty compact totally separated metric spaces have `coveringDim M = 0` and admit an order of
  snake number at most `1`.
- `Papers.arxiv_2206_06099.exists_order_snakeNumber_le_one_of_totallySeparated` and
  `Papers.arxiv_2206_06099.exists_order_snakeNumber_eq_one_of_totallySeparated`: binary-sequence
  lexicographic order on totally separated separable metric spaces with snake number at most `1`
  (and equal to `1` when `M` is nontrivial).
- `Papers.arxiv_2206_06099.exists_order_snakeNumber_eq_one_rat` and
  `Papers.arxiv_2206_06099.exists_order_snakeNumber_eq_one_cantorSet`: concrete witnesses on `ℚ`
  and `cantorSet`.
-/

public section

namespace Papers.arxiv_2206_06099

open TopologicalSpace

/-! ### Extension of Theorem B to separable metric spaces -/

/-- Every separable metric space `M` with `HasCoveringDimLE M s` admits a total order `T` with
`snakeNumber M T ≤ 2 * s + 1`. -/
theorem theoremB_separable {M : Type*} [MetricSpace M] [SeparableSpace M] {s : ℕ}
    (hs : HasCoveringDimLE M s) :
    ∃ T : LinearOrder M, snakeNumber M T ≤ ((2 * s + 1 : ℕ) : ℕ∞) := by
  obtain ⟨Z, instMetricZ, instCompactZ, j, hj_emb, _, hZ_dim⟩ :=
    exists_compactMetric_denseEmbedding_hasCoveringDimLE hs
  obtain ⟨T_Z, hT_Z⟩ := theoremB hZ_dim
  let _ := T_Z
  let T : LinearOrder M := LinearOrder.lift' j hj_emb.injective
  refine ⟨T, (snakeNumber_le_of_continuous (T_X := T) (T_Y := T_Z) hj_emb.continuous ?_).trans
    hT_Z⟩
  intro x y hxy
  exact hxy

/-- Every separable metric space `M` with `coveringDim M ≤ s` admits a total order `T` with
`snakeNumber M T ≤ 2 * s + 1`. -/
theorem theoremB_separable_coveringDim {M : Type*} [MetricSpace M] [SeparableSpace M]
    {s : ℕ} (hs : coveringDim M ≤ (s : WithBot ℕ∞)) :
    ∃ T : LinearOrder M, snakeNumber M T ≤ ((2 * s + 1 : ℕ) : ℕ∞) :=
  theoremB_separable (coveringDim_le_iff.mp hs)

/-! ### Totally separated separable metric spaces -/

/-- Every nonempty compact totally separated metric space has covering dimension `0` and admits a
total order with snake number at most `1`. -/
theorem coveringDim_eq_zero_and_snakeNumber_of_compact_totallySeparated
    (M : Type*) [MetricSpace M] [CompactSpace M] [Nonempty M] [TotallySeparatedSpace M] :
    coveringDim M = 0 ∧ ∃ T : LinearOrder M, snakeNumber M T ≤ 1 := by
  have htd : TotallyDisconnectedSpace M := inferInstance
  have hz : ZeroDimensionalSpace M :=
    (zeroDimensionalSpace_iff_totallyDisconnectedSpace (X := M)).mpr htd
  have hdim : coveringDim M = 0 := coveringDim_eq_zero_of_zeroDimensionalSpace M
  refine ⟨hdim, ?_⟩
  simpa using theoremB_coveringDim (M := M) (s := 0) hdim.le

private lemma exists_countable_clopen_separating (M : Type*)
    [MetricSpace M] [SeparableSpace M] [TotallySeparatedSpace M] :
    ∃ U : ℕ → Set M, (∀ i, IsClopen (U i)) ∧
      ∀ ⦃x y : M⦄, x ≠ y → ∃ i : ℕ, x ∈ U i ∧ y ∉ U i := by
  have : SecondCountableTopology M := UniformSpace.secondCountable_of_separable M
  let D : Set (M × M) := {p : M × M | p.1 ≠ p.2}
  by_cases hD : IsEmpty D
  · refine ⟨fun _ => ∅, fun _ => isClopen_empty, fun x y hxy => ?_⟩
    exact False.elim (hD.false ⟨(x, y), hxy⟩)
  · rw [not_isEmpty_iff] at hD
    choose W hW_clopen hW_mem hW_nmem using fun p : D =>
      exists_isClopen_of_totally_separated p.2
    let O : D → Set D := fun p => Subtype.val ⁻¹' (W p ×ˢ (W p)ᶜ)
    have hO_open : ∀ p : D, IsOpen (O p) := fun p =>
      ((hW_clopen p).isOpen.prod (hW_clopen p).compl.isOpen).preimage continuous_subtype_val
    have hO_cov : (⋃ p : D, O p) = Set.univ := by
      refine Set.eq_univ_of_forall fun q => Set.mem_iUnion.mpr ⟨q, ?_⟩
      exact ⟨hW_mem q, hW_nmem q⟩
    obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable O hO_open
    have hS_ne : S.Nonempty := by
      obtain ⟨q₀⟩ := hD
      have hq₀ : q₀ ∈ ⋃ p ∈ S, O p := by
        rw [hS_cov, hO_cov]
        trivial
      obtain ⟨p, hpS, -⟩ := Set.mem_iUnion₂.mp hq₀
      exact ⟨p, hpS⟩
    obtain ⟨g, hg⟩ := hS_count.exists_eq_range hS_ne
    refine ⟨fun i => W (g i), fun i => hW_clopen (g i), fun x y hxy => ?_⟩
    let q : D := ⟨(x, y), hxy⟩
    have hq : q ∈ ⋃ p ∈ S, O p := by
      rw [hS_cov, hO_cov]
      trivial
    obtain ⟨p, hpS, hqp⟩ := Set.mem_iUnion₂.mp hq
    rw [hg] at hpS
    obtain ⟨i, rfl⟩ := hpS
    exact ⟨i, hqp.1, hqp.2⟩

/-- Every totally separated separable metric space admits a total order `T` with
`snakeNumber M T ≤ 1`. -/
theorem exists_order_snakeNumber_le_one_of_totallySeparated (M : Type*)
    [MetricSpace M] [SeparableSpace M] [TotallySeparatedSpace M] :
    ∃ T : LinearOrder M, snakeNumber M T ≤ 1 := by
  classical
  obtain ⟨U, hU_clopen, hU_sep⟩ := exists_countable_clopen_separating M
  let c : M → (ℕ → Bool) := fun x i => decide (x ∈ U i)
  have hc_inj : Function.Injective c := by
    intro x y hxy
    by_contra hne
    obtain ⟨i, hxi, hyi⟩ := hU_sep hne
    have hi := congr_fun hxy i
    simp [c, hxi, hyi] at hi
  let T : LinearOrder M := LinearOrder.lift' (fun x => toLex (c x)) (toLex.injective.comp hc_inj)
  refine ⟨T, snakeNumber_le_iff.mpr fun x y hxy => ?_⟩
  have hne : ∃ i, c x i ≠ c y i := Function.ne_iff.mp (hc_inj.ne hxy)
  let k : ℕ := Nat.find hne
  have hk_lt : ∀ j < k, c x j = c y j := fun j hj => not_not.mp (Nat.find_min hne hj)
  have hk_ne : c x k ≠ c y k := Nat.find_spec hne
  let V : M → Set M := fun z =>
    ⋂ j ∈ Finset.range (k + 1), if z ∈ U j then U j else (U j)ᶜ
  have hV_open : ∀ z : M, IsOpen (V z) := fun z =>
    (Finset.finite_toSet _).isOpen_biInter fun j _ => by
      split_ifs
      · exact (hU_clopen j).isOpen
      · exact (hU_clopen j).compl.isOpen
  have hV_mem : ∀ z : M, z ∈ V z := fun z => by
    refine Set.mem_iInter₂.mpr fun j _ => ?_
    split_ifs with hz
    · exact hz
    · exact hz
  obtain ⟨rx, hrx_pos, hrx_ball⟩ := Metric.isOpen_iff.mp (hV_open x) x (hV_mem x)
  obtain ⟨ry, hry_pos, hry_ball⟩ := Metric.isOpen_iff.mp (hV_open y) y (hV_mem y)
  let r : ℝ := min rx ry
  have hr_pos : 0 < r := lt_min hrx_pos hry_pos
  have hball_eq : ∀ (z a : M), a ∈ V z → ∀ j ≤ k, c a j = c z j := by
    intro z a ha j hj
    have haj := Set.mem_iInter₂.mp ha j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    by_cases hz : z ∈ U j
    · simp only [hz, ↓reduceIte] at haj
      simp [c, hz, haj]
    · simp only [hz, ↓reduceIte] at haj
      have hna : a ∉ U j := haj
      simp [c, hz, hna]
  have ha_eq : ∀ a ∈ Metric.ball x r, ∀ j ≤ k, c a j = c x j := fun a ha =>
    hball_eq x a (hrx_ball (Metric.ball_subset_ball (min_le_left rx ry) ha))
  have hb_eq : ∀ b ∈ Metric.ball y r, ∀ j ≤ k, c b j = c y j := fun b hb =>
    hball_eq y b (hry_ball (Metric.ball_subset_ball (min_le_right rx ry) hb))
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · refine snakeNumberPair_le_one_of_exists_ball_lt ⟨r, hr_pos, fun a ha b hb => ?_⟩
    change Pi.Lex (· < ·) (· < ·) (c a) (c b)
    refine ⟨k, fun j hj => ?_, ?_⟩
    · rw [ha_eq a ha j hj.le, hb_eq b hb j hj.le, hk_lt j hj]
    · rw [ha_eq a ha k le_rfl, hb_eq b hb k le_rfl]
      exact hlt
  · have h0 : snakeNumberPair T x y = 0 := by
      refine snakeNumberPair_eq_zero_of_exists_ball_gt ⟨r, hr_pos, fun a ha b hb => ?_⟩
      change Pi.Lex (· < ·) (· < ·) (c b) (c a)
      refine ⟨k, fun j hj => ?_, ?_⟩
      · rw [ha_eq a ha j hj.le, hb_eq b hb j hj.le, hk_lt j hj]
      · rw [ha_eq a ha k le_rfl, hb_eq b hb k le_rfl]
        exact hgt
    rw [h0]
    exact zero_le

/-- Every nontrivial totally separated separable metric space admits a total order `T` with
`snakeNumber M T = 1`. -/
theorem exists_order_snakeNumber_eq_one_of_totallySeparated (M : Type*)
    [MetricSpace M] [SeparableSpace M] [TotallySeparatedSpace M] [Nontrivial M] :
    ∃ T : LinearOrder M, snakeNumber M T = 1 := by
  obtain ⟨T, hT⟩ := exists_order_snakeNumber_le_one_of_totallySeparated M
  exact ⟨T, le_antisymm hT (one_le_snakeNumber_of_nontrivial T)⟩

/-! ### Concrete intended-domain witnesses -/

/-- The rational numbers `ℚ` (a non-compact separable metric space) admit a total order `T` with
`snakeNumber ℚ T = 1`. -/
theorem exists_order_snakeNumber_eq_one_rat :
    ∃ T : LinearOrder ℚ, snakeNumber ℚ T = 1 := by
  have : TotallySeparatedSpace ℚ := by
    rw [totallySeparatedSpace_iff_exists_isClopen]
    intro x y hxy
    have hcont : Continuous (fun q : ℚ => (q : ℝ)) := Rat.continuous_coe_real
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨r, hr_irr, hxr, hry⟩ := exists_irrational_btwn (Rat.cast_lt.mpr hlt)
      let U : Set ℚ := {q : ℚ | (q : ℝ) < r}
      have hUc : U = {q : ℚ | (q : ℝ) ≤ r} := by
        ext q
        simp only [U, Set.mem_ofPred_eq]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun hqr => hr_irr ⟨q, hqr⟩⟩
      refine ⟨U, ⟨?_, ?_⟩, hxr, ?_⟩
      · rw [hUc]
        exact isClosed_Iic.preimage hcont
      · exact isOpen_Iio.preimage hcont
      · simp only [U, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
        exact hry.le
    · obtain ⟨r, hr_irr, hyr, hrx⟩ := exists_irrational_btwn (Rat.cast_lt.mpr hgt)
      let U : Set ℚ := {q : ℚ | r < (q : ℝ)}
      have hUc : U = {q : ℚ | r ≤ (q : ℝ)} := by
        ext q
        simp only [U, Set.mem_ofPred_eq]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun hrq => hr_irr ⟨q, hrq.symm⟩⟩
      refine ⟨U, ⟨?_, ?_⟩, hrx, ?_⟩
      · rw [hUc]
        exact isClosed_Ici.preimage hcont
      · exact isOpen_Ioi.preimage hcont
      · simp only [U, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
        exact hyr.le
  exact exists_order_snakeNumber_eq_one_of_totallySeparated ℚ

/-- The ternary Cantor set admits a total order `T` with `snakeNumber cantorSet T = 1`. -/
theorem exists_order_snakeNumber_eq_one_cantorSet :
    ∃ T : LinearOrder cantorSet, snakeNumber cantorSet T = 1 := by
  have : Nontrivial cantorSet :=
    ⟨⟨⟨0, zero_mem_cantorSet⟩, ⟨1 / 4, quarter_mem_cantorSet⟩, by
      intro h
      have := congrArg Subtype.val h
      norm_num at this⟩⟩
  have : TotallySeparatedSpace cantorSet := by
    let _ : ZeroDimensionalSpace (ℕ → Bool) := zeroDimensionalSpace_cantor
    have hsep : TotallySeparatedSpace (ℕ → Bool) := inferInstance
    rw [totallySeparatedSpace_iff_exists_isClopen]
    intro x y hxy
    let e := cantorSetHomeomorphNatToBool
    obtain ⟨U, hU_clopen, hxU, hyU⟩ :=
      exists_isClopen_of_totally_separated (e.injective.ne hxy)
    exact ⟨e ⁻¹' U, hU_clopen.preimage e.continuous, hxU, hyU⟩
  exact exists_order_snakeNumber_eq_one_of_totallySeparated cantorSet

end Papers.arxiv_2206_06099

end
