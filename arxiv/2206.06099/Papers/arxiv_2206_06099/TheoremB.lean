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
public import Papers.arxiv_2206_06099.Defs
import PaperLib.Topology.Dimension.EuclideanDimension
import Mathlib.Order.RelClasses
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Upper Bound on Snake Number via Covering Dimension

Formalizes the upper bound from covering dimension to snake number: every compact metric space `M`
with `HasCoveringDimLE M s` (equivalently `coveringDim M ≤ s`) admits a total order `T` with
`snakeNumber M T ≤ 2 * s + 1`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2206_06099.exists_fin_open_cover_refinement`: finite open cover refinement with
  diameter at most `η` and local ball-intersection multiplicity at most `s + 1`.
- `Papers.arxiv_2206_06099.theoremB`: existence of a total order `T` with
  `snakeNumber M T ≤ 2 * s + 1` under `HasCoveringDimLE M s`.
- `Papers.arxiv_2206_06099.theoremB_coveringDim`: formulation in terms of `coveringDim M ≤ s`.
-/

public section

namespace Papers.arxiv_2206_06099

/-! ### Open cover refinement with bounded diameter and local multiplicity -/

/-- Given a finite open cover `U₀` of a nonempty compact metric space `M` with
`HasCoveringDimLE M s` and `η > 0`, there exists a finite open refinement `U₁` whose elements
have diameter at most `η` and such that every point admits a ball meeting at most `s + 1` sets
from `U₁`. -/
theorem exists_fin_open_cover_refinement {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s m₀ : ℕ} (hs : HasCoveringDimLE M s) (U₀ : Fin m₀ → Set M) (hU₀_open : ∀ j, IsOpen (U₀ j))
    (hU₀_cov : (⋃ j, U₀ j) = Set.univ) {η : ℝ} (hη : 0 < η) :
    ∃ (m₁ : ℕ) (U₁ : Fin m₁ → Set M) (f : Fin m₁ → Fin m₀),
      (∀ j, IsOpen (U₁ j)) ∧ (⋃ j, U₁ j) = Set.univ ∧ (∀ j, U₁ j ⊆ U₀ (f j)) ∧
      (∀ j, ∀ x ∈ U₁ j, ∀ y ∈ U₁ j, dist x y ≤ η) ∧
      ∀ x : M, ∃ r > 0, {j : Fin m₁ | (U₁ j ∩ Metric.ball x r).Nonempty}.ncard ≤ s + 1 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨k₀, -⟩ := Set.mem_iUnion.mp (hU₀_cov ▸ Set.mem_univ x₀)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_leb⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hU₀_open hU₀_cov.symm.subset
  let δ : ℝ := min δ₀ η
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hη
  obtain ⟨m₁, V, hV_open, hV_cov, hV_card, hV_diam⟩ :=
    Metric.hasCoveringDimLE_iff_forall_pos_exists_isOpen_cover.mp hs δ hδ_pos
  let f : Fin m₁ → Fin m₀ := fun j ↦
    if hj : (V j).Nonempty then
      (hδ₀_leb hj.some (Set.mem_univ hj.some)).choose
    else
      k₀
  have hV_sub : ∀ j, V j ⊆ U₀ (f j) := by
    intro j y hy
    have hj : (V j).Nonempty := ⟨y, hy⟩
    simp only [f, hj, ↓reduceDIte]
    have hball : Metric.ball hj.some δ₀ ⊆ U₀ (hδ₀_leb hj.some (Set.mem_univ hj.some)).choose :=
      (hδ₀_leb hj.some (Set.mem_univ hj.some)).choose_spec
    apply hball
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le (hV_diam j y hy hj.some hj.some_mem) (min_le_left δ₀ η)
  obtain ⟨r₀, hr₀_pos, hr₀_leb⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hV_open hV_cov.symm.subset
  let r : ℝ := min r₀ 1
  have hr_pos : 0 < r := lt_min hr₀_pos zero_lt_one
  have hr_le_one : r ≤ 1 := min_le_right r₀ 1
  have hr_leb : ∀ x : M, ∃ j : Fin m₁, Metric.ball x r ⊆ V j := by
    intro x
    obtain ⟨j, hj⟩ := hr₀_leb x (Set.mem_univ x)
    exact ⟨j, (Metric.ball_subset_ball (min_le_left r₀ 1)).trans hj⟩
  let U₁ : Fin m₁ → Set M := fun j ↦ {x : M | r / 2 < Metric.openIndicatorDist (V j) x}
  refine ⟨m₁, U₁, f, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact isOpen_Ioi.preimage (Metric.continuous_openIndicatorDist (V j))
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j, hj⟩ := hr_leb x
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    change r / 2 < Metric.openIndicatorDist (V j) x
    by_cases hV_univ : V j = Set.univ
    · rw [hV_univ, Metric.openIndicatorDist_univ]
      linarith
    · rw [Metric.openIndicatorDist_of_ne_univ hV_univ]
      have hcompl : (V j)ᶜ.Nonempty := Set.nonempty_compl.mpr hV_univ
      have hinf : r ≤ Metric.infDist x (V j)ᶜ := by
        rw [Metric.le_infDist hcompl]
        intro y hy
        by_contra hlt
        push Not at hlt
        exact hy (hj (Metric.mem_ball'.mpr hlt))
      linarith
  · intro j x hx
    have hpos : 0 < Metric.openIndicatorDist (V j) x := lt_trans (half_pos hr_pos) hx
    exact hV_sub j ((hV_open j).openIndicatorDist_pos_iff.mp hpos)
  · intro j x hx y hy
    have hxV : x ∈ V j :=
      (hV_open j).openIndicatorDist_pos_iff.mp (lt_trans (half_pos hr_pos) hx)
    have hyV : y ∈ V j :=
      (hV_open j).openIndicatorDist_pos_iff.mp (lt_trans (half_pos hr_pos) hy)
    exact le_trans (le_of_lt (hV_diam j x hxV y hyV)) (min_le_right δ₀ η)
  · intro x
    refine ⟨r / 2, half_pos hr_pos, ?_⟩
    have hsub :
        {j : Fin m₁ | (U₁ j ∩ Metric.ball x (r / 2)).Nonempty} ⊆ {j : Fin m₁ | x ∈ V j} := by
      intro j hj
      rcases hj with ⟨y, hyU, hyB⟩
      by_contra hxV
      have hV_univ : V j ≠ Set.univ := fun h ↦ hxV (by rw [Set.mem_ofPred_eq, h]; trivial)
      have hy_dist : r / 2 < Metric.infDist y (V j)ᶜ := by
        simpa [U₁, Metric.openIndicatorDist_of_ne_univ hV_univ] using hyU
      have hinf_le : Metric.infDist y (V j)ᶜ ≤ dist y x := Metric.infDist_le_dist_of_mem hxV
      have hyB' : dist y x < r / 2 := Metric.mem_ball.mp hyB
      linarith
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hV_card x)

/-! ### Inductive tower of covers and coherent rays -/

private structure CoverLevel (M : Type*) [MetricSpace M] (s i : ℕ) where
  m : ℕ
  U : Fin m → Set M
  isOpen : ∀ j, IsOpen (U j)
  cov : (⋃ j, U j) = Set.univ
  diam : ∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y ≤ (2⁻¹ : ℝ) ^ i
  mult : ∀ x : M, ∃ r > 0, {j : Fin m | (U j ∩ Metric.ball x r).Nonempty}.ncard ≤ s + 1

private structure CoverRefinement (M : Type*) [MetricSpace M] (s i : ℕ)
    (L : CoverLevel M s i) where
  next : CoverLevel M s (i + 1)
  parent : Fin next.m → Fin L.m
  subset : ∀ j, next.U j ⊆ L.U (parent j)

private noncomputable def baseCoverLevel {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) : CoverLevel M s 0 :=
  let h := exists_fin_open_cover_refinement hs (fun _ : Fin 1 ↦ Set.univ)
    (fun _ ↦ isOpen_univ) (Set.iUnion_const _) (by norm_num : (0 : ℝ) < (2⁻¹ : ℝ) ^ 0)
  { m := h.choose
    U := h.choose_spec.choose
    isOpen := h.choose_spec.choose_spec.choose_spec.1
    cov := h.choose_spec.choose_spec.choose_spec.2.1
    diam := h.choose_spec.choose_spec.choose_spec.2.2.2.1
    mult := h.choose_spec.choose_spec.choose_spec.2.2.2.2 }

private noncomputable def refineCoverLevel {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) (i : ℕ) (L : CoverLevel M s i) :
    CoverRefinement M s i L :=
  let h := exists_fin_open_cover_refinement hs L.U L.isOpen L.cov
    (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (i + 1))
  { next :=
      { m := h.choose
        U := h.choose_spec.choose
        isOpen := h.choose_spec.choose_spec.choose_spec.1
        cov := h.choose_spec.choose_spec.choose_spec.2.1
        diam := h.choose_spec.choose_spec.choose_spec.2.2.2.1
        mult := h.choose_spec.choose_spec.choose_spec.2.2.2.2 }
    parent := h.choose_spec.choose_spec.choose
    subset := h.choose_spec.choose_spec.choose_spec.2.2.1 }

private noncomputable def towerLevel {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) : ∀ i : ℕ, CoverLevel M s i
  | 0 => baseCoverLevel hs
  | i + 1 => (refineCoverLevel hs i (towerLevel hs i)).next

private noncomputable def towerParent {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) (i : ℕ) :
    Fin (towerLevel hs (i + 1)).m → Fin (towerLevel hs i).m :=
  (refineCoverLevel hs i (towerLevel hs i)).parent

private theorem towerParent_subset {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) (i : ℕ)
    (j : Fin (towerLevel hs (i + 1)).m) :
    (towerLevel hs (i + 1)).U j ⊆ (towerLevel hs i).U (towerParent hs i j) :=
  (refineCoverLevel hs i (towerLevel hs i)).subset j

private noncomputable def iterParent {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) (i : ℕ) :
    ∀ (j : ℕ), i ≤ j → Fin (towerLevel hs j).m → Fin (towerLevel hs i).m
  | 0, hij, v =>
      have hi : i = 0 := Nat.eq_zero_of_le_zero hij
      hi ▸ v
  | j + 1, hij, v =>
      if h : i = j + 1 then
        h ▸ v
      else
        iterParent hs i j (Nat.le_of_lt_succ (lt_of_le_of_ne hij h)) (towerParent hs j v)

private theorem iterParent_self {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) (i : ℕ) (hi : i ≤ i)
    (v : Fin (towerLevel hs i).m) : iterParent hs i i hi v = v := by
  cases i with
  | zero => rfl
  | succ i => simp [iterParent]

private theorem iterParent_step_left {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) (i : ℕ) :
    ∀ (j : ℕ) (hij : i + 1 ≤ j) (v : Fin (towerLevel hs j).m),
      towerParent hs i (iterParent hs (i + 1) j hij v) =
        iterParent hs i j (Nat.le_of_succ_le hij) v
  | 0, hij, _ => absurd hij (Nat.not_succ_le_zero i)
  | j + 1, hij, v => by
      by_cases h : i + 1 = j + 1
      · have hij_eq : i = j := Nat.succ.inj h
        subst hij_eq
        have hij' : i ≤ i + 1 := Nat.le_succ i
        have hne : i ≠ i + 1 := Nat.ne_of_lt (Nat.lt_succ_self i)
        rw [iterParent_self hs (i + 1) hij v]
        rw [iterParent, dite_eq_right hne, iterParent_self]
      · have hij' : i + 1 ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne hij h)
        have hne : i ≠ j + 1 := by omega
        have h_lhs : iterParent hs (i + 1) (j + 1) hij v =
            iterParent hs (i + 1) j hij' (towerParent hs j v) := by
          rw [iterParent, dite_eq_right h]
        have h_rhs : iterParent hs i (j + 1) (Nat.le_of_succ_le hij) v =
            iterParent hs i j (Nat.le_of_succ_le hij') (towerParent hs j v) := by
          rw [iterParent, dite_eq_right hne]
        rw [h_lhs, h_rhs, iterParent_step_left hs i j hij' (towerParent hs j v)]

private theorem iterParent_comp {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) (i j : ℕ) (hij : i ≤ j) :
    ∀ (k : ℕ) (hjk : j ≤ k) (v : Fin (towerLevel hs k).m),
      iterParent hs i j hij (iterParent hs j k hjk v) =
        iterParent hs i k (hij.trans hjk) v
  | 0, hjk, v => by
      have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
      have hi : i = 0 := Nat.eq_zero_of_le_zero (hj ▸ hij)
      subst hj; subst hi; rfl
  | k + 1, hjk, v => by
      by_cases hjk_eq : j = k + 1
      · subst hjk_eq
        rw [iterParent_self]
      · have hjk' : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hjk hjk_eq)
        have hik_ne : i ≠ k + 1 := by omega
        have h1 : iterParent hs j (k + 1) hjk v =
            iterParent hs j k hjk' (towerParent hs k v) := by
          rw [iterParent, dite_eq_right hjk_eq]
        have h2 : iterParent hs i (k + 1) (hij.trans hjk) v =
            iterParent hs i k (hij.trans hjk') (towerParent hs k v) := by
          rw [iterParent, dite_eq_right hik_ne]
        rw [h1, h2, iterParent_comp hs i j hij k hjk' (towerParent hs k v)]

private theorem iterParent_subset {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) (i : ℕ) :
    ∀ (j : ℕ) (hij : i ≤ j) (v : Fin (towerLevel hs j).m),
      (towerLevel hs j).U v ⊆ (towerLevel hs i).U (iterParent hs i j hij v)
  | 0, hij, v => by
      have hi : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi; exact Set.Subset.rfl
  | j + 1, hij, v => by
      by_cases h : i = j + 1
      · subst h; rw [iterParent_self]
      · have hij' : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne hij h)
        have h_eq : iterParent hs i (j + 1) hij v =
            iterParent hs i j hij' (towerParent hs j v) := by
          rw [iterParent, dite_eq_right h]
        rw [h_eq]
        exact (towerParent_subset hs j v).trans
          (iterParent_subset hs i j hij' (towerParent hs j v))

private def hasInfiniteDesc {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) (x : M) (i : ℕ)
    (u : Fin (towerLevel hs i).m) : Prop :=
  ∀ j, ∀ hij : i ≤ j,
    ∃ v : Fin (towerLevel hs j).m, x ∈ (towerLevel hs j).U v ∧ iterParent hs i j hij v = u

private theorem exists_hasInfiniteDesc_zero {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) (x : M) :
    ∃ u : Fin (towerLevel hs 0).m, hasInfiniteDesc hs x 0 u := by
  classical
  by_contra hnone
  have hfail : ∀ u : Fin (towerLevel hs 0).m,
      ∃ j, ∃ _ : 0 ≤ j, ∀ v : Fin (towerLevel hs j).m,
        x ∈ (towerLevel hs j).U v → iterParent hs 0 j ‹_› v ≠ u := by
    intro u
    have hnot : ¬ hasInfiniteDesc hs x 0 u := fun hd ↦ hnone ⟨u, hd⟩
    simpa [hasInfiniteDesc] using hnot
  choose j hij hv using hfail
  let J : ℕ := Finset.univ.sup j
  obtain ⟨vJ, hvJ⟩ := Set.mem_iUnion.mp ((towerLevel hs J).cov ▸ Set.mem_univ x)
  let u : Fin (towerLevel hs 0).m := iterParent hs 0 J (Nat.zero_le J) vJ
  have hju_le : j u ≤ J := Finset.le_sup (Finset.mem_univ u)
  let w : Fin (towerLevel hs (j u)).m := iterParent hs (j u) J hju_le vJ
  have hxw : x ∈ (towerLevel hs (j u)).U w := iterParent_subset hs (j u) J hju_le vJ hvJ
  have hwu : iterParent hs 0 (j u) (hij u) w = u :=
    iterParent_comp hs 0 (j u) (hij u) J hju_le vJ
  exact hv u w hxw hwu

private theorem exists_hasInfiniteDesc_succ {M : Type*} [MetricSpace M] [CompactSpace M]
    [Nonempty M] {s : ℕ} (hs : HasCoveringDimLE M s) (x : M) (i : ℕ)
    (u : Fin (towerLevel hs i).m) (hu : hasInfiniteDesc hs x i u) :
    ∃ u' : Fin (towerLevel hs (i + 1)).m,
      towerParent hs i u' = u ∧ hasInfiniteDesc hs x (i + 1) u' := by
  classical
  by_contra hnone
  have hfail : ∀ u' : {u' : Fin (towerLevel hs (i + 1)).m // towerParent hs i u' = u},
      ∃ j, ∃ _ : i + 1 ≤ j, ∀ v : Fin (towerLevel hs j).m,
        x ∈ (towerLevel hs j).U v → iterParent hs (i + 1) j ‹_› v ≠ u'.1 := by
    intro u'
    have hnot : ¬ hasInfiniteDesc hs x (i + 1) u'.1 := fun hd ↦ hnone ⟨u'.1, u'.2, hd⟩
    simpa [hasInfiniteDesc] using hnot
  choose j hij hv using hfail
  let J : ℕ := max (i + 1) (Finset.univ.sup j)
  have hiJ : i ≤ J := le_trans (Nat.le_succ i) (le_max_left _ _)
  have hi1J : i + 1 ≤ J := le_max_left _ _
  obtain ⟨vJ, hvJ, hvJ_par⟩ := hu J hiJ
  let u' : Fin (towerLevel hs (i + 1)).m := iterParent hs (i + 1) J hi1J vJ
  have hu'_par : towerParent hs i u' = u := by
    rw [show u' = iterParent hs (i + 1) J hi1J vJ from rfl]
    rw [iterParent_step_left hs i J hi1J vJ]
    exact hvJ_par
  let u'Sub : {u' : Fin (towerLevel hs (i + 1)).m // towerParent hs i u' = u} := ⟨u', hu'_par⟩
  have hju'_le : j u'Sub ≤ J :=
    le_trans (Finset.le_sup (Finset.mem_univ u'Sub)) (le_max_right _ _)
  let w : Fin (towerLevel hs (j u'Sub)).m := iterParent hs (j u'Sub) J hju'_le vJ
  have hxw : x ∈ (towerLevel hs (j u'Sub)).U w :=
    iterParent_subset hs (j u'Sub) J hju'_le vJ hvJ
  have hwu' : iterParent hs (i + 1) (j u'Sub) (hij u'Sub) w = u' :=
    iterParent_comp hs (i + 1) (j u'Sub) (hij u'Sub) J hju'_le vJ
  exact hv u'Sub w hxw hwu'

private noncomputable def rayAux {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) (x : M) :
    ∀ i : ℕ, {u : Fin (towerLevel hs i).m // hasInfiniteDesc hs x i u}
  | 0 =>
      let h := exists_hasInfiniteDesc_zero hs x
      ⟨h.choose, h.choose_spec⟩
  | i + 1 =>
      let prev := rayAux hs x i
      let h := exists_hasInfiniteDesc_succ hs x i prev.1 prev.2
      ⟨h.choose, h.choose_spec.2⟩

private noncomputable def ray {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) (x : M) (i : ℕ) : Fin (towerLevel hs i).m :=
  (rayAux hs x i).1

private theorem ray_mem {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) (x : M) (i : ℕ) :
    x ∈ (towerLevel hs i).U (ray hs x i) := by
  obtain ⟨v, hxv, hveq⟩ := (rayAux hs x i).2 i le_rfl
  rw [iterParent_self] at hveq
  change x ∈ (towerLevel hs i).U (rayAux hs x i).1
  rwa [← hveq]

private theorem ray_parent {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) (x : M) (i : ℕ) :
    towerParent hs i (ray hs x (i + 1)) = ray hs x i := by
  let prev := rayAux hs x i
  exact (exists_hasInfiniteDesc_succ hs x i prev.1 prev.2).choose_spec.1

private theorem ray_iterParent {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) (x : M) (i : ℕ) :
    ∀ (k : ℕ) (hik : i ≤ k), iterParent hs i k hik (ray hs x k) = ray hs x i
  | 0, hik => by
      have hi : i = 0 := Nat.eq_zero_of_le_zero hik
      subst hi
      exact iterParent_self hs 0 hik (ray hs x 0)
  | k + 1, hik => by
      by_cases h : i = k + 1
      · subst h; exact iterParent_self hs (k + 1) hik (ray hs x (k + 1))
      · have hik' : i ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hik h)
        have h_eq : iterParent hs i (k + 1) hik (ray hs x (k + 1)) =
            iterParent hs i k hik' (towerParent hs k (ray hs x (k + 1))) := by
          rw [iterParent, dite_eq_right h]
        rw [h_eq, ray_parent hs x k, ray_iterParent hs x i k hik']

private theorem ray_coherence {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) {x y : M} {k : ℕ}
    (hxy : ray hs x k = ray hs y k) : ∀ i ≤ k, ray hs x i = ray hs y i := by
  intro i hik
  rw [← ray_iterParent hs x i k hik, ← ray_iterParent hs y i k hik, hxy]

private theorem ray_injective {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) {x y : M}
    (h : ∀ i, ray hs x i = ray hs y i) : x = y := by
  rw [← dist_eq_zero]
  refine le_antisymm ?_ dist_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  have hx : x ∈ (towerLevel hs k).U (ray hs x k) := ray_mem hs x k
  have hy : y ∈ (towerLevel hs k).U (ray hs x k) := h k ▸ ray_mem hs y k
  have hd : dist x y ≤ (2⁻¹ : ℝ) ^ k := (towerLevel hs k).diam (ray hs x k) x hx y hy
  linarith

/-! ### Lexicographic order and betweenness -/

private def ltLex {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) (x y : M) : Prop :=
  ∃ k : ℕ, (∀ i < k, ray hs x i = ray hs y i) ∧ ray hs x k < ray hs y k

private theorem ltLex_irrefl {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) (x : M) : ¬ ltLex hs x x := by
  rintro ⟨k, -, hlt⟩
  exact lt_irrefl _ hlt

private theorem ltLex_trans {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) {x y z : M}
    (hxy : ltLex hs x y) (hyz : ltLex hs y z) : ltLex hs x z := by
  rcases hxy with ⟨k₁, hk₁_eq, hk₁_lt⟩
  rcases hyz with ⟨k₂, hk₂_eq, hk₂_lt⟩
  rcases lt_trichotomy k₁ k₂ with h12 | rfl | h21
  · refine ⟨k₁, fun i hi ↦ (hk₁_eq i hi).trans (hk₂_eq i (hi.trans h12)), ?_⟩
    exact hk₂_eq k₁ h12 ▸ hk₁_lt
  · exact ⟨k₁, fun i hi ↦ (hk₁_eq i hi).trans (hk₂_eq i hi), hk₁_lt.trans hk₂_lt⟩
  · refine ⟨k₂, fun i hi ↦ (hk₁_eq i (hi.trans h21)).trans (hk₂_eq i hi), ?_⟩
    exact hk₁_eq k₂ h21 ▸ hk₂_lt

private theorem ltLex_trichotomous {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) (x y : M) :
    ltLex hs x y ∨ x = y ∨ ltLex hs y x := by
  classical
  by_cases heq : ∀ i, ray hs x i = ray hs y i
  · exact Or.inr (Or.inl (ray_injective hs heq))
  · push Not at heq
    let k : ℕ := Nat.find heq
    have hk_eq : ∀ i < k, ray hs x i = ray hs y i := fun i hi ↦
      not_not.mp (Nat.find_min heq hi)
    have hk_ne : ray hs x k ≠ ray hs y k := Nat.find_spec heq
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact Or.inl ⟨k, hk_eq, hlt⟩
    · exact Or.inr (Or.inr ⟨k, fun i hi ↦ (hk_eq i hi).symm, hgt⟩)

private theorem ltLex_between {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    {s : ℕ} (hs : HasCoveringDimLE M s) {x q z : M} {k : ℕ}
    (hxq : ltLex hs x q) (hqz : ltLex hs q z) (hxz : ∀ i ≤ k, ray hs x i = ray hs z i) :
    ∀ i ≤ k, ray hs q i = ray hs x i := by
  rcases hxq with ⟨k₁, hk₁_eq, hk₁_lt⟩
  rcases hqz with ⟨k₂, hk₂_eq, hk₂_lt⟩
  have hk_lt : k < k₁ := by
    by_contra hk_not
    have hk₁_le : k₁ ≤ k := Nat.le_of_not_lt hk_not
    rcases lt_trichotomy k₁ k₂ with h12 | rfl | h21
    · have hqz_k₁ : ray hs q k₁ = ray hs z k₁ := hk₂_eq k₁ h12
      have hxz_k₁ : ray hs x k₁ = ray hs z k₁ := hxz k₁ hk₁_le
      exact (ne_of_lt hk₁_lt) (hxz_k₁.trans hqz_k₁.symm)
    · have hxz_k₁ : ray hs x k₁ = ray hs z k₁ := hxz k₁ hk₁_le
      exact (ne_of_lt (hk₁_lt.trans hk₂_lt)) hxz_k₁
    · have hk₂_le : k₂ ≤ k := le_trans (le_of_lt h21) hk₁_le
      have hxq_k₂ : ray hs x k₂ = ray hs q k₂ := hk₁_eq k₂ h21
      have hxz_k₂ : ray hs x k₂ = ray hs z k₂ := hxz k₂ hk₂_le
      exact (ne_of_lt hk₂_lt) (hxq_k₂.symm.trans hxz_k₂)
  intro i hi
  exact (hk₁_eq i (lt_of_le_of_lt hi hk_lt)).symm

/-! ### Theorem B -/

/-- Every compact metric space `M` with `HasCoveringDimLE M s` admits a total order `T` with
`snakeNumber M T ≤ 2 * s + 1`. -/
theorem theoremB {M : Type*} [MetricSpace M] [CompactSpace M] {s : ℕ}
    (hs : HasCoveringDimLE M s) :
    ∃ T : LinearOrder M, snakeNumber M T ≤ ((2 * s + 1 : ℕ) : ℕ∞) := by
  classical
  by_cases hM : Nonempty M
  · have : Nonempty M := hM
    have hSTO : IsStrictTotalOrder M (ltLex hs) :=
      { irrefl := ltLex_irrefl hs
        trans := fun _ _ _ ↦ ltLex_trans hs
        trichotomous := fun a b h1 h2 ↦
          ((ltLex_trichotomous hs a b).resolve_left h1).resolve_right h2 }
    let T : LinearOrder M := @linearOrderOfSTO M (ltLex hs) hSTO (Classical.decRel (ltLex hs))
    refine ⟨T, ?_⟩
    rw [snakeNumber_le_natCast_iff]
    intro a b hab
    have hdist_pos : 0 < dist a b := dist_pos.mpr hab
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hdist_pos) (by norm_num : (2⁻¹ : ℝ) < 1)
    obtain ⟨ra, hra_pos, hra_card⟩ := (towerLevel hs k).mult a
    obtain ⟨rb, hrb_pos, _⟩ := (towerLevel hs k).mult b
    let r : ℝ := min (min ra rb) ((dist a b - (2⁻¹ : ℝ) ^ k) / 3)
    have hr_pos : 0 < r := lt_min (lt_min hra_pos hrb_pos) (by linarith)
    have hr_le_ra : r ≤ ra := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_le_diff : r ≤ (dist a b - (2⁻¹ : ℝ) ^ k) / 3 := min_le_right _ _
    have h_no_shared : ∀ u : Fin (towerLevel hs k).m,
        ¬ (((towerLevel hs k).U u ∩ Metric.ball a r).Nonempty ∧
           ((towerLevel hs k).U u ∩ Metric.ball b r).Nonempty) := by
      rintro u ⟨⟨x, hxU, hxa⟩, ⟨y, hyU, hyb⟩⟩
      have hax : dist a x < r := by rw [dist_comm]; exact Metric.mem_ball.mp hxa
      have hyb' : dist y b < r := Metric.mem_ball.mp hyb
      have hxy : dist x y ≤ (2⁻¹ : ℝ) ^ k := (towerLevel hs k).diam u x hxU y hyU
      have htri : dist a b ≤ dist a x + dist x y + dist y b := dist_triangle4 a x y b
      linarith
    refine ⟨r, hr_pos, ?_⟩
    rw [containsSnake_iff]
    rintro ⟨p, hp_lt, hp_mem⟩
    let A : Set (Fin (towerLevel hs k).m) :=
      {u | ((towerLevel hs k).U u ∩ Metric.ball a r).Nonempty}
    have hA_sub : A ⊆ {u | ((towerLevel hs k).U u ∩ Metric.ball a ra).Nonempty} := by
      intro u ⟨x, hxU, hxB⟩
      exact ⟨x, hxU, Metric.ball_subset_ball hr_le_ra hxB⟩
    have hA_ncard : A.ncard ≤ s + 1 :=
      (Set.ncard_le_ncard hA_sub (Set.toFinite _)).trans hra_card
    have hA_card : Fintype.card A < Fintype.card (Fin (s + 2)) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_fin]
      exact Nat.lt_succ_of_le hA_ncard
    let g : Fin (s + 2) → A := fun j ↦
      ⟨ray hs (p ⟨2 * j.1, by omega⟩) k, by
        refine ⟨p ⟨2 * j.1, by omega⟩, ray_mem hs _ k, ?_⟩
        have hm := hp_mem ⟨2 * j.1, by omega⟩
        have hev : Even (2 * j.1) := even_two_mul j.1
        simpa [hev] using hm⟩
    obtain ⟨j₁, j₂, hj_ne, hj_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hA_card
    have hj_ray : ray hs (p ⟨2 * j₁.1, by omega⟩) k = ray hs (p ⟨2 * j₂.1, by omega⟩) k :=
      congrArg Subtype.val hj_eq
    have hcontra : ∀ {j₁ j₂ : Fin (s + 2)}, j₁ < j₂ →
        ray hs (p ⟨2 * j₁.1, by omega⟩) k = ray hs (p ⟨2 * j₂.1, by omega⟩) k → False := by
      intro i₁ i₂ hi12 hray_eq
      let x := p ⟨2 * i₁.1, by omega⟩
      let q := p ⟨2 * i₁.1 + 1, by omega⟩
      let z := p ⟨2 * i₂.1, by omega⟩
      have hxq : T.lt x q := hp_lt (by change 2 * i₁.1 < 2 * i₁.1 + 1; omega)
      have hqz : T.lt q z := hp_lt (by
        have : i₁.1 < i₂.1 := hi12
        change 2 * i₁.1 + 1 < 2 * i₂.1
        omega)
      have hxz_coh : ∀ i ≤ k, ray hs x i = ray hs z i := ray_coherence hs hray_eq
      have hq_eq : ray hs q k = ray hs x k :=
        ltLex_between hs hxq hqz hxz_coh k le_rfl
      have hx_ball : x ∈ Metric.ball a r := by
        have hm := hp_mem ⟨2 * i₁.1, by omega⟩
        have hev : Even (2 * i₁.1) := even_two_mul i₁.1
        simpa [x, hev] using hm
      have hq_ball : q ∈ Metric.ball b r := by
        have hm := hp_mem ⟨2 * i₁.1 + 1, by omega⟩
        have hodd : ¬ Even (2 * i₁.1 + 1) := Nat.not_even_two_mul_add_one i₁.1
        simpa [q, hodd] using hm
      exact h_no_shared (ray hs x k)
        ⟨⟨x, ray_mem hs x k, hx_ball⟩, ⟨q, hq_eq ▸ ray_mem hs q k, hq_ball⟩⟩
    rcases lt_or_gt_of_ne hj_ne with h12 | h21
    · exact hcontra h12 hj_ray
    · exact hcontra h21 hj_ray.symm
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hM
    have hSTO : IsStrictTotalOrder M (fun _ _ ↦ False) :=
      { irrefl := fun x ↦ hEmpty.elim x
        trans := fun x ↦ hEmpty.elim x
        trichotomous := fun x ↦ hEmpty.elim x }
    let T : LinearOrder M :=
      @linearOrderOfSTO M (fun _ _ ↦ False) hSTO (fun _ _ ↦ instDecidableFalse)
    refine ⟨T, ?_⟩
    have hSub : Subsingleton M := inferInstance
    have h0 : snakeNumber M T ≤ 0 := snakeNumber_le_zero_iff_subsingleton.mpr hSub
    exact h0.trans zero_le

/-- Every compact metric space `M` with `coveringDim M ≤ s` admits a total order `T` with
`snakeNumber M T ≤ 2 * s + 1`. -/
theorem theoremB_coveringDim {M : Type*} [MetricSpace M] [CompactSpace M] {s : ℕ}
    (hs : coveringDim M ≤ (s : WithBot ℕ∞)) :
    ∃ T : LinearOrder M, snakeNumber M T ≤ ((2 * s + 1 : ℕ) : ℕ∞) :=
  theoremB (coveringDim_le_iff.mp hs)

end Papers.arxiv_2206_06099

end
