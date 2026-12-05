module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Keleti, Stephen Lacina, Changshuo
   Liu, Mengzhen Liu, José Ramón Tuirán Rangel, "Tiling of rectangles with squares via
   Diophantine approximation", arXiv:2201.11545, https://arxiv.org/abs/2201.11545. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11545.HorizTrapCarrier
import Mathlib.Tactic

/-!
# Trapezoid and Triangle Tilings: Interior Bounding-Line Bound

Formalization of Lemma `l:coordvaluesfortriangles` from `arXiv:2201.11545` under standard Lean
axioms: for any tiling of a `HorizTrapOrTri` by `n` `HorizTrapOrTri` tiles, the intersection of
the ambient interior with the union of the tile boundaries is covered by at most `n - 1` bounding
lines drawn from the tiles.

## Source correspondence

- Lemma `l:coordvaluesfortriangles` (Section `s:numberofcoordinates`, `main.tex:960-992`).
-/

namespace Papers.arxiv_2201_11545

public section

private def horizLine (h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 1 = h}
private def slantLine (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {v | v 0 = f (v 1)}

private noncomputable def HorizTrapOrTri.slopeL (S : HorizTrapOrTri) : ℝ :=
  (S.xTopL - S.xBotL) / (S.yTop - S.yBot)

private lemma HorizTrapOrTri.leftX_add (S : HorizTrapOrTri) (δ : ℝ) :
    S.leftX (S.yBot + δ) = S.xBotL + δ * S.slopeL := by
  simp only [HorizTrapOrTri.leftX_def, HorizTrapOrTri.slopeL]; ring

private def IsAffineFn (f : ℝ → ℝ) : Prop := ∃ a m : ℝ, ∀ y, f y = a + m * y

private lemma isAffineFn_leftX (S : HorizTrapOrTri) : IsAffineFn S.leftX :=
  ⟨S.xBotL - S.yBot * S.slopeL, S.slopeL,
    fun _ ↦ by simp only [HorizTrapOrTri.leftX_def, HorizTrapOrTri.slopeL]; ring⟩

private lemma isAffineFn_rightX (S : HorizTrapOrTri) : IsAffineFn S.rightX :=
  ⟨S.xBotR - S.yBot * ((S.xTopR - S.xBotR) / (S.yTop - S.yBot)),
    (S.xTopR - S.xBotR) / (S.yTop - S.yBot), fun _ ↦ by simp only [HorizTrapOrTri.rightX_def]; ring⟩

private lemma affine_eq_set_finite {f g : ℝ → ℝ} (hf : IsAffineFn f) (hg : IsAffineFn g)
    (hne : f ≠ g) : {y : ℝ | f y = g y}.Finite := by
  rcases hf with ⟨a₁, m₁, hf⟩; rcases hg with ⟨a₂, m₂, hg⟩; by_cases hm : m₁ = m₂
  · exact Set.finite_empty.subset fun y (hy : f y = g y) ↦ hne (funext fun z ↦ by
      rw [hf, hg, hm, show a₁ = a₂ by rw [hf y, hg y, hm] at hy; linarith])
  · exact (Set.finite_singleton ((a₂ - a₁) / (m₁ - m₂))).subset fun y (hy : f y = g y) ↦ by
      change y = _; rw [hf, hg] at hy; field_simp [sub_ne_zero.mpr hm]; linarith

private lemma affine_lt_on_Ioo {f g : ℝ → ℝ} (hf : IsAffineFn f) (hg : IsAffineFn g)
    {a b : ℝ} (hle : ∀ y, a < y → y < b → f y ≤ g y) (hne : f ≠ g) :
    ∀ y, a < y → y < b → f y < g y := fun y hy1 hy2 ↦ lt_of_le_of_ne (hle y hy1 hy2) fun heq ↦ by
  rcases hf with ⟨a₁, m₁, hf⟩; rcases hg with ⟨a₂, m₂, hg⟩
  have h1 := hf ((a + y) / 2) ▸ hg ((a + y) / 2) ▸ hle _ (by linarith) (by linarith)
  have h2 := hf ((y + b) / 2) ▸ hg ((y + b) / 2) ▸ hle _ (by linarith) (by linarith)
  have h0 := hf y ▸ hg y ▸ heq
  have hm : m₁ = m₂ := le_antisymm (le_of_not_gt fun h ↦ by nlinarith [sub_pos.mpr h])
    (le_of_not_gt fun h ↦ by nlinarith [sub_neg.mpr h])
  exact hne (funext fun z ↦ by rw [hf, hg, show a₁ = a₂ by rw [hm] at h0; linarith, hm])

private lemma exists_inf_of_forall_mem {α : Type*} {s : Finset α} {R : α → ℕ → Prop}
    (h : ∀ k, ∃ a ∈ s, R a k) : ∃ a ∈ s, {k : ℕ | R a k}.Infinite := by
  classical choose a ha hR using h
  obtain ⟨a₀, hinf⟩ := Finite.exists_infinite_fiber (fun k ↦ (⟨a k, ha k⟩ : s))
  exact ⟨a₀.1, a₀.2, (Set.infinite_coe_iff.mp hinf).mono fun k hk ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff] at hk; exact hk ▸ hR k⟩

private lemma pair_mem_toSet {S : HorizTrapOrTri} {x y : ℝ} : WithLp.toLp 2 ![x, y] ∈ S.toSet ↔
    S.yBot ≤ y ∧ y ≤ S.yTop ∧ S.leftX y ≤ x ∧ x ≤ S.rightX y := by simp [HorizTrapOrTri.mem_toSet]

private lemma pair_mem_interiorSet {S : HorizTrapOrTri} {x y : ℝ} :
    WithLp.toLp 2 ![x, y] ∈ S.interiorSet ↔
      S.yBot < y ∧ y < S.yTop ∧ S.leftX y < x ∧ x < S.rightX y := by
  simp [HorizTrapOrTri.mem_interiorSet]

private lemma tile_pair_mem {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) {S : HorizTrapOrTri} (hS : S ∈ tiles)
    {x y : ℝ} (hx : S.yBot ≤ y ∧ y ≤ S.yTop ∧ S.leftX y ≤ x ∧ x ≤ S.rightX y) :
    T.yBot ≤ y ∧ y ≤ T.yTop ∧ T.leftX y ≤ x ∧ x ≤ T.rightX y :=
  pair_mem_toSet.mp
    ((((isHorizTrapOrTriTiling_def _ _).mp htil).1 ▸ Set.subset_biUnion_of_mem hS)
      (pair_mem_toSet.mpr hx))

private lemma tile_yBot_ge {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) {S : HorizTrapOrTri} (hS : S ∈ tiles) :
    T.yBot ≤ S.yBot :=
  (tile_pair_mem htil hS
    ⟨le_rfl, S.yBot_lt_yTop.le, S.leftX_yBot.le, S.rightX_yBot.symm ▸ S.bot_le⟩).1

private lemma tile_yTop_le {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) {S : HorizTrapOrTri} (hS : S ∈ tiles) :
    S.yTop ≤ T.yTop :=
  (tile_pair_mem htil hS
    ⟨S.yBot_lt_yTop.le, le_rfl, S.leftX_yTop.le, S.rightX_yTop.symm ▸ S.top_le⟩).2.1

private lemma tile_covering_seq {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) (p : ℕ → EuclideanSpace ℝ (Fin 2))
    (hp : ∀ k, p k ∈ T.toSet) : ∃ S ∈ tiles, {k : ℕ | p k ∈ S.toSet}.Infinite :=
  exists_inf_of_forall_mem fun k ↦
    let ⟨S, hS, hpS⟩ := Set.mem_iUnion₂.mp
      (((isHorizTrapOrTriTiling_def _ _).mp htil).1.symm ▸ hp k)
    ⟨S, hS, hpS⟩

private lemma interior_disjoint_at_y {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) {S₁ S₂ : HorizTrapOrTri} (h1 : S₁ ∈ tiles)
    (h2 : S₂ ∈ tiles) (hne : S₁ ≠ S₂) {y : ℝ} (hy1 : S₁.yBot < y ∧ y < S₁.yTop)
    (hy2 : S₂.yBot < y ∧ y < S₂.yTop) (hol₁ : S₁.leftX y < S₂.rightX y)
    (hol₂ : S₂.leftX y < S₁.rightX y) : False := by
  obtain ⟨xm, hL, hR⟩ := exists_between (lt_min (max_lt (S₁.leftX_lt_rightX hy1.1 hy1.2) hol₂)
    (max_lt hol₁ (S₂.leftX_lt_rightX hy2.1 hy2.2)))
  rw [lt_min_iff] at hR; rw [max_lt_iff] at hL
  exact Set.disjoint_left.mp (((isHorizTrapOrTriTiling_def _ _).mp htil).2 h1 h2 hne)
    ((pair_mem_interiorSet (x := xm)).mpr ⟨hy1.1, hy1.2, hL.1, hR.1⟩)
    ((pair_mem_interiorSet (x := xm)).mpr ⟨hy2.1, hy2.2, hL.2, hR.2⟩)

private lemma disjoint_at_endpoint {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) {S₁ S₂ : HorizTrapOrTri} (h1 : S₁ ∈ tiles)
    (h2 : S₂ ∈ tiles) (hne : S₁ ≠ S₂) {b : ℝ} (hol₁ : S₁.leftX b < S₂.rightX b)
    (hol₂ : S₂.leftX b < S₁.rightX b)
    (hs : (S₁.yBot ≤ b ∧ b < S₁.yTop ∧ S₂.yBot ≤ b ∧ b < S₂.yTop) ∨
      (S₁.yBot < b ∧ b ≤ S₁.yTop ∧ S₂.yBot < b ∧ b ≤ S₂.yTop)) : False := by
  obtain ⟨η, _, hU⟩ := Metric.isOpen_iff.mp ((isOpen_lt S₁.continuous_leftX
    S₂.continuous_rightX).inter (isOpen_lt S₂.continuous_leftX S₁.continuous_rightX)) b
    ⟨hol₁, hol₂⟩
  have go (y : ℝ) (hy : |y - b| < η) (ha : S₁.yBot < y ∧ y < S₁.yTop)
      (hb : S₂.yBot < y ∧ y < S₂.yTop) :=
    let h := hU (Metric.mem_ball.mpr (by rwa [Real.dist_eq]))
    interior_disjoint_at_y htil h1 h2 hne ha hb h.1 h.2
  rcases hs with ⟨h1b, h1t, h2b, h2t⟩ | ⟨h1b, h1t, h2b, h2t⟩
  · obtain ⟨y, _, hy⟩ := exists_between (lt_min (by linarith : b < b + η) (lt_min h1t h2t))
    rw [lt_min_iff, lt_min_iff] at hy
    exact go y (abs_lt.mpr ⟨by linarith, by linarith⟩) ⟨by linarith, hy.2.1⟩ ⟨by linarith, hy.2.2⟩
  · obtain ⟨y, hy, _⟩ := exists_between (max_lt (by linarith : b - η < b) (max_lt h1b h2b))
    rw [max_lt_iff, max_lt_iff] at hy
    exact go y (abs_lt.mpr ⟨by linarith, by linarith⟩) ⟨hy.2.1, by linarith⟩ ⟨hy.2.2, by linarith⟩

private lemma tendsto_le_of_inf {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds a)) (hg : Filter.Tendsto g Filter.atTop (nhds b))
    (hinf : {k : ℕ | f k ≤ g k}.Infinite) : a ≤ b := by
  by_contra hlt; push Not at hlt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg.eventually_lt hf hlt)
  obtain ⟨k, hk_mem, hk_gt⟩ := hinf.exists_gt N; exact absurd hk_mem (not_le.mpr (hN k hk_gt.le))

private lemma mem_toSet_of_inf_pts {S : HorizTrapOrTri} {x y : ℕ → ℝ} {x₀ y₀ : ℝ}
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) (hy : Filter.Tendsto y Filter.atTop (nhds y₀))
    (hinf : {k : ℕ | WithLp.toLp 2 ![x k, y k] ∈ S.toSet}.Infinite) :
    WithLp.toLp 2 ![x₀, y₀] ∈ S.toSet := by
  have hm := fun k hk ↦ pair_mem_toSet.mp (hk : WithLp.toLp 2 ![x k, y k] ∈ S.toSet)
  exact pair_mem_toSet.mpr
    ⟨tendsto_le_of_inf tendsto_const_nhds hy (hinf.mono fun k hk ↦ (hm k hk).1),
     tendsto_le_of_inf hy tendsto_const_nhds (hinf.mono fun k hk ↦ (hm k hk).2.1),
     tendsto_le_of_inf ((S.continuous_leftX.tendsto y₀).comp hy) hx
       (hinf.mono fun k hk ↦ (hm k hk).2.2.1),
     tendsto_le_of_inf hx ((S.continuous_rightX.tendsto y₀).comp hy)
       (hinf.mono fun k hk ↦ (hm k hk).2.2.2)⟩

private lemma tendsto_add_div_nat (a c : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ a + c / (k + 2 : ℝ)) Filter.atTop (nhds a) := by
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
    (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop (tendsto_const_nhds (x := (2 : ℝ)))))

private lemma div_nat_pos_lt {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < c / (k + 2 : ℝ) ∧ c / (k + 2 : ℝ) < c := ⟨by positivity, div_lt_self hc (by linarith)⟩

private noncomputable def seqY (a b : ℝ) (k : ℕ) : ℝ := a + (b - a) / (k + 2 : ℝ)

private lemma right_edge_is_other_left_edge {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) {S : HorizTrapOrTri} (hS : S ∈ tiles)
    {y₁ y₂ : ℝ} (hy12 : y₁ < y₂) (hy1 : S.yBot ≤ y₁) (hy2 : y₂ ≤ S.yTop)
    (hne : S.rightX ≠ T.rightX) :
    ∃ S' ∈ tiles, S'.leftX = S.rightX ∧ S'.yBot < y₂ ∧ y₁ < S'.yTop := by
  have hbad : ((⋃ S' ∈ tiles, {S'.yBot, S'.yTop}) ∪ {y | S.rightX y = T.rightX y} ∪
      ⋃ S' ∈ tiles, {y | S'.leftX ≠ S.rightX ∧ S'.leftX y = S.rightX y}).Finite :=
    ((tiles.finite_toSet.biUnion fun S' _ ↦ (Set.finite_singleton S'.yTop).insert S'.yBot).union
      (affine_eq_set_finite (isAffineFn_rightX S) (isAffineFn_rightX T) hne)).union
      (tiles.finite_toSet.biUnion fun S' _ ↦ by
        by_cases heq : S'.leftX = S.rightX <;> [simp [heq];
          simpa [heq] using affine_eq_set_finite (isAffineFn_leftX S') (isAffineFn_rightX S) heq])
  obtain ⟨y₀, ⟨hy₀1, hy₀2⟩, hy₀_bad⟩ := ((Set.Ioo_infinite hy12).sdiff hbad).nonempty
  have hSy : S.yBot < y₀ ∧ y₀ < S.yTop := ⟨lt_of_le_of_lt hy1 hy₀1, lt_of_lt_of_le hy₀2 hy2⟩
  have hpT := tile_pair_mem htil hS
    ⟨hSy.1.le, hSy.2.le, S.leftX_le_rightX hSy.1.le hSy.2.le, le_rfl⟩
  have hltRT : S.rightX y₀ < T.rightX y₀ :=
    lt_of_le_of_ne hpT.2.2.2 fun h ↦ hy₀_bad (Or.inl (Or.inr h))
  let δ := T.rightX y₀ - S.rightX y₀
  obtain ⟨S', hS', hinf⟩ := tile_covering_seq htil
    (fun k ↦ WithLp.toLp 2 ![S.rightX y₀ + δ / (k + 2 : ℝ), y₀]) fun k ↦ pair_mem_toSet.mpr
      ⟨hpT.1, hpT.2.1, by linarith [hpT.2.2.1, (div_nat_pos_lt (sub_pos.mpr hltRT) k).1],
        by linarith [(div_nat_pos_lt (sub_pos.mpr hltRT) k).2]⟩
  have hp₀ := pair_mem_toSet.mp
    (mem_toSet_of_inf_pts (tendsto_add_div_nat (S.rightX y₀) δ) tendsto_const_nhds hinf)
  have hS'y : S'.yBot < y₀ ∧ y₀ < S'.yTop :=
    ⟨lt_of_le_of_ne hp₀.1 fun h ↦ hy₀_bad (Or.inl (Or.inl (Set.mem_biUnion hS' (Or.inl h.symm)))),
      lt_of_le_of_ne hp₀.2.1 fun h ↦ hy₀_bad (Or.inl (Or.inl (Set.mem_biUnion hS' (Or.inr h))))⟩
  obtain ⟨k, hk⟩ := hinf.nonempty; have hk' := pair_mem_toSet.mp hk
  have hdk := (div_nat_pos_lt (sub_pos.mpr hltRT) k).1
  have hneSS' : S' ≠ S := fun heq ↦ by rw [heq] at hk'; linarith [hk'.2.2.2]
  have hle_left : S.rightX y₀ ≤ S'.leftX y₀ := by
    by_contra hlt; push Not at hlt; exact interior_disjoint_at_y htil hS hS' hneSS'.symm hSy hS'y
      (lt_trans (S.leftX_lt_rightX hSy.1 hSy.2) (by linarith [hk'.2.2.2])) hlt
  exact ⟨S', hS', by by_contra hne_fn; exact hy₀_bad (Or.inr (Set.mem_biUnion hS'
    ⟨hne_fn, le_antisymm hp₀.2.2.1 hle_left⟩)), lt_trans hS'y.1 hy₀2, lt_trans hy₀1 hS'y.2⟩

private lemma exists_tile_above_gap {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) {b yMax : ℝ} (hby : b < yMax) (hbT : T.yBot ≤ b)
    (hyT : yMax ≤ T.yTop) {g : ℝ → ℝ} (hg : Continuous g)
    (hgap : ∀ y, b < y → y < yMax → T.leftX y ≤ g y ∧ g y ≤ T.rightX y) :
    ∃ S' ∈ tiles, WithLp.toLp 2 ![g b, b] ∈ S'.toSet ∧ b < S'.yTop ∧
      ∀ N : ℕ, ∃ k ≥ N, S'.leftX (seqY b yMax k) ≤ g (seqY b yMax k) ∧
        g (seqY b yMax k) ≤ S'.rightX (seqY b yMax k) := by
  have hy_mem (k) : b < seqY b yMax k ∧ seqY b yMax k < yMax :=
    ⟨by unfold seqY; linarith [(div_nat_pos_lt (sub_pos.mpr hby) k).1],
     by unfold seqY; linarith [(div_nat_pos_lt (sub_pos.mpr hby) k).2]⟩
  obtain ⟨S', hS', hinf⟩ := tile_covering_seq htil (fun k ↦ WithLp.toLp 2 ![g (seqY b yMax k),
    seqY b yMax k]) fun k ↦ pair_mem_toSet.mpr ⟨hbT.trans (hy_mem k).1.le,
      (hy_mem k).2.le.trans hyT, (hgap _ (hy_mem k).1 (hy_mem k).2).1,
      (hgap _ (hy_mem k).1 (hy_mem k).2).2⟩
  have hy_ten : Filter.Tendsto (seqY b yMax) Filter.atTop (nhds b) := tendsto_add_div_nat b _
  obtain ⟨k₀, hk₀⟩ := hinf.nonempty
  refine ⟨S', hS', mem_toSet_of_inf_pts ((hg.tendsto b).comp hy_ten) hy_ten hinf,
    lt_of_lt_of_le (hy_mem k₀).1 (pair_mem_toSet.mp hk₀).2.1, fun N ↦ ?_⟩
  obtain ⟨k, hm, hk⟩ := hinf.exists_gt N; exact ⟨k, hk.le, (pair_mem_toSet.mp hm).2.2⟩

private lemma exists_tile_bot_eq_at_open_seg {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) {S₀ : HorizTrapOrTri} (hS₀ : S₀ ∈ tiles)
    {b x₁ x₂ : ℝ} (hb : T.yBot < b ∧ b < T.yTop) (hS₀_top : S₀.yTop = b) (hx12 : x₁ < x₂)
    (hx_in : S₀.leftX b ≤ x₁ ∧ x₂ ≤ S₀.rightX b) :
    ∃ S₁ ∈ tiles, S₁.yBot = b ∧ ∃ x₀ ∈ Set.Ioo x₁ x₂, S₁.xBotL < x₀ ∧ x₀ < S₁.xBotR := by
  have hbad : (⋃ S' ∈ tiles, {S'.xBotL, S'.xBotR, S'.leftX b, S'.rightX b}).Finite :=
    tiles.finite_toSet.biUnion fun _ _ ↦ (((Set.finite_singleton _).insert _).insert _).insert _
  obtain ⟨x₀, ⟨hx0L, hx0R⟩, hx0_bad⟩ := ((Set.Ioo_infinite hx12).sdiff hbad).nonempty
  have hL0 := lt_of_le_of_lt hx_in.1 hx0L; have hR0 := lt_of_lt_of_le hx0R hx_in.2
  have hS0LR := S₀.leftX_le_rightX (y := b) (by linarith [S₀.yBot_lt_yTop]) hS₀_top.ge
  have hLT := tile_pair_mem htil hS₀ ⟨by linarith [S₀.yBot_lt_yTop], hS₀_top.ge, le_rfl, hS0LR⟩
  have hRT := tile_pair_mem htil hS₀ ⟨by linarith [S₀.yBot_lt_yTop], hS₀_top.ge, hS0LR, le_rfl⟩
  obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.mp ((isOpen_lt T.continuous_leftX
    (continuous_const (y := x₀))).inter (isOpen_lt (continuous_const (y := x₀))
    T.continuous_rightX)) b ⟨lt_of_le_of_lt hLT.2.2.1 hL0, lt_of_lt_of_le hR0 hRT.2.2.2⟩
  obtain ⟨S₁, hS₁, hp₀, hS₁top, _⟩ := exists_tile_above_gap htil (yMax := min T.yTop (b + r / 2))
    (lt_min hb.2 (by linarith)) hb.1.le (min_le_left _ _) (g := fun _ ↦ x₀) continuous_const
    fun y hy1 hy2 ↦ by
      have hyr := lt_of_lt_of_le hy2 (min_le_right T.yTop (b + r / 2))
      have hyb := hU (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
        : y ∈ Metric.ball b r)
      exact ⟨hyb.1.le, hyb.2.le⟩
  have hp₀' := pair_mem_toSet.mp hp₀
  have hS₁_bot : S₁.yBot = b := le_antisymm hp₀'.1 (by
    by_contra hlt; push Not at hlt
    exact disjoint_at_endpoint htil hS₀ hS₁ (fun h ↦ by rw [← h, hS₀_top] at hS₁top; linarith)
      (lt_trans hL0 (lt_of_le_of_ne hp₀'.2.2.2
        fun h ↦ hx0_bad (Set.mem_biUnion hS₁ (Or.inr (Or.inr (Or.inr h))))))
      (lt_trans (lt_of_le_of_ne hp₀'.2.2.1
        fun h ↦ hx0_bad (Set.mem_biUnion hS₁ (Or.inr (Or.inr (Or.inl h.symm))))) hR0)
      (Or.inr ⟨by linarith [S₀.yBot_lt_yTop], hS₀_top.ge, hlt, hp₀'.2.1⟩))
  exact ⟨S₁, hS₁, hS₁_bot, x₀, ⟨hx0L, hx0R⟩,
    lt_of_le_of_ne (by rw [← S₁.leftX_yBot, hS₁_bot]; exact hp₀'.2.2.1)
      (fun h ↦ hx0_bad (Set.mem_biUnion hS₁ (Or.inl h.symm))),
    lt_of_le_of_ne (by rw [← S₁.rightX_yBot, hS₁_bot]; exact hp₀'.2.2.2)
      (fun h ↦ hx0_bad (Set.mem_biUnion hS₁ (Or.inr (Or.inl h))))⟩

private lemma exists_min_by_xBotL_slopeL (s : Finset HorizTrapOrTri) (hs : s.Nonempty) :
    ∃ S₀ ∈ s, ∀ S ∈ s, S₀.xBotL < S.xBotL ∨ (S₀.xBotL = S.xBotL ∧ S₀.slopeL ≤ S.slopeL) := by
  obtain ⟨S₁, hS₁, hminX⟩ := s.exists_min_image HorizTrapOrTri.xBotL hs
  obtain ⟨S₀, hS₀, hminM⟩ := (s.filter (·.xBotL = S₁.xBotL)).exists_min_image
    HorizTrapOrTri.slopeL ⟨S₁, Finset.mem_filter.mpr ⟨hS₁, rfl⟩⟩
  exact ⟨S₀, (Finset.mem_filter.mp hS₀).1, fun S hS ↦ (lt_or_eq_of_le (hminX S hS)).elim
    (fun h ↦ Or.inl (by linarith [(Finset.mem_filter.mp hS₀).2]))
    (fun h ↦ Or.inr ⟨by linarith [(Finset.mem_filter.mp hS₀).2],
      hminM S (Finset.mem_filter.mpr ⟨hS, h.symm⟩)⟩)⟩

private lemma no_left_gap_above {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) {Tᵢ : HorizTrapOrTri} (hTi_mem : Tᵢ ∈ tiles)
    {b yMax : ℝ} (hby : b < yMax) (hbT : T.yBot ≤ b) (hyMax_top : yMax ≤ Tᵢ.yTop)
    (hTi_bot : Tᵢ.yBot = b) (hTi_minH : ∀ S ∈ tiles, S.yBot = b →
      Tᵢ.xBotL < S.xBotL ∨ (Tᵢ.xBotL = S.xBotL ∧ Tᵢ.slopeL ≤ S.slopeL))
    {g₁ : ℝ → ℝ} (hg₁ : Continuous g₁) (hg₁_b : g₁ b = Tᵢ.xBotL)
    (hle_g₁ : ∀ y, b < y → y < yMax → T.leftX y ≤ g₁ y ∧ g₁ y < Tᵢ.leftX y)
    (hleft_ok : ∀ S' ∈ tiles, S'.yBot < b → b < S'.yTop → S'.leftX b ≤ Tᵢ.xBotL →
      Tᵢ.xBotL ≤ S'.rightX b → (∀ N : ℕ, ∃ k ≥ N,
        S'.leftX (seqY b yMax k) ≤ (g₁ (seqY b yMax k) + Tᵢ.leftX (seqY b yMax k)) / 2 ∧
        (g₁ (seqY b yMax k) + Tᵢ.leftX (seqY b yMax k)) / 2 ≤ S'.rightX (seqY b yMax k)) →
      S'.leftX b = Tᵢ.xBotL) : False := by
  obtain ⟨S', hS', hp', hS'top, hgap_k⟩ := exists_tile_above_gap htil hby hbT
    (le_trans hyMax_top (tile_yTop_le htil hTi_mem)) (g := fun y ↦ (g₁ y + Tᵢ.leftX y) / 2)
    ((hg₁.add Tᵢ.continuous_leftX).div_const 2) fun y hy1 hy2 ↦ by
      have := hle_g₁ y hy1 hy2; have := (tile_pair_mem htil hTi_mem ⟨by linarith,
        le_trans hy2.le hyMax_top, le_rfl, Tᵢ.leftX_le_rightX (by linarith)
        (le_trans hy2.le hyMax_top)⟩).2.2.2
      exact ⟨by linarith, by linarith⟩
  rw [show (g₁ b + Tᵢ.leftX b) / 2 = Tᵢ.xBotL by rw [hg₁_b, ← hTi_bot, Tᵢ.leftX_yBot]; ring] at hp'
  have hp'' := pair_mem_toSet.mp hp'; rcases eq_or_lt_of_le hp''.1 with hS'b | hlt_bot
  · have hS'x : S'.xBotL ≤ Tᵢ.xBotL := by rw [← S'.leftX_yBot, hS'b]; exact hp''.2.2.1
    rcases hTi_minH S' hS' hS'b with hlt | ⟨heq, _⟩; · linarith
    obtain ⟨k, _, hkL, _⟩ := hgap_k 0; let δ := (yMax - b) / (k + 2 : ℝ)
    obtain ⟨hδ, _⟩ := div_nat_pos_lt (sub_pos.mpr hby) k
    have : seqY b yMax k = b + δ := rfl
    have := (hle_g₁ (b + δ) (by linarith) (by linarith [(div_nat_pos_lt (sub_pos.mpr hby) k).2])).2
    have hS'L_d : S'.leftX (b + δ) < Tᵢ.leftX (b + δ) := by
      have : S'.leftX (b + δ) ≤ (g₁ (b + δ) + Tᵢ.leftX (b + δ)) / 2 := hkL; linarith
    have h1 := S'.leftX_add δ; rw [hS'b] at h1; have h2 := Tᵢ.leftX_add δ; rw [hTi_bot] at h2
    rw [h1, h2, heq] at hS'L_d
    linarith [(mul_lt_mul_iff_right₀ hδ).mp (by linarith : δ * S'.slopeL < δ * Tᵢ.slopeL)]
  · have hS'Lb := hleft_ok S' hS' hlt_bot hS'top hp''.2.2.1 hp''.2.2.2 hgap_k
    have hpos0 : Tᵢ.leftX b < S'.rightX b := by
      rw [show Tᵢ.leftX b = Tᵢ.xBotL by rw [← hTi_bot, Tᵢ.leftX_yBot], ← hS'Lb]
      exact S'.leftX_lt_rightX hlt_bot hS'top
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_add_div_nat b (yMax - b)).eventually
      (((isOpen_lt Tᵢ.continuous_leftX S'.continuous_rightX).inter isOpen_Iio).mem_nhds
        ⟨hpos0, lt_min hS'top hby⟩))
    obtain ⟨k, hk_ge, hkL, _⟩ := hgap_k N; let δ := (yMax - b) / (k + 2 : ℝ)
    have hδ0 : 0 < δ := by positivity
    obtain ⟨hSR_gt, hδ_top⟩ := hN k hk_ge; have ⟨hδS, hδM⟩ := lt_min_iff.mp hδ_top
    have := (hle_g₁ (b + δ) (by linarith) hδM).2
    have hkL' : S'.leftX (b + δ) ≤ (g₁ (b + δ) + Tᵢ.leftX (b + δ)) / 2 := hkL
    exact interior_disjoint_at_y htil hTi_mem hS'
      (fun h ↦ by rw [← h, hTi_bot] at hlt_bot; exact hlt_bot.ne rfl) (y := b + δ)
      ⟨by linarith [hTi_bot], by linarith [hyMax_top, hδM]⟩ ⟨by linarith, hδS⟩ hSR_gt
      (lt_trans (by linarith : S'.leftX (b + δ) < Tᵢ.leftX (b + δ))
        (Tᵢ.leftX_lt_rightX (y := b + δ) (by linarith [hTi_bot]) (by linarith [hyMax_top, hδM])))

private lemma no_horiz_slant_collision {T : HorizTrapOrTri} {tiles : Finset HorizTrapOrTri}
    (htil : IsHorizTrapOrTriTiling T.toSet tiles) {Tᵢ : HorizTrapOrTri} (hTi_mem : Tᵢ ∈ tiles)
    {b : ℝ} (hb_range : T.yBot < b ∧ b < T.yTop) (hTi_bot : Tᵢ.yBot = b)
    (hne_TL : Tᵢ.leftX ≠ T.leftX) (hne_TR : Tᵢ.leftX ≠ T.rightX)
    (hTi_minH : ∀ S ∈ tiles, S.yBot = b →
      Tᵢ.xBotL < S.xBotL ∨ (Tᵢ.xBotL = S.xBotL ∧ Tᵢ.slopeL ≤ S.slopeL))
    (hTi_minS : ∀ S ∈ tiles, S.leftX = Tᵢ.leftX → Tᵢ.yBot ≤ S.yBot) : False := by
  have hTiL : Tᵢ.xBotL = Tᵢ.leftX b := ((congrArg Tᵢ.leftX hTi_bot.symm).trans Tᵢ.leftX_yBot).symm
  have hTiR : Tᵢ.xBotR = Tᵢ.rightX b :=
    ((congrArg Tᵢ.rightX hTi_bot.symm).trans Tᵢ.rightX_yBot).symm
  have hTi_in_T := (tile_pair_mem htil hTi_mem (x := Tᵢ.xBotL) (y := b) ⟨hTi_bot.le,
    by linarith [Tᵢ.yBot_lt_yTop], hTiL.symm.le, hTiR.symm ▸ Tᵢ.bot_le⟩).2.2
  rcases eq_or_lt_of_le hTi_in_T.1 with h_on_L | h_gt_L
  · have hlt := affine_lt_on_Ioo (isAffineFn_leftX T) (isAffineFn_leftX Tᵢ) (a := b)
      (b := Tᵢ.yTop) (fun y hy1 hy2 ↦ (tile_pair_mem htil hTi_mem ⟨by linarith, hy2.le, le_rfl,
        Tᵢ.leftX_le_rightX (by linarith) hy2.le⟩).2.2.1) hne_TL.symm
    exact no_left_gap_above htil hTi_mem (by linarith [Tᵢ.yBot_lt_yTop]) hb_range.1.le le_rfl
      hTi_bot hTi_minH T.continuous_leftX h_on_L (fun y hy1 hy2 ↦ ⟨le_rfl, hlt y hy1 hy2⟩)
      fun S' hS' hb' ht' hLb _ _ ↦ le_antisymm hLb (by linarith [(tile_pair_mem htil hS'
        ⟨hb'.le, ht'.le, le_rfl, S'.leftX_le_rightX hb'.le ht'.le⟩).2.2.1])
  · let δ₀ := Tᵢ.xBotL - T.leftX b
    obtain ⟨S_j, hS_j, hinf_j⟩ := tile_covering_seq htil
      (fun k ↦ WithLp.toLp 2 ![Tᵢ.xBotL - δ₀ / (k + 2 : ℝ), b]) fun k ↦ pair_mem_toSet.mpr
        ⟨hb_range.1.le, hb_range.2.le, by linarith [(div_nat_pos_lt (sub_pos.mpr h_gt_L) k).2],
          by linarith [hTi_in_T.2, (div_nat_pos_lt (sub_pos.mpr h_gt_L) k).1]⟩
    have hp_lim := pair_mem_toSet.mp (mem_toSet_of_inf_pts (by
      simpa [sub_eq_add_neg, neg_div] using tendsto_add_div_nat Tᵢ.xBotL (-δ₀))
      tendsto_const_nhds hinf_j)
    obtain ⟨k₀, hk₀⟩ := hinf_j.nonempty
    have hSj_left_lt : S_j.leftX b < Tᵢ.xBotL := by
      linarith [(pair_mem_toSet.mp hk₀).2.2.1, (div_nat_pos_lt (sub_pos.mpr h_gt_L) k₀).1]
    have hSj_ne_bot : S_j.yBot ≠ b := fun heq ↦ by
      have h := hSj_left_lt; rw [← heq, S_j.leftX_yBot] at h
      rcases hTi_minH S_j hS_j heq with _ | ⟨_, _⟩ <;> linarith
    have hSj_ne_top : S_j.yTop ≠ b := fun heq ↦ by
      obtain ⟨S₁, hS₁, hS₁_bot, _, hw, hS₁_L, _⟩ := exists_tile_bot_eq_at_open_seg htil hS_j
        hb_range heq hSj_left_lt ⟨le_rfl, hp_lim.2.2.2⟩
      rcases hTi_minH S₁ hS₁ hS₁_bot with _ | ⟨_, _⟩ <;> linarith [hw.2]
    have hSj_y : S_j.yBot < b ∧ b < S_j.yTop :=
      ⟨lt_of_le_of_ne hp_lim.1 hSj_ne_bot, lt_of_le_of_ne hp_lim.2.1 hSj_ne_top.symm⟩
    have hneST : S_j ≠ Tᵢ := fun h ↦ by rw [h, hTi_bot] at hSj_ne_bot; exact hSj_ne_bot rfl
    have hSj_TiR : S_j.leftX b < Tᵢ.rightX b := by
      rw [← hTiR]; exact lt_of_lt_of_le hSj_left_lt Tᵢ.bot_le
    have hSj_right_b : S_j.rightX b = Tᵢ.xBotL := le_antisymm (by
      by_contra hlt_R; push Not at hlt_R
      exact disjoint_at_endpoint htil hS_j hTi_mem hneST hSj_TiR (hTiL ▸ hlt_R)
        (Or.inl ⟨hSj_y.1.le, hSj_y.2, hTi_bot.le, by linarith [Tᵢ.yBot_lt_yTop]⟩)) hp_lim.2.2.2
    have hSj_right_eq : S_j.rightX = Tᵢ.leftX := by
      by_contra hne_ST
      obtain ⟨η, _, hU⟩ := Metric.isOpen_iff.mp
        (isOpen_lt S_j.continuous_leftX Tᵢ.continuous_rightX) b hSj_TiR
      let yMax := min (b + η / 2) (min S_j.yTop Tᵢ.yTop)
      have hyMax : b < yMax := lt_min (by linarith) (lt_min hSj_y.2 (by linarith [Tᵢ.yBot_lt_yTop]))
      have hyMax_L : yMax ≤ b + η / 2 := min_le_left _ _
      have hyMax_S : yMax ≤ S_j.yTop := (min_le_right _ _).trans (min_le_left S_j.yTop Tᵢ.yTop)
      have hyMax_T : yMax ≤ Tᵢ.yTop := (min_le_right _ _).trans (min_le_right S_j.yTop Tᵢ.yTop)
      have hle_on : ∀ y, b < y → y < yMax → S_j.rightX y ≤ Tᵢ.leftX y := fun y hy1 hy2 ↦ by
        have hyb : y - b < η := by linarith [hy2, hyMax_L]
        have hTR := hU (Metric.mem_ball.mpr
          (by rw [Real.dist_eq, abs_of_pos (by linarith)]; exact hyb) : y ∈ Metric.ball b η)
        by_contra hgt; push Not at hgt; exact interior_disjoint_at_y htil hS_j hTi_mem hneST
          (y := y) ⟨lt_trans hSj_y.1 hy1, by linarith [hy2, hyMax_S]⟩
          ⟨by linarith [hTi_bot], by linarith [hy2, hyMax_T]⟩ hTR hgt
      have hlt_on := affine_lt_on_Ioo (isAffineFn_rightX S_j) (isAffineFn_leftX Tᵢ) hle_on hne_ST
      exact no_left_gap_above htil hTi_mem hyMax hb_range.1.le hyMax_T hTi_bot hTi_minH
        S_j.continuous_rightX hSj_right_b (fun y hy1 hy2 ↦ have hyS := (lt_of_lt_of_le hy2
          hyMax_S).le
          ⟨(tile_pair_mem htil hS_j ⟨by linarith [hSj_y.1], hyS,
            S_j.leftX_le_rightX (by linarith [hSj_y.1]) hyS, le_rfl⟩).2.2.1, hlt_on y hy1 hy2⟩)
        fun S' hS' hlt_bot hS'top hS'Lb hS'Rb hgap_k ↦ le_antisymm hS'Lb (by
          by_contra hL_lt; push Not at hL_lt
          have hne_jS' : S_j ≠ S' := fun heq ↦ by
            obtain ⟨k, _, _, hkR⟩ := hgap_k 0; have := div_nat_pos_lt (sub_pos.mpr hyMax) k
            have := hlt_on (seqY b yMax k) (by unfold seqY; linarith) (by unfold seqY; linarith)
            have hkR' : (S_j.rightX _ + Tᵢ.leftX _) / 2 ≤ S'.rightX _ := hkR
            rw [← heq] at hkR'; linarith
          have hSjLR := S_j.leftX_lt_rightX hSj_y.1 hSj_y.2; rw [hSj_right_b] at hSjLR
          exact disjoint_at_endpoint htil hS_j hS' hne_jS' (lt_of_lt_of_le hSjLR hS'Rb)
            (hSj_right_b ▸ hL_lt) (Or.inr ⟨hSj_y.1, hSj_y.2.le, hlt_bot, hS'top.le⟩))
    obtain ⟨S_k, hS_k, hSk_left, _, _⟩ := right_edge_is_other_left_edge htil hS_j hSj_y.1 le_rfl
      hSj_y.2.le (fun heq ↦ hne_TR (by rw [← hSj_right_eq, heq]))
    linarith [hTi_minS S_k hS_k (by rw [hSk_left, hSj_right_eq])]

/-- **Lemma `l:coordvaluesfortriangles`**: If `T : HorizTrapOrTri` is tiled by `tiles`, then the
intersection of `T.interiorSet` with the union of the tile boundaries `frontier S.toSet` is
covered by at most `tiles.card - 1` bounding lines drawn from the tiles. -/
theorem horizTrapOrTri_tiling_interior_lines (T : HorizTrapOrTri)
    (tiles : Finset HorizTrapOrTri) (htil : IsHorizTrapOrTriTiling T.toSet tiles) :
    ∃ L : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      L.card ≤ tiles.card - 1 ∧ (∀ ℓ ∈ L, ∃ S ∈ tiles, ℓ ∈ S.boundingLines) ∧
      (T.interiorSet ∩ ⋃ S ∈ tiles, frontier S.toSet) ⊆ ⋃ ℓ ∈ L, ℓ := by
  classical
  let H_vals := (tiles.filter (fun S ↦ T.yBot < S.yBot ∧ S.yBot < T.yTop ∧
    S.xBotL < S.xBotR)).image HorizTrapOrTri.yBot
  let S_lines := (tiles.image (fun S ↦ slantLine S.leftX) ∪
    tiles.image (fun S ↦ slantLine S.rightX)).filter
    (fun ℓ ↦ ℓ ≠ slantLine T.leftX ∧ ℓ ≠ slantLine T.rightX)
  let L := H_vals.image horizLine ∪ S_lines
  let pickH (b : ℝ) : HorizTrapOrTri :=
    if h : (tiles.filter (·.yBot = b)).Nonempty then (exists_min_by_xBotL_slopeL _ h).choose else T
  have hpickH (b : ℝ) (h : (tiles.filter (·.yBot = b)).Nonempty) : pickH b ∈ tiles ∧
      (pickH b).yBot = b ∧ ∀ S' ∈ tiles, S'.yBot = b → (pickH b).xBotL < S'.xBotL ∨
      ((pickH b).xBotL = S'.xBotL ∧ (pickH b).slopeL ≤ S'.slopeL) := by
    have hs := (exists_min_by_xBotL_slopeL _ h).choose_spec
    simp only [pickH, h, ↓reduceDIte]
    exact ⟨(Finset.mem_filter.mp hs.1).1, (Finset.mem_filter.mp hs.1).2,
      fun S' hS' hSy ↦ hs.2 S' (Finset.mem_filter.mpr ⟨hS', hSy⟩)⟩
  let pickS (ℓ : Set (EuclideanSpace ℝ (Fin 2))) : HorizTrapOrTri :=
    if h : (tiles.filter (slantLine ·.leftX = ℓ)).Nonempty then
      ((tiles.filter (slantLine ·.leftX = ℓ)).exists_min_image (·.yBot) h).choose else T
  have hpickS (ℓ : Set (EuclideanSpace ℝ (Fin 2)))
      (h : (tiles.filter (slantLine ·.leftX = ℓ)).Nonempty) :
      pickS ℓ ∈ tiles ∧ slantLine (pickS ℓ).leftX = ℓ ∧
      ∀ S' ∈ tiles, slantLine S'.leftX = ℓ → (pickS ℓ).yBot ≤ S'.yBot := by
    have hs := ((tiles.filter (slantLine ·.leftX = ℓ)).exists_min_image (·.yBot) h).choose_spec
    simp only [pickS, h, ↓reduceDIte]
    exact ⟨(Finset.mem_filter.mp hs.1).1, (Finset.mem_filter.mp hs.1).2,
      fun S' hS' hSℓ ↦ hs.2 S' (Finset.mem_filter.mpr ⟨hS', hSℓ⟩)⟩
  have hH_ne : ∀ b ∈ H_vals, (tiles.filter (·.yBot = b)).Nonempty := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨S, hS, rfl⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, rfl⟩⟩
  have hS_ne : ∀ ℓ ∈ S_lines, (tiles.filter (slantLine ·.leftX = ℓ)).Nonempty := fun ℓ hℓ ↦ by
    rcases Finset.mem_filter.mp hℓ with ⟨hmem, _, hneR⟩
    rcases Finset.mem_union.mp hmem with hL | hR <;>
      rcases Finset.mem_image.mp ‹_› with ⟨S, hS, rfl⟩
    · exact ⟨S, Finset.mem_filter.mpr ⟨hS, rfl⟩⟩
    · obtain ⟨S', hS', hS'eq, _⟩ := right_edge_is_other_left_edge htil hS S.yBot_lt_yTop
        le_rfl le_rfl (fun h ↦ hneR (by rw [h]))
      exact ⟨S', Finset.mem_filter.mpr ⟨hS', by rw [hS'eq]⟩⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · have hbot_ne : (tiles.filter (·.yBot = T.yBot)).Nonempty := by
      obtain ⟨S, hS, hp₀, _⟩ := exists_tile_above_gap htil T.yBot_lt_yTop le_rfl le_rfl
        (g := fun y ↦ (T.leftX y + T.rightX y) / 2)
        ((T.continuous_leftX.add T.continuous_rightX).div_const 2) fun y hy1 hy2 ↦ by
          have := T.leftX_lt_rightX hy1 hy2; exact ⟨by linarith, by linarith⟩
      exact ⟨S, Finset.mem_filter.mpr
        ⟨hS, le_antisymm (pair_mem_toSet.mp hp₀).1 (tile_yBot_ge htil hS)⟩⟩
    let S₀ := pickH T.yBot; obtain ⟨hS₀_mem, hS₀_yBot, hS₀_min⟩ := hpickH T.yBot hbot_ne
    have hS₀_leftX : S₀.leftX = T.leftX := by
      by_contra hne
      have hlt_on := affine_lt_on_Ioo (isAffineFn_leftX T) (isAffineFn_leftX S₀) (a := T.yBot)
        (b := S₀.yTop) (fun y hy1 hy2 ↦ (tile_pair_mem htil hS₀_mem ⟨by linarith, hy2.le, le_rfl,
          S₀.leftX_le_rightX (by linarith) hy2.le⟩).2.2.1) (Ne.symm hne)
      have hTL_b : T.leftX T.yBot = S₀.xBotL := by
        have hp := tile_pair_mem htil hS₀_mem (x := S₀.xBotL) (y := T.yBot) ⟨hS₀_yBot.le,
          by linarith [hS₀_yBot, S₀.yBot_lt_yTop],
          ((congrArg S₀.leftX hS₀_yBot.symm).trans S₀.leftX_yBot).le,
          S₀.bot_le.trans ((congrArg S₀.rightX hS₀_yBot.symm).trans S₀.rightX_yBot).ge⟩
        refine le_antisymm hp.2.2.1 ?_; by_contra hlt; push Not at hlt
        have hmT : WithLp.toLp 2 ![(T.leftX T.yBot + S₀.xBotL) / 2, T.yBot] ∈ T.toSet :=
          pair_mem_toSet.mpr ⟨le_rfl, T.yBot_lt_yTop.le, by linarith, by linarith [hp.2.2.2]⟩
        rcases Set.mem_iUnion₂.mp (((isHorizTrapOrTriTiling_def _ _).mp htil).1.symm ▸ hmT) with
          ⟨S', hS', hmS'⟩
        have hmS'' := pair_mem_toSet.mp hmS'
        have hS'bot : S'.yBot = T.yBot := le_antisymm hmS''.1 (tile_yBot_ge htil hS')
        have := hmS''.2.2.1; rw [(congrArg S'.leftX hS'bot.symm).trans S'.leftX_yBot] at this
        rcases hS₀_min S' hS' hS'bot with h1 | ⟨h1, _⟩ <;> linarith
      exact no_left_gap_above htil hS₀_mem (by linarith [S₀.yBot_lt_yTop]) le_rfl le_rfl
        hS₀_yBot hS₀_min T.continuous_leftX hTL_b (fun y hy1 hy2 ↦ ⟨le_rfl, hlt_on y hy1 hy2⟩)
        (fun S' hS' hlt_bot _ _ _ _ ↦ absurd hlt_bot (not_lt.mpr (tile_yBot_ge htil hS')))
    let f : Set (EuclideanSpace ℝ (Fin 2)) → HorizTrapOrTri := fun ℓ ↦
      if h : ∃ b ∈ H_vals, ℓ = horizLine b then pickH (Classical.choose h) else pickS ℓ
    have hL_S : ∀ {ℓ}, ℓ ∈ L → ¬ (∃ b ∈ H_vals, ℓ = horizLine b) → ℓ ∈ S_lines := fun hℓ hh ↦
      (Finset.mem_union.mp hℓ).resolve_left fun hH ↦ by
        rcases Finset.mem_image.mp hH with ⟨b, hb, rfl⟩; exact hh ⟨b, hb, rfl⟩
    have hf_range : ∀ ℓ ∈ L, f ℓ ∈ tiles.erase S₀ := fun ℓ hℓ ↦ Finset.mem_erase.mpr (by
      by_cases hh : ∃ b ∈ H_vals, ℓ = horizLine b <;> simp only [f, hh, ↓reduceDIte]
      · have hb := (Classical.choose_spec hh).1; obtain ⟨hm, hbot, _⟩ := hpickH _ (hH_ne _ hb)
        rcases Finset.mem_image.mp hb with ⟨S₁, hS₁, hS₁eq⟩
        have := (Finset.mem_filter.mp hS₁).2.1
        exact ⟨fun heq ↦ by rw [heq, hS₀_yBot, ← hS₁eq] at hbot; linarith, hm⟩
      · have hℓS := hL_S hℓ hh; obtain ⟨hm, hℓ_eq, _⟩ := hpickS ℓ (hS_ne ℓ hℓS)
        exact ⟨fun heq ↦ (Finset.mem_filter.mp hℓS).2.1 (by rw [← hℓ_eq, heq, hS₀_leftX]), hm⟩)
    have hf_inj : Set.InjOn f L := fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heqf ↦ by
      have hcoll : ∀ {ℓh ℓs}, ℓs ∈ L → (∃ b ∈ H_vals, ℓh = horizLine b) →
          ¬ (∃ b ∈ H_vals, ℓs = horizLine b) → f ℓh = f ℓs → False := by
        intro ℓh ℓs hℓs hh hs heq; simp only [f] at heq; split_ifs at heq
        have hℓsS := hL_S hℓs hs; have hb := Classical.choose_spec hh
        obtain ⟨hTi_mem, hTi_bot, hTi_minH⟩ := hpickH _ (hH_ne _ hb.1)
        obtain ⟨_, hTi_left, hTi_minS⟩ := hpickS _ (hS_ne _ hℓsS); rw [← heq] at hTi_left hTi_minS
        have hb_range : T.yBot < Classical.choose hh ∧ Classical.choose hh < T.yTop := by
          rcases Finset.mem_image.mp hb.1 with ⟨S, hS, hSeq⟩
          have hf := (Finset.mem_filter.mp hS).2; rw [← hSeq]; exact ⟨hf.1, hf.2.1⟩
        exact no_horiz_slant_collision htil hTi_mem hb_range hTi_bot
          (fun h ↦ (Finset.mem_filter.mp hℓsS).2.1 (by rw [← hTi_left, h]))
          (fun h ↦ (Finset.mem_filter.mp hℓsS).2.2 (by rw [← hTi_left, h]))
          hTi_minH (fun S hS hSeq ↦ hTi_minS S hS (by rw [hSeq, hTi_left]))
      by_cases h1 : ∃ b ∈ H_vals, ℓ₁ = horizLine b <;>
          by_cases h2 : ∃ b ∈ H_vals, ℓ₂ = horizLine b
      · simp only [f] at heqf; split_ifs at heqf
        have hb1 := Classical.choose_spec h1; have hb2 := Classical.choose_spec h2
        rw [hb1.2, hb2.2, ← (hpickH _ (hH_ne _ hb1.1)).2.1,
          ← (hpickH _ (hH_ne _ hb2.1)).2.1, heqf]
      · exact absurd heqf (hcoll hℓ₂ h1 h2)
      · exact absurd heqf.symm (hcoll hℓ₁ h2 h1)
      · simp only [f] at heqf; split_ifs at heqf
        rw [← (hpickS _ (hS_ne _ (hL_S hℓ₁ h1))).2.1,
          ← (hpickS _ (hS_ne _ (hL_S hℓ₂ h2))).2.1, heqf]
    calc L.card = (L.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (tiles.erase S₀).card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_range)
      _ = tiles.card - 1 := Finset.card_erase_of_mem hS₀_mem
  · intro ℓ hℓ; rcases Finset.mem_union.mp hℓ with hH | hS
    · rcases Finset.mem_image.mp hH with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨S, hS_mem, rfl⟩
      exact ⟨S, (Finset.mem_filter.mp hS_mem).1,
        by simp [HorizTrapOrTri.mem_boundingLines, horizLine]⟩
    · rcases Finset.mem_filter.mp hS with ⟨hmem, _⟩
      rcases Finset.mem_union.mp hmem with hL | hR <;>
        rcases Finset.mem_image.mp ‹_› with ⟨S, hS_mem, rfl⟩ <;>
        exact ⟨S, hS_mem, by simp [HorizTrapOrTri.mem_boundingLines, slantLine]⟩
  · intro p ⟨hpT, hpF⟩; rcases Set.mem_iUnion₂.mp hpF with ⟨S, hS, hpS⟩
    rw [S.frontier_toSet] at hpS; rcases hpS with ⟨hpS_in, hpS_nint⟩
    simp only [HorizTrapOrTri.mem_interiorSet] at hpT hpS_nint
    simp only [HorizTrapOrTri.mem_toSet] at hpS_in
    have hslant_mem : ∀ {g : ℝ → ℝ}, (g = S.leftX ∨ g = S.rightX) → p 0 = g (p 1) →
        p ∈ ⋃ ℓ ∈ L, ℓ := fun {g} hg hpg ↦
      Set.mem_iUnion₂.mpr ⟨slantLine g, Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hg.elim (fun h ↦ Finset.mem_union.mpr (Or.inl (h ▸ Finset.mem_image_of_mem _ hS)))
          (fun h ↦ Finset.mem_union.mpr (Or.inr (h ▸ Finset.mem_image_of_mem _ hS))),
         fun heq ↦ hpT.2.2.1.ne' ((Set.ext_iff.mp heq p).mp hpg),
         fun heq ↦ hpT.2.2.2.ne ((Set.ext_iff.mp heq p).mp hpg)⟩)), hpg⟩
    by_cases h0L : p 0 = S.leftX (p 1); · exact hslant_mem (Or.inl rfl) h0L
    by_cases h0R : p 0 = S.rightX (p 1); · exact hslant_mem (Or.inr rfl) h0R
    by_cases h1B : p 1 = S.yBot
    · by_cases hbot_lt : S.xBotL < S.xBotR
      · exact Set.mem_iUnion₂.mpr ⟨horizLine S.yBot, Finset.mem_union.mpr (Or.inl
          (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨hS, by linarith [hpT.1], by linarith [hpT.2.1], hbot_lt⟩)))), h1B⟩
      · have := hpS_in.2.2; rw [h1B, S.leftX_yBot, S.rightX_yBot] at this
        exact absurd (by rw [h1B, S.leftX_yBot]; linarith [S.bot_le]) h0L
    · have h1T : p 1 = S.yTop := by
        by_contra hne; exact hpS_nint ⟨lt_of_le_of_ne hpS_in.1 (Ne.symm h1B),
          lt_of_le_of_ne hpS_in.2.1 hne, lt_of_le_of_ne hpS_in.2.2.1 (Ne.symm h0L),
          lt_of_le_of_ne hpS_in.2.2.2 h0R⟩
      by_cases htop_lt : S.xTopL < S.xTopR
      · obtain ⟨S₁, hS₁, hS₁_bot, _, _, hS₁L, hS₁R⟩ := exists_tile_bot_eq_at_open_seg htil hS
          ⟨by linarith [hpT.1], by linarith [hpT.2.1]⟩ h1T.symm htop_lt
          (by rw [h1T, S.leftX_yTop, S.rightX_yTop]; exact ⟨le_rfl, le_rfl⟩)
        refine Set.mem_iUnion₂.mpr ⟨horizLine S.yTop, Finset.mem_union.mpr (Or.inl ?_), h1T⟩
        rw [show S.yTop = S₁.yBot by rw [← h1T, ← hS₁_bot]]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨hS₁, hS₁_bot ▸ hpT.1, hS₁_bot ▸ hpT.2.1, lt_trans hS₁L hS₁R⟩))
      · have := hpS_in.2.2; rw [h1T, S.leftX_yTop, S.rightX_yTop] at this
        exact absurd (by rw [h1T, S.leftX_yTop]; linarith [S.top_le]) h0L

end

end Papers.arxiv_2201_11545
