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

public import Papers.arxiv_2201_11545.TriangleBoundaryAndWedge
import Mathlib.Tactic

/-!
# Equilateral Triangle Tilings: Potential Uniqueness

Formalization of Lemma `e:trcondition` (`oblique_tiling_potential_eq_on_b` and
`oblique_triangle_tiling_potential_eq_on_b`) from `arXiv:2201.11545` under standard Lean axioms.

## Source correspondence

- Lemma `e:trcondition` (Section `s:triangles`, `main.tex:1347-1454`).
-/

namespace Papers.arxiv_2201_11545

public section

private lemma exists_inf_of_forall_mem {α : Type*} {s : Finset α} {R : α → ℕ → Prop}
    (h : ∀ k, ∃ a ∈ s, R a k) : ∃ a ∈ s, {k : ℕ | R a k}.Infinite := by
  classical
  choose a ha hR using h
  obtain ⟨a₀, hinf⟩ := Finite.exists_infinite_fiber (fun k ↦ (⟨a k, ha k⟩ : s))
  exact ⟨a₀.1, a₀.2, (Set.infinite_coe_iff.mp hinf).mono fun k hk ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff] at hk; exact hk ▸ hR k⟩

private lemma tendsto_le_of_inf {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds a)) (hg : Filter.Tendsto g Filter.atTop (nhds b))
    (hinf : {k : ℕ | f k ≤ g k}.Infinite) : a ≤ b := by
  by_contra hlt; push Not at hlt
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg.eventually_lt hf hlt)
  obtain ⟨k, hk_mem, hk_gt⟩ := hinf.exists_gt N; exact absurd hk_mem (not_le.mpr (hN k hk_gt.le))

private lemma tendsto_add_div_nat (a c : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ a + c / (k + 2 : ℝ)) Filter.atTop (nhds a) := by
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
    (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop (tendsto_const_nhds (x := (2 : ℝ)))))

private lemma list_pair_lt : ∀ l : List ℝ, l.Pairwise (· < ·) → ∀ p ∈ l.zip l.tail, p.1 < p.2
  | [], _, _, h | [_], _, _, h => by simp at h
  | _ :: b :: t, hl, p, hp => (List.mem_cons.mp hp).elim
    (· ▸ (List.pairwise_cons.mp hl).1 b (List.mem_cons_self ..))
    (list_pair_lt (b :: t) (List.pairwise_cons.mp hl).2 p)

private lemma list_head_le {a : ℝ} {t : List ℝ} (hl : (a :: t).Pairwise (· < ·)) :
    ∀ z ∈ a :: t, a ≤ z := fun z hz ↦
  (List.mem_cons.mp hz).elim (· ▸ le_rfl) (fun h ↦ ((List.pairwise_cons.mp hl).1 z h).le)

private lemma list_mid_not_mem : ∀ l : List ℝ, l.Pairwise (· < ·) →
    ∀ p ∈ l.zip l.tail, ∀ z ∈ l, ¬ (p.1 < z ∧ z < p.2)
  | [], _, _, h, _, _, _ | [_], _, _, h, _, _, _ => by simp at h
  | _ :: b :: t, hl, p, hp, z, hz, ⟨h1, h2⟩ => by
    rcases List.pairwise_cons.mp hl with ⟨ha, hbt⟩
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hz with rfl | hz'
    · exact h1.ne rfl
    · linarith [list_head_le hbt z hz']
    · linarith [ha p.1 (List.of_mem_zip hp').1]
    · exact list_mid_not_mem (b :: t) hbt p hp' z hz' ⟨h1, h2⟩

private lemma list_telescope (δ : ℝ → ℝ) : ∀ l : List ℝ, l.Pairwise (· < ·) →
    ∀ u ∈ l, ∀ v ∈ l, u ≤ v → δ v - δ u = ((l.zip l.tail).map fun p ↦
      if u < (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < v then δ p.2 - δ p.1 else 0).sum
  | [], _, _, hu, _, _, _ => by simp at hu
  | [_], _, u, hu, v, hv, _ => by simp only [List.mem_singleton] at hu hv; subst hu hv; simp
  | a :: b :: t, hl, u, hu, v, hv, huv => by
    rcases List.pairwise_cons.mp hl with ⟨ha, hbt⟩; have hab := ha b (List.mem_cons_self ..)
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · rw [sub_self, eq_comm]; refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
      exact ite_eq_right_iff.mpr fun _ ↦ False.elim (by linarith)
    · have hb_le := list_head_le hbt v hv'
      have htail : (((b :: t).zip t).map fun p ↦
          if u < (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < v then δ p.2 - δ p.1 else 0) =
          (((b :: t).zip t).map fun p ↦
          if b < (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < v then δ p.2 - δ p.1 else 0) :=
        List.map_congr_left fun p hp ↦ by
          have h1 := list_head_le hbt p.1 (List.of_mem_zip hp).1
          have h2 := list_pair_lt (b :: t) hbt p hp
          simp only [show u < (p.1 + p.2) / 2 by linarith, show b < (p.1 + p.2) / 2 by linarith]
      have ih := list_telescope δ (b :: t) hbt b (List.mem_cons_self ..) v hv' hb_le
      dsimp only [List.tail] at ih
      change δ v - δ u = (if u < (u + b) / 2 ∧ (u + b) / 2 < v then δ b - δ u else 0) +
        (((b :: t).zip t).map _).sum
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith, by linarith⟩ h, htail, ← ih]; ring
    · linarith [ha u hu']
    · have := list_head_le hbt u hu'
      have ih := list_telescope δ (b :: t) hbt u hu' v hv' huv
      change δ v - δ u = (if u < (a + b) / 2 ∧ (a + b) / 2 < v then δ b - δ a else 0) +
        (((b :: t).zip t).map _).sum
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [h.1]), zero_add]; exact ih

private lemma sum_list_map_comm {α β : Type*} (s : Finset α) (l : List β) (f : α → β → ℝ) :
    (∑ x ∈ s, (l.map fun y ↦ f x y).sum) = (l.map fun y ↦ ∑ x ∈ s, f x y).sum := by
  induction l <;> simp_all [Finset.sum_add_distrib]

private lemma sum_ite_of_subsingleton {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] (c : ℝ) (huniq : ∀ a ∈ s, P a → ∀ b ∈ s, P b → a = b) :
    (∑ a ∈ s, if P a then c else 0) = if ∃ a ∈ s, P a then c else 0 := by
  by_cases hex : ∃ a ∈ s, P a
  · obtain ⟨a₀, ha₀, hPa₀⟩ := hex
    rw [ite_eq_left_iff.mpr (absurd ⟨a₀, ha₀, hPa₀⟩ ·), Finset.sum_eq_single a₀
      (fun b hb hne ↦ ite_eq_right_iff.mpr fun hPb ↦ absurd (huniq b hb hPb a₀ ha₀ hPa₀) hne)
      (absurd ha₀ ·), ite_eq_left_iff.mpr (absurd hPa₀ ·)]
  · rw [ite_eq_right_iff.mpr (absurd · hex),
      Finset.sum_eq_zero fun a ha ↦ ite_eq_right_iff.mpr fun hP ↦ absurd ⟨a, ha, hP⟩ hex]

private lemma mem_coordsSet_of_inf_seq {S : ObliqueTriangle} {a : ℝ} {y : ℕ → ℝ} {y₀ : ℝ}
    (hy : Filter.Tendsto y Filter.atTop (nhds y₀))
    (hinf : {k : ℕ | (a, y k) ∈ S.coordsSet}.Infinite) : (a, y₀) ∈ S.coordsSet := by
  obtain ⟨k₀, hk₀⟩ := hinf.nonempty; rcases lt_or_gt_of_ne S.side_ne_zero with h | h
  · have hk (k) (hm : (a, y k) ∈ S.coordsSet) :
        a ≤ S.x ∧ y k ≤ S.y ∧ S.x + S.y + S.side ≤ a + y k := by
      rw [S.coordsSet_neg h] at hm; exact hm
    rw [S.coordsSet_neg h]; exact ⟨(hk k₀ hk₀).1,
      tendsto_le_of_inf hy tendsto_const_nhds (hinf.mono fun k hm ↦ (hk k hm).2.1),
      tendsto_le_of_inf tendsto_const_nhds (tendsto_const_nhds.add hy)
        (hinf.mono fun k hm ↦ (hk k hm).2.2)⟩
  · have hk (k) (hm : (a, y k) ∈ S.coordsSet) :
        S.x ≤ a ∧ S.y ≤ y k ∧ a + y k ≤ S.x + S.y + S.side := by
      rw [S.coordsSet_pos h] at hm; exact hm
    rw [S.coordsSet_pos h]; exact ⟨(hk k₀ hk₀).1,
      tendsto_le_of_inf tendsto_const_nhds hy (hinf.mono fun k hm ↦ (hk k hm).2.1),
      tendsto_le_of_inf (tendsto_const_nhds.add hy) tendsto_const_nhds
        (hinf.mono fun k hm ↦ (hk k hm).2.2)⟩

private lemma cover_side_swap_at_m {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {tiles : Finset ObliqueTriangle} (htil : IsEquilateralTiling Ω tiles)
    {TΩ : HorizTrapOrTri} (hTΩ : TΩ.toSet = Ω) {bMin bMax : ℝ}
    (hBot : TΩ.yBot = Real.sqrt 3 * bMin / 2) (hTop : TΩ.yTop = Real.sqrt 3 * bMax / 2)
    {h m : ℝ} (hh1 : bMin < h) (hh2 : h < bMax)
    (hm_avoid : ∀ T ∈ tiles, m ≠ T.x ∧ m ≠ T.x + T.side ∧ m + h ≠ T.x + T.y + T.side)
    (hcov : (∃ T ∈ tiles, T.y = h ∧ 0 < T.side ∧ T.x < m ∧ m < T.x + T.side) ∨
      (∃ T ∈ tiles, T.y = h ∧ T.side < 0 ∧ T.x + T.side < m ∧ m < T.x)) :
    (∃ T ∈ tiles, T.y = h ∧ 0 < T.side ∧ T.x < m ∧ m < T.x + T.side) ∧
      (∃ T ∈ tiles, T.y = h ∧ T.side < 0 ∧ T.x + T.side < m ∧ m < T.x) := by
  classical
  obtain ⟨htil_cov, htil_disj⟩ := (isEquilateralTiling_def Ω tiles).mp htil
  have hm_in_TΩ : obliqueEquiv (m, h) ∈ TΩ.interiorSet := by
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs {T} (hT : T ∈ tiles) {a b} (hab : (a, b) ∈ T.coordsSet) :=
      ObliqueTriangle.coords_mem_trap_bounds htil hTΩ hBot hTop hT hab
    rcases hcov with ⟨T, hT, rfl, _, _, _⟩ | ⟨T, hT, rfl, _, _, _⟩ <;>
      [have h1 := (hs hT T.corners_mem_coordsSet.1).2.2.1;
       have h1 := (hs hT T.corners_mem_coordsSet.2.1).2.2.1] <;>
      [have h2 := (hs hT T.corners_mem_coordsSet.2.1).2.2.2;
       have h2 := (hs hT T.corners_mem_coordsSet.1).2.2.2] <;>
      (simp only [HorizTrapOrTri.mem_interiorSet, obliqueEquiv_apply_zero, obliqueEquiv_apply_one,
        hBot, hTop, HorizTrapOrTri.leftA_def, HorizTrapOrTri.rightA_def] at h1 h2 ⊢
       exact ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (TΩ.interior_toSet ▸ hm_in_TΩ))
  have hfib_dir (s : ℝ) (hs : s = 1 ∨ s = -1) : ∃ S ∈ tiles, (m, h) ∈ S.coordsSet ∧
      {k : ℕ | (m, h + s * (r / (k + 2 : ℝ))) ∈ S.coordsSet}.Infinite := by
    let yk : ℕ → ℝ := fun k ↦ h + s * (r / (k + 2 : ℝ))
    obtain ⟨S₀, hS₀, hinf⟩ := exists_inf_of_forall_mem fun k ↦ by
      have hk : obliqueEquiv (m, yk k) ∈ Ω := by
        rw [← hTΩ]; apply hball; rw [Metric.mem_ball, dist_obliqueEquiv]
        have hp : 0 < r / (k + 2 : ℝ) := by positivity
        have hab : |s * (r / (k + 2 : ℝ))| = r / (k + 2 : ℝ) := by
          rw [abs_mul, abs_of_pos hp]; rcases hs with rfl | rfl <;> norm_num
        simpa [yk, hab, Real.sqrt_sq_eq_abs] using div_lt_self hr (by linarith : (1 : ℝ) < k + 2)
      obtain ⟨S, hS, hmS⟩ := Set.mem_iUnion₂.mp (htil_cov.symm ▸ hk)
      exact ⟨S, hS, ObliqueTriangle.mem_toSet_oblique.mp hmS⟩
    exact ⟨S₀, hS₀, mem_coordsSet_of_inf_seq (by
      simpa [yk, mul_div_assoc] using tendsto_add_div_nat h (s * r)) hinf, hinf⟩
  have hstrad : ∀ S ∈ tiles, (m, h) ∈ S.coordsSet → h ≠ S.y → h ≠ S.y + S.side →
      ∃ δ > 0, ∀ b', |b' - h| < δ → (m, b') ∈ S.interiorCoordsSet := fun S hS hmS h1 h2 ↦ by
    rcases hm_avoid S hS with ⟨hm1, _, hm3⟩; rcases lt_or_gt_of_ne S.side_ne_zero with hn | hp
    · rw [S.coordsSet_neg hn] at hmS
      refine ⟨min (S.y - h) (m + h - (S.x + S.y + S.side)), lt_min (sub_pos.mpr
        (lt_of_le_of_ne hmS.2.1 h1)) (sub_pos.mpr (lt_of_le_of_ne hmS.2.2 hm3.symm)),
        fun b' hb ↦ ?_⟩
      obtain ⟨hA, hB⟩ := lt_min_iff.mp hb; rw [abs_lt] at hA hB; rw [S.interiorCoordsSet_neg hn]
      exact ⟨lt_of_le_of_ne hmS.1 hm1, by change b' < S.y; linarith, by change _ < m + b'; linarith⟩
    · rw [S.coordsSet_pos hp] at hmS
      refine ⟨min (h - S.y) (S.x + S.y + S.side - (m + h)), lt_min (sub_pos.mpr
        (lt_of_le_of_ne hmS.2.1 h1.symm)) (sub_pos.mpr (lt_of_le_of_ne hmS.2.2 hm3)),
        fun b' hb ↦ ?_⟩
      obtain ⟨hA, hB⟩ := lt_min_iff.mp hb; rw [abs_lt] at hA hB; rw [S.interiorCoordsSet_pos hp]
      exact ⟨lt_of_le_of_ne hmS.1 hm1.symm, by change S.y < b'; linarith,
        by change m + b' < _; linarith⟩
  have hstep {T : ObliqueTriangle} (hT : T ∈ tiles) (hTy : T.y = h) (s : ℝ)
      (hs : s = 1 ∨ s = -1) (hsT : s * T.side < 0) (δT : ℝ) (hδT : 0 < δT)
      (hT_int : ∀ u, 0 < u → u < δT → (m, h - s * u) ∈ T.interiorCoordsSet) :
      ∃ S ∈ tiles, S.y = h ∧ 0 < s * S.side ∧
        min S.x (S.x + S.side) < m ∧ m < max S.x (S.x + S.side) := by
    obtain ⟨S, hS, hmS, hinfS⟩ := hfib_dir s hs; obtain ⟨k₀, hk₀⟩ := hinfS.nonempty
    have hST : S ≠ T := fun heq ↦ by
      have hp₀ : 0 < r / (k₀ + 2 : ℝ) := by positivity
      rw [heq] at hk₀; rcases hs with rfl | rfl <;>
        [rw [T.coordsSet_neg (by linarith)] at hk₀; rw [T.coordsSet_pos (by linarith)] at hk₀] <;>
        linarith [hk₀.2.1, hTy]
    have hne_top : h ≠ S.y + S.side := fun _ ↦ by
      rcases lt_or_gt_of_ne S.side_ne_zero with hn | hp <;>
        [rw [S.coordsSet_neg hn] at hmS; rw [S.coordsSet_pos hp] at hmS] <;>
        exact (hm_avoid S hS).1 (by linarith [hmS.1, hmS.2.2])
    have hSy : S.y = h := by
      by_contra hne1; obtain ⟨δ, hδ, hS_int⟩ := hstrad S hS hmS (Ne.symm hne1) hne_top
      let u := min (δ / 2) (δT / 2); have hu0 : 0 < u := lt_min (half_pos hδ) (half_pos hδT)
      have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hmS' := hS_int (h - s * u) (by
        rw [sub_sub_cancel_left, abs_neg, abs_mul, hs1, one_mul, abs_of_pos hu0]
        linarith [min_le_left (δ / 2) (δT / 2), half_lt_self hδ])
      exact Set.disjoint_left.mp (htil_disj hS hT hST)
        (ObliqueTriangle.mem_interiorSet_oblique.mpr hmS')
        (ObliqueTriangle.mem_interiorSet_oblique.mpr (hT_int u hu0
          (lt_of_le_of_lt (min_le_right (δ / 2) (δT / 2)) (half_lt_self hδT))))
    have hsS : 0 < s * S.side := by
      have hpu : 0 < r / (k₀ + 2 : ℝ) := by positivity
      rcases lt_or_gt_of_ne S.side_ne_zero with hn | hp <;>
        [rw [S.coordsSet_neg hn] at hk₀; rw [S.coordsSet_pos hp] at hk₀] <;>
        rcases hs with rfl | rfl <;> nlinarith [hk₀.2.1]
    rcases hm_avoid S hS with ⟨hm1, hm2, _⟩; refine ⟨S, hS, hSy, hsS, ?_⟩
    rcases lt_or_gt_of_ne S.side_ne_zero with hn | hp <;>
      [rw [S.coordsSet_neg hn] at hmS; rw [S.coordsSet_pos hp] at hmS] <;>
      [rw [min_eq_right (by linarith), max_eq_left (by linarith)];
       rw [min_eq_left (by linarith), max_eq_right (by linarith)]]
    · exact ⟨lt_of_le_of_ne (by linarith [hmS.2.2]) hm2.symm, lt_of_le_of_ne hmS.1 hm1⟩
    · exact ⟨lt_of_le_of_ne hmS.1 hm1.symm, lt_of_le_of_ne (by linarith [hmS.2.2]) hm2⟩
  rcases hcov with ⟨T, hT, hTy, hTp, h1, h2⟩ | ⟨T, hT, hTy, hTn, h1, h2⟩
  · obtain ⟨S, hS, hSy, _, hS1, hS2⟩ := hstep hT hTy (-1) (Or.inr rfl) (by linarith)
      (T.x + T.side - m) (by linarith) fun u _ _ ↦ by
        rw [T.interiorCoordsSet_pos hTp]; exact ⟨h1, by linarith, by linarith⟩
    rw [min_eq_right (by linarith)] at hS1; rw [max_eq_left (by linarith)] at hS2
    exact ⟨⟨T, hT, hTy, hTp, h1, h2⟩, ⟨S, hS, hSy, by linarith, hS1, hS2⟩⟩
  · obtain ⟨S, hS, hSy, _, hS1, hS2⟩ := hstep hT hTy 1 (Or.inl rfl) (by linarith)
      (m - (T.x + T.side)) (by linarith) fun u _ _ ↦ by
        rw [T.interiorCoordsSet_neg hTn]; exact ⟨h2, by linarith, by linarith⟩
    rw [min_eq_left (by linarith)] at hS1; rw [max_eq_right (by linarith)] at hS2
    exact ⟨⟨S, hS, hSy, by linarith, hS1, hS2⟩, ⟨T, hT, hTy, hTn, h1, h2⟩⟩

private lemma sum_horiz_side_telescope (tiles : Finset ObliqueTriangle)
    (htil_disj : Set.Pairwise (tiles : Set ObliqueTriangle)
      (Function.onFun Disjoint ObliqueTriangle.interiorSet))
    (l : List ℝ) (hl : l.Pairwise (· < ·)) (hx : ∀ T ∈ tiles, T.x ∈ l)
    (hxs : ∀ T ∈ tiles, T.x + T.side ∈ l) (δ : ℝ → ℝ) (h : ℝ) (posSide : Bool) :
    (if posSide then (1 : ℝ) else -1) *
      ∑ T ∈ tiles.filter (fun T ↦ T.y = h ∧ if posSide then 0 < T.side else T.side < 0),
        (δ (T.x + T.side) - δ T.x) =
    ((l.zip l.tail).map fun p ↦
      if ∃ T ∈ tiles.filter (fun T ↦ T.y = h ∧ if posSide then 0 < T.side else T.side < 0),
        (if posSide then T.x < (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < T.x + T.side
         else T.x + T.side < (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < T.x)
      then δ p.2 - δ p.1 else 0).sum := by
  classical
  let s := tiles.filter (fun T ↦ T.y = h ∧ if posSide then 0 < T.side else T.side < 0)
  rw [Finset.mul_sum]
  have htele : ∀ T ∈ s, (if posSide then (1 : ℝ) else -1) * (δ (T.x + T.side) - δ T.x) =
      ((l.zip l.tail).map fun p ↦ if (if posSide then T.x < (p.1 + p.2) / 2 ∧
        (p.1 + p.2) / 2 < T.x + T.side else T.x + T.side < (p.1 + p.2) / 2 ∧
        (p.1 + p.2) / 2 < T.x) then δ p.2 - δ p.1 else 0).sum := fun T hT ↦ by
    rcases Finset.mem_filter.mp hT with ⟨hTm, _, hTs⟩
    cases posSide <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTs ⊢
    · rw [show -1 * (δ (T.x + T.side) - δ T.x) = δ T.x - δ (T.x + T.side) by ring]
      exact list_telescope δ l hl (T.x + T.side) (hxs T hTm) T.x (hx T hTm) (by linarith)
    · rw [one_mul]
      exact list_telescope δ l hl T.x (hx T hTm) (T.x + T.side) (hxs T hTm) (by linarith)
  rw [Finset.sum_congr rfl htele, sum_list_map_comm]
  refine congrArg List.sum (List.map_congr_left fun p _ ↦
    sum_ite_of_subsingleton s _ (δ p.2 - δ p.1) fun T₁ hT₁ h1 T₂ hT₂ h2 ↦ ?_)
  by_contra hne; rcases Finset.mem_filter.mp hT₁ with ⟨hT₁m, _, hT₁s⟩
  rcases Finset.mem_filter.mp hT₂ with ⟨hT₂m, _, hT₂s⟩; let m := (p.1 + p.2) / 2
  cases posSide <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT₁s hT₂s h1 h2
  · let d := min (m - (T₁.x + T₁.side)) (m - (T₂.x + T₂.side))
    have hd : 0 < d := lt_min (sub_pos.mpr h1.1) (sub_pos.mpr h2.1)
    have hdl : d ≤ m - (T₁.x + T₁.side) ∧ d ≤ m - (T₂.x + T₂.side) :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    exact Set.disjoint_left.mp (htil_disj hT₁m hT₂m hne)
      ((ObliqueTriangle.mem_interiorSet_oblique (p := (m, h - d / 2))).mpr
        (T₁.interiorCoordsSet_neg hT₁s ▸ ⟨h1.2, by linarith, by linarith⟩))
      ((ObliqueTriangle.mem_interiorSet_oblique (p := (m, h - d / 2))).mpr
        (T₂.interiorCoordsSet_neg hT₂s ▸ ⟨h2.2, by linarith, by linarith⟩))
  · let d := min (T₁.x + T₁.side - m) (T₂.x + T₂.side - m)
    have hd : 0 < d := lt_min (sub_pos.mpr h1.2) (sub_pos.mpr h2.2)
    have hdl : d ≤ T₁.x + T₁.side - m ∧ d ≤ T₂.x + T₂.side - m :=
      ⟨min_le_left _ _, min_le_right _ _⟩
    exact Set.disjoint_left.mp (htil_disj hT₁m hT₂m hne)
      ((ObliqueTriangle.mem_interiorSet_oblique (p := (m, h + d / 2))).mpr
        (T₁.interiorCoordsSet_pos hT₁s ▸ ⟨h1.1, by linarith, by linarith⟩))
      ((ObliqueTriangle.mem_interiorSet_oblique (p := (m, h + d / 2))).mpr
        (T₂.interiorCoordsSet_pos hT₂s ▸ ⟨h2.1, by linarith, by linarith⟩))

private lemma horiz_diff_sum_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {tiles : Finset ObliqueTriangle} (htil : IsEquilateralTiling Ω tiles)
    {TΩ : HorizTrapOrTri} (hTΩ : TΩ.toSet = Ω) {bMin bMax : ℝ}
    (hBot : TΩ.yBot = Real.sqrt 3 * bMin / 2) (hTop : TΩ.yTop = Real.sqrt 3 * bMax / 2)
    {h : ℝ} (hh1 : bMin < h) (hh2 : h < bMax) (δ : ℝ → ℝ) :
    ∑ T ∈ tiles.filter (fun T ↦ T.y = h), (δ (T.x + T.side) - δ T.x) = 0 := by
  classical
  obtain ⟨_, htil_disj⟩ := (isEquilateralTiling_def Ω tiles).mp htil
  let pts : Finset ℝ := tiles.image (·.x) ∪ tiles.image (fun T ↦ T.x + T.side) ∪
    tiles.image (fun T ↦ T.x + T.y + T.side - h)
  let l : List ℝ := pts.sort (· ≤ ·); have hl : l.Pairwise (· < ·) := pts.sortedLT_sort.pairwise
  have hmem_x : ∀ T ∈ tiles, T.x ∈ l := fun _ hT ↦ (pts.mem_sort _).mpr
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)))
  have hmem_xs : ∀ T ∈ tiles, T.x + T.side ∈ l := fun _ hT ↦ (pts.mem_sort _).mpr
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT)))
  let pos := tiles.filter (fun T ↦ T.y = h ∧ 0 < T.side)
  let neg := tiles.filter (fun T ↦ T.y = h ∧ T.side < 0)
  have hpart : tiles.filter (fun T ↦ T.y = h) = pos ∪ neg := by
    ext T; dsimp only [pos, neg]; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hT, hy⟩ ↦ (lt_or_gt_of_ne T.side_ne_zero).elim
      (fun hn ↦ Or.inr ⟨hT, hy, hn⟩) (fun hp ↦ Or.inl ⟨hT, hy, hp⟩),
      (·.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h2 ↦ ⟨h2.1, h2.2.1⟩))⟩
  have hdisj : Disjoint pos neg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith [h1.2, h2.2]
  have hpos_sum := sum_horiz_side_telescope tiles htil_disj l hl hmem_x hmem_xs δ h true
  have hneg_sum := sum_horiz_side_telescope tiles htil_disj l hl hmem_x hmem_xs δ h false
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hpos_sum hneg_sum
  have heq_map :
      ((l.zip l.tail).map fun p ↦
        if ∃ T ∈ pos, T.x < (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < T.x + T.side
        then δ p.2 - δ p.1 else 0) =
      ((l.zip l.tail).map fun p ↦
        if ∃ T ∈ neg, T.x + T.side < (p.1 + p.2) / 2 ∧ (p.1 + p.2) / 2 < T.x
        then δ p.2 - δ p.1 else 0) := by
    refine List.map_congr_left fun p hp ↦ ?_
    have hp_lt := list_pair_lt l hl p hp; let m := (p.1 + p.2) / 2
    have hm_in : p.1 < m ∧ m < p.2 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hm_avoid : ∀ T ∈ tiles, m ≠ T.x ∧ m ≠ T.x + T.side ∧ m + h ≠ T.x + T.y + T.side :=
      fun T hT ↦ ⟨fun heq ↦ list_mid_not_mem l hl p hp T.x (hmem_x T hT) (heq ▸ hm_in),
        fun heq ↦ list_mid_not_mem l hl p hp (T.x + T.side) (hmem_xs T hT) (heq ▸ hm_in),
        fun heq ↦ list_mid_not_mem l hl p hp (T.x + T.y + T.side - h)
          ((pts.mem_sort _).mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT)))
          (by rw [show T.x + T.y + T.side - h = m by linarith]; exact hm_in)⟩
    have hiff : (∃ T ∈ pos, T.x < m ∧ m < T.x + T.side) ↔
        (∃ T ∈ neg, T.x + T.side < m ∧ m < T.x) := ⟨fun ⟨T, hT, h1, h2⟩ ↦ by
        rcases Finset.mem_filter.mp hT with ⟨hTm, hTy, hTp⟩
        obtain ⟨_, S, hS, hSy, hSn, hS1, hS2⟩ := cover_side_swap_at_m htil hTΩ hBot hTop hh1 hh2
          hm_avoid (Or.inl ⟨T, hTm, hTy, hTp, h1, h2⟩)
        exact ⟨S, Finset.mem_filter.mpr ⟨hS, hSy, hSn⟩, hS1, hS2⟩, fun ⟨T, hT, h1, h2⟩ ↦ by
        rcases Finset.mem_filter.mp hT with ⟨hTm, hTy, hTn⟩
        obtain ⟨⟨S, hS, hSy, hSp, hS1, hS2⟩, _⟩ := cover_side_swap_at_m htil hTΩ hBot hTop hh1 hh2
          hm_avoid (Or.inr ⟨T, hTm, hTy, hTn, h1, h2⟩)
        exact ⟨S, Finset.mem_filter.mpr ⟨hS, hSy, hSp⟩, hS1, hS2⟩⟩
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hpart, Finset.sum_union hdisj]; change ∑ T ∈ pos, _ + ∑ T ∈ neg, _ = 0
  dsimp only [pos, neg] at hpos_sum hneg_sum heq_map
  rw [heq_map] at hpos_sum; linarith [hpos_sum, hneg_sum]

/-- **Lemma `e:trcondition`**: If an equilateral triangle `T(A, B, C)` or a trapezoid with
parallel horizontal sides on `b = B` and `b = B + C` (`C ≠ 0`) is tiled by `tiles`, and `r : ℝ → ℝ`
fixes `B` and `B + C` and satisfies `r (T.x + T.side) - r T.x = r (T.y + T.side) - r T.y` on
every tile `T ∈ tiles`, then `r T.y = T.y` and `r (T.y + T.side) = T.y + T.side` for all
`T ∈ tiles`. -/
theorem oblique_tiling_potential_eq_on_b {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {tiles : Finset ObliqueTriangle} (htil : IsEquilateralTiling Ω tiles)
    (B C : ℝ) (hC : C ≠ 0)
    (hΩ : ∃ T : HorizTrapOrTri, T.toSet = Ω ∧ T.yBot = Real.sqrt 3 * min B (B + C) / 2 ∧
      T.yTop = Real.sqrt 3 * max B (B + C) / 2)
    (r : ℝ → ℝ) (hrB : r B = B) (hrBC : r (B + C) = B + C)
    (hcond : ∀ T ∈ tiles, r (T.x + T.side) - r T.x = r (T.y + T.side) - r T.y) :
    ∀ T ∈ tiles, r T.y = T.y ∧ r (T.y + T.side) = T.y + T.side := by
  classical
  obtain ⟨TΩ, hTΩ, hBot, hTop⟩ := hΩ
  let bMin := min B (B + C); let bMax := max B (B + C); let δ : ℝ → ℝ := fun x ↦ r x - x
  have hB : bMin < bMax := min_lt_max.mpr (ne_comm.mp (by simpa [add_eq_left] using hC))
  have hδ_end : δ bMin = 0 ∧ δ bMax = 0 := by
    dsimp [δ, bMin, bMax]; rcases le_total B (B + C) with h | h <;>
      [simp [min_eq_left h, max_eq_right h, hrB, hrBC];
       simp [min_eq_right h, max_eq_left h, hrB, hrBC]]
  let H : Finset ℝ := tiles.image (·.y) ∪ tiles.image (fun T ↦ T.y + T.side)
  have hv_end (v) (hv : v ∈ H) (h : ¬ (bMin < v ∧ v < bMax)) : δ v = 0 := by
    have hR : bMin ≤ v ∧ v ≤ bMax := by
      rcases Finset.mem_union.mp hv with h1 | h2 <;>
        rcases Finset.mem_image.mp ‹_› with ⟨T, hT, rfl⟩ <;>
        [have hc := ObliqueTriangle.coords_mem_trap_bounds htil hTΩ hBot hTop hT
          T.corners_mem_coordsSet.1;
         have hc := ObliqueTriangle.coords_mem_trap_bounds htil hTΩ hBot hTop hT
          T.corners_mem_coordsSet.2.2] <;>
        exact ⟨hc.1, hc.2.1⟩
    rcases eq_or_lt_of_le hR.1 with h1 | h1; · rw [← h1, hδ_end.1]
    rcases eq_or_lt_of_le hR.2 with h2 | h2; · rw [h2, hδ_end.2]
    exact absurd ⟨h1, h2⟩ h
  have hfib (g : ObliqueTriangle → ℝ) (hg : ∀ T ∈ tiles, g T ∈ H) (F : ObliqueTriangle → ℝ) :
      ∑ T ∈ tiles, F T = ∑ v ∈ H, ∑ T ∈ tiles.filter (g · = v), F T :=
    (Finset.sum_fiberwise_of_maps_to (fun _ h ↦ hg _ h) _).symm
  have h_sq : ∑ T ∈ tiles, δ (T.y + T.side) ^ 2 = ∑ T ∈ tiles, δ T.y ^ 2 := by
    rw [hfib _ fun _ hT ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT),
      hfib _ fun _ hT ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_; by_cases hbv : bMin < v ∧ v < bMax
    · have heq (g : ObliqueTriangle → ℝ) : ∑ T ∈ tiles.filter (g · = v), δ (g T) ^ 2 =
          ((tiles.filter (g · = v)).card : ℝ) * δ v ^ 2 := by
        rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [heq _, heq _,
        oblique_tiling_card_y_eq_card_y_add_side htil hTΩ hBot hTop hbv.1 hbv.2]
    · have hz (g : ObliqueTriangle → ℝ) : ∑ T ∈ tiles.filter (g · = v), δ (g T) ^ 2 = 0 :=
        Finset.sum_eq_zero fun T hT ↦ by
          rw [(Finset.mem_filter.mp hT).2, hv_end v hv hbv]; norm_num
      rw [hz _, hz _]
  have h_cross : ∑ T ∈ tiles, δ T.y * (δ (T.y + T.side) - δ T.y) = 0 := by
    rw [hfib _ fun _ hT ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)]
    refine Finset.sum_eq_zero fun v hv ↦ ?_; by_cases hbv : bMin < v ∧ v < bMax
    · rw [Finset.sum_congr rfl fun T hT ↦ show δ T.y * (δ (T.y + T.side) - δ T.y) =
          δ v * (δ (T.x + T.side) - δ T.x) by
        have hm := Finset.mem_filter.mp hT; have hcc := hcond T hm.1; rw [hm.2] at hcc
        dsimp [δ]; rw [hm.2]; exact congrArg ((r v - v) * ·) (by linarith),
        ← Finset.mul_sum, horiz_diff_sum_eq_zero htil hTΩ hBot hTop hbv.1 hbv.2 δ, mul_zero]
    · exact Finset.sum_eq_zero fun T hT ↦ by
        rw [(Finset.mem_filter.mp hT).2, hv_end v hv hbv, zero_mul]
  have h_sum_sq : ∑ T ∈ tiles, (δ (T.y + T.side) - δ T.y) ^ 2 = 0 := by
    have hid : ∑ T ∈ tiles, (δ (T.y + T.side) - δ T.y) ^ 2 =
        (∑ T ∈ tiles, δ (T.y + T.side) ^ 2) - ∑ T ∈ tiles, δ T.y ^ 2 -
          2 * ∑ T ∈ tiles, δ T.y * (δ (T.y + T.side) - δ T.y) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hid, h_sq, h_cross]; ring
  have h_eq_tile (T) (hT : T ∈ tiles) : δ (T.y + T.side) = δ T.y := sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      h_sum_sq T hT))
  have hδ_zero : ∀ k : ℕ, ∀ v ∈ H, (H.filter (· < v)).card = k → δ v = 0 := fun k ↦
    Nat.strong_induction_on k fun k ih v hv hk ↦ by
      by_cases hbv : bMin < v ∧ v < bMax
      · obtain ⟨T₁, hT₁, hT₁y⟩ : ∃ T₁ ∈ tiles, T₁.y = v := by
          rcases Finset.mem_union.mp hv with h1 | h2 <;>
            rcases Finset.mem_image.mp ‹_› with ⟨T, hT, hTv⟩
          · exact ⟨T, hT, hTv⟩
          · have hp : 0 < (tiles.filter (fun S ↦ S.y = v)).card := by
              rw [oblique_tiling_card_y_eq_card_y_add_side htil hTΩ hBot hTop hbv.1 hbv.2]
              exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hTv⟩⟩
            obtain ⟨T₁, hT₁⟩ := Finset.card_pos.mp hp
            exact ⟨T₁, (Finset.mem_filter.mp hT₁).1, (Finset.mem_filter.mp hT₁).2⟩
        obtain ⟨S, hS, hSy, hSn⟩ : ∃ S ∈ tiles, S.y = v ∧ S.side < 0 := by
          rcases lt_or_gt_of_ne T₁.side_ne_zero with hn | hp; · exact ⟨T₁, hT₁, hT₁y, hn⟩
          have hbad : (⋃ T ∈ tiles, {T.x, T.x + T.side, T.x + T.y + T.side - v}).Finite :=
            tiles.finite_toSet.biUnion fun _ _ ↦ ((Set.finite_singleton _).insert _).insert _
          obtain ⟨m, hmI, hmB⟩ := ((Set.Ioo_infinite (by linarith : T₁.x < T₁.x + T₁.side)).sdiff
            hbad).nonempty
          obtain ⟨_, S, hS, hSy, hSn, _, _⟩ := cover_side_swap_at_m htil hTΩ hBot hTop hbv.1 hbv.2
            (fun T hT ↦ ⟨fun h' ↦ hmB (Set.mem_biUnion hT (Or.inl h')),
              fun h' ↦ hmB (Set.mem_biUnion hT (Or.inr (Or.inl h'))), fun h' ↦ hmB
              (Set.mem_biUnion hT (Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by linarith)))))⟩)
            (Or.inl ⟨T₁, hT₁, hT₁y, hp, hmI.1, hmI.2⟩)
          exact ⟨S, hS, hSy, hSn⟩
        have hw : S.y + S.side ∈ H := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hS)
        have hsub : H.filter (· < S.y + S.side) ⊂ H.filter (· < v) := Finset.ssubset_iff_of_subset
          (fun _ hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
            lt_trans (Finset.mem_filter.mp hx).2 (by linarith)⟩) |>.mpr
          ⟨S.y + S.side, Finset.mem_filter.mpr ⟨hw, by linarith⟩, by simp⟩
        rw [← hSy, ← h_eq_tile S hS]; exact ih _ (hk ▸ Finset.card_lt_card hsub) _ hw rfl
      · exact hv_end v hv hbv
  intro T hT
  have h1 := hδ_zero _ T.y (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)) rfl
  have h2 := hδ_zero _ (T.y + T.side) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT)) rfl
  dsimp [δ] at h1 h2; exact ⟨by linarith, by linarith⟩

/-- Specialized form of `oblique_tiling_potential_eq_on_b` (`e:trcondition`) for an equilateral
triangle `T₀ : ObliqueTriangle` tiled by `tiles`. -/
theorem oblique_triangle_tiling_potential_eq_on_b {T₀ : ObliqueTriangle}
    {tiles : Finset ObliqueTriangle} (htil : IsEquilateralTiling T₀.toSet tiles)
    (r : ℝ → ℝ) (hrB : r T₀.y = T₀.y) (hrBC : r (T₀.y + T₀.side) = T₀.y + T₀.side)
    (hcond : ∀ T ∈ tiles, r (T.x + T.side) - r T.x = r (T.y + T.side) - r T.y) :
    ∀ T ∈ tiles, r T.y = T.y ∧ r (T.y + T.side) = T.y + T.side :=
  oblique_tiling_potential_eq_on_b htil T₀.y T₀.side T₀.side_ne_zero
    ⟨T₀.toHorizTrapOrTri, T₀.toHorizTrapOrTri_toSet, T₀.toHorizTrapOrTri_yBot,
      T₀.toHorizTrapOrTri_yTop⟩ r hrB hrBC hcond

end

end Papers.arxiv_2201_11545
