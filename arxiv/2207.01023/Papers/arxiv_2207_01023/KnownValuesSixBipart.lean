module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "On the achromatic number of
   the Cartesian product of two complete graphs", arXiv:2207.01023,
   https://arxiv.org/abs/2207.01023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01023.KnownValuesSixBase

import Mathlib.Tactic.Push

/-!
# Bipartition and $3$-vs-$3$ Reduction for $K_6 \square K_q$ in `arXiv:2207.01023`

Absence of triangles and $5$-cycles in `activePairs M`, bipartite decomposition of `activePairs M`,
and reduction from small bipartition parts ($|A| \le 2$) to a $3$-vs-$3$ bipartition from Mirko
Horňák, *"On the achromatic number of the Cartesian product of two complete graphs"*
(`arXiv:2207.01023`), formalized on canonical `SimpleGraph` and `Finset` carriers under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2207_01023.no_triangle_in_activePairs`: `activePairs M` contains no triangle.
- `Papers.arxiv_2207_01023.no_c5_in_activePairs`: `activePairs M` contains no $5$-cycle.
- `Papers.arxiv_2207_01023.exists_bipartition_of_no_k3_no_c5`: any triangle-free and $C_5$-free
  graph on `Fin 6` has a bipartition with smaller side of size at most `3`.
- `Papers.arxiv_2207_01023.exists_three_vs_three_of_bipart`: reduction of any bipartition of
  `activePairs M` with `A.card ≤ 3` to an exact $3$-vs-$3$ bipartition.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 1 (`\label{known}`, `main.tex:61-67`), Parts 5–6 bipartition reduction for $p = 6$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_01023

/-! ### 4. Triangle, $C_5$, and Bipartite Decomposition of Active Pairs -/

private lemma tri_spec_check : checkSpec6 (fun _ ↦ true) 2 (wOfList [1, 1, 1, 0, 0, 0])
    [([0, 1], 1), ([1, 2], 1), ([0, 2], 1)] [] [] [] = true := by decide

private lemma c5_spec_check : checkSpec6 (fun _ ↦ true) 3 (wOfList [1, 1, 1, 1, 1, 0])
    [([0, 1], 1), ([1, 2], 1), ([2, 3], 1), ([3, 4], 1), ([4, 0], 1)] [] [] [] = true := by decide

/-- Prepends `{x, y}` to a weighted active-pair list `L` while preserving membership. -/
theorem activePair_cons {q a : ℕ} {M : Fin 6 → Fin q → Fin a} {x y : Fin 6} {n : ℕ}
    {L : List (List (Fin 6) × ℕ)} (h : {x, y} ∈ activePairs M)
    (hL : ∀ p ∈ L, p.1.toFinset ∈ activePairs M) :
    ∀ p ∈ (([x, y], n) :: L), p.1.toFinset ∈ activePairs M := by
  intro p hp; rcases List.mem_cons.mp hp with rfl | hp
  · simpa [List.toFinset_cons] using h
  · exact hL p hp

/-- `activePairs M` cannot contain a triangle when `41 ≤ q` and `2 * q + 4 ≤ a`. -/
theorem no_triangle_in_activePairs {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    {u v w : Fin 6} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (h1 : {u, v} ∈ activePairs M)
    (h2 : {v, w} ∈ activePairs M) (h3 : {u, w} ∈ activePairs M) : False := by
  obtain ⟨σ, hσ⟩ := extendNodupPerm_exists [u, v, w] (by simp [huv, hvw, huw])
  exact cw_spec_contra hq ha_lb (permMat_mem_matClass σ hM) (fun _ ↦ true) 2
    (wOfList [1, 1, 1, 0, 0, 0]) [([0, 1], 1), ([1, 2], 1), ([0, 2], 1)] (fun _ _ _ ↦ rfl)
    (activePair_cons (permMat_activePair σ (hσ 0 (by simp)) (hσ 1 (by simp)) h1) <|
     activePair_cons (permMat_activePair σ (hσ 1 (by simp)) (hσ 2 (by simp)) h2) <|
     activePair_cons (permMat_activePair σ (hσ 0 (by simp)) (hσ 2 (by simp)) h3) (by simp))
    tri_spec_check (by rw [sum_wOfList _ rfl]; simp; omega)

/-- `activePairs M` cannot contain a $5$-cycle when `41 ≤ q` and `2 * q + 4 ≤ a`. -/
theorem no_c5_in_activePairs {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    {v₀ v₁ v₂ v₃ v₄ : Fin 6} (hcard : ({v₀, v₁, v₂, v₃, v₄} : Finset (Fin 6)).card = 5)
    (h01 : {v₀, v₁} ∈ activePairs M) (h12 : {v₁, v₂} ∈ activePairs M)
    (h23 : {v₂, v₃} ∈ activePairs M) (h34 : {v₃, v₄} ∈ activePairs M)
    (h40 : {v₄, v₀} ∈ activePairs M) : False := by
  obtain ⟨σ, hσ⟩ := extendNodupPerm_exists [v₀, v₁, v₂, v₃, v₄] (list_nodup_of_toFinset_card
    (by simpa [List.toFinset_cons, List.toFinset_nil] using hcard))
  exact cw_spec_contra hq ha_lb (permMat_mem_matClass σ hM) (fun _ ↦ true) 3
    (wOfList [1, 1, 1, 1, 1, 0]) [([0, 1], 1), ([1, 2], 1), ([2, 3], 1), ([3, 4], 1), ([4, 0], 1)]
    (fun _ _ _ ↦ rfl)
    (activePair_cons (permMat_activePair σ (hσ 0 (by simp)) (hσ 1 (by simp)) h01) <|
     activePair_cons (permMat_activePair σ (hσ 1 (by simp)) (hσ 2 (by simp)) h12) <|
     activePair_cons (permMat_activePair σ (hσ 2 (by simp)) (hσ 3 (by simp)) h23) <|
     activePair_cons (permMat_activePair σ (hσ 3 (by simp)) (hσ 4 (by simp)) h34) <|
     activePair_cons (permMat_activePair σ (hσ 4 (by simp)) (hσ 0 (by simp)) h40) (by simp))
    c5_spec_check (by rw [sum_wOfList _ rfl]; simp; omega)

private abbrev adj6 (E : Finset (Finset (Fin 6))) (u v : Fin 6) : Prop :=
  u ≠ v ∧ ({u, v} : Finset (Fin 6)) ∈ E

private lemma adj6_symm {E : Finset (Finset (Fin 6))} {u v : Fin 6}
    (h : adj6 E u v) : adj6 E v u := ⟨h.1.symm, Finset.pair_comm u v ▸ h.2⟩

private lemma no_adj_triple {E : Finset (Finset (Fin 6))} {p q r : Fin 6}
    (h1 : ¬ adj6 E p q) (h2 : ¬ adj6 E p r) (h3 : ¬ adj6 E q r) :
    ∀ u ∈ ({p, q, r} : Finset (Fin 6)), ∀ w ∈ ({p, q, r} : Finset (Fin 6)), ¬ adj6 E u w := by
  intro u hu w hw huw; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
  rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> first
    | exact huw.1 rfl | exact h1 huw | exact h2 huw | exact h3 huw
    | exact h1 (adj6_symm huw) | exact h2 (adj6_symm huw) | exact h3 (adj6_symm huw)

private lemma adj_filter_ind {E : Finset (Finset (Fin 6))} {T : Finset (Fin 6)} {v : Fin 6}
    (hno3 : ¬ ∃ u v w : Fin 6, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ {u, v} ∈ E ∧ {v, w} ∈ E ∧ {u, w} ∈ E) :
    ∀ x ∈ T.filter (adj6 E v), ∀ y ∈ T.filter (adj6 E v), ¬ adj6 E x y := fun x hx y hy hxy ↦
  let hx' := (Finset.mem_filter.mp hx).2; let hy' := (Finset.mem_filter.mp hy).2
  hno3 ⟨v, x, y, hx'.1, hxy.1, hy'.1, hx'.2, hxy.2, hy'.2⟩

private lemma not_adj_sdiff_filter {E : Finset (Finset (Fin 6))} {T : Finset (Fin 6)} {v : Fin 6} :
    ∀ z ∈ T \ insert v (T.filter (adj6 E v)), ¬ adj6 E v z := fun _ hz hvz ↦
  (Finset.mem_sdiff.mp hz).2
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hz, hvz⟩))

private lemma bipart_step_deg1 {E : Finset (Finset (Fin 6))} {T A' : Finset (Fin 6)} {v : Fin 6}
    (hvT : v ∈ T) (hdeg : (T.filter (adj6 E v)).card ≤ 1) (hA'sub : A' ⊆ T.erase v)
    (hA' : ∀ u ∈ T.erase v, ∀ w ∈ T.erase v, adj6 E u w → (u ∈ A' ↔ w ∉ A')) :
    ∃ A ⊆ T, ∀ u ∈ T, ∀ w ∈ T, adj6 E u w → (u ∈ A ↔ w ∉ A) := by
  classical
  have hrest {u x} (hu : u ∈ T) (hx : x ∈ T) (huv : u ≠ v) (hxv : x ≠ v) (hux : adj6 E u x) :
      u ∈ A' ↔ x ∉ A' :=
    hA' u (Finset.mem_erase.mpr ⟨huv, hu⟩) x (Finset.mem_erase.mpr ⟨hxv, hx⟩) hux
  by_cases hna : ∃ w ∈ T.erase v, adj6 E v w ∧ w ∈ A'
  · obtain ⟨w, hwT, hvw, hwA⟩ := hna
    have hvA' : v ∉ A' := fun h ↦ (Finset.mem_erase.mp (hA'sub h)).1 rfl
    have huniq (z) (hz : z ∈ T) (hzv : adj6 E v z) : z = w := Finset.card_le_one.mp hdeg _
      (Finset.mem_filter.mpr ⟨hz, hzv⟩) _
      (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hwT).2, hvw⟩)
    refine ⟨A', hA'sub.trans (Finset.erase_subset _ _), fun u hu x hx hux ↦ ?_⟩
    rcases eq_or_ne u v with rfl | huv; · simp [hvA', huniq x hx hux ▸ hwA]
    rcases eq_or_ne x v with rfl | hxv; · simp [hvA', huniq u hu (adj6_symm hux) ▸ hwA]
    exact hrest hu hx huv hxv hux
  · push Not at hna; refine ⟨insert v A', Finset.insert_subset hvT
      (hA'sub.trans (Finset.erase_subset _ _)), fun u hu x hx hux ↦ ?_⟩
    rcases eq_or_ne u v with rfl | huv
    · simp [hux.1.symm, hna x (Finset.mem_erase.mpr ⟨hux.1.symm, hx⟩) hux]
    rcases eq_or_ne x v with rfl | hxv
    · simp [hux.1, hna u (Finset.mem_erase.mpr ⟨huv, hu⟩) (adj6_symm hux)]
    simp only [Finset.mem_insert, huv, hxv, false_or]; exact hrest hu hx huv hxv hux

private lemma bipart_2reg_six {E : Finset (Finset (Fin 6))}
    (hno3 : ¬ ∃ u v w : Fin 6, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ {u, v} ∈ E ∧ {v, w} ∈ E ∧ {u, w} ∈ E)
    {T : Finset (Fin 6)} (h2reg : ∀ w ∈ T, (T.filter (adj6 E w)).card = 2)
    {v : Fin 6} (hvT : v ∈ T) (hN2 : (T.filter (adj6 E v)).card = 2)
    (hR3 : (T \ insert v (T.filter (adj6 E v))).card = 3) :
    ∃ A ⊆ T, ∀ u ∈ T, ∀ w ∈ T, adj6 E u w → (u ∈ A ↔ w ∉ A) := by
  classical
  let N := T.filter (adj6 E v); let R := T \ insert v N
  have hNT : N ⊆ T := Finset.filter_subset _ _; have hRT : R ⊆ T := Finset.sdiff_subset
  have hN_ind := adj_filter_ind (T := T) (v := v) hno3
  have hv_no_R := not_adj_sdiff_filter (E := E) (T := T) (v := v)
  obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp (show N.card = 2 from hN2)
  have haN : a ∈ N := (by simp [hNab]); have hbN : b ∈ N := (by simp [hNab])
  have huniqN (u) (huN : u ∈ N) : ∃ x ∈ R, ∀ w ∈ R, adj6 E u w ↔ w = x := by
    have hc1 : (R.filter (adj6 E u)).card = 1 := by
      have := Finset.card_le_card (show T.filter (adj6 E u) ⊆ insert v (R.filter (adj6 E u))
        from fun w hw ↦ if hwv : w = v then hwv ▸ Finset.mem_insert_self _ _ else
          let hwm := Finset.mem_filter.mp hw; Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hwm.1, fun hm ↦ (Finset.mem_insert.mp hm).elim hwv
              (hN_ind u huN w · hwm.2)⟩, hwm.2⟩))
      have := Finset.card_le_card (Finset.insert_subset (Finset.mem_filter.mpr
        ⟨hvT, adj6_symm (Finset.mem_filter.mp huN).2⟩) (Finset.filter_subset_filter _ hRT))
      have hvn : v ∉ R.filter (adj6 E u) := fun h ↦
        (Finset.mem_sdiff.mp (Finset.filter_subset _ _ h)).2 (Finset.mem_insert_self _ _)
      rw [h2reg u (hNT huN), Finset.card_insert_of_notMem hvn] at *; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    exact ⟨x, (Finset.mem_filter.mp (hx ▸ Finset.mem_singleton_self x)).1, fun w hwR ↦ by
      rw [← Finset.mem_singleton, ← hx, Finset.mem_filter]; exact ⟨fun h ↦ ⟨hwR, h⟩, (·.2)⟩⟩
  obtain ⟨x, hxR, hax⟩ := huniqN a haN; obtain ⟨y, hyR, hby⟩ := huniqN b hbN
  have hno_vN (z) (hz : z ∈ R) (hzx : z ≠ x) (hzy : z ≠ y) {w} (hw : w ∈ insert v N)
      (hzw : adj6 E z w) : False := by
    rcases Finset.mem_insert.mp hw with rfl | hw; · exact hv_no_R z hz (adj6_symm hzw)
    rw [hNab] at hw; rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hzx ((hax z hz).mp (adj6_symm hzw))
    · exact hzy ((hby z hz).mp (adj6_symm (Finset.mem_singleton.mp hw ▸ hzw)))
  have hxy : x ≠ y := by
    intro hxy; subst hxy
    have hfab : T.filter (adj6 E x) = {a, b} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (Finset.mem_filter.mpr ⟨hNT haN, adj6_symm ((hax x hxR).mpr rfl)⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
          ⟨hNT hbN, adj6_symm ((hby x hxR).mpr rfl)⟩)))
      (by rw [h2reg x (hRT hxR), Finset.card_pair hab])).symm
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hxR]; change R.card = 3 at hR3; omega : 0 < (R.erase x).card)
    obtain ⟨hzx, hzR⟩ := Finset.mem_erase.mp hz
    have := Finset.card_le_card (show T.filter (adj6 E z) ⊆ (R.erase x).erase z from fun w hw ↦
      let hzw := (Finset.mem_filter.mp hw).2
      Finset.mem_erase.mpr ⟨hzw.1.symm, Finset.mem_erase.mpr ⟨fun h ↦ by
        have hm : z ∈ T.filter (adj6 E x) :=
          Finset.mem_filter.mpr ⟨hRT hzR, adj6_symm (h ▸ hzw)⟩
        rw [hfab, ← hNab] at hm
        exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_insert_of_mem hm),
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1,
          fun hm ↦ hno_vN z hzR hzx hzx hm hzw⟩⟩⟩)
    rw [h2reg z (hRT hzR), Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzx, hzR⟩),
      Finset.card_erase_of_mem hxR] at this; change R.card = 3 at hR3; omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by
    have := Finset.card_sdiff_add_card_eq_card
      (Finset.insert_subset hxR (Finset.singleton_subset_iff.mpr hyR))
    rw [Finset.card_pair hxy] at this; change R.card = 3 at hR3; omega : (R \ {x, y}).card = 1)
  have hzm := Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)
  have hzx : z ≠ x := fun h ↦ hzm.2 (by simp [h])
  have hzy : z ≠ y := fun h ↦ hzm.2 (by simp [h])
  have hfz : T.filter (adj6 E z) = {x, y} := by
    refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_)
      (by rw [h2reg z (hRT hzm.1), Finset.card_pair hxy])
    have hzw := (Finset.mem_filter.mp hw).2
    have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1,
      fun hm ↦ hno_vN z hzm.1 hzx hzy hm hzw⟩
    by_contra hnw; exact hzw.1 (Finset.mem_singleton.mp
      (hz ▸ Finset.mem_sdiff.mpr ⟨hwR, hnw⟩)).symm
  have hzx_a : adj6 E z x := (Finset.mem_filter.mp (hfz ▸ Finset.mem_insert_self _ _)).2
  have hzy_a : adj6 E z y :=
    (Finset.mem_filter.mp (hfz ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  have hno_AA := no_adj_triple (hv_no_R _ hxR) (hv_no_R _ hyR) fun h ↦ hno3
    ⟨x, y, z, hxy, hzy_a.1.symm, hzx_a.1.symm, h.2, (adj6_symm hzy_a).2, (adj6_symm hzx_a).2⟩
  have hno_BB := no_adj_triple (hN_ind _ haN _ hbN) (fun h ↦ hzx ((hax _ hzm.1).mp h))
    (fun h ↦ hzy ((hby _ hzm.1).mp h))
  have hT_other (r) (hr : r ∈ T) (hrn : r ∉ ({v, x, y} : Finset (Fin 6))) :
      r ∈ ({a, b, z} : Finset (Fin 6)) := by
    by_cases hrN : r ∈ insert v N
    · rw [Finset.mem_insert, hNab] at hrN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrn hrN ⊢; tauto
    have hrz : r ∈ R \ {x, y} := Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hr, hrN⟩, fun hm ↦ hrn (by simp_all)⟩
    rw [hz] at hrz; simp [Finset.mem_singleton.mp hrz]
  refine ⟨{v, x, y}, Finset.insert_subset hvT
    (Finset.insert_subset (hRT hxR) (Finset.singleton_subset_iff.mpr (hRT hyR))),
    fun u hu w hw huw ↦ ?_⟩
  by_cases huA : u ∈ ({v, x, y} : Finset (Fin 6))
  · exact iff_of_true huA fun hwA ↦ hno_AA u huA w hwA huw
  · exact iff_of_false huA fun hnw ↦
      hno_BB u (hT_other u hu huA) w (hT_other w hw (hnw ·)) huw

private lemma bipart_min_deg2 {E : Finset (Finset (Fin 6))}
    (hno3 : ¬ ∃ u v w : Fin 6, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ {u, v} ∈ E ∧ {v, w} ∈ E ∧ {u, w} ∈ E)
    (hno5 : ¬ ∃ v₀ v₁ v₂ v₃ v₄ : Fin 6, ({v₀, v₁, v₂, v₃, v₄} : Finset (Fin 6)).card = 5 ∧
      {v₀, v₁} ∈ E ∧ {v₁, v₂} ∈ E ∧ {v₂, v₃} ∈ E ∧ {v₃, v₄} ∈ E ∧ {v₄, v₀} ∈ E)
    {T : Finset (Fin 6)} (hlow : ∀ v ∈ T, 2 ≤ (T.filter (adj6 E v)).card) :
    ∃ A ⊆ T, ∀ u ∈ T, ∀ w ∈ T, adj6 E u w → (u ∈ A ↔ w ∉ A) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
  · exact ⟨∅, Finset.Subset.rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  obtain ⟨v, hvT, hv_case⟩ : ∃ v ∈ T, 3 ≤ (T.filter (adj6 E v)).card ∨
      ∀ w ∈ T, (T.filter (adj6 E w)).card = 2 :=
    if h3 : ∃ v ∈ T, 3 ≤ (T.filter (adj6 E v)).card then
      ⟨_, h3.choose_spec.1, .inl h3.choose_spec.2⟩
    else ⟨v0, hv0, .inr fun w hw ↦ by
      have := hlow w hw; have : ¬ 3 ≤ (T.filter (adj6 E w)).card := fun h ↦ h3 ⟨w, hw, h⟩; omega⟩
  let N := T.filter (adj6 E v); let R := T \ insert v N
  have hNT : N ⊆ T := Finset.filter_subset _ _; have hRT : R ⊆ T := Finset.sdiff_subset
  have hvN : v ∉ N := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
  have hN2 : 2 ≤ N.card := hlow v hvT
  have hT6 : T.card ≤ 6 := (Finset.card_le_univ T).trans (by simp)
  have hR_card : R.card + (N.card + 1) = T.card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hvT hNT)
    rwa [Finset.card_insert_of_notMem hvN] at this
  have hN_ind := adj_filter_ind (T := T) (v := v) hno3
  have hv_no_R := not_adj_sdiff_filter (E := E) (T := T) (v := v)
  have hvR (z) (hz : z ∈ R) : z ≠ v := fun h ↦
    (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_self _ _)
  by_cases hR2 : R.card ≤ 2
  · have hR_ind : ∀ x ∈ R, ∀ y ∈ R, ¬ adj6 E x y := fun x hx y hy hxy ↦ by
      have hdeg_ge (z) (hz : z ∈ R) : ∃ a ∈ N, adj6 E z a := by
        have hsub : T.filter (adj6 E z) ⊆ N ∪ R.erase z := fun w hw ↦
          let hwm := Finset.mem_filter.mp hw
          if hwv : w = v then False.elim (hv_no_R z hz (hwv ▸ adj6_symm hwm.2))
          else if hwN : w ∈ N then Finset.mem_union_left _ hwN else Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hwm.2.1.symm, Finset.mem_sdiff.mpr ⟨hwm.1, by simp [hwv, hwN]⟩⟩)
        have hnr : ((N ∪ R.erase z) \ N).card ≤ 1 := by
          have := Finset.card_le_card (show (N ∪ R.erase z) \ N ⊆ R.erase z from fun _ hw ↦
            (Finset.mem_union.mp (Finset.mem_sdiff.mp hw).1).elim
              (fun h ↦ False.elim ((Finset.mem_sdiff.mp hw).2 h)) id)
          rw [Finset.card_erase_of_mem hz] at this; omega
        have := Finset.card_le_card (Finset.sdiff_subset_sdiff hsub (Finset.Subset.rfl : N ⊆ N))
        have := hlow z (hRT hz); have := Finset.card_sdiff_add_card_inter (T.filter (adj6 E z)) N
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (T.filter (adj6 E z) ∩ N).card)
        exact ⟨a, (Finset.mem_inter.mp ha).2, (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2⟩
      obtain ⟨a, haN, hxa⟩ := hdeg_ge x hx; obtain ⟨b, hbN, hyb⟩ := hdeg_ge y hy
      by_cases hab : a = b
      · subst hab; exact hno3 ⟨x, y, a, hxy.1, hyb.1, hxa.1, hxy.2, hyb.2, hxa.2⟩
      · have hva := (Finset.mem_filter.mp haN).2; have hvb := (Finset.mem_filter.mp hbN).2
        have hay : a ≠ y := fun h ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem (h ▸ haN))
        have hxb : x ≠ b := fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (h ▸ hbN))
        exact hno5 ⟨v, a, x, y, b, by
          rw [Finset.card_insert_of_notMem (by
              simp [hva.1, (hvR x hx).symm, (hvR y hy).symm, hvb.1]),
            Finset.card_insert_of_notMem (by simp [hxa.1.symm, hay, hab]),
            Finset.card_insert_of_notMem (by simp [hxy.1, hxb]), Finset.card_pair hyb.1],
          hva.2, (adj6_symm hxa).2, hxy.2, hyb.2, (adj6_symm hvb).2⟩
    refine ⟨N, hNT, fun u hu w hw huw ↦ ?_⟩
    have hm (z) (hz : z ∈ T) (hzn : z ∉ N) : z = v ∨ z ∈ R :=
      if hzv : z = v then .inl hzv else .inr (Finset.mem_sdiff.mpr ⟨hz, by simp [hzv, hzn]⟩)
    by_cases huN : u ∈ N; · exact iff_of_true huN fun hwN ↦ hN_ind u huN w hwN huw
    refine iff_of_false huN fun hnw ↦ ?_; have hwN : w ∉ N := fun hm ↦ hnw hm
    rcases hm u hu huN with rfl | huR <;> rcases hm w hw hwN with rfl | hwR <;>
      first | exact huw.1 rfl | exact hv_no_R _ hwR huw | exact hv_no_R _ huR (adj6_symm huw) |
        exact hR_ind _ huR _ hwR huw
  · exact bipart_2reg_six hno3 (hv_case.elim (fun h ↦ by change N.card ≥ 3 at h; omega) id)
      hvT (by change N.card = 2; omega) (by change R.card = 3; omega)

/-- Any triangle-free and $C_5$-free edge set `E` on `Fin 6` admits a bipartition `A` with
`A.card ≤ 3`. -/
theorem exists_bipartition_of_no_k3_no_c5 (E : Finset (Finset (Fin 6)))
    (h2 : ∀ e ∈ E, e.card = 2)
    (hno3 : ¬ ∃ u v w : Fin 6, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ {u, v} ∈ E ∧ {v, w} ∈ E ∧ {u, w} ∈ E)
    (hno5 : ¬ ∃ v₀ v₁ v₂ v₃ v₄ : Fin 6, ({v₀, v₁, v₂, v₃, v₄} : Finset (Fin 6)).card = 5 ∧
      {v₀, v₁} ∈ E ∧ {v₁, v₂} ∈ E ∧ {v₂, v₃} ∈ E ∧ {v₃, v₄} ∈ E ∧ {v₄, v₀} ∈ E) :
    ∃ A : Finset (Fin 6), A.card ≤ 3 ∧ ∀ e ∈ E, (e ∩ A).card = 1 := by
  classical
  have hind : ∀ n : ℕ, ∀ T : Finset (Fin 6), T.card = n →
      ∃ A ⊆ T, ∀ u ∈ T, ∀ v ∈ T, adj6 E u v → (u ∈ A ↔ v ∉ A) := fun n ↦
    Nat.strong_induction_on n fun n ih T hTc ↦
      if hlow : ∃ v ∈ T, (T.filter (adj6 E v)).card ≤ 1 then
        let ⟨_, hA'sub, hA'⟩ := ih (T.erase hlow.choose).card
          (hTc ▸ Finset.card_erase_lt_of_mem hlow.choose_spec.1) _ rfl
        bipart_step_deg1 hlow.choose_spec.1 hlow.choose_spec.2 hA'sub hA'
      else bipart_min_deg2 hno3 hno5 (by push Not at hlow; exact hlow)
  obtain ⟨A, _, hA⟩ := hind 6 Finset.univ rfl
  have hc (B : Finset (Fin 6)) (hB : ∀ u v : Fin 6, u ≠ v → {u, v} ∈ E → (u ∈ B ↔ v ∉ B))
      (e) (he : e ∈ E) : (e ∩ B).card = 1 := by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (h2 e he); have hiff := hB u v huv he
    if hu : u ∈ B then exact pair_inter_card_one hu (hiff.mp hu)
    else rw [Finset.pair_comm]; exact pair_inter_card_one (by_contra fun h ↦ hu (hiff.mpr h)) hu
  by_cases hcard : A.card ≤ 3
  · exact ⟨A, hcard, hc A fun u v huv he ↦ hA u (Finset.mem_univ _) v (Finset.mem_univ _) ⟨huv, he⟩⟩
  · refine ⟨Finset.univ \ A, by rw [fin6_univ_sdiff_card]; omega, hc _ fun u v huv he ↦ ?_⟩
    have := hA u (Finset.mem_univ _) v (Finset.mem_univ _) ⟨huv, he⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto

/-! ### 5. Small Bipartitions ($|A| \le 2$) and Reduction to $3$-vs-$3$ -/

private def p2Has0 (m : ℕ) : Bool := maskBit6 m 0

private def p2Hit01 (m : ℕ) : Bool :=
  (if maskBit6 m 0 then 1 else 0) + (if maskBit6 m 1 then 1 else 0) == 1

private def p2Hit01_no02 (m : ℕ) : Bool := p2Hit01 m && (m != listMask6 [0, 2])

/-- Bitmask predicate checking that exactly one of bits `0, 1, 2` is set in `m`. -/
@[expose] def p2Hit012 (m : ℕ) : Bool :=
  (if maskBit6 m 0 then 1 else 0) + (if maskBit6 m 1 then 1 else 0) +
  (if maskBit6 m 2 then 1 else 0) == 1

/-- Definitional expansion of `p2Hit012`. -/
theorem p2Hit012_def (m : ℕ) :
    p2Hit012 m =
      ((if maskBit6 m 0 then 1 else 0) + (if maskBit6 m 1 then 1 else 0) +
      (if maskBit6 m 2 then 1 else 0) == 1) := rfl

private lemma bip_small_checks_lt3 :
    checkSpec6 p2Has0 5 (wOfList [4, 1, 1, 1, 1, 1])
      [([0, 1], 1), ([0, 2], 1), ([0, 3], 1), ([0, 4], 1), ([0, 5], 1)] [] [] [] = true ∧
    checkSpec6 p2Hit01 4 (wOfList [3, 0, 1, 1, 1, 1])
      [([0, 2], 1), ([0, 3], 1), ([0, 4], 1), ([0, 5], 1)] [] [] [] = true ∧
    checkSpec6 p2Hit01_no02 4 (wOfList [2, 1, 1, 1, 1, 1])
      [([0, 3], 1), ([0, 4], 1), ([0, 5], 1), ([1, 2], 1)] [] [] [] = true := by decide

/-- Decidable `checkSpec6` verification bundle for `3`-vs-`3` vertex-degree checks. -/
theorem bip_small_checks :
    checkSpec6 p2Hit012 3 (wOfList [2, 0, 0, 1, 1, 1])
      [([0, 3], 1), ([0, 4], 1), ([0, 5], 1)] [] [] [([0, 1, 2], 1)] = true ∧
    checkSpec6 p2Hit012 7 (wOfList [2, 2, 2, 5, 1, 1])
      [([0, 3], 2), ([1, 3], 2), ([2, 3], 2)] [] [] [([0, 1, 2], 1)] = true := by decide

/-- Lifts a bipartition intersection predicate `hp` on `S` to active pairs of `M`. -/
theorem p2Hit_of_inter {q a : ℕ} {M : Fin 6 → Fin q → Fin a} {A : Finset (Fin 6)}
    (hA : ∀ e ∈ activePairs M, (e ∩ A).card = 1) (p2 : ℕ → Bool)
    (hp : ∀ S : Finset (Fin 6), (S ∩ A).card = 1 → p2 (setMask6 S) = true) :
    ∀ S : Finset (Fin 6), S.card = 2 → 0 < supportCount M S → p2 (setMask6 S) = true :=
  fun S hS hpos ↦ hp S (hA S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hpos⟩))

private lemma p2Hit01_val (S : Finset (Fin 6)) (hS : (S ∩ {0, 1}).card = 1) :
    p2Hit01 (setMask6 S) = true := by
  have he : (if maskBit6 (setMask6 S) 0 then 1 else 0) +
      (if maskBit6 (setMask6 S) 1 then 1 else 0) = (S ∩ {0, 1}).card := by
    simp only [maskBit6_setMask6, if_decide_eq_if]
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [p2Hit01, he, hS]

/-- Evaluates `p2Hit012 (setMask6 S)` to `true` when `(S ∩ {0, 1, 2}).card = 1`. -/
theorem p2Hit012_val (S : Finset (Fin 6)) (hS : (S ∩ {0, 1, 2}).card = 1) :
    p2Hit012 (setMask6 S) = true := by
  have he : (if maskBit6 (setMask6 S) 0 then 1 else 0) +
      (if maskBit6 (setMask6 S) 1 then 1 else 0) +
      (if maskBit6 (setMask6 S) 2 then 1 else 0) = (S ∩ {0, 1, 2}).card := by
    simp only [maskBit6_setMask6, if_decide_eq_if]
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  simp [p2Hit012, he, hS]

/-- Bounds `compCount M p.1.toFinset ≤ 8` for every pair `p` in an active-pair list `L`. -/
theorem cw_mem_comp8 {q a : ℕ} (hq : 1 ≤ q) {M : Fin 6 → Fin q → Fin a}
    (hM : M ∈ MatClass 6 q Finset.univ) (L : List (List (Fin 6) × ℕ))
    (hL : ∀ p ∈ L, p.1.toFinset ∈ activePairs M) :
    ∀ p ∈ L, compCount M p.1.toFinset ≤ 8 := fun p hp ↦ compCount_le_eight hq hM (hL p hp)

private lemma pair_inter_triple_card_one {x y u v w : Fin 6} (hx : x = u ∨ x = v ∨ x = w)
    (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w) : ({x, y} ∩ ({u, v, w} : Finset (Fin 6))).card = 1 :=
  pair_inter_card_one (by rcases hx with rfl | rfl | rfl <;> simp) (by simp [hyu, hyv, hyw])

private lemma permMat_inter_pair {q a : ℕ} {M : Fin 6 → Fin q → Fin a} (σ : Equiv.Perm (Fin 6))
    {x₀ x₁ : Fin 6} (h0 : σ 0 = x₀) (h1 : σ 1 = x₁)
    (hcross : ∀ e ∈ activePairs M, (e ∩ ({x₀, x₁} : Finset (Fin 6))).card = 1) :
    ∀ e ∈ activePairs (permMat σ M), (e ∩ ({0, 1} : Finset (Fin 6))).card = 1 := fun e he ↦ by
  rw [mem_activePairs_permMat_iff] at he
  have hc := Finset.card_image_of_injective (e ∩ {0, 1}) σ.injective
  rw [Finset.image_inter _ _ σ.injective, Finset.image_insert, Finset.image_singleton,
    h0, h1] at hc; rw [← hc]; exact hcross _ he

private lemma k24_rule1_contra {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    (hcross : ∀ e ∈ activePairs M, (e ∩ ({0, 1} : Finset (Fin 6))).card = 1)
    (h02 : {0, 2} ∈ activePairs M) (h03 : {0, 3} ∈ activePairs M)
    (h04 : {0, 4} ∈ activePairs M) (h05 : {0, 5} ∈ activePairs M) : False :=
  cw_spec_contra hq ha_lb hM p2Hit01 4 (wOfList [3, 0, 1, 1, 1, 1])
    [([0, 2], 1), ([0, 3], 1), ([0, 4], 1), ([0, 5], 1)]
    (p2Hit_of_inter hcross p2Hit01 p2Hit01_val) (activePair_cons h02 <| activePair_cons h03 <|
      activePair_cons h04 <| activePair_cons h05 (by simp))
    bip_small_checks_lt3.2.1 (by rw [sum_wOfList _ rfl]; simp; omega)

private lemma k24_rule2_contra {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    (hcross : ∀ e ∈ activePairs M, (e ∩ ({0, 1} : Finset (Fin 6))).card = 1)
    (h03 : {0, 3} ∈ activePairs M) (h04 : {0, 4} ∈ activePairs M)
    (h05 : {0, 5} ∈ activePairs M) (h12 : {1, 2} ∈ activePairs M) : False := by
  by_cases h02 : {0, 2} ∈ activePairs M; · exact k24_rule1_contra hq ha_lb hM hcross h02 h03 h04 h05
  refine cw_spec_contra hq ha_lb hM p2Hit01_no02 4 (wOfList [2, 1, 1, 1, 1, 1])
    [([0, 3], 1), ([0, 4], 1), ([0, 5], 1), ([1, 2], 1)] (fun S hS2 hpos ↦ by
      have hm : S ∈ activePairs M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS2, hpos⟩
      have hne : setMask6 S ≠ listMask6 [0, 2] := fun heq ↦ by
        rw [listMask6_eq_setMask6, setMask6_eq_iff] at heq
        apply h02; convert hm; simpa [List.toFinset_cons] using heq.symm
      simp [p2Hit01_no02, p2Hit01_val S (hcross S hm), hne])
    (activePair_cons h03 <| activePair_cons h04 <| activePair_cons h05 <|
      activePair_cons h12 (by simp)) bip_small_checks_lt3.2.2
    (by rw [sum_wOfList _ rfl]; simp; omega)

private lemma k24_perm_rule1 {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ) {x₀ x₁ : Fin 6}
    (hx01 : x₀ ≠ x₁) (hcross : ∀ e ∈ activePairs M, (e ∩ ({x₀, x₁} : Finset (Fin 6))).card = 1)
    {B : Finset (Fin 6)} (hB : B = Finset.univ \ {x₀, x₁})
    (hN : ∀ b ∈ B, {x₀, b} ∈ activePairs M) : False := by
  have hBc : B.card = 4 := (by rw [hB, fin6_univ_sdiff_card, Finset.card_pair hx01])
  obtain ⟨σ, hσ⟩ := extendNodupPerm_exists ([x₀, x₁] ++ B.toList) (List.nodup_append.mpr
    ⟨by simp [hx01], Finset.nodup_toList B, fun u hu v hv huv ↦ by
      subst huv
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_toList] at hu hv
      exact (Finset.mem_sdiff.mp (hB ▸ hv)).2 (by rcases hu with rfl | rfl <;> simp)⟩)
  let M' := permMat σ M; have h0 : σ 0 = x₀ := hσ 0 (by simp [hBc])
  have hadj (k : Fin 4) : {0, ⟨k.1 + 2, by omega⟩} ∈ activePairs M' := by
    rw [mem_activePairs_permMat_iff, Finset.image_insert, Finset.image_singleton, h0]
    refine hN _ ?_; rw [hσ (k.1 + 2) (by simp [hBc]; omega), List.getElem_append_right (by simp)]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  exact k24_rule1_contra hq ha_lb (permMat_mem_matClass σ hM)
    (permMat_inter_pair σ h0 (hσ 1 (by simp [hBc])) hcross) (hadj 0) (hadj 1) (hadj 2) (hadj 3)

private lemma k24_perm_rule2 {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ) {x₀ x₁ : Fin 6}
    (hx01 : x₀ ≠ x₁) (hcross : ∀ e ∈ activePairs M, (e ∩ ({x₀, x₁} : Finset (Fin 6))).card = 1)
    {B Nx : Finset (Fin 6)} (hB : B = Finset.univ \ {x₀, x₁})
    (hNx : Nx = B.filter fun b ↦ {x₀, b} ∈ activePairs M) (hNxc : Nx.card = 3)
    (hcov : B ⊆ Nx ∪ B.filter fun b ↦ {x₁, b} ∈ activePairs M) : False := by
  have hBc : B.card = 4 := (by rw [hB, fin6_univ_sdiff_card, Finset.card_pair hx01])
  obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp (by
    have := Finset.card_sdiff_add_card_eq_card (hNx ▸ Finset.filter_subset _ B)
    omega : (B \ Nx).card = 1)
  have hb0m := Finset.mem_sdiff.mp (hb₀ ▸ Finset.mem_singleton_self b₀)
  have hb0Ny : {x₁, b₀} ∈ activePairs M := (Finset.mem_union.mp (hcov hb0m.1)).elim
    (fun h ↦ False.elim (hb0m.2 h)) fun h ↦ (Finset.mem_filter.mp h).2
  have hb0_ne : ∀ z ∈ ({x₀, x₁} : Finset (Fin 6)), b₀ ≠ z :=
    fun z hz h ↦ (Finset.mem_sdiff.mp (hB ▸ hb0m.1)).2 (h ▸ hz)
  obtain ⟨σ, hσ⟩ := extendNodupPerm_exists ([x₀, x₁, b₀] ++ Nx.toList) (List.nodup_append.mpr
    ⟨by simp [hx01, (hb0_ne x₀ (by simp)).symm, (hb0_ne x₁ (by simp)).symm],
     Finset.nodup_toList Nx, fun u hu v hv huv ↦ by
       subst huv
       simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_toList] at hu hv
       rcases hu with rfl | rfl | rfl <;> first | exact hb0m.2 hv |
         exact (Finset.mem_sdiff.mp (hB ▸ hNx ▸ Finset.filter_subset _ B <| hv)).2 (by simp)⟩)
  let M' := permMat σ M; have h0 : σ 0 = x₀ := hσ 0 (by simp [hNxc])
  have h1 : σ 1 = x₁ := hσ 1 (by simp [hNxc])
  have hadj0 (k : Fin 3) : {0, ⟨k.1 + 3, by omega⟩} ∈ activePairs M' := by
    rw [mem_activePairs_permMat_iff, Finset.image_insert, Finset.image_singleton, h0]
    have hm : σ ⟨k.1 + 3, by omega⟩ ∈ Nx := by
      rw [hσ (k.1 + 3) (by simp [hNxc]; omega), List.getElem_append_right (by simp)]
      exact Finset.mem_toList.mp (List.getElem_mem _)
    exact (Finset.mem_filter.mp (hNx ▸ hm : _ ∈ B.filter _)).2
  exact k24_rule2_contra hq ha_lb (permMat_mem_matClass σ hM) (permMat_inter_pair σ h0 h1 hcross)
    (hadj0 0) (hadj0 1) (hadj0 2) (permMat_activePair σ h1 (hσ 2 (by simp [hNxc])) hb0Ny)

private lemma k24_deg_le_two {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ) {x₀ x₁ : Fin 6}
    (hx01 : x₀ ≠ x₁) (hcross : ∀ e ∈ activePairs M, (e ∩ ({x₀, x₁} : Finset (Fin 6))).card = 1)
    {B : Finset (Fin 6)} (hB : B = Finset.univ \ {x₀, x₁})
    (hcov : B ⊆ B.filter (fun b ↦ {x₀, b} ∈ activePairs M) ∪
      B.filter fun b ↦ {x₁, b} ∈ activePairs M) :
    (B.filter fun b ↦ {x₀, b} ∈ activePairs M).card ≤ 2 := by
  let Nx := B.filter fun b ↦ {x₀, b} ∈ activePairs M
  have hNxs : Nx ⊆ B := Finset.filter_subset _ B
  have hBc : B.card = 4 := (by rw [hB, fin6_univ_sdiff_card, Finset.card_pair hx01])
  have hle4 : Nx.card ≤ 4 := (Finset.card_le_card hNxs).trans_eq hBc
  by_contra hgt; change ¬ Nx.card ≤ 2 at hgt
  rcases (by omega : Nx.card = 4 ∨ Nx.card = 3) with h4 | h3
  · exact k24_perm_rule1 hq ha_lb hM hx01 hcross hB fun b hb ↦ (Finset.mem_filter.mp
      ((Finset.eq_of_subset_of_card_le hNxs (by rw [h4, hBc])).symm ▸ hb : b ∈ Nx)).2
  · exact k24_perm_rule2 hq ha_lb hM hx01 hcross hB rfl h3 hcov

/-- Upgrades a bipartition `A` with `A.card ≤ 3` to an exact $3$-element bipartition `A'`. -/
theorem exists_three_vs_three_of_bipart {q a : ℕ} (hq : 41 ≤ q) (ha_lb : 2 * q + 4 ≤ a)
    {M : Fin 6 → Fin q → Fin a} (hM : M ∈ MatClass 6 q Finset.univ)
    (A : Finset (Fin 6)) (hAle : A.card ≤ 3) (hcross : ∀ e ∈ activePairs M, (e ∩ A).card = 1) :
    ∃ A' : Finset (Fin 6), A'.card = 3 ∧ ∀ e ∈ activePairs M, (e ∩ A').card = 1 := by
  by_cases hA3 : A.card = 3; · exact ⟨A, hA3, hcross⟩
  obtain ⟨A₂, hA2c, hA2cr⟩ : ∃ A₂ : Finset (Fin 6),
      A₂.card = 2 ∧ ∀ e ∈ activePairs M, (e ∩ A₂).card = 1 := by
    by_cases hA2 : A.card = 2; · exact ⟨A, hA2, hcross⟩
    by_cases hA0 : A.card = 0
    · rw [Finset.card_eq_zero.mp hA0] at hcross
      have hE0 : activePairs M = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by simpa using hcross e he
      have := three_mul_card_le_six_mul_add_activePairs (by omega) (by omega) hM
      rw [hE0, Finset.sum_empty] at this; omega
    obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
    have ha_mem : ∀ e ∈ activePairs M, a₀ ∈ e := fun e he ↦ by
      by_contra hn; have hc := hcross e he
      rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr hn)] at hc
      simp at hc
    let B := (Finset.univ.erase a₀).filter fun b ↦ {a₀, b} ∈ activePairs M
    have hBsub : B ⊆ Finset.univ.erase a₀ := Finset.filter_subset _ _
    have hc_er : (Finset.univ.erase a₀ : Finset (Fin 6)).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    by_cases hB5 : B.card = 5
    · obtain ⟨σ, hσ⟩ := extendNodupPerm_exists [a₀] (by simp)
      let M' := permMat σ M; have h0 : σ 0 = a₀ := hσ 0 (by simp)
      have hBeq : B = Finset.univ.erase a₀ := Finset.eq_of_subset_of_card_le hBsub (by omega)
      have hadj (k : Fin 5) : {0, ⟨k.1 + 1, by omega⟩} ∈ activePairs M' := by
        rw [mem_activePairs_permMat_iff, Finset.image_insert, Finset.image_singleton, h0]
        refine (Finset.mem_filter.mp (hBeq.symm ▸ Finset.mem_erase.mpr ⟨?_,
          Finset.mem_univ _⟩ : _ ∈ B)).2
        rw [← h0]; exact σ.injective.ne fun h ↦ by have := congrArg Fin.val h; simp at this
      refine False.elim (cw_spec_contra hq ha_lb (permMat_mem_matClass σ hM) p2Has0 5
        (wOfList [4, 1, 1, 1, 1, 1])
        [([0, 1], 1), ([0, 2], 1), ([0, 3], 1), ([0, 4], 1), ([0, 5], 1)] (fun S hS hpos ↦ by
          rw [p2Has0, maskBit6_setMask6, decide_eq_true_eq]
          have hm := ha_mem _ ((mem_activePairs_permMat_iff σ M S).mp
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hpos⟩))
          rw [← h0] at hm; obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
          exact σ.injective hxe ▸ hx)
        (activePair_cons (hadj 0) <| activePair_cons (hadj 1) <| activePair_cons (hadj 2) <|
          activePair_cons (hadj 3) <| activePair_cons (hadj 4) (by simp))
        bip_small_checks_lt3.1 (by rw [sum_wOfList _ rfl]; simp; omega))
    · have := Finset.card_le_card hBsub; have := Finset.card_sdiff_add_card_eq_card hBsub
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase a₀ \ B).card)
      have hb0m := Finset.mem_sdiff.mp hb₀
      have hba : a₀ ≠ b₀ := (Finset.mem_erase.mp hb0m.1).1.symm
      refine ⟨{a₀, b₀}, Finset.card_pair hba, fun e he ↦ ?_⟩
      have ha_in := ha_mem e he
      have hb_nin : b₀ ∉ e := fun hb_in ↦ hb0m.2 (Finset.mem_filter.mpr ⟨hb0m.1, by
        rw [Finset.eq_of_subset_of_card_le (Finset.insert_subset ha_in
          (Finset.singleton_subset_iff.mpr hb_in))
          (by rw [(Finset.mem_filter.mp he).2.1, Finset.card_pair hba])]; exact he⟩)
      rw [Finset.inter_comm]; exact pair_inter_card_one ha_in hb_nin
  obtain ⟨a₀, a₁, ha01, rfl⟩ := Finset.card_eq_two.mp hA2c
  let B := Finset.univ \ ({a₀, a₁} : Finset (Fin 6))
  have hBc : B.card = 4 := (by rw [fin6_univ_sdiff_card, Finset.card_pair ha01])
  let N0 := B.filter fun b ↦ {a₀, b} ∈ activePairs M
  let N1 := B.filter fun b ↦ {a₁, b} ∈ activePairs M
  have hmem_e : ∀ e ∈ activePairs M, (∃ b ∈ N0, e = {a₀, b}) ∨ (∃ b ∈ N1, e = {a₁, b}) :=
    fun e he ↦ by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he).2.1
      have hc := hA2cr {u, v} he
      have hk (x y : Fin 6) (hx : x = a₀ ∨ x = a₁) (heq : ({u, v} : Finset (Fin 6)) = {x, y}) :
          (∃ b ∈ N0, ({u, v} : Finset (Fin 6)) = {a₀, b}) ∨
          (∃ b ∈ N1, ({u, v} : Finset (Fin 6)) = {a₁, b}) := by
        have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyA ↦ by
          have hs : ({u, v} : Finset (Fin 6)) ⊆ {a₀, a₁} := fun z hz ↦ by
            rw [heq] at hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · rcases hx with rfl | rfl <;> simp
            · exact Finset.mem_singleton.mp hz ▸ hyA
          rw [Finset.inter_eq_left.mpr hs, Finset.card_pair huv] at hc; omega⟩
        rcases hx with rfl | rfl
        · exact .inl ⟨y, Finset.mem_filter.mpr ⟨hyB, heq ▸ he⟩, heq⟩
        · exact .inr ⟨y, Finset.mem_filter.mpr ⟨hyB, heq ▸ he⟩, heq⟩
      by_cases hu0 : u = a₀; · exact hk u v (.inl hu0) rfl
      by_cases hu1 : u = a₁; · exact hk u v (.inr hu1) rfl
      have hvA : v = a₀ ∨ v = a₁ := by
        by_contra hv; push Not at hv
        rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_left.mpr fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz <;> simp_all)] at hc; simp at hc
      exact hk v u hvA (Finset.pair_comm _ _)
  by_cases hrem : (B \ (N0 ∪ N1)).Nonempty
  · obtain ⟨b, hb⟩ := hrem; have hbm := Finset.mem_sdiff.mp hb
    have hne (z : Fin 6) (hz : z = a₀ ∨ z = a₁) : z ≠ b :=
      fun h ↦ (Finset.mem_sdiff.mp hbm.1).2 (h ▸ by rcases hz with rfl | rfl <;> simp)
    refine ⟨{a₀, a₁, b}, by rw [Finset.card_insert_of_notMem (by simp [ha01, hne a₀ (.inl rfl)]),
      Finset.card_pair (hne a₁ (.inr rfl))], fun e he ↦ ?_⟩
    have hnb {S : Finset (Fin 6)} (hS : S ⊆ B) {c : Fin 6} (hc : c ∈ S) : c ≠ a₀ ∧ c ≠ a₁ :=
      ⟨fun h ↦ (Finset.mem_sdiff.mp (hS hc)).2 (by simp [h]),
       fun h ↦ (Finset.mem_sdiff.mp (hS hc)).2 (by simp [h])⟩
    rcases hmem_e e he with ⟨c, hc0, rfl⟩ | ⟨c, hc1, rfl⟩
    · have hc := hnb (Finset.filter_subset _ _) hc0
      exact pair_inter_triple_card_one (.inl rfl) hc.1 hc.2
        (fun h ↦ hbm.2 (Finset.mem_union_left _ (h ▸ hc0)))
    · have hc := hnb (Finset.filter_subset _ _) hc1
      exact pair_inter_triple_card_one (.inr (.inl rfl)) hc.1 hc.2
        (fun h ↦ hbm.2 (Finset.mem_union_right _ (h ▸ hc1)))
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
    have hN0s : N0 ⊆ B := Finset.filter_subset _ B; have hN1s : N1 ⊆ B := Finset.filter_subset _ B
    have hN0_le : N0.card ≤ 2 := k24_deg_le_two hq ha_lb hM ha01 hA2cr rfl hrem
    have hN1_le : N1.card ≤ 2 := k24_deg_le_two hq ha_lb hM ha01.symm
      (by simpa [Finset.pair_comm] using hA2cr) (by simp [B, Finset.pair_comm])
      fun z hz ↦ Finset.mem_union.mpr (Finset.mem_union.mp (hrem hz)).symm
    have := Finset.card_union_add_card_inter N0 N1; have := Finset.card_le_card hrem
    have hN1c : N1.card = 2 := (by omega)
    have hdisjN : Disjoint N0 N1 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    refine ⟨insert a₀ N1, by rw [Finset.card_insert_of_notMem (fun h ↦
      (Finset.mem_sdiff.mp (hN1s h)).2 (by simp)), hN1c], fun e he ↦ ?_⟩
    rcases hmem_e e he with ⟨b, hb0, rfl⟩ | ⟨b, hb1, rfl⟩
    · exact pair_inter_card_one (Finset.mem_insert_self _ _) fun h ↦ (Finset.mem_insert.mp h).elim
        (fun h ↦ (Finset.mem_sdiff.mp (hN0s hb0)).2 (by simp [h]))
        fun h ↦ Finset.disjoint_left.mp hdisjN hb0 h
    · rw [Finset.pair_comm]; exact pair_inter_card_one (Finset.mem_insert_of_mem hb1) fun h ↦
        (Finset.mem_insert.mp h).elim (fun h ↦ ha01 h.symm)
          fun h ↦ (Finset.mem_sdiff.mp (hN1s h)).2 (by simp)

end Papers.arxiv_2207_01023
