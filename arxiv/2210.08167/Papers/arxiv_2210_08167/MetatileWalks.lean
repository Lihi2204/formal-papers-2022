module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.MetatileDigraph

/-!
# First-Return Digraph Walks and Metatiles Bijection (`arXiv:2210.08167`)

Establishes the canonical bijection `walkEquivMetatile : MetatileWalk C ≃ Metatile C` between
first-return walks from the `0`-node in the metatile generating digraph and metatiles of `C`,
together with preservation of metatile length and comb count.

## Main declarations

- **Walk-metatile bijection**: `walkEquivMetatile`, `walkEquivMetatile_length`,
  `walkEquivMetatile_numCombs`, `walkEquivMetatile_symm_length`, `walkEquivMetatile_symm_numCombs`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 3, lines 355–380 (first-return walks in the metatile digraph correspond bijectively to
  metatiles and preserve length and comb count): `walkEquivMetatile`, `walkEquivMetatile_length`,
  `walkEquivMetatile_numCombs`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Placed Tiles Along Digraph Walks and Tiling Step Extraction -/

section WalkBijection

private def tilesFold (C : Comb) (tiles : List (ℕ × TileStep)) : Finset ℕ :=
  tiles.foldr (fun t acc ↦ tileCells C t ∪ acc) ∅

@[simp] private lemma mem_tilesFold (C : Comb) (tiles : List (ℕ × TileStep)) (z : ℕ) :
    z ∈ tilesFold C tiles ↔ ∃ t ∈ tiles, z ∈ tileCells C t := by
  induction tiles with | nil => simp [tilesFold] | cons t ts ih =>
    simp only [tilesFold, List.foldr_cons, Finset.mem_union, List.mem_cons]
    change z ∈ tileCells C t ∨ z ∈ tilesFold C ts ↔ _; rw [ih]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨t, Or.inl rfl, h1⟩) fun ⟨t', ht', h1⟩ ↦ ⟨t', Or.inr ht', h1⟩,
      fun ⟨t', ht', h1⟩ ↦ ht'.elim (fun e ↦ Or.inl (e ▸ h1)) fun ht ↦ Or.inr ⟨t', ht, h1⟩⟩

private def placedTilesAux (C : Comb) (M : ℕ) (s : MetatileState) :
    List TileStep → List (ℕ × TileStep)
  | [] => []
  | a :: rest => (M + 1 - s.length, a) ::
      placedTilesAux C (M + stepLength C s a) (nextState C s a) rest

@[simp] private lemma length_placedTilesAux (C : Comb) (M : ℕ) (s : MetatileState)
    (steps : List TileStep) : (placedTilesAux C M s steps).length = steps.length := by
  induction steps generalizing M s with | nil => rfl | cons _ _ ih => simp [placedTilesAux, ih]

private lemma map_snd_placedTilesAux (C : Comb) (M : ℕ) (s : MetatileState)
    (steps : List TileStep) : (placedTilesAux C M s steps).map Prod.snd = steps := by
  induction steps generalizing M s with | nil => rfl | cons _ _ ih => simp [placedTilesAux, ih]

private lemma placedTilesAux_append (C : Comb) (M : ℕ) (s : MetatileState)
    (u v : List TileStep) : placedTilesAux C M s (u ++ v) = placedTilesAux C M s u ++
      placedTilesAux C (M + walkLengthFrom C s u) (walkState C s u) v := by
  induction u generalizing M s with
  | nil => simp [placedTilesAux]
  | cons _ _ ih =>
    simp only [List.cons_append, placedTilesAux, walkLengthFrom_cons, walkState_cons,
      Nat.add_assoc, ih]

private lemma placedTilesAux_spec (C : Comb) {M : ℕ} {s : MetatileState}
    (hs_len : s.length ≤ C.length - 1) (hs_le : s.length ≤ M) (steps : List TileStep) :
    let M_end := M + walkLengthFrom C s steps; let s_end := walkState C s steps
    let tiles := placedTilesAux C M s steps
    s_end.length ≤ M_end ∧
      (∀ t ∈ tiles, M + 1 - s.length ≤ t.1 ∧ t.1 ≤ M_end ∧
        (t.2 = .comb → t.1 + C.length - 1 ≤ M_end)) ∧
      (tiles.map Prod.fst).Pairwise (· < ·) ∧
      (∀ t ∈ tiles, t.1 ∉ stateCovered M s) ∧
      (∀ (i j : ℕ) (hi : i < tiles.length) (hj : j < tiles.length),
        i ≠ j → tiles[i].1 ∉ tileCells C tiles[j]) ∧
      stateCovered M_end s_end = stateCovered M s ∪ tilesFold C tiles := by
  induction steps generalizing M s with
  | nil => exact ⟨by simpa using hs_le, by simp [placedTilesAux], by simp [placedTilesAux],
      by simp [placedTilesAux], fun i _ hi _ _ ↦ by simp [placedTilesAux] at hi,
      by simp [placedTilesAux, tilesFold]⟩
  | cons a rest ih =>
    dsimp only at ih ⊢
    rcases stateCovered_nextState C hs_len hs_le a with ⟨hM'_le, hpos_lt, hcov_step⟩
    rcases ih (length_nextState_le C s hs_len a) hM'_le with
      ⟨hend_le, hbounds, hpair, hnot_cov, hdisj, hcov_rest⟩
    have hM_eq : M + walkLengthFrom C s (a :: rest) =
        M + stepLength C s a + walkLengthFrom C (nextState C s a) rest := by
      simp [Nat.add_assoc]
    have hpair' : ((placedTilesAux C M s (a :: rest)).map Prod.fst).Pairwise (· < ·) := by
      simp only [placedTilesAux, List.map_cons, List.pairwise_cons]
      exact ⟨fun _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩; exact lt_of_lt_of_le hpos_lt (hbounds t ht).1,
        hpair⟩
    have hnot_cov' : ∀ t ∈ placedTilesAux C M s (a :: rest), t.1 ∉ stateCovered M s := by
      intro t ht; simp only [placedTilesAux, List.mem_cons] at ht
      rcases ht with rfl | ht_rest
      · exact pos_notMem_stateCovered hs_le
      · exact fun hm ↦ hnot_cov t ht_rest (by rw [hcov_step]; exact Finset.subset_union_left hm)
    refine ⟨by rw [walkState_cons, hM_eq]; exact hend_le, ?_, hpair', hnot_cov', ?_, ?_⟩
    · intro t ht; simp only [placedTilesAux, List.mem_cons] at ht
      rcases ht with rfl | ht_rest
      · refine ⟨le_rfl, by simp only [walkLengthFrom_cons]; omega, fun ha ↦ ?_⟩
        subst ha; cases s with
        | zero =>
          simp only [MetatileState.length_zero, Nat.sub_zero, stepLength_zero_comb,
            walkLengthFrom_cons]
          have := C.length_pos; omega
        | nonempty _ _ _ =>
          simp only [MetatileState.length_nonempty, stepLength_nonempty_comb,
            walkLengthFrom_cons] at hs_len hs_le ⊢
          omega
      · rcases hbounds t ht_rest with ⟨h1, h2, h3⟩
        exact ⟨le_trans (le_of_lt hpos_lt) h1, by rw [hM_eq]; exact h2,
          fun hc ↦ by rw [hM_eq]; exact h3 hc⟩
    · intro i j hi hj hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp := List.pairwise_iff_getElem.mp hpair' i j (by simpa [placedTilesAux] using hi)
          (by simpa [placedTilesAux] using hj) hlt
        simp only [List.getElem_map] at hp; exact fun hm ↦ by have := le_of_mem_tileCells hm; omega
      · cases i with
        | zero => omega
        | succ i' =>
          have hi' : i' < (placedTilesAux C (M + stepLength C s a) (nextState C s a) rest).length :=
            Nat.lt_of_succ_lt_succ (by simpa [placedTilesAux] using hi)
          cases j with
          | zero =>
            intro hm
            exact hnot_cov _ (List.getElem_mem hi')
              (by rw [hcov_step]; exact Finset.subset_union_right hm)
          | succ j' =>
            have hj' : j' < (placedTilesAux C (M + stepLength C s a)
                (nextState C s a) rest).length :=
              Nat.lt_of_succ_lt_succ (by simpa [placedTilesAux] using hj)
            exact hdisj i' j' hi' hj' (by omega)
    · rw [walkState_cons, hM_eq, hcov_rest, hcov_step, placedTilesAux]; ext z
      simp only [Finset.mem_union, mem_tilesFold, List.mem_cons]; constructor
      · rintro ((hz | hz) | ⟨t, ht, hz⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨_, Or.inl rfl, hz⟩
        · exact Or.inr ⟨t, Or.inr ht, hz⟩
      · rintro (hz | ⟨t, rfl | ht, hz⟩)
        · exact Or.inl (Or.inl hz)
        · exact Or.inl (Or.inr hz)
        · exact Or.inr ⟨t, ht, hz⟩

private lemma stateCovered_walkState_zero (C : Comb) (steps : List TileStep) :
    stateCovered (walkLength C steps) (walkState C .zero steps) =
      tilesFold C (placedTilesAux C 0 .zero steps) := by
  have h := (placedTilesAux_spec C (M := 0) (s := .zero)
    (by simp) MetatileState.length_zero.le steps).2.2.2.2.2
  simpa [walkLength_def, stateCovered_zero, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one] using h

private lemma eq_of_pairwise_lt_of_mem_iff : ∀ {l₁ l₂ : List ℕ},
    l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by have := (h y).mpr (by simp); simp at this
  | x :: _, [], _, _, h => by have := (h x).mp (by simp); simp at this
  | x :: xs, y :: ys, hx, hy, h => by
    have hx' := List.pairwise_cons.mp hx; have hy' := List.pairwise_cons.mp hy
    have hxy : x = y := le_antisymm
      ((List.mem_cons.mp ((h y).mpr (by simp))).elim (fun e ↦ le_of_eq e.symm)
        fun hm ↦ le_of_lt (hx'.1 y hm))
      ((List.mem_cons.mp ((h x).mp (by simp))).elim (fun e ↦ le_of_eq e.symm)
        fun hm ↦ le_of_lt (hy'.1 x hm))
    subst hxy; congr 1; refine eq_of_pairwise_lt_of_mem_iff hx'.2 hy'.2 fun z ↦ ?_
    have hz := h z; simp only [List.mem_cons] at hz
    exact ⟨fun hzx ↦ (hz.mp (Or.inr hzx)).resolve_left
        (fun e ↦ by subst e; exact (lt_irrefl _) (hx'.1 _ hzx)),
      fun hzy ↦ (hz.mpr (Or.inr hzy)).resolve_left
        (fun e ↦ by subst e; exact (lt_irrefl _) (hy'.1 _ hzy))⟩

private lemma mem_takeWhile_pred {α : Type*} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs.takeWhile p → p x = true
  | [], _, hx => by simp at hx
  | _ :: _, _, hx => by
    simp only [List.takeWhile_cons] at hx; split_ifs at hx with hp
    · rcases List.mem_cons.mp hx with rfl | hm <;> [exact hp; exact mem_takeWhile_pred p hm]
    · simp at hx

private lemma head?_dropWhile_false {α : Type*} (p : α → Bool) :
    ∀ {xs : List α} {r : α} {rs : List α}, xs.dropWhile p = r :: rs → p r = false
  | [], _, _, h => by simp at h
  | _ :: _, _, _, h => by
    simp only [List.dropWhile_cons] at h; split_ifs at h with hp
    · exact head?_dropWhile_false p h
    · simp only [List.cons.injEq] at h; rcases h with ⟨rfl, _⟩; simp [hp]

private lemma mem_toFinset_filter_map_fst (tiles : List (ℕ × TileStep)) (a : TileStep) (x : ℕ) :
    x ∈ ((tiles.filter (fun t ↦ t.2 == a)).map Prod.fst).toFinset ↔ (x, a) ∈ tiles := by
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨fun ⟨⟨_, _⟩, ⟨ht, hc⟩, he⟩ ↦ by dsimp at he hc; subst he hc; exact ht,
    fun ht ↦ ⟨(x, a), ⟨ht, rfl⟩, rfl⟩⟩

private lemma count_comb_eq_card_filter (tiles : List (ℕ × TileStep))
    (hn : (tiles.map Prod.fst).Pairwise (· < ·)) :
    #((tiles.filter (fun t ↦ t.2 == .comb)).map Prod.fst).toFinset =
      (tiles.map Prod.snd).count .comb := by
  have hnd : ((tiles.filter (fun t ↦ t.2 == .comb)).map Prod.fst).Nodup :=
    hn.nodup.sublist (List.Sublist.map _ List.filter_sublist)
  rw [List.toFinset_card_of_nodup hnd, List.length_map]
  clear hn hnd; induction tiles with
  | nil => simp | cons t _ ih => cases h2 : t.2 <;> simp [ih, h2]

private lemma tilesFold_eq_squares_union (C : Comb) (tiles : List (ℕ × TileStep)) :
    tilesFold C tiles =
      ((tiles.filter (fun t : ℕ × TileStep ↦ t.2 == .square)).map Prod.fst).toFinset ∪
        (((tiles.filter (fun t : ℕ × TileStep ↦ t.2 == .comb)).map Prod.fst).toFinset).biUnion
          (fun x ↦ C.cells.image (· + x)) := by
  ext z; simp only [mem_tilesFold, Finset.mem_union, Finset.mem_biUnion,
    mem_toFinset_filter_map_fst]
  refine ⟨fun ⟨⟨a, b⟩, ht, hz⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases b with
    | square => rw [tileCells_square, Finset.mem_singleton] at hz; subst hz; exact Or.inl ht
    | comb => rw [tileCells_comb] at hz; exact Or.inr ⟨a, ht, hz⟩
  · rcases h with hS | ⟨x, hx, hz⟩
    · exact ⟨(z, .square), hS, by simp⟩
    · exact ⟨(x, .comb), hx, by rw [tileCells_comb]; exact hz⟩

private lemma isMetatile_tilingOfWalk (C : Comb) (w : MetatileWalk C)
    (T : RestrictedOverlapTiling C (walkLength C w.1))
    (hcs : T.combStarts =
      (((placedTilesAux C 0 .zero w.1).filter
        (fun t : ℕ × TileStep ↦ t.2 == .comb)).map Prod.fst).toFinset) :
    IsMetatile T := by
  let tiles := placedTilesAux C 0 .zero w.1
  have hspec := placedTilesAux_spec C (M := 0) (s := .zero)
    (by simp) MetatileState.length_zero.le w.1
  have hne_w : w.1 ≠ [] := (isFirstReturnWalk_iff_walkState.mp w.2).1
  rcases List.exists_cons_of_ne_nil hne_w with ⟨a₀, w', ha₀⟩
  have htiles_eq : tiles = (1, a₀) :: placedTilesAux C (stepLength C .zero a₀)
      (nextState C .zero a₀) w' := by simp [tiles, ha₀, placedTilesAux]
  have hn_pos : 1 ≤ walkLength C w.1 := one_le_walkLength_of_isFirstReturnWalk w.2
  refine isMetatile_iff.mpr ⟨hn_pos, fun m hm1 hmn hcut ↦ ?_⟩
  let left := tiles.takeWhile (fun t : ℕ × TileStep ↦ decide (t.1 ≤ m))
  let right := tiles.dropWhile (fun t : ℕ × TileStep ↦ decide (t.1 ≤ m))
  let k := left.length; have hsplit : left ++ right = tiles := List.takeWhile_append_dropWhile
  have htile_side : ∀ t ∈ tiles, ∀ z ∈ tileCells C t,
      (t.1 ≤ m → z ≤ m) ∧ (m + 1 ≤ t.1 → m + 1 ≤ z) := fun t ht z htz ↦ by
    refine ⟨fun htm ↦ ?_, fun htm ↦ le_trans htm (le_of_mem_tileCells htz)⟩
    cases h2 : t.2 with
    | square => rw [tileCells_eq_square C h2, Finset.mem_singleton] at htz; omega
    | comb =>
      have htcs : t.1 ∈ T.combStarts := by
        rw [hcs]; exact (mem_toFinset_filter_map_fst tiles .comb t.1).mpr (h2 ▸ ht)
      rcases (hasCut_iff.mp hcut).2.2 t.1 htcs with hle | hge
      · rw [tileCells_eq_comb C h2, Finset.mem_image] at htz; rcases htz with ⟨c, hc, rfl⟩
        have := C.lt_length_of_mem_cells hc; omega
      · omega
  have hleft_ne : left ≠ [] := by
    simp only [left, htiles_eq, List.takeWhile_cons, decide_eq_true_eq, hm1, ↓reduceIte]
    exact List.cons_ne_nil _ _
  have hk1 : 1 ≤ k := List.length_pos_of_ne_nil hleft_ne
  have hleft_le : ∀ t ∈ left, t.1 ≤ m := fun t ht ↦
    decide_eq_true_eq.mp (mem_takeWhile_pred (fun t : ℕ × TileStep ↦ decide (t.1 ≤ m)) ht)
  have hcov_end : tilesFold C tiles = Finset.Icc 1 (walkLength C w.1) := by
    rw [← stateCovered_walkState_zero, walkState_eq_zero_of_isFirstReturnWalk w.2,
      stateCovered_zero]
  have hright_ne : right ≠ [] := fun hnil ↦ by
    have hm1_mem : m + 1 ∈ Finset.Icc 1 (walkLength C w.1) := Finset.mem_Icc.mpr ⟨by omega, hmn⟩
    rw [← hcov_end, mem_tilesFold] at hm1_mem; rcases hm1_mem with ⟨t, ht', htz⟩
    have := (htile_side t ht' _ htz).1
      (hleft_le t (by rwa [← hsplit, hnil, List.append_nil] at ht'))
    omega
  have hright_ge : ∀ t ∈ right, m + 1 ≤ t.1 := fun t ht ↦ by
    rcases List.exists_cons_of_ne_nil hright_ne with ⟨r₀, _, hr⟩
    have hr0 : m < r₀.1 := by
      have hf := head?_dropWhile_false (fun t : ℕ × TileStep ↦ decide (t.1 ≤ m)) hr
      simp only [decide_eq_false_iff_not, not_le] at hf; exact hf
    rw [hr] at ht; rcases List.mem_cons.mp ht with rfl | hm
    · exact hr0
    · have hp := (List.pairwise_append.mp (List.map_append ▸
          (show ((left ++ right).map Prod.fst).Pairwise (· < ·) from hsplit ▸ hspec.2.2.1))).2.1
      rw [hr, List.map_cons, List.pairwise_cons] at hp
      have := hp.1 t.1 (List.mem_map_of_mem hm); omega
  have hk2 : k < w.1.length := by
    have hlt : left.length < tiles.length := by
      rw [← hsplit, List.length_append]; have := List.length_pos_of_ne_nil hright_ne; omega
    simpa [tiles] using hlt
  have htiles_split : left ++ right = placedTilesAux C 0 .zero (w.1.take k) ++
      placedTilesAux C (walkLength C (w.1.take k))
        (walkState C .zero (w.1.take k)) (w.1.drop k) := by
    rw [hsplit]; simpa [List.take_append_drop, walkLength_def] using
      placedTilesAux_append C 0 .zero (w.1.take k) (w.1.drop k)
  have hleft_eq : left = placedTilesAux C 0 .zero (w.1.take k) :=
    List.append_inj_left htiles_split (by simp [k, Nat.min_eq_left hk2.le])
  set Mk := walkLength C (w.1.take k); set sk := walkState C .zero (w.1.take k)
  have hspec_k := placedTilesAux_spec C (M := 0) (s := .zero)
    (by simp) MetatileState.length_zero.le (w.1.take k)
  have hcov_k : stateCovered Mk sk = Finset.Icc 1 m := by
    rw [stateCovered_walkState_zero, ← hleft_eq]; ext z; rw [mem_tilesFold]
    refine ⟨fun ⟨t, ht, htz⟩ ↦ Finset.mem_Icc.mpr ⟨by
        have := le_of_mem_tileCells htz
        have := (hspec.2.1 t
          (by change t ∈ tiles; rw [← hsplit]; exact List.mem_append_left right ht)).1
        simp at this; omega,
        (htile_side t (hsplit ▸ List.mem_append_left right ht) z htz).1 (hleft_le t ht)⟩,
      fun hz ↦ ?_⟩
    have hz_cov : z ∈ Finset.Icc 1 (walkLength C w.1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz).1, by have := (Finset.mem_Icc.mp hz).2; omega⟩
    rw [← hcov_end, mem_tilesFold] at hz_cov; rcases hz_cov with ⟨t, ht, htz⟩
    rcases List.mem_append.mp (hsplit ▸ ht) with htL | htR
    · exact ⟨t, htL, htz⟩
    · have := (htile_side t ht z htz).2 (hright_ge t htR); rw [Finset.mem_Icc] at hz; omega
  exact walkState_take_ne_zero_of_isFirstReturnWalk w.2 hk1 hk2
    (stateCovered_eq_Icc_iff (by simpa [Mk, sk, walkLength_def] using hspec_k.1) hm1 hcov_k).2

private def tilingOfWalk (C : Comb) (w : MetatileWalk C) : Metatile C :=
  let n := walkLength C w.1; let tiles := placedTilesAux C 0 .zero w.1
  have hspec := placedTilesAux_spec C (M := 0) (s := .zero)
    (by simp) MetatileState.length_zero.le w.1
  let combStarts := (tiles.filter (fun t ↦ t.2 == .comb)).map Prod.fst |>.toFinset
  let squares := (tiles.filter (fun t ↦ t.2 == .square)).map Prod.fst |>.toFinset
  let T : RestrictedOverlapTiling C n :=
    { combStarts := combStarts
      squares := squares
      combStarts_subset := fun x hx ↦ by
        have hb := hspec.2.1 (x, .comb) ((mem_toFinset_filter_map_fst tiles .comb x).mp hx)
        exact ⟨by simpa using hb.1, by simpa [n, walkLength_def] using hb.2.2 rfl⟩
      squares_subset := fun x hx ↦ by
        have hb := hspec.2.1 (x, .square) ((mem_toFinset_filter_map_fst tiles .square x).mp hx)
        exact Finset.mem_Icc.mpr ⟨by simpa using hb.1, by simpa [n, walkLength_def] using hb.2.1⟩
      combStarts_sepFree := by
        rw [isSepFree_iff_forall_lt]; intro x hx y hy hxy hmem
        rcases List.mem_iff_getElem.mp ((mem_toFinset_filter_map_fst tiles .comb x).mp hx) with
          ⟨i, hi, hi_eq⟩
        rcases List.mem_iff_getElem.mp ((mem_toFinset_filter_map_fst tiles .comb y).mp hy) with
          ⟨j, hj, hj_eq⟩
        have hnot := hspec.2.2.2.2.1 j i hj hi (fun h ↦ by
          subst h; rw [hi_eq] at hj_eq; exact absurd (congrArg Prod.fst hj_eq) hxy.ne)
        rw [hi_eq, hj_eq, tileCells_comb, Finset.mem_image] at hnot
        exact hnot ⟨y - x, (mem_setOfComb.mp hmem).2, by omega⟩
      squares_disjoint_combs := fun s hs x hx c hc _ ↦ by
        rcases List.mem_iff_getElem.mp ((mem_toFinset_filter_map_fst tiles .square s).mp hs) with
          ⟨i, hi, hi_eq⟩
        rcases List.mem_iff_getElem.mp ((mem_toFinset_filter_map_fst tiles .comb x).mp hx) with
          ⟨j, hj, hj_eq⟩
        have hnot := hspec.2.2.2.2.1 i j hi hj (fun h ↦ by
          subst h; have := hi_eq.symm.trans hj_eq; simp at this)
        rw [hi_eq, hj_eq, tileCells_comb, Finset.mem_image] at hnot
        exact hnot ⟨c, hc, by omega⟩
      cover := by
        have hcov := stateCovered_walkState_zero C w.1
        rw [walkState_eq_zero_of_isFirstReturnWalk w.2, stateCovered_zero,
          tilesFold_eq_squares_union] at hcov
        exact hcov.symm }
  ⟨n, T, isMetatile_tilingOfWalk C w T rfl⟩

private lemma tiling_tile_disj_prev {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n)
    {q p : ℕ} (_hq : q ∈ T.squares ∪ T.combStarts) (_hp : p ∈ T.squares ∪ T.combStarts)
    (hqp : q < p) : p ∉ tileCells C (q, if q ∈ T.combStarts then .comb else .square) := by
  by_cases hqC : q ∈ T.combStarts
  · simp only [hqC, ↓reduceIte, tileCells_comb, Finset.mem_image]; rintro ⟨c, hc, hEq⟩
    rcases Finset.mem_union.mp _hp with hpS | hpC
    · exact T.squares_disjoint_combs p hpS q hqC c hc (by omega)
    · have hsep := isSepFree_iff_forall_lt.mp T.combStarts_sepFree q hqC p hpC hqp
      rw [mem_setOfComb] at hsep; exact hsep ⟨by omega, by rwa [show p - q = c by omega]⟩
  · simp only [hqC, ↓reduceIte, tileCells_square, Finset.mem_singleton]; omega

private def tilingSteps {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) : List TileStep :=
  ((T.squares ∪ T.combStarts).sort (· ≤ ·)).map
    (fun p ↦ if p ∈ T.combStarts then TileStep.comb else TileStep.square)

private def tilingTiles {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    List (ℕ × TileStep) :=
  ((T.squares ∪ T.combStarts).sort (· ≤ ·)).map
    (fun p ↦ (p, if p ∈ T.combStarts then TileStep.comb else TileStep.square))

private lemma length_tilingSteps {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    (tilingSteps T).length = ((T.squares ∪ T.combStarts).sort (· ≤ ·)).length := List.length_map _

private lemma length_tilingTiles {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    (tilingTiles T).length = ((T.squares ∪ T.combStarts).sort (· ≤ ·)).length := List.length_map _

private lemma getElem_tilingSteps {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) {j : ℕ}
    (hj : j < ((T.squares ∪ T.combStarts).sort (· ≤ ·)).length) :
    (tilingSteps T)[j]'(by rw [length_tilingSteps]; exact hj) =
      if ((T.squares ∪ T.combStarts).sort (· ≤ ·))[j]'hj ∈ T.combStarts then
        TileStep.comb else .square := List.getElem_map _

private lemma getElem_tilingTiles {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) {j : ℕ}
    (hj : j < ((T.squares ∪ T.combStarts).sort (· ≤ ·)).length) :
    (tilingTiles T)[j]'(by rw [length_tilingTiles]; exact hj) =
      (((T.squares ∪ T.combStarts).sort (· ≤ ·))[j]'hj,
        if ((T.squares ∪ T.combStarts).sort (· ≤ ·))[j]'hj ∈ T.combStarts then
          TileStep.comb else .square) := List.getElem_map _

private lemma tilesFold_tilingTiles {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    tilesFold C (tilingTiles T) = Finset.Icc 1 n := by
  rw [← T.cover]; ext z
  simp only [mem_tilesFold, tilingTiles, List.mem_map, Finset.mem_sort, Finset.mem_union,
    Finset.mem_biUnion]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hz⟩
    by_cases hpC : p ∈ T.combStarts <;>
      simp only [hpC, ↓reduceIte, tileCells_comb, tileCells_square] at hz
    · exact Or.inr ⟨p, hpC, hz⟩
    · exact Or.inl (by simpa using (Finset.mem_singleton.mp hz) ▸ hp.resolve_right hpC)
  · rintro (hzS | ⟨x, hxC, hz⟩)
    · have hnotC : z ∉ T.combStarts := fun hzC ↦
        T.squares_disjoint_combs z hzS z hzC 0 C.zero_mem_cells (by omega)
      exact ⟨(z, .square), ⟨z, Or.inl hzS, by simp [hnotC]⟩, by simp⟩
    · exact ⟨(x, .comb), ⟨x, Or.inr hxC, by simp [hxC]⟩, by simp [hz]⟩

private lemma placedTilesAux_tilingSteps {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n)
    (k : ℕ) (hk : k ≤ ((T.squares ∪ T.combStarts).sort (· ≤ ·)).length) :
    (walkState C .zero ((tilingSteps T).take k)).length ≤ C.length - 1 ∧
      (walkState C .zero ((tilingSteps T).take k)).length ≤ walkLength C ((tilingSteps T).take k) ∧
      placedTilesAux C 0 .zero ((tilingSteps T).take k) = (tilingTiles T).take k ∧
      ∀ hlt : k < ((T.squares ∪ T.combStarts).sort (· ≤ ·)).length,
        walkLength C ((tilingSteps T).take k) + 1 -
          (walkState C .zero ((tilingSteps T).take k)).length =
          ((T.squares ∪ T.combStarts).sort (· ≤ ·))[k]'hlt := by
  set ps := (T.squares ∪ T.combStarts).sort (· ≤ ·)
  have hps_sort : ps.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ T.squares ∪ T.combStarts := fun _ ↦ Finset.mem_sort _
  have hpos_of : ∀ k' (hk_lt : k' < ps.length),
      (walkState C .zero ((tilingSteps T).take k')).length ≤ C.length - 1 →
      (walkState C .zero ((tilingSteps T).take k')).length ≤
        walkLength C ((tilingSteps T).take k') →
      placedTilesAux C 0 .zero ((tilingSteps T).take k') = (tilingTiles T).take k' →
      walkLength C ((tilingSteps T).take k') + 1 -
        (walkState C .zero ((tilingSteps T).take k')).length = ps[k'] := by
    intro k' hk_lt _ hsle hpl
    set sk := walkState C .zero ((tilingSteps T).take k')
    set Mk := walkLength C ((tilingSteps T).take k')
    have hcov : stateCovered Mk sk = tilesFold C ((tilingTiles T).take k') := by
      have h1 := stateCovered_walkState_zero C ((tilingSteps T).take k')
      change stateCovered Mk sk =
        tilesFold C (placedTilesAux C 0 .zero ((tilingSteps T).take k')) at h1
      rwa [hpl] at h1
    set p := ps[k']
    have hp_mem : p ∈ T.squares ∪ T.combStarts := (hps_mem p).mp (List.getElem_mem hk_lt)
    have hp_pos : 1 ≤ p := (Finset.mem_union.mp hp_mem).elim
      (fun hS ↦ (Finset.mem_Icc.mp (T.squares_subset hS)).1) (fun hC ↦ (T.combStarts_subset p hC).1)
    have hp_le_n : p ≤ n := (Finset.mem_union.mp hp_mem).elim
      (fun hS ↦ (Finset.mem_Icc.mp (T.squares_subset hS)).2)
      (fun hC ↦ by have := (T.combStarts_subset p hC).2; have := C.length_pos; omega)
    have htile_take : ∀ q ∈ T.squares ∪ T.combStarts, q < p →
        (q, if q ∈ T.combStarts then TileStep.comb else .square) ∈ (tilingTiles T).take k' := by
      intro q hq hqp
      rcases List.mem_iff_getElem.mp ((hps_mem q).mpr hq) with ⟨j, hj, hj_eq⟩
      have hj_lt : j < k' := by
        by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
        · omega
        · have := List.pairwise_iff_getElem.mp hps_sort k' j hk_lt hj hlt; omega
      refine List.mem_take_iff_getElem.mpr ⟨j, lt_min hj_lt (length_tilingTiles T ▸ hj), ?_⟩
      rw [getElem_tilingTiles T hj, hj_eq]
    have hp_cover : Finset.Icc 1 (p - 1) ⊆ stateCovered Mk sk := fun z hz ↦ by
      rcases Finset.mem_Icc.mp hz with ⟨hz1, hzp⟩
      have hz_cov : z ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hz1, by omega⟩
      rw [← T.cover, Finset.mem_union, Finset.mem_biUnion] at hz_cov; rw [hcov, mem_tilesFold]
      rcases hz_cov with hzS | ⟨x, hx, hxc⟩
      · have hnotC : z ∉ T.combStarts := fun hzC ↦
          T.squares_disjoint_combs z hzS z hzC 0 C.zero_mem_cells (by omega)
        exact ⟨_, htile_take z (Finset.mem_union_left _ hzS) (by omega), by simp [hnotC]⟩
      · rcases Finset.mem_image.mp hxc with ⟨c, hc, rfl⟩
        exact ⟨_, htile_take x (Finset.mem_union_right _ hx) (by omega),
          by simp [hx, Finset.mem_image.mpr ⟨c, hc, rfl⟩]⟩
    have hp_not : p ∉ stateCovered Mk sk := by
      rw [hcov, mem_tilesFold]; rintro ⟨t, ht, htz⟩
      rcases List.mem_take_iff_getElem.mp ht with ⟨j, hj, hj_eq⟩
      have hj_k : j < k' := (lt_min_iff.mp hj).1
      have hj_ps : j < ps.length := by rw [← length_tilingTiles T]; exact (lt_min_iff.mp hj).2
      rw [getElem_tilingTiles T hj_ps] at hj_eq; rw [← hj_eq] at htz
      exact tiling_tile_disj_prev T ((hps_mem ps[j]).mp (List.getElem_mem hj_ps)) hp_mem
        (List.pairwise_iff_getElem.mp hps_sort j k' hj_ps hk_lt hj_k) htz
    have hpos_not := pos_notMem_stateCovered (M := Mk) (s := sk) hsle
    have hpos_sub := Icc_lt_pos_subset_stateCovered Mk sk
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpos_not (hp_cover (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact hp_not (hpos_sub (Finset.mem_Icc.mpr ⟨hp_pos, by omega⟩))
  have hmain : ∀ m ≤ ps.length,
      (walkState C .zero ((tilingSteps T).take m)).length ≤ C.length - 1 ∧
        (walkState C .zero ((tilingSteps T).take m)).length ≤
          walkLength C ((tilingSteps T).take m) ∧
        placedTilesAux C 0 .zero ((tilingSteps T).take m) = (tilingTiles T).take m := by
    intro m hm; induction m with
    | zero => simp [walkState_nil, walkLength_nil, placedTilesAux]
    | succ k' ih =>
      have hk_lt : k' < ps.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k') hm
      rcases ih hk_lt.le with ⟨hslen, hsle, hpl⟩
      have hpos_eq := hpos_of k' hk_lt hslen hsle hpl
      have hk_st : k' < (tilingSteps T).length := (length_tilingSteps T).symm ▸ hk_lt
      have hk_tl : k' < (tilingTiles T).length := (length_tilingTiles T).symm ▸ hk_lt
      have hstep := stateCovered_nextState C hslen hsle (tilingSteps T)[k']
      have htake_succ : (tilingSteps T).take (k' + 1) =
          (tilingSteps T).take k' ++ [(tilingSteps T)[k']] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk_st, Option.toList_some]
      refine ⟨?_, ?_, ?_⟩
      · rw [htake_succ, walkState_append, walkState_cons, walkState_nil]
        exact length_nextState_le C _ hslen _
      · rw [htake_succ, walkState_append, walkLength_def, walkLengthFrom_append]
        simpa [walkState_cons, walkLengthFrom_cons, walkLength_def] using hstep.1
      · rw [htake_succ, placedTilesAux_append, hpl]
        have hstep_tile : placedTilesAux C (0 + walkLengthFrom C .zero ((tilingSteps T).take k'))
            (walkState C .zero ((tilingSteps T).take k')) [(tilingSteps T)[k']] =
            [(ps[k'], (tilingSteps T)[k'])] := by
          simp [placedTilesAux, ← hpos_eq, walkLength_def]
        rw [hstep_tile, List.take_add_one, List.getElem?_eq_getElem hk_tl, Option.toList_some]
        congr 1; rw [getElem_tilingTiles T hk_lt, getElem_tilingSteps T hk_lt]
  rcases hmain k hk with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, fun hlt ↦ hpos_of k hlt h1 h2 h3⟩

private lemma walkOfTiling_props {C : Comb} (M : Metatile C) :
    IsFirstReturnWalk C .zero (tilingSteps M.2.1) ∧
      placedTilesAux C 0 .zero (tilingSteps M.2.1) = tilingTiles M.2.1 ∧
      walkLength C (tilingSteps M.2.1) = M.1 := by
  rcases M with ⟨n, T, hMeta⟩
  set ps := (T.squares ∪ T.combStarts).sort (· ≤ ·)
  have hps_sort : ps.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ T.squares ∪ T.combStarts := fun _ ↦ Finset.mem_sort _
  have hps_ne : ps ≠ [] := fun hnil ↦ by
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, (isMetatile_iff.mp hMeta).1⟩
    rw [← T.cover, Finset.mem_union, Finset.mem_biUnion] at h1
    rcases h1 with h1S | ⟨x, hx, _⟩
    · have := (hps_mem 1).mpr (Finset.mem_union_left _ h1S); rw [hnil] at this; simp at this
    · have := (hps_mem x).mpr (Finset.mem_union_right _ hx); rw [hnil] at this; simp at this
  rcases placedTilesAux_tilingSteps T ps.length le_rfl with ⟨_, hsle, hpl, _⟩
  rw [List.take_of_length_le (length_tilingSteps T).le] at hsle hpl
  rw [List.take_of_length_le (length_tilingTiles T).le] at hpl
  have hcov_end : stateCovered (walkLength C (tilingSteps T))
      (walkState C .zero (tilingSteps T)) = Finset.Icc 1 n := by
    rw [stateCovered_walkState_zero, hpl, tilesFold_tilingTiles]
  rcases stateCovered_eq_Icc_iff hsle (isMetatile_iff.mp hMeta).1 hcov_end with
    ⟨hlen_end, hzero_end⟩
  refine ⟨?_, hpl, hlen_end⟩; rw [isFirstReturnWalk_iff_walkState]
  refine ⟨by simp [tilingSteps, ps, hps_ne], hzero_end, fun k hk1 hk2 hzero ↦ ?_⟩
  have hk_lt : k < ps.length := length_tilingSteps T ▸ hk2
  rcases placedTilesAux_tilingSteps T k hk_lt.le with ⟨_, _, hpl_k, hpos_k⟩
  set Mk := walkLength C ((tilingSteps T).take k)
  have hMk_eq : Mk + 1 = ps[k] := by
    have h := hpos_k hk_lt; rw [hzero, MetatileState.length_zero, Nat.sub_zero] at h; exact h
  have hcov_k : Finset.Icc 1 Mk = tilesFold C ((tilingTiles T).take k) := by
    have h1 := stateCovered_walkState_zero C ((tilingSteps T).take k)
    change stateCovered Mk (walkState C .zero ((tilingSteps T).take k)) =
      tilesFold C (placedTilesAux C 0 .zero ((tilingSteps T).take k)) at h1
    rwa [hzero, stateCovered_zero, hpl_k] at h1
  have hps0 : 1 ≤ ps[0]'(List.length_pos_of_ne_nil hps_ne) :=
    (Finset.mem_union.mp ((hps_mem _).mp (List.getElem_mem _))).elim
      (fun hS ↦ (Finset.mem_Icc.mp (T.squares_subset hS)).1) (fun hC ↦ (T.combStarts_subset _ hC).1)
  have hMk_pos : 1 ≤ Mk := by
    have := List.pairwise_iff_getElem.mp hps_sort 0 k (List.length_pos_of_ne_nil hps_ne) hk_lt hk1
    omega
  have hpk_le_n : ps[k] ≤ n :=
    (Finset.mem_union.mp ((hps_mem ps[k]).mp (List.getElem_mem hk_lt))).elim
      (fun hS ↦ (Finset.mem_Icc.mp (T.squares_subset hS)).2)
      (fun hC ↦ by have := (T.combStarts_subset ps[k] hC).2; have := C.length_pos; omega)
  refine (isMetatile_iff.mp hMeta).2 Mk hMk_pos (by omega)
    (hasCut_iff.mpr ⟨hMk_pos, by omega, fun x hx ↦ ?_⟩)
  rcases List.mem_iff_getElem.mp ((hps_mem x).mpr (Finset.mem_union_right _ hx)) with ⟨j, hj, hj_eq⟩
  by_cases hjk : j < k
  · left; have ht_mem : (x, TileStep.comb) ∈ (tilingTiles T).take k := by
      refine List.mem_take_iff_getElem.mpr ⟨j, lt_min hjk (length_tilingTiles T ▸ hj), ?_⟩
      rw [getElem_tilingTiles T hj, hj_eq, ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]
    have hmem_end : x + C.length - 1 ∈ Finset.Icc 1 Mk := by
      rw [hcov_k, mem_tilesFold]; exact ⟨(x, .comb), ht_mem, by
        rw [tileCells_comb]; exact Finset.mem_image.mpr
          ⟨C.length - 1, C.length_sub_one_mem_cells, by have := C.length_pos; omega⟩⟩
    exact (Finset.mem_Icc.mp hmem_end).2
  · right; rcases eq_or_lt_of_le (not_lt.mp hjk) with rfl | hkj
    · rw [← hj_eq, ← hMk_eq]
    · have := List.pairwise_iff_getElem.mp hps_sort k j hk_lt hj hkj; omega

private def walkOfTiling (C : Comb) (M : Metatile C) : MetatileWalk C :=
  ⟨tilingSteps M.2.1, (walkOfTiling_props M).1⟩

private lemma metatile_ext_of_length {C : Comb} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {T₁ : RestrictedOverlapTiling C n₁} {T₂ : RestrictedOverlapTiling C n₂}
    {h₁ : IsMetatile T₁} {h₂ : IsMetatile T₂} (hc : T₁.combStarts = T₂.combStarts) :
    (⟨n₁, T₁, h₁⟩ : Metatile C) = ⟨n₂, T₂, h₂⟩ := by
  subst hn
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (RestrictedOverlapTiling.ext_combStarts hc)))

/-- Canonical bijection between first-return walks in the metatile digraph of `C` and metatiles
of `C`. -/
def walkEquivMetatile (C : Comb) : MetatileWalk C ≃ Metatile C where
  toFun := tilingOfWalk C
  invFun := walkOfTiling C
  left_inv w := by
    apply Subtype.ext; dsimp [walkOfTiling, tilingOfWalk, tilingSteps]
    set tiles := placedTilesAux C 0 .zero w.1
    have hspec := placedTilesAux_spec C (M := 0) (s := .zero)
      (by simp) MetatileState.length_zero.le w.1
    set combStarts := ((tiles.filter (fun t ↦ t.2 == .comb)).map Prod.fst).toFinset
    set squares := ((tiles.filter (fun t ↦ t.2 == .square)).map Prod.fst).toFinset
    have hps_eq : (squares ∪ combStarts).sort (· ≤ ·) = tiles.map Prod.fst := by
      refine eq_of_pairwise_lt_of_mem_iff (Finset.sortedLT_sort _).pairwise hspec.2.2.1 fun z ↦ ?_
      simp only [Finset.mem_sort, Finset.mem_union, squares, combStarts,
        mem_toFinset_filter_map_fst, List.mem_map]
      exact ⟨fun h ↦ h.elim (fun hs ↦ ⟨_, hs, rfl⟩) fun hc ↦ ⟨_, hc, rfl⟩,
        fun ⟨⟨a, b⟩, ht, hEq⟩ ↦ by subst hEq; cases b <;> [exact Or.inl ht; exact Or.inr ht]⟩
    change ((squares ∪ combStarts).sort (· ≤ ·)).map
      (fun p ↦ if p ∈ combStarts then TileStep.comb else .square) = w.1
    rw [hps_eq, List.map_map]
    have hmem : ∀ t ∈ tiles, t.1 ∈ combStarts ↔ t.2 = .comb := fun t ht ↦ by
      rw [show t.1 ∈ combStarts ↔ (t.1, .comb) ∈ tiles from
        mem_toFinset_filter_map_fst tiles .comb t.1]
      refine ⟨fun ht' ↦ ?_, fun ht2 ↦ ht2 ▸ ht⟩
      rcases List.mem_iff_getElem.mp ht with ⟨i, hi, hi_eq⟩
      rcases List.mem_iff_getElem.mp ht' with ⟨j, hj, hj_eq⟩
      have hij : i = j := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hp := List.pairwise_iff_getElem.mp hspec.2.2.1 i j
            (by rw [List.length_map]; exact hi) (by rw [List.length_map]; exact hj) hlt
          simp only [List.getElem_map] at hp; rw [hi_eq, hj_eq] at hp; omega
        · have hp := List.pairwise_iff_getElem.mp hspec.2.2.1 j i
            (by rw [List.length_map]; exact hj) (by rw [List.length_map]; exact hi) hgt
          simp only [List.getElem_map] at hp; rw [hi_eq, hj_eq] at hp; omega
      subst hij; rw [hj_eq] at hi_eq; exact (congrArg Prod.snd hi_eq).symm
    have hcongr : tiles.map
        ((fun p ↦ if p ∈ combStarts then TileStep.comb else .square) ∘ Prod.fst) =
        tiles.map Prod.snd := List.map_congr_left fun t ht ↦ by
      cases h2 : t.2
      · simp [(hmem t ht).not.mpr (by simp [h2])]
      · simp [(hmem t ht).mpr h2]
    rw [hcongr]; exact map_snd_placedTilesAux C 0 .zero w.1
  right_inv M := by
    rcases walkOfTiling_props M with ⟨_, hpl, hlen⟩
    dsimp only [tilingOfWalk, walkOfTiling]
    refine metatile_ext_of_length hlen ?_
    dsimp only
    rw [hpl]; ext x
    rw [mem_toFinset_filter_map_fst]
    simp only [tilingTiles, List.mem_map, Finset.mem_sort, Finset.mem_union]
    refine ⟨?_, fun hx ↦ ⟨x, Or.inr hx, by simp [hx]⟩⟩
    rintro ⟨p, _, hEq⟩; have h1 := (Prod.mk.inj hEq).1; subst h1
    by_cases hp : p ∈ M.2.1.combStarts
    · exact hp
    · simp [hp] at hEq

@[simp] theorem walkEquivMetatile_length (C : Comb) (w : MetatileWalk C) :
    (walkEquivMetatile C w).1 = walkLength C w.1 := by dsimp [walkEquivMetatile, tilingOfWalk]

@[simp] theorem walkEquivMetatile_numCombs (C : Comb) (w : MetatileWalk C) :
    (walkEquivMetatile C w).2.1.numCombs = walkCombs w.1 := by
  dsimp [walkEquivMetatile, tilingOfWalk]
  rw [walkCombs_def, RestrictedOverlapTiling.numCombs_def, count_comb_eq_card_filter _
    (placedTilesAux_spec C (M := 0) (s := .zero) (by simp)
      MetatileState.length_zero.le w.1).2.2.1,
    map_snd_placedTilesAux]

@[simp] theorem walkEquivMetatile_symm_length (C : Comb) (M : Metatile C) :
    walkLength C ((walkEquivMetatile C).symm M).1 = M.1 := (walkOfTiling_props M).2.2

@[simp] theorem walkEquivMetatile_symm_numCombs (C : Comb) (M : Metatile C) :
    walkCombs ((walkEquivMetatile C).symm M).1 = M.2.1.numCombs := by
  have h := walkEquivMetatile_numCombs C ((walkEquivMetatile C).symm M)
  rw [Equiv.apply_symm_apply] at h; exact h.symm

end WalkBijection

end Papers.arxiv_2210_08167
