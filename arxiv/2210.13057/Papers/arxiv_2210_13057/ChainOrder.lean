module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.ChainNoCert
public import Papers.arxiv_2210_13057.Threshold

/-!
# Section 3.4 (Part 3a): Side-and-Degree Ordering & Induced `2K_2` Extraction

This module provides the deterministic EM subroutines for the bipartite branch of Section 3.4 of
`arXiv:2210.13057`:
- `emSideDegOrder`: sorts vertices by `(side(u), deg(u))` ascending (`N(v)ᶜ` in `[0, s)`, `N(v)` in
  `[s, n)`, both in non-decreasing degree order) in `≤ 21 * sortIO M B (n + 1)` I/Os.
- `emChain2K2`: given a nestedness violation `(i, w)` in `H = G.comap σ`, extracts an explicit
  induced `2K_2` on original vertex IDs in `≤ 16 * scanIO B (n + 2m + 1)` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Step D: Side-and-degree ordering `emSideDegOrder` -/

/-- Two-stream zip combining `tagArray` (`(u, side, 0, 0)`) and `degArray` (`(deg u, u, 0, 0)`)
in lockstep into `[(side, deg u, u, 0)]`. -/
@[expose]
def zipSideDegStep {W : ℕ} [NeZero W] :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some t, some d => ((), true, true, some (mkElem W t.f1.val d.f0.val t.f0.val 0))
  | (), some _, none => ((), true, false, none)
  | (), none, some _ => ((), false, true, none)
  | (), none, none => ((), false, false, none)

/-- Scan-map step converting `(side, deg u, u, 0)` into canonical `ordArray` format
`(deg u, u, 0, 0)`. -/
@[expose]
def sideDegToOrdStep {W : ℕ} [NeZero W] : Unit → EMElem W → Unit × Option (EMElem W) :=
  fun () e => ((), some (mkElem W e.f1.val e.f2.val 0 0))

/-- Canonical `(side, deg, vertex)` array for vertex `v`'s bipartition `(N(v)ᶜ, N(v))`. -/
@[expose]
def sideDegArray (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : List (EMElem W) :=
  (List.finRange n).map fun u => mkElem W (if G.Adj v u then 1 else 0) (G.degree u) u.val 0

theorem sideDegArray_length (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) : (sideDegArray W G v).length = n := by
  simp [sideDegArray]

theorem runTwoStream_zipSideDeg_spec {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (runTwoStream (zipSideDegStep (W := W)) () (tagArray W G v) (degArray W G)).2 =
      sideDegArray W G v := by
  have hgen : ∀ l : List (Fin n),
      (runTwoStream (zipSideDegStep (W := W)) ()
        (l.map fun u => mkElem W u.val (if G.Adj v u then 1 else 0) 0 0)
        (l.map fun u => mkElem W (G.degree u) u.val 0 0)).2 =
        l.map fun u => mkElem W (if G.Adj v u then 1 else 0) (G.degree u) u.val 0 := by
    intro l
    induction l with
    | nil => simp [runTwoStream_nil_nil]
    | cons u ut ih =>
        have hdu : G.degree u < W := by
          have := G.degree_lt_card_verts u; simp only [Fintype.card_fin] at this; omega
        have htu : (mkElem W u.val (if G.Adj v u then 1 else 0) 0 0).f0.val = u.val :=
          finOfNat_val (by omega)
        have hts : (mkElem W u.val (if G.Adj v u then 1 else 0) 0 0).f1.val =
            if G.Adj v u then 1 else 0 := by
          simp only [mkElem_eq_mk]; exact finOfNat_val (by split_ifs <;> omega)
        have hdd : (mkElem W (G.degree u) u.val 0 0).f0.val = G.degree u := finOfNat_val hdu
        rw [List.map_cons, List.map_cons, runTwoStream_cons_cons]
        dsimp only [zipSideDegStep]
        rw [htu, hts, hdd]
        simp only [Bool.true_or, ↓reduceIte, ih, List.map_cons]
  exact hgen (List.finRange n)

private theorem equiv_of_perm_sideDegArray {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    {ys : List (EMElem W)} (hperm : ys.Perm (sideDegArray W G v)) :
    ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n,
      ys[i.val]'(by rw [hperm.length_eq, sideDegArray_length]; exact i.isLt) =
        mkElem W (if G.Adj v (σ i) then 1 else 0) (G.degree (σ i)) (σ i).val 0 := by
  have hlen : ys.length = n := hperm.length_eq.trans (sideDegArray_length W G v)
  have hmem : ∀ i : Fin n, ∃ u : Fin n,
      ys[i.val]'(by omega) = mkElem W (if G.Adj v u then 1 else 0) (G.degree u) u.val 0 := by
    intro i
    have hm := hperm.subset (List.getElem_mem (by omega : i.val < ys.length))
    simp only [sideDegArray, List.mem_map, List.mem_finRange, true_and] at hm
    obtain ⟨u, hu⟩ := hm; exact ⟨u, hu.symm⟩
  choose f hf using hmem
  have hinj : Function.Injective f := by
    have hnd_sd : (sideDegArray W G v).Nodup := by
      unfold sideDegArray
      refine (List.nodup_finRange n).map ?_
      intro a b hab
      have hv := congrArg (fun e : EMElem W => e.f2.val) hab
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)] at hv
      exact Fin.ext hv
    have hnd_ys : ys.Nodup := hperm.nodup_iff.mpr hnd_sd
    intro i j hij
    have heq : ys[i.val]'(by omega) = ys[j.val]'(by omega) := by rw [hf i, hf j, hij]
    have hval := (List.nodup_iff_injective_getElem.mp hnd_ys)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) heq
    exact Fin.ext (by simpa using congrArg Fin.val hval)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

private theorem stepBlock_sideDegToOrd {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (σ : Fin n ≃ Fin n) :
    (stepBlock (sideDegToOrdStep (W := W)) ()
      ((List.finRange n).map fun r =>
        mkElem W (if G.Adj v (σ r) then 1 else 0) (G.degree (σ r)) (σ r).val 0)).2 =
      (List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0 := by
  have hgen : ∀ l : List (Fin n),
      (stepBlock (sideDegToOrdStep (W := W)) ()
        (l.map fun r =>
          mkElem W (if G.Adj v (σ r) then 1 else 0) (G.degree (σ r)) (σ r).val 0)).2 =
        l.map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0 := by
    intro l
    induction l with
    | nil => simp [stepBlock_nil]
    | cons r rt ih =>
        have hdr : G.degree (σ r) < W := by
          have := G.degree_lt_card_verts (σ r); simp only [Fintype.card_fin] at this; omega
        have hf1 : (mkElem W (if G.Adj v (σ r) then 1 else 0)
            (G.degree (σ r)) (σ r).val 0).f1.val = G.degree (σ r) := finOfNat_val hdr
        have hf2 : (mkElem W (if G.Adj v (σ r) then 1 else 0)
            (G.degree (σ r)) (σ r).val 0).f2.val = (σ r).val := finOfNat_val (by omega)
        rw [List.map_cons, stepBlock_cons]
        dsimp only [sideDegToOrdStep]
        rw [hf1, hf2, ih, List.map_cons]
  exact hgen (List.finRange n)

private theorem stepBlock_attachRank_local {W : ℕ} [NeZero W] (xs : List (EMElem W)) (r0 : ℕ)
    (hrW : r0 + xs.length < W) :
    (stepBlock (attachRankStep (W := W)) ⟨r0, by omega⟩ xs).2 =
      (List.finRange xs.length).map fun i =>
        mkElem W (xs[i.val]).f1.val (r0 + i.val) 0 0 := by
  induction xs generalizing r0 with
  | nil => simp [stepBlock_nil]
  | cons x xt ih =>
      simp only [List.length_cons] at hrW
      rw [stepBlock_cons]
      have hfn : finOfNat W (r0 + 1) = ⟨r0 + 1, by omega⟩ := by ext; exact finOfNat_val (by omega)
      simp only [attachRankStep_eval, hfn, List.length_cons, List.finRange_succ, List.map_cons,
        List.map_map, Fin.val_zero, Nat.add_zero, List.getElem_cons_zero]
      congr 1
      rw [ih (r0 + 1) (by omega)]
      apply List.map_congr_left
      intro i _
      simp [Nat.add_assoc, Nat.add_comm 1 i.val]

/-- Packed input tuple for computing the side-and-degree ordering in `emSideDegOrder`. -/
abbrev SideOrdIn (W : ℕ) :=
  (Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)

private def emSideDegOrderPre {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (SideOrdIn W) (SideOrdIn W) :=
  let mapDeg := emScanMap (W := W) (M := M) (B := B) (by omega) (ptrDiffStep (W := W))
  let tsZip := emTwoStream (W := W) (M := M) (B := B) (by omega) (zipSideDegStep (W := W))
  let srt := emSort (W := W) (M := M) (B := B) (leF0F1 (W := W))
  let s1 : EMProg W M B (SideOrdIn W) (SideOrdIn W) :=
    (EMProg.pure fun inp =>
        let ((pB, n), (_, b4, _, _, _, _)) := inp
        (inp, (pB, finOfNat W (numBlocks B (n.val + 1)), b4,
          (false, (⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W))))).comp
      ((mapDeg.first (SideOrdIn W)).comp (EMProg.pure fun (inp, _) => inp))
  let s2 : EMProg W M B (SideOrdIn W) (SideOrdIn W) :=
    (EMProg.pure fun inp =>
        let ((_, n), (b0, b4, b5, _, _, _)) := inp
        (inp, (b0, finOfNat W (numBlocks B n.val), b4, finOfNat W (numBlocks B n.val), b5,
          ()))).comp
      ((tsZip.first (SideOrdIn W)).comp (EMProg.pure fun (inp, _) => inp))
  let s3 : EMProg W M B (SideOrdIn W) (SideOrdIn W) :=
    (EMProg.pure fun inp =>
        let ((_, n), (_, _, b5, b6, b7, _)) := inp
        (inp, (b5, finOfNat W (numBlocks B n.val), b7, b6))).comp
      ((srt.first (SideOrdIn W)).comp (EMProg.pure fun (inp, _) => inp))
  s1.comp (s2.comp s3)

private def emSideDegOrderPost {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (SideOrdIn W) Unit :=
  let mapOrd := emScanMap (W := W) (M := M) (B := B) (by omega) (sideDegToOrdStep (W := W))
  let mapRk := emScanMap (W := W) (M := M) (B := B) (by omega) (attachRankStep (W := W))
  let srtRk := emSort (W := W) (M := M) (B := B) (leF0 (W := W))
  let s4 : EMProg W M B (SideOrdIn W) (SideOrdIn W) :=
    (EMProg.pure fun inp =>
        let ((_, n), (b0, _, _, b6, _, _)) := inp
        (inp, (b6, finOfNat W (numBlocks B n.val), b0, ()))).comp
      ((mapOrd.first (SideOrdIn W)).comp (EMProg.pure fun (inp, _) => inp))
  let s5 : EMProg W M B (SideOrdIn W) (SideOrdIn W) :=
    (EMProg.pure fun inp =>
        let ((_, n), (b0, _, b5, _, _, _)) := inp
        (inp, (b0, finOfNat W (numBlocks B n.val), b5, (⟨0, NeZero.pos W⟩ : Fin W)))).comp
      ((mapRk.first (SideOrdIn W)).comp (EMProg.pure fun (inp, _) => inp))
  let s6 : EMProg W M B (SideOrdIn W) Unit :=
    (EMProg.pure fun inp =>
        let ((_, n), (_, _, b5, _, b7, b8)) := inp
        (b5, finOfNat W (numBlocks B n.val), b8, b7)).comp srtRk
  s4.comp (s5.comp s6)

/-- Deterministic `O(sort(n))`-I/O EM program computing a side-then-degree ordering `σ` from
`ptrArray` at `ptrBase` and `tagArray W G v` at `b0`, leaving `ordArray` at `b0` and
`rankArray W σ` at `b7`. -/
def emSideDegOrder {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (SideOrdIn W) Unit :=
  (emSideDegOrderPre (W := W) (M := M) (B := B) hF).comp
    (emSideDegOrderPost (W := W) (M := M) (B := B) hF)

private theorem sideDegOrder_props {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (σ : Fin n ≃ Fin n)
    (hpwY : ((List.finRange n).map fun r =>
      mkElem W (if G.Adj v (σ r) then 1 else 0) (G.degree (σ r)) (σ r).val 0).Pairwise
        (fun a b => leF0F1 a b = true)) :
    let s := n - G.degree v
    (∀ r : Fin n, r.val < s ↔ ¬ G.Adj v (σ r)) ∧
    (∀ r₁ r₂ : Fin n, r₁.val < s → r₂.val < s → r₁ ≤ r₂ →
      G.degree (σ r₁) ≤ G.degree (σ r₂)) ∧
    (∀ r₁ r₂ : Fin n, s ≤ r₁.val → s ≤ r₂.val → r₁ ≤ r₂ →
      G.degree (σ r₁) ≤ G.degree (σ r₂)) := by
  have hrel : ∀ r₁ r₂ : Fin n, r₁ < r₂ →
      let s1 := if G.Adj v (σ r₁) then 1 else 0
      let s2 := if G.Adj v (σ r₂) then 1 else 0
      s1 < s2 ∨ (s1 = s2 ∧ G.degree (σ r₁) ≤ G.degree (σ r₂)) := by
    intro r₁ r₂ hlt
    have hp := List.pairwise_map.mp hpwY
    have h := List.pairwise_iff_getElem.mp hp r₁.val r₂.val (by simp) (by simp) hlt
    have hf1 : (List.finRange n)[r₁.val]'(by simp) = r₁ := by simp
    have hf2 : (List.finRange n)[r₂.val]'(by simp) = r₂ := by simp
    rw [hf1, hf2] at h
    have hd1 : G.degree (σ r₁) < W := by
      have := G.degree_lt_card_verts (σ r₁); simp only [Fintype.card_fin] at this; omega
    have hd2 : G.degree (σ r₂) < W := by
      have := G.degree_lt_card_verts (σ r₂); simp only [Fintype.card_fin] at this; omega
    simp only [leF0F1_eq_true, mkElem_eq_mk,
      finOfNat_val (by split_ifs <;> omega : (if G.Adj v (σ r₁) then 1 else 0) < W),
      finOfNat_val (by split_ifs <;> omega : (if G.Adj v (σ r₂) then 1 else 0) < W),
      finOfNat_val hd1, finOfNat_val hd2] at h
    exact h
  have hside_iff : ∀ r : Fin n, r.val < n - G.degree v ↔ ¬ G.Adj v (σ r) := by
    let Z : Finset (Fin n) := Finset.univ.filter fun r => ¬ G.Adj v (σ r)
    have hcardZ : Z.card = n - G.degree v := by
      have hdisj : Disjoint Z (Finset.univ.filter fun r => G.Adj v (σ r)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have huniv : Z ∪ (Finset.univ.filter fun r => G.Adj v (σ r)) = Finset.univ := by
        ext r; simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; tauto
      have hcard1 : (Finset.univ.filter fun r => G.Adj v (σ r)).card = G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun r _ => σ r) (fun r hr => ?_) (fun _ _ _ _ h => σ.injective h)
          (fun u hu => ⟨σ.symm u, ?_, σ.apply_symm_apply u⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact (SimpleGraph.mem_neighborFinset G v (σ r)).mpr hr
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ.apply_symm_apply]
          exact (SimpleGraph.mem_neighborFinset G v u).mp hu
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [huniv, Finset.card_univ, Fintype.card_fin, hcard1] at hsum; omega
    have hdown : ∀ a b : Fin n, a < b → b ∈ Z → a ∈ Z := by
      intro a b hab hb
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      intro ha
      have hr := hrel a b hab
      simp only [ha, hb, ↓reduceIte] at hr; omega
    have hZ_eq : Z = Finset.univ.filter fun r : Fin n => r.val < n - G.degree v := by
      have hsub_or : ∀ r : Fin n, r ∈ Z → r.val < n - G.degree v := by
        intro r hr
        have hlt_sub : (Finset.univ.filter fun a : Fin n => a ≤ r) ⊆ Z := fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rcases eq_or_lt_of_le ha with rfl | hlt
          · exact hr
          · exact hdown a r hlt hr
        have hc := Finset.card_le_card hlt_sub
        have hcr : (Finset.univ.filter fun a : Fin n => a ≤ r).card = r.val + 1 := by
          have hbij : (Finset.univ.filter fun a : Fin n => a ≤ r).card =
              (Finset.range (r.val + 1)).card := by
            refine Finset.card_bij (fun a _ => a.val) (fun a ha => ?_)
              (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at ha
              exact Finset.mem_range.mpr (by omega)
            · simp only [Finset.mem_range] at hk
              exact ⟨⟨k, by omega⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega, rfl⟩
          rw [hbij, Finset.card_range]
        omega
      refine Finset.eq_of_subset_of_card_le (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hsub_or r hr) ?_
      rw [hcardZ]
      have hc2 : (Finset.univ.filter fun r : Fin n => r.val < n - G.degree v).card =
          n - G.degree v := by
        have hbij : (Finset.univ.filter fun r : Fin n => r.val < n - G.degree v).card =
            (Finset.range (n - G.degree v)).card := by
          refine Finset.card_bij (fun r _ => r.val) (fun r hr => ?_)
            (fun _ _ _ _ h => Fin.ext h) (fun k hk => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact Finset.mem_range.mpr hr
          · simp only [Finset.mem_range] at hk
            exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
        rw [hbij, Finset.card_range]
      omega
    intro r
    have hmemZ : r ∈ Z ↔ r.val < n - G.degree v := by
      rw [hZ_eq]; simp
    simpa only [Z, Finset.mem_filter, Finset.mem_univ, true_and] using hmemZ.symm
  refine ⟨hside_iff, ?_, ?_⟩
  · intro r₁ r₂ h1 h2 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hr := hrel r₁ r₂ hlt
      simp only [(hside_iff r₁).mp h1, (hside_iff r₂).mp h2, ↓reduceIte] at hr; omega
  · intro r₁ r₂ h1 h2 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have ha1 : G.Adj v (σ r₁) := by by_contra h; exact absurd ((hside_iff r₁).mpr h) (by omega)
      have ha2 : G.Adj v (σ r₂) := by by_contra h; exact absurd ((hside_iff r₂).mpr h) (by omega)
      have hr := hrel r₁ r₂ hlt
      simp only [ha1, ha2, ↓reduceIte] at hr; omega

private theorem emSideDegOrderPre_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (hnmW : 2 * n + 2 * G.edgeFinset.card + 2 < W)
    {ptrBase b0 b4 b5 b6 b7 b8 : Fin W}
    (hdisj :
      let S := numBlocks B (2 * n + 1)
      (∀ x ∈ ([b0, b4, b5, b6, b7, b8] : List (Fin W)),
        x.val + S ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ x.val) ∧
      ([b0, b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun x y =>
        x.val + S ≤ y.val ∨ y.val + S ≤ x.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hptr : DiskSlice cfg.disk B ptrBase.val (ptrArray W G))
    (htag : DiskSlice cfg.disk B b0.val (tagArray W G v)) :
    let inp : SideOrdIn W := ((ptrBase, ⟨n, by omega⟩), (b0, b4, b5, b6, b7, b8))
    let s := n - G.degree v
    ∃ (σ : Fin n ≃ Fin n) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emSideDegOrderPre (W := W) (M := M) (B := B) hF).Run inp cfg inp cfg' io ∧
      io ≤ 11 * sortIO M B (n + 1) ∧
      (∀ r : Fin n, r.val < s ↔ ¬ G.Adj v (σ r)) ∧
      (∀ r₁ r₂ : Fin n, r₁.val < s → r₂.val < s → r₁ ≤ r₂ →
        G.degree (σ r₁) ≤ G.degree (σ r₂)) ∧
      (∀ r₁ r₂ : Fin n, s ≤ r₁.val → s ≤ r₂.val → r₁ ≤ r₂ →
        G.degree (σ r₁) ≤ G.degree (σ r₂)) ∧
      DiskSlice cfg'.disk B b6.val
        ((List.finRange n).map fun r =>
          mkElem W (if G.Adj v (σ r) then 1 else 0) (G.degree (σ r)) (σ r).val 0) ∧
      (∀ a, (∀ x ∈ ([b4, b5, b6, b7] : List (Fin W)),
        a < x.val ∨ x.val + numBlocks B (2 * n + 1) ≤ a) → cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  set S := numBlocks B (2 * n + 1)
  rcases hdisj with ⟨hdp, hpw⟩
  have hpw04 : b0.val + S ≤ b4.val ∨ b4.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b4 (by simp)
  have hpw05 : b0.val + S ≤ b5.val ∨ b5.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b5 (by simp)
  have hpw45 : b4.val + S ≤ b5.val ∨ b5.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b5 (by simp)
  have hpw56 : b5.val + S ≤ b6.val ∨ b6.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 b6 (by simp)
  have hpw57 : b5.val + S ≤ b7.val ∨ b7.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 b7 (by simp)
  have hpw67 : b6.val + S ≤ b7.val ∨ b7.val + S ≤ b6.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).1 b7 (by simp)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2n : numBlocks B (n + n) ≤ S := numBlocks_mono (by omega)
  -- Step 1: ptrDiffStep (ptrBase -> b4) via emComputeDegrees_run
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hdsD₁, hout₁⟩ :=
    emComputeDegrees_run hB (by omega) G (by omega) (by omega)
      (ptrBase := ptrBase) (outBase := b4)
      (by have h := hdp b4 (by simp); rcases h with h | h <;> [left; right] <;> omega)
      hwf hptr
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have htag₁ : DiskSlice cfg₁.disk B b0.val (tagArray W G v) :=
    htag.frame_unchanged fun r hr => hout₁ _ (by
      rw [tagArray_length] at hr
      rcases hpw04 with h | h <;> [left; right] <;> omega)
  -- Step 2: zipSideDegStep (b0, b4 -> b5)
  have hzip_eq := runTwoStream_zipSideDeg_spec (W := W) (by omega) G v
  obtain ⟨cfg₂, hrun₂, hdsZ₂, hout₂⟩ := emTwoStream_run hB (by omega) (zipSideDegStep (W := W))
    (baseL := b0) (baseR := b4) (outBase := b5) (xs := tagArray W G v) (ys := degArray W G)
    (by rw [tagArray_length, degArray_length]; omega)
    (by rw [tagArray_length, degArray_length]; rcases hpw05 with h | h <;> [right; left] <;> omega)
    (by rw [tagArray_length, degArray_length]; rcases hpw45 with h | h <;> [right; left] <;> omega)
    () cfg₁ hwf₁ htag₁ hdsD₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  rw [hzip_eq] at hdsZ₂ hout₂
  -- Step 3: emSort leF0F1 (b5 -> b6, scratch b7)
  obtain ⟨ys, cfg₃, io₃, hrun₃, hio₃, hperm, hpwY, hdsY₃, hout₃⟩ :=
    emSort_run hB hF (leF0F1 (W := W)) leF0F1_trans leF0F1_total
      (inBase := b5) (scratchBase := b7) (outBase := b6) (xs := sideDegArray W G v)
      (by rw [sideDegArray_length]; omega)
      (by rw [sideDegArray_length]; rcases hpw56 with h | h <;> [right; left] <;> omega)
      (by rw [sideDegArray_length]; rcases hpw57 with h | h <;> [right; left] <;> omega)
      (by rw [sideDegArray_length]; rcases hpw67 with h | h <;> [left; right] <;> omega)
      hwf₂ hdsZ₂
  obtain ⟨σ, hσ⟩ := equiv_of_perm_sideDegArray (by omega) G v hperm
  have hys_len : ys.length = n := hperm.length_eq.trans (sideDegArray_length W G v)
  have hys_eq : ys = (List.finRange n).map fun r =>
      mkElem W (if G.Adj v (σ r) then 1 else 0) (G.degree (σ r)) (σ r).val 0 := by
    apply List.ext_getElem (by simp [hys_len])
    intro i hi _
    have hin : i < n := by omega
    rw [List.getElem_map]
    have hfr : (List.finRange n)[i]'(by simp [hin]) = ⟨i, hin⟩ := by simp
    rw [hfr]; exact hσ ⟨i, hin⟩
  rw [hys_eq] at hdsY₃ hpwY
  obtain ⟨hside_iff, hdeg_lo, hdeg_hi⟩ := sideDegOrder_props (by omega) G v σ hpwY
  have hfn_nb : ∀ len (hle : len ≤ n + 1), finOfNat W (numBlocks B len) =
      ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  have hrun₂' := hrun₂
  simp only [tagArray_length, degArray_length, hzip_eq, sideDegArray_length] at hrun₂'
  have hrun₃' := hrun₃; simp only [sideDegArray_length] at hrun₃'
  have hio_tot : io₁ + ((numBlocks B n + numBlocks B n + numBlocks B n) + io₃) ≤
      11 * sortIO M B (n + 1) := by
    rw [sideDegArray_length] at hio₃
    have h1 : sortIO M B n ≤ sortIO M B (n + 1) := sortIO_mono (by omega)
    have h2 := scanIO_le_sortIO M B (n + 1)
    have h3 := (numBlocks_le_scanIO B (n + 1)).trans h2
    have h4 : numBlocks B n ≤ sortIO M B (n + 1) :=
      (numBlocks_mono (B := B) (by omega : n ≤ n + 1)).trans h3
    omega
  let inp : SideOrdIn W := ((ptrBase, ⟨n, by omega⟩), (b0, b4, b5, b6, b7, b8))
  refine ⟨σ, cfg₃, io₁ + ((numBlocks B n + numBlocks B n + numBlocks B n) + io₃),
    ?_, hio_tot, hside_iff, hdeg_lo, hdeg_hi, hdsY₃, fun a ha => ?_⟩
  · dsimp only [emSideDegOrderPre]
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := inp) ?_ ?_
    · rw [← Nat.zero_add io₁]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [inp, hfn_nb (n + 1) le_rfl]
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf (EMProg.run_first _ hrun₁) (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := inp) ?_ ?_
      · rw [← Nat.zero_add (numBlocks B n + numBlocks B n + numBlocks B n)]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp, hfn_nb n (Nat.le_succ n)]
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂') (EMProg.run_pure _ _ cfg₂)
      · rw [← Nat.zero_add io₃]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        simp only [inp, hfn_nb n (Nat.le_succ n)]
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃') (EMProg.run_pure _ _ cfg₃)
  · have h4 := ha b4 (by simp); have h5 := ha b5 (by simp)
    have h6 := ha b6 (by simp); have h7 := ha b7 (by simp)
    rw [hout₃ a (by rw [sideDegArray_length]; rcases h6 with h | h <;> [left; right] <;> omega)
        (by rw [sideDegArray_length]; rcases h7 with h | h <;> [left; right] <;> omega),
      hout₂ a (by rw [sideDegArray_length]; rcases h5 with h | h <;> [left; right] <;> omega),
      hout₁ a (by rcases h4 with h | h <;> [left; right] <;> omega)]

private theorem emSideDegOrderPost_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (σ : Fin n ≃ Fin n)
    (hnmW : 2 * n + 2 * G.edgeFinset.card + 2 < W)
    {ptrBase b0 b4 b5 b6 b7 b8 : Fin W}
    (hpw : ([b0, b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun x y =>
      x.val + numBlocks B (2 * n + 1) ≤ y.val ∨ y.val + numBlocks B (2 * n + 1) ≤ x.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hdsY : DiskSlice cfg.disk B b6.val
      ((List.finRange n).map fun r =>
        mkElem W (if G.Adj v (σ r) then 1 else 0) (G.degree (σ r)) (σ r).val 0)) :
    let inp : SideOrdIn W := ((ptrBase, ⟨n, by omega⟩), (b0, b4, b5, b6, b7, b8))
    ∃ (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emSideDegOrderPost (W := W) (M := M) (B := B) hF).Run inp cfg () cfg' io ∧
      io ≤ 10 * sortIO M B (n + 1) ∧
      DiskSlice cfg'.disk B b0.val
        ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) ∧
      DiskSlice cfg'.disk B b7.val (rankArray W σ) ∧
      (∀ a, (∀ x ∈ ([b0, b5, b7, b8] : List (Fin W)),
        a < x.val ∨ x.val + numBlocks B (2 * n + 1) ≤ a) → cfg'.disk a = cfg.disk a) := by
  set S := numBlocks B (2 * n + 1)
  have hpw05 : b0.val + S ≤ b5.val ∨ b5.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b5 (by simp)
  have hpw06 : b0.val + S ≤ b6.val ∨ b6.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b6 (by simp)
  have hpw07 : b0.val + S ≤ b7.val ∨ b7.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b7 (by simp)
  have hpw08 : b0.val + S ≤ b8.val ∨ b8.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b8 (by simp)
  have hpw57 : b5.val + S ≤ b7.val ∨ b7.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 b7 (by simp)
  have hpw58 : b5.val + S ≤ b8.val ∨ b8.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 b8 (by simp)
  have hpw78 : b7.val + S ≤ b8.val ∨ b8.val + S ≤ b7.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).2).1 b8 (by simp)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  set ys := (List.finRange n).map fun r =>
    mkElem W (if G.Adj v (σ r) then 1 else 0) (G.degree (σ r)) (σ r).val 0
  set ordArr := (List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0
  have hlenY : ys.length = n := by simp [ys]
  have hlenO : ordArr.length = n := by simp [ordArr]
  -- Step 4: sideDegToOrdStep (b6 -> b0)
  have hord_eq : (stepBlock (sideDegToOrdStep (W := W)) () ys).2 = ordArr :=
    stepBlock_sideDegToOrd (by omega) G v σ
  obtain ⟨cfg₁, hrun₁, hdsO₁, hout₁⟩ := emScanMap_run hB (by omega) (sideDegToOrdStep (W := W))
    (inBase := b6) (outBase := b0) (xs := ys) (by omega)
    (by rw [hlenY]; rcases hpw06 with h | h <;> [left; right] <;> omega) () cfg hwf hdsY
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  rw [hord_eq] at hdsO₁ hout₁
  -- Step 5: attachRankStep (b0 -> b5)
  obtain ⟨cfg₂, hrun₂, hdsT₂, hout₂⟩ := emScanMap_run hB (by omega) (attachRankStep (W := W))
    (inBase := b0) (outBase := b5) (xs := ordArr) (by omega)
    (by rw [hlenO]; rcases hpw05 with h | h <;> [right; left] <;> omega)
    ⟨0, NeZero.pos W⟩ cfg₁ hwf₁ hdsO₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have htmp_eq : (stepBlock (attachRankStep (W := W)) ⟨0, NeZero.pos W⟩ ordArr).2 =
      (List.finRange n).map fun r => mkElem W (σ r).val r.val 0 0 := by
    rw [stepBlock_attachRank_local ordArr 0 (by omega)]
    apply List.ext_getElem (by simp [ordArr])
    intro i hi _
    have hin : i < n := by
      simp only [ordArr, List.length_map, List.length_finRange] at hi; exact hi
    simp only [ordArr, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Nat.zero_add,
      mkElem_f1, finOfNat_val (by omega : (σ ⟨i, hin⟩).val < W)]
  set tmpArr := (List.finRange n).map fun r => mkElem W (σ r).val r.val 0 0
  have hlenT : tmpArr.length = n := by simp [tmpArr]
  rw [htmp_eq] at hdsT₂ hout₂
  -- Step 6: emSort leF0 (b5 -> b7, scratch b8)
  obtain ⟨ysR, cfg₃, io₃, hrun₃, hio₃, hpermR, hpwR, hdsR₃, hout₃⟩ :=
    emSort_run hB hF (leF0 (W := W)) leF0_trans leF0_total
      (inBase := b5) (scratchBase := b8) (outBase := b7) (xs := tmpArr) (by omega)
      (by rw [hlenT]; rcases hpw57 with h | h <;> [right; left] <;> omega)
      (by rw [hlenT]; rcases hpw58 with h | h <;> [right; left] <;> omega)
      (by rw [hlenT]; rcases hpw78 with h | h <;> [left; right] <;> omega)
      hwf₂ hdsT₂
  -- Identify ysR = rankArray W σ
  have hperm_rank : ysR.Perm (rankArray W σ) := by
    refine hpermR.trans ?_
    rw [rankArray_eq_map]
    have hpf : ((List.finRange n).map σ).Perm (List.finRange n) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
        (List.nodup_finRange n)]
      intro u; simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm u, σ.apply_symm_apply u⟩
    have h1 := hpf.map (fun u : Fin n => mkElem W u.val (σ.symm u).val 0 0)
    rw [List.map_map] at h1
    have h2 : tmpArr = (List.finRange n).map
        ((fun u : Fin n => mkElem W u.val (σ.symm u).val 0 0) ∘ σ) := by
      apply List.map_congr_left; intro r _; simp
    rw [h2]; exact h1
  have hpw_tgt : (rankArray W σ).Pairwise (fun a b => leF0 a b = true) := by
    rw [rankArray_eq_map]; rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange n).imp fun {a b} hab => by
      simp only [leF0_eq_true, mkElem_eq_mk,
        finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)]
      exact Nat.le_of_lt hab
  have hysR_eq : ysR = rankArray W σ := by
    apply eq_of_perm_pairwise hperm_rank hpwR hpw_tgt
    intro a ha b hb h1 h2
    have ha' := hperm_rank.subset ha; have hb' := hperm_rank.subset hb
    simp only [rankArray_eq_map, List.mem_map, List.mem_finRange, true_and] at ha' hb'
    obtain ⟨va, rfl⟩ := ha'; obtain ⟨vb, rfl⟩ := hb'
    simp only [leF0_eq_true, mkElem_eq_mk,
      finOfNat_val (by omega : va.val < W),
      finOfNat_val (by omega : vb.val < W)] at h1 h2
    have : va = vb := Fin.ext (by omega); subst this; rfl
  rw [hysR_eq] at hdsR₃
  have hdsO₃ : DiskSlice cfg₃.disk B b0.val ordArr :=
    hdsO₁.frame_unchanged fun r hr => by
      rw [hlenO] at hr
      rw [hout₃ (b0.val + r)
            (by rw [hlenT]; rcases hpw07 with h | h <;> [left; right] <;> omega)
            (by rw [hlenT]; rcases hpw08 with h | h <;> [left; right] <;> omega),
        hout₂ (b0.val + r)
            (by rw [hlenT]; rcases hpw05 with h | h <;> [left; right] <;> omega)]
  have hfn_nb : finOfNat W (numBlocks B n) =
      ⟨numBlocks B n, by have := numBlocks_le_self (B := B) (N := n) hB; omega⟩ := by
    ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := n) hB; omega)
  have hrun₁' := hrun₁; simp only [hlenY, hord_eq, hlenO] at hrun₁'
  have hrun₂' := hrun₂; simp only [hlenO, htmp_eq, hlenT] at hrun₂'
  have hrun₃' := hrun₃; simp only [hlenT] at hrun₃'
  have hio_tot : (numBlocks B n + numBlocks B n) + ((numBlocks B n + numBlocks B n) + io₃) ≤
      10 * sortIO M B (n + 1) := by
    rw [hlenT] at hio₃
    have h1 : sortIO M B n ≤ sortIO M B (n + 1) := sortIO_mono (by omega)
    have h2 : numBlocks B n ≤ sortIO M B (n + 1) :=
      ((numBlocks_mono (B := B) (by omega : n ≤ n + 1)).trans (numBlocks_le_scanIO B (n + 1))).trans
        (scanIO_le_sortIO M B (n + 1))
    omega
  let inp : SideOrdIn W := ((ptrBase, ⟨n, by omega⟩), (b0, b4, b5, b6, b7, b8))
  refine ⟨cfg₃, (numBlocks B n + numBlocks B n) + ((numBlocks B n + numBlocks B n) + io₃),
    ?_, hio_tot, hdsO₃, hdsR₃, fun a ha => ?_⟩
  · dsimp only [emSideDegOrderPost]
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := inp) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B n + numBlocks B n)]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [inp, hfn_nb]
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf (EMProg.run_first _ hrun₁') (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := inp) ?_ ?_
      · rw [← Nat.zero_add (numBlocks B n + numBlocks B n)]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp, hfn_nb]
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂') (EMProg.run_pure _ _ cfg₂)
      · rw [← Nat.zero_add io₃]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        simp only [inp, hfn_nb]
        exact hrun₃'
  · have h0 := ha b0 (by simp); have h5 := ha b5 (by simp)
    have h7 := ha b7 (by simp); have h8 := ha b8 (by simp)
    rw [hout₃ a (by rw [hlenT]; rcases h7 with h | h <;> [left; right] <;> omega)
        (by rw [hlenT]; rcases h8 with h | h <;> [left; right] <;> omega),
      hout₂ a (by rw [hlenT]; rcases h5 with h | h <;> [left; right] <;> omega),
      hout₁ a (by rw [hlenO]; rcases h0 with h | h <;> [left; right] <;> omega)]

theorem emSideDegOrder_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (hnmW : 2 * n + 2 * G.edgeFinset.card + 2 < W)
    {ptrBase b0 b4 b5 b6 b7 b8 : Fin W}
    (hdisj :
      let S := numBlocks B (2 * n + 1)
      (∀ x ∈ ([b0, b4, b5, b6, b7, b8] : List (Fin W)),
        x.val + S ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ x.val) ∧
      ([b0, b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun x y =>
        x.val + S ≤ y.val ∨ y.val + S ≤ x.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hptr : DiskSlice cfg.disk B ptrBase.val (ptrArray W G))
    (htag : DiskSlice cfg.disk B b0.val (tagArray W G v)) :
    let s := n - G.degree v
    ∃ (σ : Fin n ≃ Fin n) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emSideDegOrder (W := W) (M := M) (B := B) hF).Run
        ((ptrBase, ⟨n, by omega⟩), (b0, b4, b5, b6, b7, b8)) cfg () cfg' io ∧
      io ≤ 21 * sortIO M B (n + 1) ∧
      (∀ r : Fin n, r.val < s ↔ ¬ G.Adj v (σ r)) ∧
      (∀ r₁ r₂ : Fin n, r₁.val < s → r₂.val < s → r₁ ≤ r₂ →
        G.degree (σ r₁) ≤ G.degree (σ r₂)) ∧
      (∀ r₁ r₂ : Fin n, s ≤ r₁.val → s ≤ r₂.val → r₁ ≤ r₂ →
        G.degree (σ r₁) ≤ G.degree (σ r₂)) ∧
      DiskSlice cfg'.disk B b0.val
        ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) ∧
      DiskSlice cfg'.disk B b7.val (rankArray W σ) ∧
      (∀ a, (∀ x ∈ ([b0, b4, b5, b6, b7, b8] : List (Fin W)),
        a < x.val ∨ x.val + numBlocks B (2 * n + 1) ≤ a) → cfg'.disk a = cfg.disk a) := by
  obtain ⟨σ, cfg₁, io₁, hrun₁, hio₁, hside, hlo, hhi, hdsY₁, hout₁⟩ :=
    emSideDegOrderPre_run hB hF G v hnmW hdisj hwf hptr htag
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdsO₂, hdsR₂, hout₂⟩ :=
    emSideDegOrderPost_run hB hF G v σ hnmW hdisj.2 hwf₁ hdsY₁
  refine ⟨σ, cfg₂, io₁ + io₂, EMProg.run_comp hwf hrun₁ hrun₂, by omega, hside, hlo, hhi,
    hdsO₂, hdsR₂, fun a ha => ?_⟩
  rw [hout₂ a (fun x hx => ha x (by simp at hx ⊢; tauto)),
    hout₁ a (fun x hx => ha x (by simp at hx ⊢; tauto))]

/-! ### Step E: `O(scan(n))`-I/O induced `2K_2` extractor for non-chain bipartite graphs -/

/-- Packed input tuple for the `O(scan(n))` induced-`2K_2` extractor `emChain2K2`. -/
abbrev Chain2K2In (W : ℕ) :=
  (Fin W × Fin W × Fin W) × (Fin W × Fin W) × (Fin W × Fin W × Fin W)

/-- Given a nestedness violation `(i, w)` in `H = G.comap σ`, extracts `w' ∈ N_H(i + 1) \ N_H(i)`
and decodes `(i, w, i + 1, w')` to original vertex IDs forming an induced `2K_2` in `G`. -/
def emChain2K2 {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (Chain2K2In W) (ChainCert W) :=
  let ex := emExtractNbrs (W := W) (M := M) (B := B) (by omega)
  let tsDiff := emTwoStream (W := W) (M := M) (B := B) hF (dynFindDiffSkipStep (W := W))
  let dec4 := emDecode4 (W := W) (M := M) (B := B) (by omega)
  let s1 : EMProg W M B (Chain2K2In W) (Chain2K2In W × Fin W × Fin W) :=
    (EMProg.pure fun inp =>
        let ((_, b2, b3), (i, _), (b4, _, _)) := inp
        let i1 := finOfNat W (i.val + 1)
        ((inp, i1), (b2, b3, i1, b4))).comp
      ((ex.first (Chain2K2In W × Fin W)).comp
        (EMProg.pure fun ((inp, i1), dI1) => (inp, i1, dI1)))
  let s2 : EMProg W M B (Chain2K2In W × Fin W × Fin W)
      ((Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W) × Fin W) :=
    (EMProg.pure fun (inp, i1, dI1) =>
        let ((b0, b2, b3), (i, w), (b4, b5, b6)) := inp
        (((b0, i, w, i1), (b4, b5, b6, dI1)), (b2, b3, i, b5))).comp
      ((ex.first _).comp (EMProg.pure fun ((p1, p2), dI) => (p1, p2, dI)))
  let s3 : EMProg W M B
      ((Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W) × Fin W)
      (Fin W × Fin W × Fin W × Fin W × Fin W) :=
    (EMProg.pure fun ((b0, i, w, i1), (b4, b5, b6, dI1), dI) =>
        ((b0, i, w, i1), (b4, finOfNat W (numBlocks B dI1.val),
          b5, finOfNat W (numBlocks B dI.val), b6,
          ((none : Option (Fin W)), (none : Option (Fin W)))))).comp
      ((tsDiff.first (Fin W × Fin W × Fin W × Fin W)).comp
        (EMProg.pure fun ((b0, i, w, i1), ((_, optW'), _)) =>
          (b0, i, w, i1, optW'.getD ⟨0, NeZero.pos W⟩)))
  s1.comp (s2.comp (s3.comp (dec4.comp (EMProg.pure fun (a, b, c, d) => ChainCert.no2K2 a b c d))))

theorem emChain2K2_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
    {s : ℕ} (hs : s ≤ n)
    (hbipH : (G.comap σ).IsBipartiteWith {u : Fin n | u.val < s} {u : Fin n | s ≤ u.val})
    (hdeg_lo : ∀ r₁ r₂ : Fin n, r₁.val < s → r₂.val < s → r₁ ≤ r₂ →
      G.degree (σ r₁) ≤ G.degree (σ r₂))
    {i w : Fin n} (hi1_lt : i.val + 1 < s) (hw_ge : s ≤ w.val)
    (hiw : (G.comap σ).Adj i w) (hni1w : ¬ (G.comap σ).Adj ⟨i.val + 1, by omega⟩ w)
    (hnmW : 4 * n + 4 * G.edgeFinset.card + 2 < W)
    {b0 b2 b3 b4 b5 b6 : Fin W}
    (hdisj :
      let S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
      ([b0, b2, b3, b4, b5, b6] : List (Fin W)).Pairwise fun a b =>
        a.val + S ≤ b.val ∨ b.val + S ≤ a.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hord : DiskSlice cfg.disk B b0.val
      ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0))
    (hrep : AdjRowRep W B (G.comap σ) cfg.disk b2.val b3.val) :
    ∃ (cert : ChainCert W) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emChain2K2 (W := W) (M := M) (B := B) hF).Run
        ((b0, b2, b3), (⟨i.val, by omega⟩, ⟨w.val, by omega⟩), (b4, b5, b6)) cfg cert cfg' io ∧
      io ≤ 16 * scanIO B (n + 2 * G.edgeFinset.card + 1) ∧
      cert.IsValidNoCert G ∧
      (∀ a,
        (a < b4.val ∨ b4.val + numBlocks B n ≤ a) →
        (a < b5.val ∨ b5.val + numBlocks B n ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  set S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
  set H := G.comap σ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G σ
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2n : numBlocks B (2 * n) ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hdeg_le : ∀ u : Fin n, H.degree u ≤ n := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by simp)
  have hnb_deg : ∀ u : Fin n, numBlocks B (H.degree u) ≤ numBlocks B n := fun u =>
    numBlocks_mono (hdeg_le u)
  have hpw04 : b0.val + S ≤ b4.val ∨ b4.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hdisj).1 b4 (by simp)
  have hpw05 : b0.val + S ≤ b5.val ∨ b5.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hdisj).1 b5 (by simp)
  have hpw24 : b2.val + S ≤ b4.val ∨ b4.val + S ≤ b2.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).1 b4 (by simp)
  have hpw34 : b3.val + S ≤ b4.val ∨ b4.val + S ≤ b3.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).1 b4 (by simp)
  have hpw35 : b3.val + S ≤ b5.val ∨ b5.val + S ≤ b3.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).1 b5 (by simp)
  have hpw45 : b4.val + S ≤ b5.val ∨ b5.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).1 b5 (by simp)
  have hpw46 : b4.val + S ≤ b6.val ∨ b6.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).1 b6 (by simp)
  have hpw56 : b5.val + S ≤ b6.val ∨ b6.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).2).1 b6 (by simp)
  let i1 : Fin n := ⟨i.val + 1, by omega⟩
  -- Step 1: extract N_H(i1) -> b4
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hdsI1₁, hout₁⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by rw [hmH]; omega)
      (ptrBase := b2) (edgeBase := b3) (outBase := b4) i1
      (by rw [hmH]; rcases hpw34 with h | h <;> [right; left] <;> omega) hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ : AdjRowRep W B H cfg₁.disk b2.val b3.val :=
    ⟨hrep.1.frame_unchanged fun r hr => hout₁ _ (by
        rw [ptrArray_length] at hr; have := (hnb_deg i1).trans hS_n
        rcases hpw24 with h | h <;> [left; right] <;> omega),
      hrep.2.frame_unchanged fun r hr => hout₁ _ (by
        rw [edgeArray_length, hmH] at hr; have := (hnb_deg i1).trans hS_n
        rcases hpw34 with h | h <;> [left; right] <;> omega)⟩
  -- Step 2: extract N_H(i) -> b5
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdsI₂, hout₂⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by rw [hmH]; omega)
      (ptrBase := b2) (edgeBase := b3) (outBase := b5) i
      (by rw [hmH]; rcases hpw35 with h | h <;> [right; left] <;> omega) hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hdsI1₂ : DiskSlice cfg₂.disk B b4.val (adjElemList W H i1) :=
    hdsI1₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [adjElemList_length] at hr; have := (hnb_deg i1).trans hS_n; have := (hnb_deg i).trans hS_n
      rcases hpw45 with h | h <;> [left; right] <;> omega)
  -- Step 3: dynFindDiffSkipStep (b4 \ b5, out b6, 0 writes)
  have hadj_pw : ∀ u : Fin n, (adjElemList W H u).Pairwise fun a b => a.f0.val < b.f0.val := by
    intro u; rw [adjElemList_eq_map]; rw [List.pairwise_map]
    exact (adjList_pairwise_lt H u).imp fun {a b} hab => by
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)]
      exact hab
  have hspecW := runTwoStream_dynFindDiffSkip_spec (none : Option (Fin W))
    (adjElemList W H i1) (adjElemList W H i) (hadj_pw i1) (hadj_pw i)
  obtain ⟨cfg₃, hrun₃, _, hout₃⟩ := emTwoStream_run hB hF (dynFindDiffSkipStep (W := W))
    (baseL := b4) (baseR := b5) (outBase := b6)
    (xs := adjElemList W H i1) (ys := adjElemList W H i)
    (by rw [adjElemList_length, adjElemList_length]; have := hdeg_le i1; have := hdeg_le i; omega)
    (by rw [adjElemList_length, adjElemList_length]
        have := (numBlocks_mono (B := B) (show H.degree i1 + H.degree i ≤ 2 * n by
          have := hdeg_le i1; have := hdeg_le i; omega)).trans hS_2n
        have := (hnb_deg i1).trans hS_n; rcases hpw46 with h | h <;> [right; left] <;> omega)
    (by rw [adjElemList_length, adjElemList_length]
        have := (numBlocks_mono (B := B) (show H.degree i1 + H.degree i ≤ 2 * n by
          have := hdeg_le i1; have := hdeg_le i; omega)).trans hS_2n
        have := (hnb_deg i).trans hS_n; rcases hpw56 with h | h <;> [right; left] <;> omega)
    (none, none) cfg₂ hwf₂ hdsI1₂ hdsI₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have hdisk₃ : cfg₃.disk = cfg₂.disk := by
    funext a; exact hout₃ a (by rw [hspecW.1, List.length_nil, numBlocks_zero]; omega)
  -- Show optW' = some w'F using deg_H(i) ≤ deg_H(i1) and w ∈ N_H(i) \ N_H(i1)
  set optW := (runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
    (adjElemList W H i1) (adjElemList W H i)).1.2
  have hdeg_le_i : H.degree i ≤ H.degree i1 := by
    have hbij : ∀ u : Fin n, (H.neighborFinset u).card = (G.neighborFinset (σ u)).card :=
      fun u => by
      refine Finset.card_bij (fun y _ => σ y) (fun y hy => ?_) (fun _ _ _ _ h => σ.injective h)
        (fun z hz => ⟨σ.symm z, ?_, σ.apply_symm_apply z⟩)
      · simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj] at hy ⊢; exact hy
      · simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
          σ.apply_symm_apply] at hz ⊢; exact hz
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hbij i, hbij i1, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg_lo i i1 (by omega) (by simp [i1]; omega) (Fin.le_def.mpr (by simp [i1]))
  have hoptW_ne : optW ≠ none := by
    intro hnone
    have hsub : H.neighborFinset i1 ⊆ (H.neighborFinset i).erase w := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨e, he, hfe⟩ := hspecW.2.2.2 hnone _
        ((mem_adjElemList_elem_iff H i1 _).mpr ⟨u, hu, rfl⟩) (by simp)
      obtain ⟨u', hiu', rfl⟩ := (mem_adjElemList_elem_iff H i e).mp he
      have huu' : u' = u := Fin.ext (by
        have h := congrArg Fin.val hfe
        simpa only [mkElem_eq_mk,
          finOfNat_val (by omega : u'.val < W),
          finOfNat_val (by omega : u.val < W)] using h)
      refine Finset.mem_erase.mpr ⟨fun h => hni1w (h ▸ hu), ?_⟩
      rw [SimpleGraph.mem_neighborFinset]; exact huu' ▸ hiu'
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset H i w).mpr hiw)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
    omega
  cases hoptW : optW with
  | none => exact absurd hoptW hoptW_ne
  | some w'F =>
      obtain ⟨_, ⟨ew, hew, hwf0⟩, hnotI⟩ := hspecW.2.2.1 w'F hoptW
      obtain ⟨w', hi1w', rfl⟩ := (mem_adjElemList_elem_iff H i1 ew).mp hew
      have hw'W : w'.val < W := by have := w'.isLt; omega
      have hw'F_eq : w'F = ⟨w'.val, hw'W⟩ := by
        apply Fin.ext
        have hv : w'F.val = (mkElem W w'.val 0 0 0).f0.val := (congrArg Fin.val hwf0).symm
        rw [hv]; exact finOfNat_val hw'W
      have hniw' : ¬ H.Adj i w' := fun h =>
        hnotI _ ((mem_adjElemList_elem_iff H i _).mpr ⟨w', h, rfl⟩) hwf0
      have hw'_ge : s ≤ w'.val := by
        rcases hbipH.mem_of_adj hi1w' with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · simp only [Set.mem_ofPred_eq, i1] at h; omega
      have hnii1 : ¬ H.Adj i i1 := fun h => by
        rcases hbipH.mem_of_adj h with ⟨_, h2⟩ | ⟨h1, _⟩ <;>
          (simp only [Set.mem_ofPred_eq, i1] at *; omega)
      have hnww' : ¬ H.Adj w w' := fun h => by
        rcases hbipH.mem_of_adj h with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
          (simp only [Set.mem_ofPred_eq] at *; omega)
      -- Step 4: decode (i, w, i1, w') on b0
      have hord₃ : DiskSlice cfg₃.disk B b0.val
          ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) := by
        rw [hdisk₃]
        refine hord.frame_unchanged fun r hr => ?_
        have hlo : ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0).length =
            n := by simp
        rw [hlo] at hr
        rw [hout₂ (b0.val + r)
              (by have := (hnb_deg i).trans hS_n
                  rcases hpw05 with h | h <;> [left; right] <;> omega),
          hout₁ (b0.val + r)
              (by have := (hnb_deg i1).trans hS_n
                  rcases hpw04 with h | h <;> [left; right] <;> omega)]
      obtain ⟨cfg₄, hrun₄, hdisk₄⟩ :=
        emDecode4_run hB (by omega) G σ (by omega) i w i1 w' hwf₃ hord₃
      have hfn_i1 : finOfNat W (i.val + 1) = ⟨i1.val, by omega⟩ := by
        ext; exact finOfNat_val (by omega)
      have hfn_nb : ∀ d (hd : d ≤ n), finOfNat W (numBlocks B d) =
          ⟨numBlocks B d, by have := numBlocks_le_self (B := B) (N := d) hB; omega⟩ :=
        fun d hd => by
          ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := d) hB; omega)
      have hrun₃' := hrun₃
      simp only [adjElemList_length, hspecW.1, List.length_nil, numBlocks_zero, Nat.add_zero]
        at hrun₃'
      have hio_tot : io₁ + (io₂ + ((numBlocks B (H.degree i1) + numBlocks B (H.degree i)) + 4)) ≤
          16 * scanIO B (n + 2 * G.edgeFinset.card + 1) := by
        have hsc1 : 1 ≤ scanIO B (n + 2 * G.edgeFinset.card + 1) := le_max_left _ _
        have h1 := scanIO_mono (B := B) (show H.degree i1 ≤ n + 2 * G.edgeFinset.card + 1 by
          have := hdeg_le i1; omega)
        have h2 := scanIO_mono (B := B) (show H.degree i ≤ n + 2 * G.edgeFinset.card + 1 by
          have := hdeg_le i; omega)
        have h3 := (numBlocks_le_scanIO B (H.degree i1)).trans h1
        have h4 := (numBlocks_le_scanIO B (H.degree i)).trans h2
        omega
      let inp : Chain2K2In W := ((b0, b2, b3), (⟨i.val, by omega⟩, ⟨w.val, by omega⟩), (b4, b5, b6))
      let dI1F : Fin W := ⟨H.degree i1, by have := hdeg_le i1; omega⟩
      let dIF : Fin W := ⟨H.degree i, by have := hdeg_le i; omega⟩
      let mid2 := ((b0, (⟨i.val, by omega⟩ : Fin W), (⟨w.val, by omega⟩ : Fin W),
        (⟨i1.val, by omega⟩ : Fin W)), (b4, b5, b6, dI1F), dIF)
      refine ⟨ChainCert.no2K2 ⟨(σ i).val, by omega⟩ ⟨(σ w).val, by omega⟩
          ⟨(σ i1).val, by omega⟩ ⟨(σ w').val, by omega⟩, cfg₄,
          io₁ + (io₂ + ((numBlocks B (H.degree i1) + numBlocks B (H.degree i)) + 4)),
          ?_, hio_tot, ?_, fun a h4 h5 => ?_⟩
      · dsimp only [emChain2K2]
        refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp, ⟨i1.val, by omega⟩, dI1F)) ?_ ?_
        · rw [← Nat.zero_add io₁]
          refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
          simp only [inp, hfn_i1]
          simpa only [Nat.add_zero, dI1F] using
            EMProg.run_comp hwf (EMProg.run_first _ hrun₁) (EMProg.run_pure _ _ cfg₁)
        · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := mid2) ?_ ?_
          · rw [← Nat.zero_add io₂]
            refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
            simpa only [Nat.add_zero, mid2, inp, dI1F, dIF] using
              EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂) (EMProg.run_pure _ _ cfg₂)
          · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃)
                (c := (b0, ⟨i.val, by omega⟩, ⟨w.val, by omega⟩, ⟨i1.val, by omega⟩,
                  ⟨w'.val, hw'W⟩)) ?_ ?_
            · rw [← Nat.zero_add (numBlocks B (H.degree i1) + numBlocks B (H.degree i))]
              refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
              simp only [mid2, dI1F, dIF, hfn_nb (H.degree i1) (hdeg_le i1),
                hfn_nb (H.degree i) (hdeg_le i)]
              have hw'_get : ((runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
                  (adjElemList W H i1) (adjElemList W H i)).1.2).getD ⟨0, NeZero.pos W⟩ =
                  ⟨w'.val, hw'W⟩ := by
                change optW.getD ⟨0, NeZero.pos W⟩ = ⟨w'.val, hw'W⟩
                rw [hoptW, Option.getD_some]; exact hw'F_eq
              have hpure3 := EMProg.run_pure (W := W) (M := M) (B := B)
                (fun p : (Fin W × Fin W × Fin W × Fin W) ×
                    ((Option (Fin W) × Option (Fin W)) × Fin W) =>
                  (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1.2.getD ⟨0, NeZero.pos W⟩))
                ((b0, ⟨i.val, by omega⟩, ⟨w.val, by omega⟩, ⟨i1.val, by omega⟩),
                  ((runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
                    (adjElemList W H i1) (adjElemList W H i)).1, ⟨0, NeZero.pos W⟩)) cfg₃
              rw [hw'_get] at hpure3
              have hc3 := EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃') hpure3
              rwa [Nat.add_zero] at hc3
            · change EMProg.Run _ _ _ _ _ (4 + 0)
              exact EMProg.run_comp hwf₃ hrun₄ (EMProg.run_pure _ _ cfg₄)
      · refine ⟨(σ i).isLt, (σ w).isLt, (σ i1).isLt, (σ w').isLt, ?_⟩
        simp only [Fin.eta]
        exact ⟨hiw, hi1w', hnii1, hniw', fun h => hni1w h.symm, hnww'⟩
      · rw [hdisk₄, hdisk₃,
          hout₂ a (by have := hnb_deg i; rcases h5 with h | h <;> [left; right] <;> omega),
          hout₁ a (by have := hnb_deg i1; rcases h4 with h | h <;> [left; right] <;> omega)]

end Papers.arxiv_2210_13057
