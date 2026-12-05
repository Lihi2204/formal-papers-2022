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

public import Papers.arxiv_2210_13057.GraphClassesChain
public import Papers.arxiv_2210_13057.SplitCert

/-!
# Section 3.4 (Part 1): Chain Certificates and Maximum-Degree Bipartition Filter

This module provides the certificate type and deterministic `O(sort(n + m))`-I/O maximum-degree
bipartition filter for Section 3.4 of Meyer–Tran–Tsakalidis (`arXiv:2210.13057`):
- `ChainCert W`: `yes s` (with bipartition `(V \ U, U)` and both NNOs written at `certBase` in
  `O(scan(n))` I/Os) or an `O(1)`-size NO-certificate (`no2K2`, `noC3`, or `noC5`).
- `emMaxDegVertex`: `O(scan(n))`-I/O maximum-degree vertex finder from `ptrArray`.
- `emCheckMaxDegBip`: deterministic `O(sort(n + m))`-I/O test deciding whether `(N(v), N(v)ᶜ)` is
  a valid bipartition of `G`, or returning a same-side edge prioritizing `N(v)` over `N(v)ᶜ`.
- `emNonBipChainNoCert`: deterministic `O(scan(n))`-I/O extractor turning any edge in `N(v)ᶜ`
  (when `N(v)` is independent and `v` has maximum degree) into an explicit induced `C_3`, `C_5`,
  or `2K_2`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Bipartite chain certificate type and soundness -/

/-- Certificate returned by `emCertifyChain`: either `yes s` (with the bipartition `(V \ U, U)`
and nested neighborhood orderings of both sides written at `certBase`, where `s = |V \ U|`) or an
`O(1)`-size forbidden induced subgraph (`2K_2`, `C_3`, or `C_5`) on original vertex IDs. -/
inductive ChainCert (W : ℕ) where
  | yes (s : Fin W)
  | no2K2 (a b c d : Fin W)
  | noC3 (a b c : Fin W)
  | noC5 (a b c d e : Fin W)
  deriving DecidableEq

/-- Validity of a NO-certificate for bipartite chain graphs (`2K_2`, `C_3`, or `C_5`). -/
@[expose]
def ChainCert.IsValidNoCert {W n : ℕ} (G : SimpleGraph (Fin n)) : ChainCert W → Prop
  | .yes _ => False
  | .no2K2 a b c d =>
      ∃ (ha : a.val < n) (hb : b.val < n) (hc : c.val < n) (hd : d.val < n),
        let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
        let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩
        G.Adj va vb ∧ G.Adj vc vd ∧
          ¬ G.Adj va vc ∧ ¬ G.Adj va vd ∧ ¬ G.Adj vb vc ∧ ¬ G.Adj vb vd
  | .noC3 a b c =>
      ∃ (ha : a.val < n) (hb : b.val < n) (hc : c.val < n),
        let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
        let vc : Fin n := ⟨c.val, hc⟩
        G.Adj va vb ∧ G.Adj vb vc ∧ G.Adj vc va
  | .noC5 a b c d e =>
      ∃ (ha : a.val < n) (hb : b.val < n) (hc : c.val < n) (hd : d.val < n) (he : e.val < n),
        let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
        let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩; let ve : Fin n := ⟨e.val, he⟩
        G.Adj va vb ∧ G.Adj vb vc ∧ G.Adj vc vd ∧ G.Adj vd ve ∧ G.Adj ve va ∧
          ¬ G.Adj va vc ∧ ¬ G.Adj va vd ∧ ¬ G.Adj vb vd ∧ ¬ G.Adj vb ve ∧ ¬ G.Adj vc ve

theorem ChainCert.IsValidNoCert.not_isBipartiteChainGraph {W n : ℕ}
    {G : SimpleGraph (Fin n)} {c : ChainCert W} (hc : c.IsValidNoCert G) :
    (Nonempty (SimpleGraph.twoK2Graph ↪g G) ∨
      Nonempty (SimpleGraph.cycleGraph 3 ↪g G) ∨
      Nonempty (SimpleGraph.cycleGraph 5 ↪g G)) ∧ ¬ IsBipartiteChainGraph G := by
  have hforb : Nonempty (SimpleGraph.twoK2Graph ↪g G) ∨
      Nonempty (SimpleGraph.cycleGraph 3 ↪g G) ∨
      Nonempty (SimpleGraph.cycleGraph 5 ↪g G) := by
    cases c with
    | yes _ => exact False.elim hc
    | no2K2 a b c d =>
        obtain ⟨ha, hb, hc', hd, h1, h2, h3, h4, h5, h6⟩ := hc
        exact Or.inl ⟨twoK2GraphEmbedding h1 h2 h3 h4 h5 h6⟩
    | noC3 a b c =>
        obtain ⟨ha, hb, hc', h1, h2, h3⟩ := hc
        exact Or.inr (Or.inl ⟨cycleThreeEmbedding h1 h2 h3⟩)
    | noC5 a b c d e =>
        obtain ⟨ha, hb, hc', hd, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hc
        exact Or.inr (Or.inr ⟨cycleFiveEmbedding h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩)
  refine ⟨hforb, fun hch => ?_⟩
  have ⟨h2K2, hC3C5⟩ := isBipartiteChainGraph_iff_forbidden.mp hch
  rcases hforb with h2 | h3 | h5
  · obtain ⟨f⟩ := h2; exact h2K2.false f
  · exact hC3C5.1 h3
  · exact hC3C5.2 h5

instance instBoundedCtrlChainCert (W : ℕ) [NeZero W] : BoundedCtrl W (ChainCert W) where
  numStates := 4
  numRegs := 5
  enc :=
    let z : Fin W := ⟨0, NeZero.pos W⟩
    ⟨fun
      | .yes s => (⟨0, by omega⟩, ![s, z, z, z, z])
      | .no2K2 a b c d => (⟨1, by omega⟩, ![a, b, c, d, z])
      | .noC3 a b c => (⟨2, by omega⟩, ![a, b, c, z, z])
      | .noC5 a b c d e => (⟨3, by omega⟩, ![a, b, c, d, e]), by
      intro x y h
      cases x <;> cases y <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h <;>
        first
        | omega
        | (have h0 := congrFun h.2 0; have h1 := congrFun h.2 1; have h2 := congrFun h.2 2
           have h3 := congrFun h.2 3; have h4 := congrFun h.2 4
           simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
           simp [h0, h1, h2, h3, h4])⟩

/-- Canonical `n`-element YES-certificate array for a bipartite chain graph: the first `s` entries
are `V \ U` in NNO order (tagged `0`) and the remaining `n - s` entries are `U` in NNO order
(tagged `1`). -/
@[expose]
def chainCertArray (W n : ℕ) [NeZero W] (σ : Fin n ≃ Fin n) (s : ℕ) : List (EMElem W) :=
  (List.finRange n).map fun r => mkElem W (σ r).val (if s ≤ r.val then 1 else 0) 0 0

theorem chainCertArray_length (W n : ℕ) [NeZero W] (σ : Fin n ≃ Fin n) (s : ℕ) :
    (chainCertArray W n σ s).length = n := by
  simp [chainCertArray]

theorem chainCertArray_eq_map (W n : ℕ) [NeZero W] (σ : Fin n ≃ Fin n) (s : ℕ) :
    chainCertArray W n σ s =
      (List.finRange n).map fun r =>
        mkElem W (σ r).val (if s ≤ r.val then 1 else 0) 0 0 := rfl

/-! ### Step A: Maximum-degree vertex finder from `ptrArray` (`emMaxDegVertex`) -/

/-- Scan-fold step over `ptrArray W G` tracking `(started, prevPtr, idx, bestV, bestDeg)`. -/
@[expose]
def maxDegStep {W : ℕ} [NeZero W] :
    (Bool × Fin W × Fin W × Fin W × Fin W) → EMElem W →
      (Bool × Fin W × Fin W × Fin W × Fin W)
  | (false, _, _, _, _), e =>
      (true, e.f0, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
  | (true, prev, idx, bestV, bestDeg), e =>
      let d := e.f0.val - prev.val
      let nextIdx := finOfNat W (idx.val + 1)
      if idx.val = 0 ∨ bestDeg.val < d then
        (true, e.f0, nextIdx, idx, finOfNat W d)
      else
        (true, e.f0, nextIdx, bestV, bestDeg)

theorem foldl_maxDeg_spec {W n : ℕ} [NeZero W] (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W) :
    let st := (ptrArray W G).foldl (maxDegStep (W := W))
      (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
    ∃ hv : st.2.2.2.1.val < n,
      st.2.2.2.2.val = G.degree ⟨st.2.2.2.1.val, hv⟩ ∧
      ∀ u : Fin n, G.degree u ≤ G.degree ⟨st.2.2.2.1.val, hv⟩ := by
  have hdeg_le : ∀ v : Fin n, G.degree v ≤ 2 * G.edgeFinset.card := fun v => by
    have h1 := adjOffset_le_twice_edges G (k := v.val + 1) (by omega)
    have h2 := adjOffset_succ G v.isLt
    simp only [Fin.eta] at h2
    omega
  have hgen : ∀ (k : ℕ) (hk : k ≤ n) (bv : Fin n),
      (∀ u : Fin n, u.val < k → G.degree u ≤ G.degree bv) →
      let st := (((List.range (n + 1)).drop (k + 1)).map fun i =>
        mkElem W (adjOffset G i) 0 0 0).foldl (maxDegStep (W := W))
        (true, ⟨adjOffset G k, by have := adjOffset_le_twice_edges G hk; omega⟩,
          ⟨k, by omega⟩, ⟨bv.val, by have := bv.isLt; omega⟩,
          ⟨if k = 0 then 0 else G.degree bv, by split_ifs <;> [omega; (have := hdeg_le bv; omega)]⟩)
      ∃ v : Fin n,
        st.2.2.2.1.val = v.val ∧
        st.2.2.2.2.val = G.degree v ∧
        ∀ u : Fin n, G.degree u ≤ G.degree v := by
    intro k
    generalize hd : n - k = d
    induction d generalizing k with
    | zero =>
        intro hk bv hmax
        have hkn : k = n := by omega
        subst k
        have hdrop : (List.range (n + 1)).drop (n + 1) = [] :=
          List.drop_eq_nil_of_le (by simp)
        dsimp only
        rw [hdrop, List.map_nil, List.foldl_nil]
        exact ⟨bv, rfl, by simp [hn.ne'], fun u => hmax u u.isLt⟩
    | succ d' ih =>
        intro hk bv hmax
        have hkn : k < n := by omega
        have hdrop : (List.range (n + 1)).drop (k + 1) =
            (k + 1) :: (List.range (n + 1)).drop (k + 2) := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]
          simp
        dsimp only
        rw [hdrop, List.map_cons, List.foldl_cons]
        have hoff_le : adjOffset G (k + 1) ≤ 2 * G.edgeFinset.card :=
          adjOffset_le_twice_edges G (by omega)
        have hfn_off : (mkElem W (adjOffset G (k + 1)) 0 0 0).f0 =
            ⟨adjOffset G (k + 1), by omega⟩ := by ext; exact finOfNat_val (by omega)
        have hfn_k1 : finOfNat W (k + 1) = ⟨k + 1, by omega⟩ := by
          ext; exact finOfNat_val (by omega)
        have hdiff : adjOffset G (k + 1) - adjOffset G k = G.degree ⟨k, hkn⟩ := by
          rw [adjOffset_succ G hkn]; omega
        have hfn_deg : finOfNat W (G.degree ⟨k, hkn⟩) =
            ⟨G.degree ⟨k, hkn⟩, by have := hdeg_le ⟨k, hkn⟩; omega⟩ := by
          ext; exact finOfNat_val (by have := hdeg_le ⟨k, hkn⟩; omega)
        simp only [maxDegStep, hfn_off, hfn_k1, hdiff, hfn_deg]
        by_cases hupd : k = 0 ∨ (if k = 0 then 0 else G.degree bv) < G.degree ⟨k, hkn⟩
        · simp only [hupd, ↓reduceIte]
          have hmax' : ∀ u : Fin n, u.val < k + 1 → G.degree u ≤ G.degree ⟨k, hkn⟩ := by
            intro u hu
            by_cases huk : u.val = k
            · have : u = ⟨k, hkn⟩ := Fin.ext huk; rw [this]
            · have hlt : u.val < k := by omega
              have hne0 : k ≠ 0 := by omega
              rcases hupd with rfl | hgt
              · omega
              · simp only [hne0, ↓reduceIte] at hgt
                exact (hmax u hlt).trans hgt.le
          have hrec := ih (k + 1) (by omega) (by omega) ⟨k, hkn⟩ hmax'
          simpa only [Nat.succ_ne_zero, ↓reduceIte] using hrec
        · simp only [hupd, ↓reduceIte]
          push Not at hupd
          have hne0 : k ≠ 0 := hupd.1
          have hle : G.degree ⟨k, hkn⟩ ≤ G.degree bv := by
            have h2 := hupd.2; simp only [hne0, ↓reduceIte] at h2; exact h2
          have hmax' : ∀ u : Fin n, u.val < k + 1 → G.degree u ≤ G.degree bv := by
            intro u hu
            by_cases huk : u.val = k
            · have : u = ⟨k, hkn⟩ := Fin.ext huk; rw [this]; exact hle
            · exact hmax u (by omega)
          have hrec := ih (k + 1) (by omega) (by omega) bv hmax'
          simpa only [hne0, Nat.succ_ne_zero, ↓reduceIte] using hrec
  rw [ptrArray_eq_map]
  have hrange : List.range (n + 1) = 0 :: (List.range (n + 1)).drop 1 := by
    rw [List.range_succ_eq_map]; simp [List.drop_succ_cons]
  have h0 : (mkElem W (adjOffset G 0) 0 0 0).f0 =
      ⟨adjOffset G 0, by rw [adjOffset_zero]; omega⟩ := by
    ext; exact finOfNat_val (by rw [adjOffset_zero]; omega)
  have hgen0 := hgen 0 (by omega) ⟨0, hn⟩ (fun u hu => by omega)
  simp only [↓reduceIte, Nat.zero_add] at hgen0
  have hst_eq : ((List.range (n + 1)).map fun i => mkElem W (adjOffset G i) 0 0 0).foldl
      (maxDegStep (W := W))
      (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) =
      (((List.range (n + 1)).drop 1).map fun i => mkElem W (adjOffset G i) 0 0 0).foldl
      (maxDegStep (W := W))
      (true, ⟨adjOffset G 0, by rw [adjOffset_zero]; omega⟩,
        ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) := by
    conv_lhs => rw [hrange]
    rw [List.map_cons, List.foldl_cons]
    simp only [maxDegStep, h0]
  obtain ⟨v, hv1, hv2, hv3⟩ := hgen0
  set st' := (((List.range (n + 1)).drop 1).map fun i => mkElem W (adjOffset G i) 0 0 0).foldl
      (maxDegStep (W := W))
      (true, ⟨adjOffset G 0, by rw [adjOffset_zero]; omega⟩,
        ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
  dsimp only
  rw [hst_eq]
  have hlt : st'.2.2.2.1.val < n := by rw [hv1]; exact v.isLt
  have hfv : (⟨st'.2.2.2.1.val, hlt⟩ : Fin n) = v := Fin.ext hv1
  refine ⟨hlt, ?_, ?_⟩
  · rw [hfv]; exact hv2
  · rw [hfv]; exact hv3

/-- First-order EM program finding a maximum-degree vertex of `G` from `ptrArray` at `ptrBase` in
`numBlocks B (n + 1)` I/Os. Input: `(ptrBase, n)`. Output: `Fin W`. -/
@[expose]
def emMaxDegVertex {W M B : ℕ} [NeZero W] (hF : 0 < M / B) :
    EMProg W M B (Fin W × Fin W) (Fin W) :=
  let fld := emScanFold (W := W) (M := M) (B := B) hF (maxDegStep (W := W))
  let z : Fin W := ⟨0, NeZero.pos W⟩
  (EMProg.pure fun (pB, n) =>
      (pB, finOfNat W (numBlocks B (n.val + 1)), (false, z, z, z, z))).comp
    (fld.comp (EMProg.pure fun (_, _, _, bv, _) => bv))

theorem emMaxDegVertex_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 0 < M / B)
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W) {ptrBase : Fin W}
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hptr : DiskSlice cfg.disk B ptrBase.val (ptrArray W G)) :
    ∃ (v : Fin n) (cfg' : EMConfig W (M / B)),
      (emMaxDegVertex (W := W) (M := M) (B := B) hF).Run
        (ptrBase, ⟨n, by omega⟩) cfg ⟨v.val, by omega⟩ cfg' (numBlocks B (n + 1)) ∧
      (∀ u : Fin n, G.degree u ≤ G.degree v) ∧
      cfg'.disk = cfg.disk := by
  have hnbW : numBlocks B (n + 1) < W := by
    have := numBlocks_le_self (B := B) (N := n + 1) hB; omega
  obtain ⟨fr₁, hrun₁⟩ := emScanFold_run hB hF (maxDegStep (W := W))
    (base := ptrBase) (xs := ptrArray W G) (by rw [ptrArray_length]; exact hnbW)
    (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
    cfg hwf hptr
  obtain ⟨hv, _, hmax⟩ := foldl_maxDeg_spec (W := W) hn G hnmW
  set st := (ptrArray W G).foldl (maxDegStep (W := W))
    (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
  refine ⟨⟨st.2.2.2.1.val, hv⟩, ⟨fr₁, cfg.disk⟩, ?_, hmax, rfl⟩
  dsimp only [emMaxDegVertex]
  rw [← Nat.zero_add (numBlocks B (n + 1))]
  refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
  have hfn : finOfNat W (numBlocks B (n + 1)) = ⟨numBlocks B (n + 1), hnbW⟩ := by
    ext; exact finOfNat_val hnbW
  simp only [hfn]
  have hrun₁' : (emScanFold (W := W) (M := M) (B := B) hF (maxDegStep (W := W))).Run
      (ptrBase, ⟨numBlocks B (n + 1), hnbW⟩,
        (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))
      cfg st ⟨fr₁, cfg.disk⟩ (numBlocks B (n + 1)) := by
    simpa only [ptrArray_length] using hrun₁
  change EMProg.Run _ _ _ _ _ (numBlocks B (n + 1) + 0)
  exact EMProg.run_comp hwf hrun₁' (by
    simpa only [Fin.eta] using EMProg.run_pure (W := W) (M := M) (B := B)
      (fun s : Bool × Fin W × Fin W × Fin W × Fin W => s.2.2.2.1) st ⟨fr₁, cfg.disk⟩)

/-! ### Step B: Tagging vertices and checking `(N(v), N(v)ᶜ)` bipartiteness -/

/-- Canonical vertex-side tag array `[(u, [G.Adj v u], 0, 0) | u ∈ Fin n]`. -/
@[expose]
def tagArray (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : List (EMElem W) :=
  (List.finRange n).map fun u => mkElem W u.val (if G.Adj v u then 1 else 0) 0 0

theorem tagArray_length (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) : (tagArray W G v).length = n := by
  simp [tagArray]

/-- Two-stream step tagging `[0..n-1]` against sorted `N(v)` while counting `s = |N(v)ᶜ|`. -/
@[expose]
def tagNbrStep {W : ℕ} [NeZero W] :
    Fin W → Option (EMElem W) → Option (EMElem W) → Fin W × Bool × Bool × Option (EMElem W)
  | cnt0, some x, some y =>
      if x.f0.val < y.f0.val then
        (finOfNat W (cnt0.val + 1), true, false, some (mkElem W x.f0.val 0 0 0))
      else if x.f0.val = y.f0.val then
        (cnt0, true, true, some (mkElem W x.f0.val 1 0 0))
      else
        (cnt0, false, true, none)
  | cnt0, some x, none =>
      (finOfNat W (cnt0.val + 1), true, false, some (mkElem W x.f0.val 0 0 0))
  | cnt0, none, some _ => (cnt0, false, true, none)
  | cnt0, none, none => (cnt0, false, false, none)

theorem runTwoStream_tagNbr_spec {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    let res := runTwoStream (tagNbrStep (W := W)) ⟨0, NeZero.pos W⟩
      ((List.range n).map fun r => mkElem W r 0 0 0) (adjElemList W G v)
    res.1.val = n - G.degree v ∧ res.2 = tagArray W G v := by
  have hgen : ∀ (us : List (Fin n)) (ys : List (EMElem W)) (c : ℕ) (hc : c + us.length ≤ n),
      us.Pairwise (· < ·) →
      ys.Pairwise (fun a b => a.f0.val < b.f0.val) →
      (∀ u ∈ us, G.Adj v u ↔ ∃ y ∈ ys, y.f0.val = u.val) →
      let r := runTwoStream (tagNbrStep (W := W)) ⟨c, by omega⟩
        (us.map fun u => mkElem W u.val 0 0 0) ys
      r.1.val = c + (us.filter fun u => !decide (G.Adj v u)).length ∧
      r.2 = us.map fun u => mkElem W u.val (if G.Adj v u then 1 else 0) 0 0 := by
    intro us ys
    generalize hd : us.length + ys.length = d
    induction d using Nat.strongRecOn generalizing us ys with
    | ind d ih =>
        intro c hc hus hys hcov
        dsimp only
        cases us with
        | nil =>
            have hdrain : ∀ l : List (EMElem W),
                runTwoStream (tagNbrStep (W := W)) ⟨c, by omega⟩ [] l = (⟨c, by omega⟩, []) := by
              intro l; induction l with
              | nil => simp [runTwoStream_nil_nil]
              | cons _ tl ihl => simp [runTwoStream_nil_cons, tagNbrStep, ihl]
            simp [hdrain]
        | cons u ut =>
            rw [List.pairwise_cons] at hus
            have huW : u.val < W := by omega
            have hfn_c : finOfNat W (c + 1) = ⟨c + 1, by omega⟩ := by
              ext; exact finOfNat_val (by omega)
            have huf0 : (mkElem W u.val 0 0 0).f0.val = u.val := finOfNat_val huW
            cases ys with
            | nil =>
                rw [List.map_cons, runTwoStream_cons_nil]
                dsimp only [tagNbrStep]
                rw [huf0, hfn_c]
                have hnu : ¬ G.Adj v u := fun h => by
                  obtain ⟨y, hy, _⟩ := (hcov u List.mem_cons_self).mp h; simp at hy
                have hrec := ih ut.length (by simp at hd; omega) ut [] rfl (c + 1)
                  (by simp at hc; omega) hus.2 List.Pairwise.nil
                  (fun w hw => hcov w (List.mem_cons_of_mem u hw))
                dsimp only at hrec
                refine ⟨by rw [hrec.1]; simp [hnu]; omega, by rw [hrec.2]; simp [hnu]⟩
            | cons y yt =>
                rw [List.pairwise_cons] at hys
                rw [List.map_cons, runTwoStream_cons_cons]
                dsimp only [tagNbrStep]
                rw [huf0]
                by_cases hlt : u.val < y.f0.val
                · simp only [hlt, ↓reduceIte, Bool.true_or, Bool.false_eq_true, hfn_c]
                  have hnu : ¬ G.Adj v u := fun h => by
                    obtain ⟨z, hz, hzu⟩ := (hcov u List.mem_cons_self).mp h
                    rcases List.mem_cons.mp hz with rfl | hzt
                    · omega
                    · have := hys.1 z hzt; omega
                  have hrec := ih (ut.length + (y :: yt).length) (by simp at hd ⊢; omega)
                    ut (y :: yt) rfl (c + 1) (by simp at hc; omega) hus.2
                    (List.pairwise_cons.mpr hys) (fun w hw => hcov w (List.mem_cons_of_mem u hw))
                  dsimp only at hrec
                  refine ⟨by rw [hrec.1]; simp [hnu]; omega, by rw [hrec.2]; simp [hnu]⟩
                · by_cases heq : u.val = y.f0.val
                  · simp only [heq, lt_irrefl, ↓reduceIte, Bool.true_or]
                    have hadj : G.Adj v u :=
                      (hcov u List.mem_cons_self).mpr ⟨y, List.mem_cons_self, heq.symm⟩
                    have hrec := ih (ut.length + yt.length) (by simp at hd ⊢; omega) ut yt rfl c
                      (by simp at hc; omega) hus.2 hys.2 (fun w hw => by
                        rw [hcov w (List.mem_cons_of_mem u hw)]
                        constructor
                        · rintro ⟨z, hz, hzw⟩
                          rcases List.mem_cons.mp hz with rfl | hzt
                          · have : u.val < w.val := hus.1 w hw; omega
                          · exact ⟨z, hzt, hzw⟩
                        · rintro ⟨z, hzt, hzw⟩
                          exact ⟨z, List.mem_cons_of_mem y hzt, hzw⟩)
                    dsimp only at hrec
                    refine ⟨by rw [hrec.1]; simp [hadj], by rw [hrec.2]; simp [hadj, heq]⟩
                  · simp only [hlt, heq, ↓reduceIte, Bool.or_false, Bool.not_true,
                      Bool.false_eq_true]
                    have hrec := ih ((u :: ut).length + yt.length) (by simp at hd ⊢; omega)
                      (u :: ut) yt rfl c hc (List.pairwise_cons.mpr hus) hys.2 (fun w hw => by
                        rw [hcov w hw]
                        constructor
                        · rintro ⟨z, hz, hzw⟩
                          rcases List.mem_cons.mp hz with rfl | hzt
                          · rcases List.mem_cons.mp hw with rfl | hwt
                            · omega
                            · have : u.val < w.val := hus.1 w hwt; omega
                          · exact ⟨z, hzt, hzw⟩
                        · rintro ⟨z, hzt, hzw⟩
                          exact ⟨z, List.mem_cons_of_mem y hzt, hzw⟩)
                    simpa only [List.map_cons] using hrec
  have hr_eq : ((List.range n).map fun r => mkElem W r 0 0 0) =
      (List.finRange n).map fun u => mkElem W u.val 0 0 0 := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [hr_eq]
  have hadj_pw : (adjElemList W G v).Pairwise fun a b => a.f0.val < b.f0.val := by
    rw [adjElemList_eq_map]
    rw [List.pairwise_map]
    exact (adjList_pairwise_lt G v).imp fun {a b} hab => by
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)]
      exact hab
  have h0 := hgen (List.finRange n) (adjElemList W G v) 0 (by simp) (List.pairwise_lt_finRange n)
    hadj_pw (fun u _ => by
      constructor
      · intro hvu
        refine ⟨mkElem W u.val 0 0 0, (mem_adjElemList_elem_iff G v _).mpr ⟨u, hvu, rfl⟩,
          finOfNat_val (by omega)⟩
      · rintro ⟨y, hy, hyu⟩
        obtain ⟨w, hvw, rfl⟩ := (mem_adjElemList_elem_iff G v y).mp hy
        rw [mkElem_f0, finOfNat_val (by omega)] at hyu
        exact (Fin.ext hyu : w = u) ▸ hvw)
  dsimp only at h0 ⊢
  refine ⟨?_, h0.2⟩
  rw [h0.1, Nat.zero_add]
  have hcnt : ((List.finRange n).filter fun u => !decide (G.Adj v u)).length =
      (Finset.univ.filter fun u : Fin n => ¬ G.Adj v u).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext u; simp
  rw [hcnt, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsum : (Finset.univ.filter fun u : Fin n => ¬ G.Adj v u).card +
      (G.neighborFinset v).card = n := by
    have hdisj : Disjoint (Finset.univ.filter fun u : Fin n => ¬ G.Adj v u)
        (G.neighborFinset v) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset] at hu1 hu2
        exact hu1 hu2
    rw [← Finset.card_union_of_disjoint hdisj]
    have huniv : (Finset.univ.filter fun u : Fin n => ¬ G.Adj v u) ∪ G.neighborFinset v =
        Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset, iff_true]; tauto
    rw [huniv]; simp
  omega

/-- Two-stream step joining `f0`-sorted edges `L` with `tagArray` `R` (`f0 = 0..n-1`), emitting
`(e.f1, e.f0, tag(e.f0), 0)` to prepare sorting by `e.f1`. -/
@[expose]
def attachSide1Step {W : ℕ} [NeZero W] :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some e, some t =>
      if t.f0.val < e.f0.val then ((), false, true, none)
      else if e.f0.val =
        t.f0.val then ((), true, false, some (mkElem W e.f1.val e.f0.val t.f1.val 0))
      else ((), true, false, none)
  | (), some _, none => ((), true, false, none)
  | (), none, some _ => ((), false, true, none)
  | (), none, none => ((), false, false, none)

/-- Two-stream step joining `f0`-sorted half-tagged edges `L` (`(b, a, side(a), 0)`) with
`tagArray` `R` (`f0 = 0..n-1`), emitting `(a, b, side(a), side(b))`. -/
@[expose]
def attachSide2Step {W : ℕ} [NeZero W] :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some e, some t =>
      if t.f0.val < e.f0.val then ((), false, true, none)
      else if e.f0.val = t.f0.val then
        ((), true, false, some (mkElem W e.f1.val e.f0.val e.f2.val t.f1.val))
      else ((), true, false, none)
  | (), some _, none => ((), true, false, none)
  | (), none, some _ => ((), false, true, none)
  | (), none, none => ((), false, false, none)

theorem runTwoStream_attachSide1_spec {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (es : List (EMElem W)) (hpw : es.Pairwise fun a b => a.f0.val ≤ b.f0.val)
    (hbnd : ∀ e ∈ es, e.f0.val < n) :
    (runTwoStream (attachSide1Step (W := W)) () es (tagArray W G v)).2 =
      es.map fun e => mkElem W e.f1.val e.f0.val
        (if h : e.f0.val < n then if G.Adj v ⟨e.f0.val, h⟩ then 1 else 0 else 0) 0 := by
  have hgen : ∀ (es : List (EMElem W)) (ts : List (Fin n)),
      es.Pairwise (fun a b => a.f0.val ≤ b.f0.val) →
      ts.Pairwise (· < ·) →
      (∀ e ∈ es, ∃ t ∈ ts, t.val = e.f0.val) →
      (runTwoStream (attachSide1Step (W := W)) () es
        (ts.map fun u => mkElem W u.val (if G.Adj v u then 1 else 0) 0 0)).2 =
        es.map fun e => mkElem W e.f1.val e.f0.val
          (if h : e.f0.val < n then if G.Adj v ⟨e.f0.val, h⟩ then 1 else 0 else 0) 0 := by
    intro es ts
    generalize hd : es.length + ts.length = d
    induction d using Nat.strongRecOn generalizing es ts with
    | ind d ih =>
        intro hes hts hcov
        cases es with
        | nil =>
            have hdrain : ∀ l : List (EMElem W),
                (runTwoStream (attachSide1Step (W := W)) () [] l).2 = [] := by
              intro l; induction l with
              | nil => simp [runTwoStream_nil_nil]
              | cons _ tl ihl => simp [runTwoStream_nil_cons, attachSide1Step, ihl]
            simp [hdrain]
        | cons e et =>
            rw [List.pairwise_cons] at hes
            cases ts with
            | nil =>
                obtain ⟨t, ht, _⟩ := hcov e List.mem_cons_self; simp at ht
            | cons t tt =>
                rw [List.pairwise_cons] at hts
                rw [List.map_cons, runTwoStream_cons_cons]
                dsimp only [attachSide1Step]
                have htf0 : (mkElem W t.val (if G.Adj v t then 1 else 0) 0 0).f0.val = t.val :=
                  finOfNat_val (by omega)
                have htf1 : (mkElem W t.val (if G.Adj v t then 1 else 0) 0 0).f1.val =
                    if G.Adj v t then 1 else 0 := by
                  simp only [mkElem_eq_mk]; exact finOfNat_val (by split_ifs <;> omega)
                rw [htf0]
                by_cases hlt : t.val < e.f0.val
                · simp only [hlt, ↓reduceIte]
                  exact ih ((e :: et).length + tt.length) (by simp at hd ⊢; omega) (e :: et) tt rfl
                    (List.pairwise_cons.mpr hes) hts.2 (fun x hx => by
                      obtain ⟨s, hs, hse⟩ := hcov x hx
                      rcases List.mem_cons.mp hs with rfl | hst
                      · rcases List.mem_cons.mp hx with rfl | hxt
                        · omega
                        · have := hes.1 x hxt; omega
                      · exact ⟨s, hst, hse⟩)
                · have heq : e.f0.val = t.val := by
                    obtain ⟨s, hs, hse⟩ := hcov e List.mem_cons_self
                    rcases List.mem_cons.mp hs with rfl | hst
                    · omega
                    · have : t.val < s.val := hts.1 s hst; omega
                  simp only [heq, lt_irrefl, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                  rw [htf1, List.map_cons]
                  congr 1
                  · simp only [heq, t.isLt, ↓reduceDIte, Fin.eta]
                  · have hrec := ih (et.length + (t :: tt).length) (by simp at hd ⊢; omega)
                      et (t :: tt) rfl hes.2 (List.pairwise_cons.mpr hts)
                      (fun x hx => hcov x (List.mem_cons_of_mem e hx))
                    simpa only [List.map_cons] using hrec
  exact hgen es (List.finRange n) hpw (List.pairwise_lt_finRange n) fun e he =>
    ⟨⟨e.f0.val, hbnd e he⟩, List.mem_finRange _, rfl⟩

theorem runTwoStream_attachSide2_spec {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (es : List (EMElem W)) (hpw : es.Pairwise fun a b => a.f0.val ≤ b.f0.val)
    (hbnd : ∀ e ∈ es, e.f0.val < n) :
    (runTwoStream (attachSide2Step (W := W)) () es (tagArray W G v)).2 =
      es.map fun e => mkElem W e.f1.val e.f0.val e.f2.val
        (if h : e.f0.val < n then if G.Adj v ⟨e.f0.val, h⟩ then 1 else 0 else 0) := by
  have hgen : ∀ (es : List (EMElem W)) (ts : List (Fin n)),
      es.Pairwise (fun a b => a.f0.val ≤ b.f0.val) →
      ts.Pairwise (· < ·) →
      (∀ e ∈ es, ∃ t ∈ ts, t.val = e.f0.val) →
      (runTwoStream (attachSide2Step (W := W)) () es
        (ts.map fun u => mkElem W u.val (if G.Adj v u then 1 else 0) 0 0)).2 =
        es.map fun e => mkElem W e.f1.val e.f0.val e.f2.val
          (if h : e.f0.val < n then if G.Adj v ⟨e.f0.val, h⟩ then 1 else 0 else 0) := by
    intro es ts
    generalize hd : es.length + ts.length = d
    induction d using Nat.strongRecOn generalizing es ts with
    | ind d ih =>
        intro hes hts hcov
        cases es with
        | nil =>
            have hdrain : ∀ l : List (EMElem W),
                (runTwoStream (attachSide2Step (W := W)) () [] l).2 = [] := by
              intro l; induction l with
              | nil => simp [runTwoStream_nil_nil]
              | cons _ tl ihl => simp [runTwoStream_nil_cons, attachSide2Step, ihl]
            simp [hdrain]
        | cons e et =>
            rw [List.pairwise_cons] at hes
            cases ts with
            | nil =>
                obtain ⟨t, ht, _⟩ := hcov e List.mem_cons_self; simp at ht
            | cons t tt =>
                rw [List.pairwise_cons] at hts
                rw [List.map_cons, runTwoStream_cons_cons]
                dsimp only [attachSide2Step]
                have htf0 : (mkElem W t.val (if G.Adj v t then 1 else 0) 0 0).f0.val = t.val :=
                  finOfNat_val (by omega)
                have htf1 : (mkElem W t.val (if G.Adj v t then 1 else 0) 0 0).f1.val =
                    if G.Adj v t then 1 else 0 := by
                  simp only [mkElem_eq_mk]; exact finOfNat_val (by split_ifs <;> omega)
                rw [htf0]
                by_cases hlt : t.val < e.f0.val
                · simp only [hlt, ↓reduceIte]
                  exact ih ((e :: et).length + tt.length) (by simp at hd ⊢; omega) (e :: et) tt rfl
                    (List.pairwise_cons.mpr hes) hts.2 (fun x hx => by
                      obtain ⟨s, hs, hse⟩ := hcov x hx
                      rcases List.mem_cons.mp hs with rfl | hst
                      · rcases List.mem_cons.mp hx with rfl | hxt
                        · omega
                        · have := hes.1 x hxt; omega
                      · exact ⟨s, hst, hse⟩)
                · have heq : e.f0.val = t.val := by
                    obtain ⟨s, hs, hse⟩ := hcov e List.mem_cons_self
                    rcases List.mem_cons.mp hs with rfl | hst
                    · omega
                    · have : t.val < s.val := hts.1 s hst; omega
                  simp only [heq, lt_irrefl, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                  rw [htf1, List.map_cons]
                  congr 1
                  · simp only [heq, t.isLt, ↓reduceDIte, Fin.eta]
                  · have hrec := ih (et.length + (t :: tt).length) (by simp at hd ⊢; omega)
                      et (t :: tt) rfl hes.2 (List.pairwise_cons.mpr hts)
                      (fun x hx => hcov x (List.mem_cons_of_mem e hx))
                    simpa only [List.map_cons] using hrec
  exact hgen es (List.finRange n) hpw (List.pairwise_lt_finRange n) fun e he =>
    ⟨⟨e.f0.val, hbnd e he⟩, List.mem_finRange _, rfl⟩

/-- Scan-fold step over tagged edges `(a, b, side(a), side(b))` returning:
- `some (true, a, b)` if any edge has both endpoints in `N(v)` (priority 1 → immediate `C_3`),
- `some (false, a, b)` if `N(v)` is independent and an edge has both endpoints in `N(v)ᶜ`,
- `none` iff `(N(v), N(v)ᶜ)` is a valid bipartition of `G`. -/
@[expose]
def findSameSideStep {W : ℕ} :
    Option (Bool × Fin W × Fin W) → EMElem W → Option (Bool × Fin W × Fin W)
  | some (true, x, y), _ => some (true, x, y)
  | st, e =>
      if e.f2.val = 1 ∧ e.f3.val = 1 then some (true, e.f0, e.f1)
      else if e.f2.val = 0 ∧ e.f3.val = 0 then
        match st with
        | none => some (false, e.f0, e.f1)
        | some p => some p
      else st

theorem foldl_findSameSide_spec {W : ℕ} (es : List (EMElem W)) :
    let r := es.foldl (findSameSideStep (W := W)) none
    (r = none → ∀ e ∈ es, ¬ (e.f2.val = 1 ∧ e.f3.val = 1) ∧ ¬ (e.f2.val = 0 ∧ e.f3.val = 0)) ∧
    (∀ x y, r = some (true, x, y) →
      ∃ e ∈ es, e.f0 = x ∧ e.f1 = y ∧ e.f2.val = 1 ∧ e.f3.val = 1) ∧
    (∀ x y, r = some (false, x, y) →
      (∀ e ∈ es, ¬ (e.f2.val = 1 ∧ e.f3.val = 1)) ∧
      ∃ e ∈ es, e.f0 = x ∧ e.f1 = y ∧ e.f2.val = 0 ∧ e.f3.val = 0) := by
  have hgen : ∀ (l : List (EMElem W)) (st : Option (Bool × Fin W × Fin W)),
      let r := l.foldl (findSameSideStep (W := W)) st
      (r = none → st = none ∧
        ∀ e ∈ l, ¬ (e.f2.val = 1 ∧ e.f3.val = 1) ∧ ¬ (e.f2.val = 0 ∧ e.f3.val = 0)) ∧
      (∀ x y, r = some (true, x, y) →
        st = some (true, x, y) ∨
        ∃ e ∈ l, e.f0 = x ∧ e.f1 = y ∧ e.f2.val = 1 ∧ e.f3.val = 1) ∧
      (∀ x y, r = some (false, x, y) →
        (∀ e ∈ l, ¬ (e.f2.val = 1 ∧ e.f3.val = 1)) ∧
        (st = some (false, x, y) ∨
          ∃ e ∈ l, e.f0 = x ∧ e.f1 = y ∧ e.f2.val = 0 ∧ e.f3.val = 0)) := by
    intro l; induction l with
    | nil => intro st; simp
    | cons a tl ih =>
        intro st
        dsimp only
        rw [List.foldl_cons]
        cases st with
        | some p =>
            rcases p with ⟨b, x0, y0⟩
            cases b with
            | true =>
                dsimp only [findSameSideStep]
                have ⟨h1, h2, h3⟩ := ih (some (true, x0, y0))
                refine ⟨fun hr => absurd (h1 hr).1 (by simp),
                  fun x y hr => ?_, fun x y hr => ?_⟩
                · rcases h2 x y hr with heq | hex
                  · exact Or.inl heq
                  · obtain ⟨e, he, h⟩ := hex; exact Or.inr ⟨e, List.mem_cons_of_mem a he, h⟩
                · exfalso
                  rcases (h3 x y hr).2 with heq | ⟨e, he, _⟩
                  · simp at heq
                  · have htru : ∀ l' : List (EMElem W),
                        l'.foldl (findSameSideStep (W := W)) (some (true, x0, y0)) =
                          some (true, x0, y0) := by
                      intro l'; induction l' with
                      | nil => rfl
                      | cons _ t' iht => exact iht
                    rw [htru tl] at hr; simp at hr
            | false =>
                dsimp only [findSameSideStep]
                by_cases h11 : a.f2.val = 1 ∧ a.f3.val = 1
                · simp only [h11, and_self, ↓reduceIte]
                  have htru : ∀ l' : List (EMElem W),
                      l'.foldl (findSameSideStep (W := W)) (some (true, a.f0, a.f1)) =
                        some (true, a.f0, a.f1) := by
                    intro l'; induction l' with
                    | nil => rfl
                    | cons _ t' iht => exact iht
                  rw [htru tl]
                  refine ⟨fun hr => by simp at hr, fun x y hr => ?_, fun x y hr => by simp at hr⟩
                  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hr
                  exact Or.inr ⟨a, List.mem_cons_self, hr.1, hr.2, h11.1, h11.2⟩
                · have hstep : (if a.f2.val = 1 ∧ a.f3.val = 1 then some (true, a.f0, a.f1)
                      else if a.f2.val = 0 ∧ a.f3.val = 0 then some (false, x0, y0)
                      else some (false, x0, y0)) = some (false, x0, y0) := by
                    simp only [h11, ↓reduceIte]; split_ifs <;> rfl
                  rw [hstep]
                  have ⟨h1, h2, h3⟩ := ih (some (false, x0, y0))
                  refine ⟨fun hr => absurd (h1 hr).1 (by simp), fun x y hr => ?_, fun x y hr => ?_⟩
                  · rcases h2 x y hr with heq | ⟨e, he, h⟩
                    · simp at heq
                    · exact Or.inr ⟨e, List.mem_cons_of_mem a he, h⟩
                  · refine ⟨fun e he => ?_, ?_⟩
                    · rcases List.mem_cons.mp he with rfl | het
                      · exact h11
                      · exact (h3 x y hr).1 e het
                    · rcases (h3 x y hr).2 with heq | ⟨e, he, h⟩
                      · exact Or.inl heq
                      · exact Or.inr ⟨e, List.mem_cons_of_mem a he, h⟩
        | none =>
            dsimp only [findSameSideStep]
            by_cases h11 : a.f2.val = 1 ∧ a.f3.val = 1
            · simp only [h11, and_self, ↓reduceIte]
              have htru : ∀ l' : List (EMElem W),
                  l'.foldl (findSameSideStep (W := W)) (some (true, a.f0, a.f1)) =
                    some (true, a.f0, a.f1) := by
                intro l'; induction l' with
                | nil => rfl
                | cons _ t' iht => exact iht
              rw [htru tl]
              refine ⟨fun hr => by simp at hr, fun x y hr => ?_, fun x y hr => by simp at hr⟩
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hr
              exact Or.inr ⟨a, List.mem_cons_self, hr.1, hr.2, h11.1, h11.2⟩
            · simp only [h11, ↓reduceIte]
              by_cases h00 : a.f2.val = 0 ∧ a.f3.val = 0
              · simp only [h00, and_self, ↓reduceIte]
                have ⟨h1, h2, h3⟩ := ih (some (false, a.f0, a.f1))
                refine ⟨fun hr => absurd (h1 hr).1 (by simp), fun x y hr => ?_, fun x y hr => ?_⟩
                · rcases h2 x y hr with heq | ⟨e, he, h⟩
                  · simp at heq
                  · exact Or.inr ⟨e, List.mem_cons_of_mem a he, h⟩
                · refine ⟨fun e he => ?_, ?_⟩
                  · rcases List.mem_cons.mp he with rfl | het
                    · exact h11
                    · exact (h3 x y hr).1 e het
                  · rcases (h3 x y hr).2 with heq | ⟨e, he, h⟩
                    · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at heq
                      exact Or.inr ⟨a, List.mem_cons_self, heq.1, heq.2, h00.1, h00.2⟩
                    · exact Or.inr ⟨e, List.mem_cons_of_mem a he, h⟩
              · simp only [h00, ↓reduceIte]
                have ⟨h1, h2, h3⟩ := ih none
                refine ⟨fun hr => ⟨trivial, fun e he => ?_⟩, fun x y hr => ?_, fun x y hr => ?_⟩
                · rcases List.mem_cons.mp he with rfl | het
                  · exact ⟨h11, h00⟩
                  · exact (h1 hr).2 e het
                · rcases h2 x y hr with heq | ⟨e, he, h⟩
                  · simp at heq
                  · exact Or.inr ⟨e, List.mem_cons_of_mem a he, h⟩
                · refine ⟨fun e he => ?_, ?_⟩
                  · rcases List.mem_cons.mp he with rfl | het
                    · exact h11
                    · exact (h3 x y hr).1 e het
                  · rcases (h3 x y hr).2 with heq | ⟨e, he, h⟩
                    · simp at heq
                    · exact Or.inr ⟨e, List.mem_cons_of_mem a he, h⟩
  have ⟨h1, h2, h3⟩ := hgen es none
  refine ⟨fun hr => (h1 hr).2, fun x y hr => (h2 x y hr).resolve_left (by simp),
    fun x y hr => ⟨(h3 x y hr).1, (h3 x y hr).2.resolve_left (by simp)⟩⟩

/-! ### `emCheckMaxDegBip`: testing whether `(N(v), N(v)ᶜ)` is a bipartition -/

/-- Packed input tuple for `emCheckMaxDegBip` testing whether `(N(v), N(v)ᶜ)` is a bipartition. -/
abbrev BipChkIn (W : ℕ) :=
  (Fin W × Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)

private def emCheckMaxDegBipPre {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (BipChkIn W) (BipChkIn W × Fin W × Fin W) :=
  let ext := emExtractNbrs (W := W) (M := M) (B := B) (by omega)
  let gen := emGenerate (W := W) (M := M) (B := B) (by omega) (rangeGenStep (W := W))
  let tsTag := emTwoStream (W := W) (M := M) (B := B) (by omega) (tagNbrStep (W := W))
  let tsMat := emTwoStream (W := W) (M := M) (B := B) (by omega) (matDirStep (W := W))
  -- Step 1: extract N(v) -> b4, returning deg(v)
  let s1 : EMProg W M B (BipChkIn W) (BipChkIn W × Fin W) :=
    (EMProg.pure fun inp =>
        let ((pB, eB, _, _, vF), (_, b4, _, _, _, _)) := inp
        (inp, (pB, eB, vF, b4))).comp (ext.first (BipChkIn W))
  -- Step 2: generate [0..n-1] -> b5
  let s2 : EMProg W M B (BipChkIn W × Fin W) (BipChkIn W × Fin W) :=
    (EMProg.pure fun (inp, dv) =>
        let ((_, _, n, _, _), (_, _, b5, _, _, _)) := inp
        ((inp, dv), (b5, n, (⟨0, NeZero.pos W⟩ : Fin W)))).comp
      ((gen.first (BipChkIn W × Fin W)).comp (EMProg.pure fun (st, _) => st))
  -- Step 3: two-stream tagNbrStep (b5, b4 -> b0), returning s = |N(v)ᶜ|
  let s3 : EMProg W M B (BipChkIn W × Fin W) (BipChkIn W × Fin W × Fin W) :=
    (EMProg.pure fun (inp, dv) =>
        let ((_, _, n, _, _), (b0, b4, b5, _, _, _)) := inp
        ((inp, dv), (b5, finOfNat W (numBlocks B n.val), b4, finOfNat W (numBlocks B dv.val),
          b0, (⟨0, NeZero.pos W⟩ : Fin W)))).comp
      ((tsTag.first (BipChkIn W × Fin W)).comp
        (EMProg.pure fun ((inp, dv), (cnt0, _)) => (inp, dv, cnt0)))
  -- Step 4: materialize dirEdgeArray W G -> b5
  let s4 : EMProg W M B (BipChkIn W × Fin W × Fin W) (BipChkIn W × Fin W × Fin W) :=
    (EMProg.pure fun st =>
        let (((pB, eB, n, twoM, _), (_, _, b5, _, _, _)), _, _) := st
        (st, (pB, finOfNat W (numBlocks B (n.val + 1)),
          eB, finOfNat W (numBlocks B twoM.val), b5,
          (false, (⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W))))).comp
      ((tsMat.first (BipChkIn W × Fin W × Fin W)).comp (EMProg.pure fun (st, _) => st))
  s1.comp (s2.comp (s3.comp s4))

private def emCheckMaxDegBipMid {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (BipChkIn W × Fin W × Fin W) (BipChkIn W × Fin W × Fin W) :=
  let ts1 := emTwoStream (W := W) (M := M) (B := B) (by omega) (attachSide1Step (W := W))
  let srt := emSort (W := W) (M := M) (B := B) (leF0 (W := W))
  -- Step 5: attach side(u) to dirEdgeArray (b5, b0 -> b6)
  let s5 : EMProg W M B (BipChkIn W × Fin W × Fin W) (BipChkIn W × Fin W × Fin W) :=
    (EMProg.pure fun st =>
        let (((_, _, n, twoM, _), (b0, _, b5, b6, _, _)), _, _) := st
        (st, (b5, finOfNat W (numBlocks B twoM.val), b0, finOfNat W (numBlocks B n.val),
          b6, ()))).comp
      ((ts1.first (BipChkIn W × Fin W × Fin W)).comp (EMProg.pure fun (st, _) => st))
  -- Step 6: sort b6 by leF0 -> b7 (scratch b8)
  let s6 : EMProg W M B (BipChkIn W × Fin W × Fin W) (BipChkIn W × Fin W × Fin W) :=
    (EMProg.pure fun st =>
        let (((_, _, _, twoM, _), (_, _, _, b6, b7, b8)), _, _) := st
        (st, (b6, finOfNat W (numBlocks B twoM.val), b8, b7))).comp
      ((srt.first (BipChkIn W × Fin W × Fin W)).comp (EMProg.pure fun (st, _) => st))
  s5.comp s6

private def emCheckMaxDegBipFin {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (BipChkIn W × Fin W × Fin W)
      (Fin W × Fin W × Option (Bool × Fin W × Fin W)) :=
  let ts2 := emTwoStream (W := W) (M := M) (B := B) (by omega) (attachSide2Step (W := W))
  let fld := emScanFold (W := W) (M := M) (B := B) (by omega) (findSameSideStep (W := W))
  -- Step 7: attach side(v) (b7, b0 -> b5)
  let s7 : EMProg W M B (BipChkIn W × Fin W × Fin W) (BipChkIn W × Fin W × Fin W) :=
    (EMProg.pure fun st =>
        let (((_, _, n, twoM, _), (b0, _, b5, _, b7, _)), _, _) := st
        (st, (b7, finOfNat W (numBlocks B twoM.val), b0, finOfNat W (numBlocks B n.val),
          b5, ()))).comp
      ((ts2.first (BipChkIn W × Fin W × Fin W)).comp (EMProg.pure fun (st, _) => st))
  -- Step 8: scan-fold findSameSideStep over b5
  let s8 : EMProg W M B (BipChkIn W × Fin W × Fin W)
      (Fin W × Fin W × Option (Bool × Fin W × Fin W)) :=
    (EMProg.pure fun st =>
        let (((_, _, _, twoM, _), (_, _, b5, _, _, _)), dv, cnt0) := st
        ((dv, cnt0), (b5, finOfNat W (numBlocks B twoM.val),
          (none : Option (Bool × Fin W × Fin W))))).comp
      ((fld.first (Fin W × Fin W)).comp
        (EMProg.pure fun ((dv, cnt0), res) => (dv, cnt0, res)))
  s7.comp s8

private def emCheckMaxDegBipPost {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (BipChkIn W × Fin W × Fin W)
      (Fin W × Fin W × Option (Bool × Fin W × Fin W)) :=
  (emCheckMaxDegBipMid (W := W) (M := M) (B := B) hF).comp
    (emCheckMaxDegBipFin (W := W) (M := M) (B := B) hF)

/-- Deterministic `O(sort(n + m))`-I/O EM program checking whether `(N(v), N(v)ᶜ)` is a valid
bipartition of `G`. Leaves `tagArray W G v` at `b0` and `adjElemList W G v` at `b4`.
Input: `((ptrBase, edgeBase, n, twoM, v), (b0, b4, b5, b6, b7, b8))`.
Output: `(deg(v), |N(v)ᶜ|, sameSideEdge)`. -/
def emCheckMaxDegBip {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (BipChkIn W) (Fin W × Fin W × Option (Bool × Fin W × Fin W)) :=
  (emCheckMaxDegBipPre (W := W) (M := M) (B := B) hF).comp
    (emCheckMaxDegBipPost (W := W) (M := M) (B := B) hF)

private theorem emCheckMaxDegBipPre_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (hnmW : 4 * n + 4 * G.edgeFinset.card + 2 < W)
    {ptrBase edgeBase b0 b4 b5 b6 b7 b8 : Fin W}
    (hdisj :
      let S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
      (∀ x ∈ ([b0, b4, b5, b6, b7, b8] : List (Fin W)),
        (x.val + S ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ x.val) ∧
        (x.val + S ≤ edgeBase.val ∨ edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ x.val)) ∧
      ([b0, b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun x y =>
        x.val + S ≤ y.val ∨ y.val + S ≤ x.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val) :
    let inp : BipChkIn W :=
      ((ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ⟨v.val, by omega⟩),
        (b0, b4, b5, b6, b7, b8))
    ∃ (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emCheckMaxDegBipPre (W := W) (M := M) (B := B) hF).Run inp cfg
        (inp, ⟨G.degree v, by
          have : G.degree v ≤ n := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact (Finset.card_le_univ _).trans (by simp)
          omega⟩, ⟨n - G.degree v, by omega⟩) cfg' io ∧
      io ≤ 15 * scanIO B (n + 2 * G.edgeFinset.card + 1) ∧
      DiskSlice cfg'.disk B b0.val (tagArray W G v) ∧
      DiskSlice cfg'.disk B b4.val (adjElemList W G v) ∧
      DiskSlice cfg'.disk B b5.val (dirEdgeArray W G) ∧
      (∀ a,
        (∀ x ∈ ([b0, b4, b5] : List (Fin W)),
          a < x.val ∨ x.val + numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  set S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
  rcases hdisj with ⟨hdisj_pe, hpw⟩
  have hpw_04 : b0.val + S ≤ b4.val ∨ b4.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b4 (by simp)
  have hpw_05 : b0.val + S ≤ b5.val ∨ b5.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b5 (by simp)
  have hpw_45 : b4.val + S ≤ b5.val ∨ b5.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b5 (by simp)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_nm : numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_2n : numBlocks B (n + n) ≤ S := numBlocks_mono (by omega)
  have hdeg_le : G.degree v ≤ n := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by simp)
  have hnb_dv : numBlocks B (G.degree v) ≤ S := (numBlocks_mono hdeg_le).trans hS_n
  have hnb_ndv : numBlocks B (n + G.degree v) ≤ S := numBlocks_mono (by omega)
  have hrep_frame : ∀ {d₁ d₂ : ℕ → List (EMElem W)} {x : Fin W}
      (hx : x ∈ ([b0, b4, b5, b6, b7, b8] : List (Fin W))) (hlen : ℕ), numBlocks B hlen ≤ S →
      (∀ a, a < x.val ∨ x.val + numBlocks B hlen ≤ a → d₂ a = d₁ a) →
      AdjRowRep W B G d₁ ptrBase.val edgeBase.val →
      AdjRowRep W B G d₂ ptrBase.val edgeBase.val := by
    intro d₁ d₂ x hx hlen hle hout hr
    have ⟨hp, he⟩ := hdisj_pe x hx
    refine ⟨hr.1.frame_unchanged fun r hr' => hout _ ?_,
      hr.2.frame_unchanged fun r hr' => hout _ ?_⟩
    · rw [ptrArray_length] at hr'; rcases hp with h | h <;> [right; left] <;> omega
    · rw [edgeArray_length] at hr'; rcases he with h | h <;> [right; left] <;> omega
  -- Step 1: extract N(v) -> b4
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hdsN₁, hout₁⟩ :=
    emExtractNbrs_run hB (by omega) G (by omega) (by omega)
      (ptrBase := ptrBase) (edgeBase := edgeBase) (outBase := b4) v
      (by have he := (hdisj_pe b4 (by simp)).2; rcases he with h | h <;> [left; right] <;> omega)
      hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ := hrep_frame (by simp) _ hnb_dv hout₁ hrep
  -- Step 2: generate [0..n-1] -> b5
  obtain ⟨cfg₂, hrun₂, hdsR₂, hout₂⟩ := emGenerate_run hB (by omega) (rangeGenStep (W := W))
    (outBase := b5) (len := n) (by omega) ⟨0, NeZero.pos W⟩ cfg₁ hwf₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hrep₂ := hrep_frame (by simp) _ hS_n hout₂ hrep₁
  have hR_eq : (genList (rangeGenStep (W := W)) n ⟨0, NeZero.pos W⟩).2 =
      (List.range n).map fun r => mkElem W r 0 0 0 := by
    have hgen : ∀ (m s : ℕ) (hs : s + m < W),
        (genList (rangeGenStep (W := W)) m ⟨s, by omega⟩).2 =
          (List.range m).map fun r => mkElem W (s + r) 0 0 0 := by
      intro m; induction m with
      | zero => intro s _; simp [genList_zero]
      | succ m' ih =>
          intro s hs; simp only [genList_succ, rangeGenStep_eval]
          have hfn : finOfNat W (s + 1) = ⟨s + 1, by omega⟩ := by ext; exact finOfNat_val (by omega)
          rw [hfn, ih (s + 1) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1; apply List.map_congr_left; intro r _; simp [Nat.add_assoc, Nat.add_comm 1 r]
    simpa using hgen n 0 (by omega)
  set listR := (List.range n).map fun r => mkElem W r 0 0 0
  rw [hR_eq] at hdsR₂
  have hlenR : listR.length = n := by simp [listR]
  have hdsN₂ : DiskSlice cfg₂.disk B b4.val (adjElemList W G v) :=
    hdsN₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [adjElemList_length] at hr; rcases hpw_45 with h | h <;> [left; right] <;> omega)
  -- Step 3: two-stream tagNbrStep (b5, b4 -> b0)
  have htag := runTwoStream_tagNbr_spec (W := W) (by omega) G v
  obtain ⟨cfg₃, hrun₃, hdsT₃, hout₃⟩ := emTwoStream_run hB (by omega) (tagNbrStep (W := W))
    (baseL := b5) (baseR := b4) (outBase := b0) (xs := listR) (ys := adjElemList W G v)
    (by rw [hlenR, adjElemList_length]; omega)
    (by rw [hlenR, adjElemList_length]; rcases hpw_05 with h | h <;> [left; right] <;> omega)
    (by rw [hlenR, adjElemList_length]; rcases hpw_04 with h | h <;> [left; right] <;> omega)
    ⟨0, NeZero.pos W⟩ cfg₂ hwf₂ hdsR₂ hdsN₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have htag2 : (runTwoStream (tagNbrStep (W := W)) ⟨0, NeZero.pos W⟩ listR
      (adjElemList W G v)).2 = tagArray W G v := htag.2
  rw [htag2] at hdsT₃ hout₃
  have hrep₃ := hrep_frame (by simp) _ (by rw [tagArray_length]; exact hS_n) hout₃ hrep₂
  have hdsN₃ : DiskSlice cfg₃.disk B b4.val (adjElemList W G v) :=
    hdsN₂.frame_unchanged fun r hr => hout₃ _ (by
      rw [adjElemList_length] at hr; rw [tagArray_length]
      rcases hpw_04 with h | h <;> [right; left] <;> omega)
  -- Step 4: materialize dirEdgeArray W G -> b5
  obtain ⟨cfg₄, io₄, hrun₄, hio₄, hdir₄, hout₄⟩ :=
    emMaterializeDirEdges_run hB (by omega) G (by omega)
      (ptrBase := ptrBase) (edgeBase := edgeBase) (outBase := b5)
      (by have hp := (hdisj_pe b5 (by simp)).1; rcases hp with h | h <;> [left; right] <;> omega)
      (by have he := (hdisj_pe b5 (by simp)).2; rcases he with h | h <;> [left; right] <;> omega)
      hwf₃ hrep₃
  have hdsT₄ : DiskSlice cfg₄.disk B b0.val (tagArray W G v) :=
    hdsT₃.frame_unchanged fun r hr => hout₄ _ (by
      rw [tagArray_length] at hr; rcases hpw_05 with h | h <;> [left; right] <;> omega)
  have hdsN₄ : DiskSlice cfg₄.disk B b4.val (adjElemList W G v) :=
    hdsN₃.frame_unchanged fun r hr => hout₄ _ (by
      rw [adjElemList_length] at hr; rcases hpw_45 with h | h <;> [left; right] <;> omega)
  have hfn_nb : ∀ len (hle : len ≤ 2 * G.edgeFinset.card + n + 1),
      finOfNat W (numBlocks B len) =
        ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  have hrun₃' := hrun₃
  simp only [hlenR, adjElemList_length, htag2, tagArray_length] at hrun₃'
  have hio_tot : io₁ + (numBlocks B n +
      ((numBlocks B n + numBlocks B (G.degree v) + numBlocks B n) + io₄)) ≤
      15 * scanIO B (n + 2 * G.edgeFinset.card + 1) := by
    have hsc_pos : 1 ≤ scanIO B (n + 2 * G.edgeFinset.card + 1) := le_max_left _ _
    have h1 := scanIO_mono (B := B) (show G.degree v ≤ n + 2 * G.edgeFinset.card + 1 by omega)
    have h2 := (numBlocks_le_scanIO B n).trans
      (scanIO_mono (B := B) (show n ≤ n + 2 * G.edgeFinset.card + 1 by omega))
    have h3 := (numBlocks_le_scanIO B (G.degree v)).trans h1
    omega
  refine ⟨cfg₄, _, ?_, hio_tot, hdsT₄, hdsN₄, hdir₄, fun a ha => ?_⟩
  · dsimp only [emCheckMaxDegBipPre]
    let inp : BipChkIn W :=
      ((ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ⟨v.val, by omega⟩),
        (b0, b4, b5, b6, b7, b8))
    let dvF : Fin W := ⟨G.degree v, by omega⟩
    let cntF : Fin W := ⟨n - G.degree v, by omega⟩
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp, dvF)) ?_ ?_
    · rw [← Nat.zero_add io₁]
      exact EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) (EMProg.run_first _ hrun₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := (inp, dvF)) ?_ ?_
      · rw [← Nat.zero_add (numBlocks B n)]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂) (EMProg.run_pure _ _ cfg₂)
      · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := (inp, dvF, cntF)) ?_ ?_
        · rw [← Nat.zero_add (numBlocks B n + numBlocks B (G.degree v) + numBlocks B n)]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          simp only [inp, dvF, hfn_nb n (by omega), hfn_nb (G.degree v) (by omega)]
          have hcnt_eq : (runTwoStream (tagNbrStep (W := W)) ⟨0, NeZero.pos W⟩ listR
              (adjElemList W G v)).1 = cntF := Fin.ext htag.1
          have hc3 := EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃') (by
            simpa only [hcnt_eq] using EMProg.run_pure (W := W) (M := M) (B := B)
              (fun p : (BipChkIn W × Fin W) × (Fin W × Fin W) => (p.1.1, p.1.2, p.2.1))
              ((inp, dvF), _) cfg₃)
          rwa [Nat.add_zero] at hc3
        · rw [← Nat.zero_add io₄]
          refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          simp only [inp, hfn_nb (n + 1) (by omega), hfn_nb (2 * G.edgeFinset.card) (by omega)]
          simpa only [Nat.add_zero] using
            EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄) (EMProg.run_pure _ _ cfg₄)
  · have h0 := ha b0 (by simp); have h4 := ha b4 (by simp); have h5 := ha b5 (by simp)
    rw [hout₄ a (by rcases h5 with h | h <;> [left; right] <;> omega),
      hout₃ a (by rw [tagArray_length]; rcases h0 with h | h <;> [left; right] <;> omega),
      hout₂ a (by rcases h5 with h | h <;> [left; right] <;> omega),
      hout₁ a (by rcases h4 with h | h <;> [left; right] <;> omega)]

private theorem emCheckMaxDegBipPost_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (hnmW : 4 * n + 4 * G.edgeFinset.card + 2 < W)
    {ptrBase edgeBase b0 b4 b5 b6 b7 b8 : Fin W}
    (hpw : ([b0, b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun x y =>
      x.val + numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ y.val ∨
      y.val + numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ x.val)
    {cfg₁ : EMConfig W (M / B)} (hwf₁ : cfg₁.WellFormed B)
    (hdsT₁ : DiskSlice cfg₁.disk B b0.val (tagArray W G v))
    (hdsN₁ : DiskSlice cfg₁.disk B b4.val (adjElemList W G v))
    (hdir₁ : DiskSlice cfg₁.disk B b5.val (dirEdgeArray W G)) :
    let inp : BipChkIn W :=
      ((ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ⟨v.val, by omega⟩),
        (b0, b4, b5, b6, b7, b8))
    let dvF : Fin W := ⟨G.degree v, by
      have : G.degree v ≤ n := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_univ _).trans (by simp)
      omega⟩
    let cntF : Fin W := ⟨n - G.degree v, by omega⟩
    ∃ (res : Option (Bool × Fin W × Fin W)) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emCheckMaxDegBipPost (W := W) (M := M) (B := B) hF).Run
        (inp, dvF, cntF) cfg₁ (dvF, cntF, res) cfg' io ∧
      io ≤ 15 * sortIO M B (n + 2 * G.edgeFinset.card + 1) ∧
      (res = none → G.IsBipartiteWith (G.neighborSet v) (G.neighborSet v)ᶜ) ∧
      (∀ xF yF, res = some (true, xF, yF) →
        ∃ x y : Fin n, x.val = xF.val ∧ y.val = yF.val ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) ∧
      (∀ xF yF, res = some (false, xF, yF) →
        (∀ a b : Fin n, G.Adj v a → G.Adj v b → ¬ G.Adj a b) ∧
        ∃ x y : Fin n, x.val = xF.val ∧ y.val = yF.val ∧
          ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ G.Adj x y) ∧
      DiskSlice cfg'.disk B b0.val (tagArray W G v) ∧
      DiskSlice cfg'.disk B b4.val (adjElemList W G v) ∧
      (∀ a,
        (∀ x ∈ ([b5, b6, b7, b8] : List (Fin W)),
          a < x.val ∨ x.val + numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ a) →
        cfg'.disk a = cfg₁.disk a) := by
  set S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
  have hpw_05 : b0.val + S ≤ b5.val ∨ b5.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b5 (by simp)
  have hpw_06 : b0.val + S ≤ b6.val ∨ b6.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b6 (by simp)
  have hpw_07 : b0.val + S ≤ b7.val ∨ b7.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b7 (by simp)
  have hpw_08 : b0.val + S ≤ b8.val ∨ b8.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hpw).1 b8 (by simp)
  have hpw_45 : b4.val + S ≤ b5.val ∨ b5.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b5 (by simp)
  have hpw_46 : b4.val + S ≤ b6.val ∨ b6.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b6 (by simp)
  have hpw_47 : b4.val + S ≤ b7.val ∨ b7.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b7 (by simp)
  have hpw_48 : b4.val + S ≤ b8.val ∨ b8.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b8 (by simp)
  have hpw_56 : b5.val + S ≤ b6.val ∨ b6.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 b6 (by simp)
  have hpw_57 : b5.val + S ≤ b7.val ∨ b7.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 b7 (by simp)
  have hpw_67 : b6.val + S ≤ b7.val ∨ b7.val + S ≤ b6.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).1 b7 (by simp)
  have hpw_68 : b6.val + S ≤ b8.val ∨ b8.val + S ≤ b6.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).1 b8 (by simp)
  have hpw_78 : b7.val + S ≤ b8.val ∨ b8.val + S ≤ b7.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).2).1 b8 (by simp)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_2mn : numBlocks B (2 * G.edgeFinset.card + n) ≤ S := numBlocks_mono (by omega)
  have hdeg_le : G.degree v ≤ n := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by simp)
  -- Step 5: attachSide1Step (b5, b0 -> b6)
  have hpw_dir : (dirEdgeArray W G).Pairwise fun a b => a.f0.val ≤ b.f0.val := by
    have hs := dirEdgeArray_pairwise_strict (W := W) (by omega) G
    exact hs.imp fun h => by rcases h with h1 | ⟨h1, _⟩ <;> omega
  have hbnd_dir : ∀ e ∈ dirEdgeArray W G, e.f0.val < n := fun e he => by
    obtain ⟨a, b, _, rfl⟩ := (mem_dirEdgeArray_iff G).mp he
    rw [mkElem_f0, finOfNat_val (by omega)]; exact a.isLt
  have hside1 := runTwoStream_attachSide1_spec (W := W) (by omega) G v (dirEdgeArray W G)
    hpw_dir hbnd_dir
  set list1 := (dirEdgeArray W G).map fun e => mkElem W e.f1.val e.f0.val
    (if h : e.f0.val < n then if G.Adj v ⟨e.f0.val, h⟩ then 1 else 0 else 0) 0
  have hlen1 : list1.length = 2 * G.edgeFinset.card := by simp [list1, dirEdgeArray_length]
  obtain ⟨cfg₂, hrun₂, hds1₂, hout₂⟩ := emTwoStream_run hB (by omega) (attachSide1Step (W := W))
    (baseL := b5) (baseR := b0) (outBase := b6) (xs := dirEdgeArray W G) (ys := tagArray W G v)
    (by rw [dirEdgeArray_length, tagArray_length]; omega)
    (by rw [dirEdgeArray_length,
      tagArray_length]; rcases hpw_56 with h | h <;> [right; left] <;> omega)
    (by rw [dirEdgeArray_length,
      tagArray_length]; rcases hpw_06 with h | h <;> [right; left] <;> omega)
    () cfg₁ hwf₁ hdir₁ hdsT₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  rw [hside1] at hds1₂ hout₂
  have hdsT₂ : DiskSlice cfg₂.disk B b0.val (tagArray W G v) :=
    hdsT₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [tagArray_length] at hr; rw [hlen1]; rcases hpw_06 with h | h <;> [left; right] <;> omega)
  have hdsN₂ : DiskSlice cfg₂.disk B b4.val (adjElemList W G v) :=
    hdsN₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [adjElemList_length] at hr; rw [hlen1]; have := (numBlocks_mono (B :=
        B) hdeg_le).trans hS_n
      rcases hpw_46 with h | h <;> [left; right] <;> omega)
  -- Step 6: sort list1 by leF0 (b6 -> b7, scratch b8)
  obtain ⟨ys, cfg₃, io₃, hrun₃, hio₃, hpermY, hpwY, hdsY₃, hout₃⟩ :=
    emSort_run hB hF (leF0 (W := W)) leF0_trans leF0_total
      (inBase := b6) (scratchBase := b8) (outBase := b7) (xs := list1) (by rw [hlen1]; omega)
      (by rw [hlen1]; rcases hpw_67 with h | h <;> [right; left] <;> omega)
      (by rw [hlen1]; rcases hpw_68 with h | h <;> [right; left] <;> omega)
      (by rw [hlen1]; rcases hpw_78 with h | h <;> [left; right] <;> omega)
      hwf₂ hds1₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have hlenY : ys.length = 2 * G.edgeFinset.card := hpermY.length_eq.trans hlen1
  have hdsT₃ : DiskSlice cfg₃.disk B b0.val (tagArray W G v) :=
    hdsT₂.frame_unchanged fun r hr => by
      rw [tagArray_length] at hr; rw [hlen1] at hout₃
      exact hout₃ ((b0.val) + r)
        (by rcases hpw_07 with h | h <;> [left; right] <;> omega)
        (by rcases hpw_08 with h | h <;> [left; right] <;> omega)
  have hdsN₃ : DiskSlice cfg₃.disk B b4.val (adjElemList W G v) :=
    hdsN₂.frame_unchanged fun r hr => by
      rw [adjElemList_length] at hr; rw [hlen1] at hout₃
      have := (numBlocks_mono (B := B) hdeg_le).trans hS_n
      exact hout₃ ((b4.val) + r)
        (by rcases hpw_47 with h | h <;> [left; right] <;> omega)
        (by rcases hpw_48 with h | h <;> [left; right] <;> omega)
  -- Step 7: attachSide2Step (b7, b0 -> b5)
  have hpwY' : ys.Pairwise fun a b => a.f0.val ≤ b.f0.val :=
    hpwY.imp fun h => by simpa [leF0_eq_true] using h
  have hbndY : ∀ e ∈ ys, e.f0.val < n := fun e he => by
    have hm := hpermY.subset he
    simp only [list1, List.mem_map] at hm
    obtain ⟨d, hd, rfl⟩ := hm
    obtain ⟨a, b, _, rfl⟩ := (mem_dirEdgeArray_iff G).mp hd
    simp only [mkElem_eq_mk,
      finOfNat_val (by omega : b.val < W)]; exact b.isLt
  have hside2 := runTwoStream_attachSide2_spec (W := W) (by omega) G v ys hpwY' hbndY
  set list2 := ys.map fun e => mkElem W e.f1.val e.f0.val e.f2.val
    (if h : e.f0.val < n then if G.Adj v ⟨e.f0.val, h⟩ then 1 else 0 else 0)
  have hlen2 : list2.length = 2 * G.edgeFinset.card := by simp [list2, hlenY]
  obtain ⟨cfg₄, hrun₄, hds2₄, hout₄⟩ := emTwoStream_run hB (by omega) (attachSide2Step (W := W))
    (baseL := b7) (baseR := b0) (outBase := b5) (xs := ys) (ys := tagArray W G v)
    (by rw [hlenY, tagArray_length]; omega)
    (by rw [hlenY, tagArray_length]; rcases hpw_57 with h | h <;> [left; right] <;> omega)
    (by rw [hlenY, tagArray_length]; rcases hpw_05 with h | h <;> [right; left] <;> omega)
    () cfg₃ hwf₃ hdsY₃ hdsT₃
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  rw [hside2] at hds2₄ hout₄
  have hdsT₄ : DiskSlice cfg₄.disk B b0.val (tagArray W G v) :=
    hdsT₃.frame_unchanged fun r hr => hout₄ _ (by
      rw [tagArray_length] at hr; rw [hlen2]; rcases hpw_05 with h | h <;> [left; right] <;> omega)
  have hdsN₄ : DiskSlice cfg₄.disk B b4.val (adjElemList W G v) :=
    hdsN₃.frame_unchanged fun r hr => hout₄ _ (by
      rw [adjElemList_length] at hr; rw [hlen2]; have := (numBlocks_mono (B :=
        B) hdeg_le).trans hS_n
      rcases hpw_45 with h | h <;> [left; right] <;> omega)
  -- Step 8: fold findSameSideStep over list2 at b5
  obtain ⟨fr₅, hrun₅⟩ := emScanFold_run hB (by omega) (findSameSideStep (W := W))
    (base := b5) (xs := list2)
    (by rw [hlen2]; have := numBlocks_le_self (B := B) (N := 2 * G.edgeFinset.card) hB; omega)
    none cfg₄ hwf₄ hds2₄
  let cfg₅ : EMConfig W (M / B) := ⟨fr₅, cfg₄.disk⟩
  -- Characterize elements of list2
  have hmem2 : ∀ e : EMElem W, e ∈ list2 ↔
      ∃ a b : Fin n, G.Adj a b ∧
        e = mkElem W a.val b.val (if G.Adj v a then 1 else 0) (if G.Adj v b then 1 else 0) := by
    intro e
    simp only [list2, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy1 := hpermY.subset hy
      simp only [list1, List.mem_map] at hy1
      obtain ⟨d, hd, rfl⟩ := hy1
      obtain ⟨a, b, hab, rfl⟩ := (mem_dirEdgeArray_iff G).mp hd
      refine ⟨a, b, hab, ?_⟩
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W),
        a.isLt, b.isLt, ↓reduceDIte, Fin.eta]
      have hf2 : (finOfNat W (if G.Adj v a then 1 else 0)).val =
          if G.Adj v a then 1 else 0 := finOfNat_val (by split_ifs <;> omega)
      rw [hf2]
    · rintro ⟨a, b, hab, rfl⟩
      have hd : mkElem W a.val b.val 0 0 ∈ dirEdgeArray W G :=
        (mem_dirEdgeArray_iff G).mpr ⟨a, b, hab, rfl⟩
      let y := mkElem W b.val a.val (if G.Adj v a then 1 else 0) 0
      have hy1 : y ∈ list1 := by
        simp only [list1, List.mem_map]
        refine ⟨mkElem W a.val b.val 0 0, hd, ?_⟩
        simp [y, finOfNat_val (by omega : a.val < W), finOfNat_val (by omega : b.val < W),
          a.isLt, Fin.eta]
      refine ⟨y, hpermY.mem_iff.mpr hy1, ?_⟩
      simp only [y, mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W),
        b.isLt, ↓reduceDIte, Fin.eta]
      have hf2 : (finOfNat W (if G.Adj v a then 1 else 0)).val =
          if G.Adj v a then 1 else 0 := finOfNat_val (by split_ifs <;> omega)
      rw [hf2]
  have hspec := foldl_findSameSide_spec list2
  set res := list2.foldl (findSameSideStep (W := W)) none
  have hfn_nb : ∀ len (hle : len ≤ 2 * G.edgeFinset.card + n + 1),
      finOfNat W (numBlocks B len) =
        ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  have hrun₂' := hrun₂; simp only [dirEdgeArray_length, tagArray_length, hside1, hlen1] at hrun₂'
  have hrun₃' := hrun₃; simp only [hlen1] at hrun₃'
  have hrun₄' := hrun₄; simp only [hlenY, tagArray_length, hside2, hlen2] at hrun₄'
  have hrun₅' := hrun₅; simp only [hlen2] at hrun₅'
  have hio_mid : (numBlocks B (2 * G.edgeFinset.card) + numBlocks B n +
      numBlocks B (2 * G.edgeFinset.card)) + io₃ +
      ((numBlocks B (2 * G.edgeFinset.card) + numBlocks B n +
        numBlocks B (2 * G.edgeFinset.card)) + numBlocks B (2 * G.edgeFinset.card)) ≤
      15 * sortIO M B (n + 2 * G.edgeFinset.card + 1) := by
    have h1 := scanIO_le_sortIO M B (n + 2 * G.edgeFinset.card + 1)
    have h2 := sortIO_mono (M := M) (B := B)
      (show 2 * G.edgeFinset.card ≤ n + 2 * G.edgeFinset.card + 1 by omega)
    have h3 := (numBlocks_le_scanIO B (2 * G.edgeFinset.card)).trans
      ((scanIO_mono (B := B) (by omega)).trans h1)
    have h4 := (numBlocks_le_scanIO B n).trans ((scanIO_mono (B := B) (by omega)).trans h1)
    rw [hlen1] at hio₃
    omega
  let inp : BipChkIn W :=
    ((ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ⟨v.val, by omega⟩),
      (b0, b4, b5, b6, b7, b8))
  let st1 := (inp, (⟨G.degree v, by omega⟩ : Fin W), (⟨n - G.degree v, by omega⟩ : Fin W))
  have hrun_mid : (emCheckMaxDegBipMid (W := W) (M := M) (B := B) hF).Run st1 cfg₁ st1 cfg₃
      ((numBlocks B (2 * G.edgeFinset.card) + numBlocks B n +
        numBlocks B (2 * G.edgeFinset.card)) + io₃) := by
    dsimp only [emCheckMaxDegBipMid]
    refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := st1) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B (2 * G.edgeFinset.card) + numBlocks B n +
        numBlocks B (2 * G.edgeFinset.card))]
      refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
      simp only [st1, inp, hfn_nb (2 * G.edgeFinset.card) (by omega), hfn_nb n (by omega)]
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂') (EMProg.run_pure _ _ cfg₂)
    · rw [← Nat.zero_add io₃]
      refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
      simp only [st1, inp, hfn_nb (2 * G.edgeFinset.card) (by omega)]
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃') (EMProg.run_pure _ _ cfg₃)
  have hrun_fin : (emCheckMaxDegBipFin (W := W) (M := M) (B := B) hF).Run st1 cfg₃
      (⟨G.degree v, by omega⟩, ⟨n - G.degree v, by omega⟩, res) cfg₅
      ((numBlocks B (2 * G.edgeFinset.card) + numBlocks B n +
        numBlocks B (2 * G.edgeFinset.card)) + numBlocks B (2 * G.edgeFinset.card)) := by
    dsimp only [emCheckMaxDegBipFin]
    refine EMProg.run_comp hwf₃ (cfg₁ := cfg₄) (c := st1) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B (2 * G.edgeFinset.card) + numBlocks B n +
        numBlocks B (2 * G.edgeFinset.card))]
      refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
      simp only [st1, inp, hfn_nb (2 * G.edgeFinset.card) (by omega), hfn_nb n (by omega)]
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄') (EMProg.run_pure _ _ cfg₄)
    · rw [← Nat.zero_add (numBlocks B (2 * G.edgeFinset.card))]
      refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
      simp only [st1, inp, hfn_nb (2 * G.edgeFinset.card) (by omega)]
      change EMProg.Run _ _ _ _ _ (numBlocks B (2 * G.edgeFinset.card) + 0)
      exact EMProg.run_comp hwf₄ (EMProg.run_first _ hrun₅') (EMProg.run_pure _ _ cfg₅)
  refine ⟨res, cfg₅, _, EMProg.run_comp hwf₁ hrun_mid hrun_fin, hio_mid, ?_, ?_, ?_,
    hdsT₄, hdsN₄, fun a ha => ?_⟩
  · intro hnone
    refine ⟨disjoint_compl_right, fun {a b} hab => ?_⟩
    have hmem := (hmem2 _).mpr ⟨a, b, hab, rfl⟩
    have ⟨hn11, hn00⟩ := hspec.1 hnone _ hmem
    simp only [mkElem_eq_mk,
      finOfNat_val (by split_ifs <;> omega : (if G.Adj v a then 1 else 0) < W),
      finOfNat_val (by split_ifs <;> omega : (if G.Adj v b then 1 else 0) < W)] at hn11 hn00
    by_cases ha : G.Adj v a <;> by_cases hb : G.Adj v b
    · simp [ha, hb] at hn11
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · simp [ha, hb] at hn00
  · intro xF yF hsome
    obtain ⟨e, he, h0, h1, h2, h3⟩ := hspec.2.1 xF yF hsome
    obtain ⟨a, b, hab, rfl⟩ := (hmem2 e).mp he
    simp only [mkElem_eq_mk,
      finOfNat_val (by split_ifs <;> omega : (if G.Adj v a then 1 else 0) < W),
      finOfNat_val (by split_ifs <;> omega : (if G.Adj v b then 1 else 0) < W)] at h2 h3
    have hva : G.Adj v a := by by_contra h; simp [h] at h2
    have hvb : G.Adj v b := by by_contra h; simp [h] at h3
    refine ⟨a, b, ?_, ?_, hva, hvb, hab⟩
    · rw [← h0]; exact (finOfNat_val (by omega)).symm
    · rw [← h1]; exact (finOfNat_val (by omega)).symm
  · intro xF yF hsome
    obtain ⟨hno11, e, he, h0, h1, h2, h3⟩ := hspec.2.2 xF yF hsome
    refine ⟨fun a b hva hvb hab => ?_, ?_⟩
    · have h := hno11 _ ((hmem2 _).mpr ⟨a, b, hab, rfl⟩)
      simp [hva, hvb, finOfNat_val (by omega : 1 < W)] at h
    · obtain ⟨a, b, hab, rfl⟩ := (hmem2 e).mp he
      simp only [mkElem_eq_mk,
        finOfNat_val (by split_ifs <;> omega : (if G.Adj v a then 1 else 0) < W),
        finOfNat_val (by split_ifs <;> omega : (if G.Adj v b then 1 else 0) < W)] at h2 h3
      have hnva : ¬ G.Adj v a := by intro h; simp [h] at h2
      have hnvb : ¬ G.Adj v b := by intro h; simp [h] at h3
      refine ⟨a, b, ?_, ?_, hnva, hnvb, hab⟩
      · rw [← h0]; exact (finOfNat_val (by omega)).symm
      · rw [← h1]; exact (finOfNat_val (by omega)).symm
  · change cfg₄.disk a = cfg₁.disk a
    have h5 := ha b5 (by simp); have h6 := ha b6 (by simp)
    have h7 := ha b7 (by simp); have h8 := ha b8 (by simp)
    rw [hout₄ a (by rw [hlen2]; rcases h5 with h | h <;> [left; right] <;> omega),
      hout₃ a (by rw [hlen1]; rcases h7 with h | h <;> [left; right] <;> omega)
        (by rw [hlen1]; rcases h8 with h | h <;> [left; right] <;> omega),
      hout₂ a (by rw [hlen1]; rcases h6 with h | h <;> [left; right] <;> omega)]

theorem emCheckMaxDegBip_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (hnmW : 4 * n + 4 * G.edgeFinset.card + 2 < W)
    {ptrBase edgeBase b0 b4 b5 b6 b7 b8 : Fin W}
    (hdisj :
      let S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
      (∀ x ∈ ([b0, b4, b5, b6, b7, b8] : List (Fin W)),
        (x.val + S ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ x.val) ∧
        (x.val + S ≤ edgeBase.val ∨ edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ x.val)) ∧
      ([b0, b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun x y =>
        x.val + S ≤ y.val ∨ y.val + S ≤ x.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val) :
    ∃ (res : Option (Bool × Fin W × Fin W)) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emCheckMaxDegBip (W := W) (M := M) (B := B) hF).Run
        ((ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ⟨v.val, by omega⟩),
          (b0, b4, b5, b6, b7, b8)) cfg
        (⟨G.degree v, by
          have : G.degree v ≤ n := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact (Finset.card_le_univ _).trans (by simp)
          omega⟩, ⟨n - G.degree v, by omega⟩, res) cfg' io ∧
      io ≤ 30 * sortIO M B (n + 2 * G.edgeFinset.card + 1) ∧
      (res = none → G.IsBipartiteWith (G.neighborSet v) (G.neighborSet v)ᶜ) ∧
      (∀ xF yF, res = some (true, xF, yF) →
        ∃ x y : Fin n, x.val = xF.val ∧ y.val = yF.val ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) ∧
      (∀ xF yF, res = some (false, xF, yF) →
        (∀ a b : Fin n, G.Adj v a → G.Adj v b → ¬ G.Adj a b) ∧
        ∃ x y : Fin n, x.val = xF.val ∧ y.val = yF.val ∧
          ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ G.Adj x y) ∧
      DiskSlice cfg'.disk B b0.val (tagArray W G v) ∧
      DiskSlice cfg'.disk B b4.val (adjElemList W G v) ∧
      (∀ a,
        (∀ x ∈ ([b0, b4, b5, b6, b7, b8] : List (Fin W)),
          a < x.val ∨ x.val + numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hdsT₁, hdsN₁, hdir₁, hout₁⟩ :=
    emCheckMaxDegBipPre_run hB hF G v hnmW hdisj hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  obtain ⟨res, cfg₂, io₂, hrun₂, hio₂, hnone, htrue, hfalse, hdsT₂, hdsN₂, hout₂⟩ :=
    emCheckMaxDegBipPost_run hB hF G v hnmW hdisj.2 hwf₁ hdsT₁ hdsN₁ hdir₁
  have hsc := scanIO_le_sortIO M B (n + 2 * G.edgeFinset.card + 1)
  refine ⟨res, cfg₂, io₁ + io₂, EMProg.run_comp hwf hrun₁ hrun₂, by omega,
    hnone, htrue, hfalse, hdsT₂, hdsN₂, fun a ha => ?_⟩
  rw [hout₂ a (fun x hx => ha x (by simp at hx ⊢; tauto)),
    hout₁ a (fun x hx => ha x (by simp at hx ⊢; tauto))]


end Papers.arxiv_2210_13057
