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

public import Papers.arxiv_2210_13057.BipartiteSteps

import Mathlib.Tactic.Ring

/-!
# Section 3.4: External-Memory Bipartiteness Certification (`lem:cycle`)

Completes the deterministic `O(sort(n + m))`-I/O external-memory bipartiteness certifier of Lemma 4
(`lem_cycle`, `arXiv:2210.13057`) under standard Lean axioms (`1 ≤ B`, `8 ≤ M / B`):
- `emColorAndCheckBip` (`≤ 30 * sortIO M B (n + 1 + 2m)`): computes `eulerColor T rank` at slot `5`.
- `emWriteBipYes` (`2 * numBlocks B n ≤ 2 * scanIO B n`): writes `bipartiteCertArray W n col`.
- `emExtractOddCycle` (`≤ 30 * sortIO M B (n + 1 + 2m)`): writes `oddCycleCertArray W cyc`.
- `emCertifyBipartite` and **`lem_cycle`**: Lemma 4 (`main.tex`).
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Context tuple and first-order step wrappers -/

/-- Packed external-memory call context `((n, m_G, m_T), (ptrG, edgeG, ptrT, edgeT),
(certBase, scrBase))` for `emCertifyBipartite`. -/
abbrev BipCtx (W : ℕ) :=
  (Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W)

private theorem run_pure_first_map {W M B : ℕ} [NeZero W] {α β γ δ ε : Type}
    [BoundedCtrl W α] [BoundedCtrl W γ] [BoundedCtrl W δ]
    {p : EMProg W M B β γ} {f : α → δ × β} {g : δ × γ → ε}
    {a : α} {c : γ} {cfg cfg' : EMConfig W (M / B)} {io : ℕ}
    (hwf : cfg.WellFormed B) (hp : p.Run (f a).2 cfg c cfg' io) :
    ((EMProg.pure f).comp (p.first δ) |>.comp (EMProg.pure g)).Run
      a cfg (g ((f a).1, c)) cfg' io := by
  have h1 := EMProg.run_comp (io₁ := 0) (io₂ := io) hwf (EMProg.run_pure f a cfg)
    (EMProg.run_first δ hp)
  simpa only [Nat.zero_add, Nat.add_zero] using
    EMProg.run_comp hwf h1 (EMProg.run_pure g ((f a).1, c) cfg')

/-- First-order fold wrapper reading `(adjOffset T a, adjOffset T b)` from `ptrArray W T`. -/
@[expose]
def bipReadPtrABFold {W : ℕ} [NeZero W] :
    ((Fin W × Fin W) × (Fin W × Fin W × Fin W)) → EMElem W →
      ((Fin W × Fin W) × (Fin W × Fin W × Fin W))
  | (ab, st), e => (ab, bipReadPtrABStep ab.1 ab.2 st e)

/-- First-order fold wrapper reading `(cid ea, rank ea, clen ea, rank eb)` from
`cycleRankArray`. -/
@[expose]
def bipReadRankABFold {W : ℕ} :
    ((Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W)) → EMElem W →
      ((Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W))
  | (ab, st), e => (ab, bipReadRankABStep ab.1 ab.2 st e)

/-- First-order two-stream step tagging `(dirEdgeArray W T, cycleRankArray)` with
`(inArc, arcPos)` carrying `(cidA, rankA, P, posB)` in the accumulator. -/
@[expose]
def bipArcTagStep {W : ℕ} [NeZero W] :
    (Fin W × Fin W × Fin W × Fin W) → Option (EMElem W) → Option (EMElem W) →
      (Fin W × Fin W × Fin W × Fin W) × Bool × Bool × Option (EMElem W)
  | st, some a, some b => (st, true, true, bipArcTagFn st.1 st.2.1 st.2.2.1 st.2.2.2 a b)
  | st, some _, none => (st, true, false, none)
  | st, none, some _ => (st, false, true, none)
  | st, none, none => (st, false, false, none)

private theorem foldl_bipReadPtrABFold {W : ℕ} [NeZero W]
    (ab : Fin W × Fin W) (st : Fin W × Fin W × Fin W) (xs : List (EMElem W)) :
    xs.foldl (bipReadPtrABFold (W := W)) (ab, st) =
      (ab, xs.foldl (bipReadPtrABStep ab.1 ab.2) st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xt ih => exact ih (bipReadPtrABStep ab.1 ab.2 st x)

private theorem foldl_bipReadRankABFold {W : ℕ}
    (ab : Fin W × Fin W) (st : Fin W × Fin W × Fin W × Fin W) (xs : List (EMElem W)) :
    xs.foldl (bipReadRankABFold (W := W)) (ab, st) =
      (ab, xs.foldl (bipReadRankABStep ab.1 ab.2) st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xt ih => exact ih (bipReadRankABStep ab.1 ab.2 st x)

private theorem runTwoStream_bipArcTag {W : ℕ} [NeZero W]
    (st : Fin W × Fin W × Fin W × Fin W) (xs ys : List (EMElem W)) (hlen : xs.length = ys.length) :
    (runTwoStream (bipArcTagStep (W := W)) st xs ys).2 =
      (List.zipWith (bipArcTagFn st.1 st.2.1 st.2.2.1 st.2.2.2) xs ys).filterMap id := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [runTwoStream_nil_nil]
      | cons _ _ => simp at hlen
  | cons a atl ih =>
      cases ys with
      | nil => simp at hlen
      | cons b btl =>
          rw [runTwoStream_cons_cons]
          simp only [bipArcTagStep, Bool.true_or, ↓reduceIte, List.zipWith_cons_cons]
          have h := ih btl (by simpa using hlen)
          cases hf : bipArcTagFn st.1 st.2.1 st.2.2.1 st.2.2.2 a b <;> simp [h]

private theorem degree_pos_of_reachable_ne {n : ℕ} {T : SimpleGraph (Fin n)} [DecidableRel T.Adj]
    {a b : Fin n} (hr : T.Reachable a b) (hne : a ≠ b) : 0 < T.degree a := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ haw _ =>
      rw [← adjList_length]
      exact List.length_pos_of_mem ((mem_adjList T).mpr haw)

private theorem dirEdgeArray_pairwise_f0 {W n : ℕ} [NeZero W] (hnW : n < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (dirEdgeArray W G).Pairwise fun a b => a.f0.val ≤ b.f0.val := by
  rw [dirEdgeArray_eq_finRange, List.pairwise_map]
  refine (List.pairwise_lt_finRange _).imp ?_
  intro i j hij
  have hlex := dirEdgeEquiv_lex_lt G hij
  have hi : (mkElem W (dirEdgeEquiv G i).val.1.val (dirEdgeEquiv G i).val.2.val 0 0).f0.val =
      (dirEdgeEquiv G i).val.1.val := finOfNat_val (by omega)
  have hj : (mkElem W (dirEdgeEquiv G j).val.1.val (dirEdgeEquiv G j).val.2.val 0 0).f0.val =
      (dirEdgeEquiv G j).val.1.val := finOfNat_val (by omega)
  rw [hi, hj]
  rcases hlex with h1 | ⟨h1, _⟩ <;> omega

private theorem dirEdgeArray_mem_iff {W n : ℕ} [NeZero W]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : EMElem W) :
    e ∈ dirEdgeArray W G ↔ ∃ u v : Fin n, G.Adj u v ∧ e = mkElem W u.val v.val 0 0 := by
  rw [dirEdgeArray_eq_flatMap]
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, mem_adjList]
  constructor
  · rintro ⟨u, v, huv, rfl⟩; exact ⟨u, v, huv, rfl⟩
  · rintro ⟨u, v, huv, rfl⟩; exact ⟨u, v, huv, rfl⟩

/-! ### Phase 2 (`emColorAndCheckBip`) & YES-certificate write (`emWriteBipYes`) -/

/-- Phase 2: derives `bipartiteCertArray W n (eulerColor T rank)` at slot `5` from `ptrT` and
slot `4` (`cycleRankArray`), then annotates all directed edges of `G` with endpoint colors and
returns `(foundSameColor, aF, bF)`. Preserves slots `0..4`, `certBase`, and all inputs. -/
def emColorAndCheckBip {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (BipCtx W) (Bool × Fin W × Fin W) :=
  let hF1 : 0 < M / B := by omega
  let hF3 : 3 ≤ M / B := by omega
  let hF4 : 4 ≤ M / B := by omega
  let sl (ctx : BipCtx W) (idx : ℕ) : Fin W := bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 idx
  let qN (ctx : BipCtx W) : Fin W := finOfNat W (numBlocks B ctx.1.1.val)
  let qP (ctx : BipCtx W) : Fin W := finOfNat W (numBlocks B (ctx.1.1.val + 1))
  let qMG (ctx : BipCtx W) : Fin W := finOfNat W (numBlocks B (2 * ctx.1.2.1.val))
  let qMT (ctx : BipCtx W) : Fin W := finOfNat W (numBlocks B (2 * ctx.1.2.2.val))
  let z : Fin W := ⟨0, NeZero.pos W⟩
  let comb1 : EMElem W → EMElem W → EMElem W := fun v e => mkElem W e.f1.val e.f0.val v.f1.val 0
  let comb2 : EMElem W → EMElem W → EMElem W :=
    fun v e => mkElem W e.f1.val e.f0.val e.f2.val v.f1.val
  let p1 : EMProg W M B (BipCtx W) (BipCtx W) :=
    EMProg.pure (fun ctx : BipCtx W => (ctx, (ctx.2.1.2.2.1, qP ctx, sl ctx 6, (false, z, z))))
    |>.comp ((emScanMap hF3 (bipPtrInfoStep (W := W))).first (BipCtx W))
    |>.comp (EMProg.pure Prod.fst)
  let p2 : EMProg W M B (BipCtx W) (BipCtx W) :=
    EMProg.pure (fun ctx : BipCtx W => (ctx, (sl ctx 6, qN ctx, sl ctx 4, qMT ctx, sl ctx 5, ())))
    |>.comp ((emTwoStream hF4 (bipColorJoinStep (W := W))).first (BipCtx W))
    |>.comp (EMProg.pure Prod.fst)
  let p3 : EMProg W M B (BipCtx W) (BipCtx W) :=
    EMProg.pure (fun ctx : BipCtx W =>
      (ctx, (ctx.2.1.1, qP ctx, ctx.2.1.2.1, qMG ctx, sl ctx 6, (false, z, z))))
    |>.comp ((emTwoStream hF4 (matDirStep (W := W))).first (BipCtx W))
    |>.comp (EMProg.pure Prod.fst)
  let p4 : EMProg W M B (BipCtx W) (BipCtx W) :=
    EMProg.pure (fun ctx : BipCtx W => (ctx, (sl ctx 6, qMG ctx, sl ctx 5, qN ctx, sl ctx 7, ())))
    |>.comp ((emTwoStream hF4 (bipAnnotJoinStep comb1)).first (BipCtx W))
    |>.comp (EMProg.pure Prod.fst)
  let p5 : EMProg W M B (BipCtx W) (BipCtx W) :=
    EMProg.pure (fun ctx : BipCtx W => (ctx, (sl ctx 7, qMG ctx, sl ctx 9, sl ctx 8)))
    |>.comp ((emSort (leF0 (W := W))).first (BipCtx W))
    |>.comp (EMProg.pure Prod.fst)
  let p6 : EMProg W M B (BipCtx W) (BipCtx W) :=
    EMProg.pure (fun ctx : BipCtx W => (ctx, (sl ctx 8, qMG ctx, sl ctx 5, qN ctx, sl ctx 7, ())))
    |>.comp ((emTwoStream hF4 (bipAnnotJoinStep comb2)).first (BipCtx W))
    |>.comp (EMProg.pure Prod.fst)
  let p7 : EMProg W M B (BipCtx W) (Bool × Fin W × Fin W) :=
    EMProg.pure (fun ctx : BipCtx W => (sl ctx 7, qMG ctx, (false, z, z)))
    |>.comp (emScanFold hF1 (bipSameColorStep (W := W)))
  p1.comp (p2.comp (p3.comp (p4.comp (p5.comp (p6.comp p7)))))

theorem emColorAndCheckBip_run {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF8 : 8 ≤ M / B) (hW2 : 2 ≤ W)
    {n : ℕ} {G T : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTleG : T ≤ G)
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W)
    {ptrG edgeG ptrT edgeT certBase scrBase : Fin W}
    (hscrW : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) < W)
    (hdisjPG : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ ptrG.val ∨
      ptrG.val + numBlocks B (n + 1) ≤ scrBase.val)
    (hdisjEG : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ edgeG.val ∨
      edgeG.val + numBlocks B (2 * G.edgeFinset.card) ≤ scrBase.val)
    (hdisjPT : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ ptrT.val ∨
      ptrT.val + numBlocks B (n + 1) ≤ scrBase.val)
    {cid rank clen : Fin (2 * T.edgeFinset.card) → ℕ}
    (hrankW : ∀ i, rank i < W)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrepG : AdjRowRep W B G cfg.disk ptrG.val edgeG.val)
    (hptrT : DiskSlice cfg.disk B ptrT.val (ptrArray W T))
    (hcr4 : DiskSlice cfg.disk B
      (scrBase.val + 4 * (2 * numBlocks B (n + 1 + 2 * G.edgeFinset.card)))
      (cycleRankArray W (2 * T.edgeFinset.card) cid rank clen)) :
    let Q := numBlocks B (n + 1 + 2 * G.edgeFinset.card)
    let ctx : BipCtx W :=
      ((⟨n, by omega⟩, ⟨G.edgeFinset.card, by omega⟩,
        ⟨T.edgeFinset.card, by have := card_edgeFinset_le_of_le hTleG; omega⟩),
       (ptrG, edgeG, ptrT, edgeT), (certBase, scrBase))
    ∃ (res : Bool × Fin W × Fin W) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emColorAndCheckBip (W := W) (M := M) (B := B) hF8).Run ctx cfg res cfg' io ∧
      io ≤ 30 * sortIO M B (n + 1 + 2 * G.edgeFinset.card) ∧
      DiskSlice cfg'.disk B (scrBase.val + 5 * (2 * Q))
        (bipartiteCertArray W n (eulerColor T rank)) ∧
      (res.1 = false → ∀ u v : Fin n, G.Adj u v → eulerColor T rank u ≠ eulerColor T rank v) ∧
      (res.1 = true → ∃ (ha : res.2.1.val < n) (hb : res.2.2.val < n),
        G.Adj ⟨res.2.1.val, ha⟩ ⟨res.2.2.val, hb⟩ ∧
        eulerColor T rank ⟨res.2.1.val, ha⟩ = eulerColor T rank ⟨res.2.2.val, hb⟩) ∧
      (∀ a, a < scrBase.val + 5 * (2 * Q) ∨ scrBase.val + 20 * Q ≤ a →
        cfg'.disk a = cfg.disk a) := by
  let L := 2 * T.edgeFinset.card
  let mG := 2 * G.edgeFinset.card
  set N := n + 1 + 2 * G.edgeFinset.card
  set Q := numBlocks B N
  have hmT_le : T.edgeFinset.card ≤ G.edgeFinset.card := card_edgeFinset_le_of_le hTleG
  have hqN_le : numBlocks B n ≤ Q := numBlocks_mono (by omega)
  have hqP_le : numBlocks B (n + 1) ≤ Q := numBlocks_mono (by omega)
  have hqMG_le : numBlocks B mG ≤ Q := numBlocks_mono (by omega)
  have hqMT_le : numBlocks B L ≤ Q := numBlocks_mono (by omega)
  have hQ_le_scan : Q ≤ scanIO B N := numBlocks_le_scanIO B N
  have hscan_le_sort : scanIO B N ≤ sortIO M B N := by
    exact scanIO_le_sortIO _ _ _
  let nF : Fin W := ⟨n, by omega⟩
  let mGF : Fin W := ⟨G.edgeFinset.card, by omega⟩
  let mTF : Fin W := ⟨T.edgeFinset.card, by omega⟩
  let ctx : BipCtx W := ((nF, mGF, mTF), (ptrG, edgeG, ptrT, edgeT), (certBase, scrBase))
  let slF (idx : ℕ) : Fin W := bipSlot B nF mGF scrBase idx
  have hsl_val : ∀ idx ≤ 10, (slF idx).val = scrBase.val + idx * (2 * Q) := fun idx hidx =>
    finOfNat_val (by
      change scrBase.val + idx * (2 * Q) < W
      have : idx * (2 * Q) ≤ 20 * Q := by nlinarith
      omega)
  have hfn_qN : finOfNat W (numBlocks B n) =
      ⟨numBlocks B n, by have := numBlocks_le_self (B := B) (N := n) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n) hB; omega))
  have hfn_qP : finOfNat W (numBlocks B (n + 1)) =
      ⟨numBlocks B (n + 1), by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega))
  have hfn_qMG : finOfNat W (numBlocks B mG) =
      ⟨numBlocks B mG, by have := numBlocks_le_self (B := B) (N := mG) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := mG) hB; omega))
  have hfn_qMT : finOfNat W (numBlocks B L) =
      ⟨numBlocks B L, by have := numBlocks_le_self (B := B) (N := L) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := L) hB; omega))
  let col := eulerColor T rank
  let colVal (u : Fin n) : ℕ := if col u then 1 else 0
  let comb1 : EMElem W → EMElem W → EMElem W := fun v e => mkElem W e.f1.val e.f0.val v.f1.val 0
  let comb2 : EMElem W → EMElem W → EMElem W :=
    fun v e => mkElem W e.f1.val e.f0.val e.f2.val v.f1.val
  -- Step 1: ptrT -> s6 (vInfo)
  obtain ⟨cfg₁, hrun₁, hds₁, hpres₁⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) (bipPtrInfoStep (W := W))
      (inBase := ptrT) (outBase := slF 6) (xs := ptrArray W T)
      (by rw [ptrArray_length]; omega)
      (by rw [ptrArray_length, hsl_val 6 (by omega)]
          rcases hdisjPT with h | h <;> [left; right] <;> omega)
      (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) cfg hwf hptrT
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hvInfo_eq := stepBlock_bipPtrInfo (W := W) (by omega) T (by omega)
  rw [hvInfo_eq] at hds₁
  let vInfo := (List.finRange n).map fun u => mkElem W u.val (adjOffset T u.val) (T.degree u) 0
  have hvInfo_len : vInfo.length = n := by simp [vInfo]
  have hcr4_1 : DiskSlice cfg₁.disk B (slF 4).val (cycleRankArray W L cid rank clen) := by
    rw [hsl_val 4 (by omega)]
    intro j hj; rw [← hcr4 j hj]
    rw [cycleRankArray_length] at hj
    exact hpres₁ _ (by rw [hvInfo_eq, List.length_map, List.length_finRange,
      hsl_val 6 (by omega)]; left; omega)
  -- Step 2: join (s6, s4) -> s5 (bipartiteCertArray W n col)
  obtain ⟨cfg₂, hrun₂, hds₂, hpres₂⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (bipColorJoinStep (W := W))
      (baseL := slF 6) (baseR := slF 4) (outBase := slF 5)
      (xs := vInfo) (ys := cycleRankArray W L cid rank clen)
      (by rw [hvInfo_len, cycleRankArray_length]; omega)
      (by rw [hvInfo_len, cycleRankArray_length, hsl_val 5 (by omega), hsl_val 6 (by omega)]
          have : numBlocks B (n + L) ≤ Q := numBlocks_mono (by omega)
          left; omega)
      (by rw [hvInfo_len, cycleRankArray_length, hsl_val 4 (by omega), hsl_val 5 (by omega)]
          right; omega)
      () cfg₁ hwf₁ hds₁ hcr4_1
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hcol_eq : (runTwoStream (bipColorJoinStep (W := W)) () vInfo
      (cycleRankArray W L cid rank clen)).2 = bipartiteCertArray W n col :=
    runTwoStream_bipColorJoin (W := W) (cid := cid) (clen := clen) (by omega) T (by omega) hrankW
  rw [hcol_eq] at hds₂
  have hrepG₂ : AdjRowRep W B G cfg₂.disk ptrG.val edgeG.val := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [ptrArray_length] at hj
      rw [hpres₂ _ (by
            rw [hcol_eq, bipartiteCertArray_length, hsl_val 5 (by omega)]
            rcases hdisjPG with h | h <;> [right; left] <;> omega),
          hpres₁ _ (by
            rw [hvInfo_eq, List.length_map, List.length_finRange, hsl_val 6 (by omega)]
            rcases hdisjPG with h | h <;> [right; left] <;> omega)]
      exact hrepG.1 j (by rw [ptrArray_length]; exact hj)
    · rw [edgeArray_length] at hj
      rw [hpres₂ _ (by
            rw [hcol_eq, bipartiteCertArray_length, hsl_val 5 (by omega)]
            rcases hdisjEG with h | h <;> [right; left] <;> omega),
          hpres₁ _ (by
            rw [hvInfo_eq, List.length_map, List.length_finRange, hsl_val 6 (by omega)]
            rcases hdisjEG with h | h <;> [right; left] <;> omega)]
      exact hrepG.2 j (by rw [edgeArray_length]; exact hj)
  -- Step 3: materialize dirEdgeArray W G at s6
  have hqN_eq : numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ Q := le_rfl
  have hq2mG_le : numBlocks B (2 * G.edgeFinset.card) ≤ Q := hqMG_le
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hds₃, hpres₃⟩ :=
    emMaterializeDirEdges_run hB (by omega : 4 ≤ M / B) G (by omega)
      (outBase := slF 6)
      (by rw [hsl_val 6 (by omega)]; rcases hdisjPG with h | h <;> [left; right] <;> omega)
      (by rw [hsl_val 6 (by omega)]; rcases hdisjEG with h | h <;> [left; right] <;> omega)
      hwf₂ hrepG₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have hcol5_3 : DiskSlice cfg₃.disk B (slF 5).val (bipartiteCertArray W n col) := by
    intro j hj; rw [← hds₂ j hj]; rw [bipartiteCertArray_length] at hj
    exact hpres₃ _ (by rw [hsl_val 5 (by omega), hsl_val 6 (by omega)]; left; omega)
  -- Step 4: attach col u via bipAnnotJoinStep comb1 ((s6, s5) -> s7)
  obtain ⟨cfg₄, hrun₄, hds₄, hpres₄⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (bipAnnotJoinStep comb1)
      (baseL := slF 6) (baseR := slF 5) (outBase := slF 7)
      (xs := dirEdgeArray W G) (ys := bipartiteCertArray W n col)
      (by rw [dirEdgeArray_length, bipartiteCertArray_length]; omega)
      (by rw [dirEdgeArray_length, bipartiteCertArray_length, hsl_val 6 (by omega),
          hsl_val 7 (by omega)]
          have : numBlocks B (2 * G.edgeFinset.card + n) ≤ Q := numBlocks_mono (by omega)
          right; omega)
      (by rw [dirEdgeArray_length, bipartiteCertArray_length, hsl_val 5 (by omega),
          hsl_val 7 (by omega)]; right; omega)
      () cfg₃ hwf₃ hds₃ hcol5_3
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  have hdir_lt : ∀ e ∈ dirEdgeArray W G, e.f0.val < n := fun e he => by
    obtain ⟨u, v, _, rfl⟩ := (dirEdgeArray_mem_iff G e).mp he
    simp only [mkElem_eq_mk,
      finOfNat_val (by omega : u.val < W)]; exact u.isLt
  have hpass1_eq : (runTwoStream (bipAnnotJoinStep comb1) () (dirEdgeArray W G)
      (bipartiteCertArray W n col)).2 =
      (dirEdgeArray W G).map fun e =>
        if h : e.f0.val < n then
          comb1 (mkElem W e.f0.val (colVal ⟨e.f0.val, h⟩) 0 0) e
        else e :=
    runTwoStream_bipAnnotJoin (W := W) (by omega) comb1 colVal hdir_lt
      (dirEdgeArray_pairwise_f0 (by omega) G)
  let list4 := (runTwoStream (bipAnnotJoinStep comb1) () (dirEdgeArray W G)
      (bipartiteCertArray W n col)).2
  have hlist4_len : list4.length = mG := by
    dsimp only [list4]; rw [hpass1_eq, List.length_map, dirEdgeArray_length]
  have hcomb1_eval : ∀ u v : Fin n,
      (if h : (mkElem W u.val v.val 0 0).f0.val < n then
        comb1 (mkElem W (mkElem W u.val v.val 0 0).f0.val
          (colVal ⟨(mkElem W u.val v.val 0 0).f0.val, h⟩) 0 0)
          (mkElem W u.val v.val 0 0)
      else mkElem W u.val v.val 0 0) = mkElem W v.val u.val (colVal u) 0 := fun u v => by
    have hf0 : (mkElem W u.val v.val 0 0).f0.val = u.val := finOfNat_val (by omega)
    have hf1 : (mkElem W u.val v.val 0 0).f1.val = v.val := finOfNat_val (by omega)
    have hcv : (mkElem W u.val (colVal u) 0 0).f1.val = colVal u :=
      finOfNat_val (by dsimp only [colVal]; split_ifs <;> omega)
    split_ifs with h
    · dsimp only [comb1]
      have hfin : (⟨(mkElem W u.val v.val 0 0).f0.val, h⟩ : Fin n) = u := Fin.ext hf0
      rw [hfin, hf0, hf1, hcv]
    · exfalso; exact h (by rw [hf0]; exact u.isLt)
  have hlist4_mem : ∀ x ∈ list4, ∃ u v : Fin n,
      G.Adj u v ∧ x = mkElem W v.val u.val (colVal u) 0 := fun x hx => by
    dsimp only [list4] at hx; rw [hpass1_eq, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx; obtain ⟨u, v, huv, rfl⟩ := (dirEdgeArray_mem_iff G e).mp he
    exact ⟨u, v, huv, hcomb1_eval u v⟩
  have hlist4_all : ∀ u v : Fin n, G.Adj u v →
      mkElem W v.val u.val (colVal u) 0 ∈ list4 := fun u v huv => by
    dsimp only [list4]; rw [hpass1_eq, List.mem_map]
    exact ⟨mkElem W u.val v.val 0 0, (dirEdgeArray_mem_iff G _).mpr ⟨u, v, huv, rfl⟩,
      hcomb1_eval u v⟩
  -- Step 5: sort s7 -> s8 (scratch s9) by leF0
  obtain ⟨ys₅, cfg₅, io₅, hrun₅, hio₅, hperm₅, hpw₅, hds₅, hpres₅⟩ :=
    emSort_run hB (by omega : 6 ≤ M / B) (leF0 (W := W)) leF0_trans leF0_total
      (inBase := slF 7) (scratchBase := slF 9) (outBase := slF 8) (xs := list4)
      (by rw [hlist4_len]; omega)
      (by rw [hlist4_len, hsl_val 7 (by omega), hsl_val 8 (by omega)]; right; omega)
      (by rw [hlist4_len, hsl_val 7 (by omega), hsl_val 9 (by omega)]; right; omega)
      (by rw [hlist4_len, hsl_val 8 (by omega), hsl_val 9 (by omega)]; left; omega)
      hwf₄ hds₄
  have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
  have hys₅_len : ys₅.length = mG := by rw [hperm₅.length_eq, hlist4_len]
  have hcol5_5 : DiskSlice cfg₅.disk B (slF 5).val (bipartiteCertArray W n col) := by
    intro j hj; rw [← hcol5_3 j hj]; rw [bipartiteCertArray_length] at hj
    rw [hpres₅ _ (by rw [hlist4_len, hsl_val 5 (by omega), hsl_val 8 (by omega)]; left; omega)
          (by rw [hlist4_len, hsl_val 5 (by omega), hsl_val 9 (by omega)]; left; omega),
        hpres₄ _ (by rw [show (runTwoStream _ _ _ _).2.length = mG from hlist4_len,
          hsl_val 5 (by omega), hsl_val 7 (by omega)]; left; omega)]
  -- Step 6: attach col v via bipAnnotJoinStep comb2 ((s8, s5) -> s7)
  obtain ⟨cfg₆, hrun₆, hds₆, hpres₆⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (bipAnnotJoinStep comb2)
      (baseL := slF 8) (baseR := slF 5) (outBase := slF 7)
      (xs := ys₅) (ys := bipartiteCertArray W n col)
      (by rw [hys₅_len, bipartiteCertArray_length]; omega)
      (by rw [hys₅_len, bipartiteCertArray_length, hsl_val 7 (by omega), hsl_val 8 (by omega)]
          have : numBlocks B (mG + n) ≤ Q := numBlocks_mono (by omega)
          left; omega)
      (by rw [hys₅_len, bipartiteCertArray_length, hsl_val 5 (by omega), hsl_val 7 (by omega)]
          right; omega)
      () cfg₅ hwf₅ hds₅ hcol5_5
  have hwf₆ : cfg₆.WellFormed B := hrun₆.wellFormed hwf₅
  have hys₅_lt : ∀ x ∈ ys₅, x.f0.val < n := fun x hx => by
    obtain ⟨u, v, _, rfl⟩ := hlist4_mem x (hperm₅.subset hx)
    simp only [mkElem_eq_mk,
      finOfNat_val (by omega : v.val < W)]; exact v.isLt
  have hys₅_mono : ys₅.Pairwise fun a b => a.f0.val ≤ b.f0.val :=
    hpw₅.imp fun h => by simpa only [leF0_eq_true] using h
  have hpass2_eq : (runTwoStream (bipAnnotJoinStep comb2) () ys₅
      (bipartiteCertArray W n col)).2 =
      ys₅.map fun e =>
        if h : e.f0.val < n then
          comb2 (mkElem W e.f0.val (colVal ⟨e.f0.val, h⟩) 0 0) e
        else e :=
    runTwoStream_bipAnnotJoin (W := W) (by omega) comb2 colVal hys₅_lt hys₅_mono
  let list6 := (runTwoStream (bipAnnotJoinStep comb2) () ys₅ (bipartiteCertArray W n col)).2
  have hlist6_len : list6.length = mG := by
    dsimp only [list6]; rw [hpass2_eq, List.length_map, hys₅_len]
  have hcomb2_eval : ∀ u v : Fin n,
      (if h : (mkElem W v.val u.val (colVal u) 0).f0.val < n then
        comb2 (mkElem W (mkElem W v.val u.val (colVal u) 0).f0.val
          (colVal ⟨(mkElem W v.val u.val (colVal u) 0).f0.val, h⟩) 0 0)
          (mkElem W v.val u.val (colVal u) 0)
      else mkElem W v.val u.val (colVal u) 0) =
      mkElem W u.val v.val (colVal u) (colVal v) := fun u v => by
    have hf0 : (mkElem W v.val u.val (colVal u) 0).f0.val = v.val := finOfNat_val (by omega)
    have hf1 : (mkElem W v.val u.val (colVal u) 0).f1.val = u.val := finOfNat_val (by omega)
    have hf2 : (mkElem W v.val u.val (colVal u) 0).f2.val = colVal u :=
      finOfNat_val (by dsimp only [colVal]; split_ifs <;> omega)
    have hcv : (mkElem W v.val (colVal v) 0 0).f1.val = colVal v :=
      finOfNat_val (by dsimp only [colVal]; split_ifs <;> omega)
    split_ifs with h
    · dsimp only [comb2]
      have hfin : (⟨(mkElem W v.val u.val (colVal u) 0).f0.val, h⟩ : Fin n) = v := Fin.ext hf0
      rw [hfin, hf0, hf1, hf2, hcv]
    · exfalso; exact h (by rw [hf0]; exact v.isLt)
  have hlist6_mem : ∀ x ∈ list6, ∃ u v : Fin n,
      G.Adj u v ∧ x = mkElem W u.val v.val (colVal u) (colVal v) := fun x hx => by
    dsimp only [list6] at hx; rw [hpass2_eq, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx; obtain ⟨u, v, huv, rfl⟩ := hlist4_mem e (hperm₅.subset he)
    exact ⟨u, v, huv, hcomb2_eval u v⟩
  have hlist6_all : ∀ u v : Fin n, G.Adj u v →
      mkElem W u.val v.val (colVal u) (colVal v) ∈ list6 := fun u v huv => by
    dsimp only [list6]; rw [hpass2_eq, List.mem_map]
    exact ⟨mkElem W v.val u.val (colVal u) 0, hperm₅.symm.subset (hlist4_all u v huv),
      hcomb2_eval u v⟩
  -- Step 7: fold bipSameColorStep on s7
  obtain ⟨frames₇, hrun₇⟩ :=
    emScanFold_run hB (by omega : 0 < M / B) (bipSameColorStep (W := W))
      (base := slF 7) (xs := list6)
      (by rw [hlist6_len]; have := numBlocks_le_self (B := B) (N := mG) hB; omega)
      (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) cfg₆ hwf₆ hds₆
  let cfg₇ : EMConfig W (M / B) := ⟨frames₇, cfg₆.disk⟩
  let res := list6.foldl (bipSameColorStep (W := W)) (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
  have hfold := foldl_bipSameColor (W := W) list6
  have hcol5_final : DiskSlice cfg₇.disk B (scrBase.val + 5 * (2 * Q))
      (bipartiteCertArray W n col) := by
    rw [← hsl_val 5 (by omega)]
    intro j hj; rw [← hcol5_5 j hj]; rw [bipartiteCertArray_length] at hj
    exact hpres₆ _ (by rw [show (runTwoStream _ _ _ _).2.length = mG from hlist6_len,
      hsl_val 5 (by omega), hsl_val 7 (by omega)]; left; omega)
  -- Semantic soundness of res
  have hres_false : res.1 = false →
      ∀ u v : Fin n, G.Adj u v → col u ≠ col v := fun hf u v huv heq => by
    have hne := hfold.1 hf _ (hlist6_all u v huv)
    exact hne (by simp only [mkElem_eq_mk, colVal, heq])
  have hres_true : res.1 = true →
      ∃ (ha : res.2.1.val < n) (hb : res.2.2.val < n),
        G.Adj ⟨res.2.1.val, ha⟩ ⟨res.2.2.val, hb⟩ ∧
        col ⟨res.2.1.val, ha⟩ = col ⟨res.2.2.val, hb⟩ := fun ht => by
    obtain ⟨e, he, h23, ha_eq, hb_eq⟩ := hfold.2 ht
    obtain ⟨u, v, huv, rfl⟩ := hlist6_mem e he
    have hu_v : res.2.1.val = u.val := by rw [ha_eq]; exact finOfNat_val (by omega)
    have hv_v : res.2.2.val = v.val := by rw [hb_eq]; exact finOfNat_val (by omega)
    have ha : res.2.1.val < n := by omega
    have hb : res.2.2.val < n := by omega
    have hfa : (⟨res.2.1.val, ha⟩ : Fin n) = u := Fin.ext hu_v
    have hfb : (⟨res.2.2.val, hb⟩ : Fin n) = v := Fin.ext hv_v
    refine ⟨ha, hb, by rw [hfa, hfb]; exact huv, ?_⟩
    rw [hfa, hfb]
    have hval := congrArg Fin.val h23
    simp only [mkElem_eq_mk,
      finOfNat_val (by dsimp only [colVal]; split_ifs <;> omega : colVal u < W),
      finOfNat_val (by dsimp only [colVal]; split_ifs <;> omega : colVal v < W)] at hval
    dsimp only [colVal] at hval
    cases hu : col u <;> cases hv : col v <;> simp_all
  -- Assemble Run and I/O bound
  let ioTot := (numBlocks B (n + 1) + numBlocks B n) +
    ((numBlocks B n + numBlocks B L + numBlocks B n) +
      (io₃ + ((numBlocks B mG + numBlocks B n + numBlocks B mG) +
        (io₅ + ((numBlocks B mG + numBlocks B n + numBlocks B mG) + numBlocks B mG)))))
  have hio_bound : ioTot ≤ 30 * sortIO M B N := by
    have hio3_le : io₃ ≤ 3 * scanIO B N := by
      have : n + 2 * G.edgeFinset.card + 1 = N := by omega
      rwa [this] at hio₃
    have hio5_le : io₅ ≤ 6 * sortIO M B N := by
      rw [hlist4_len] at hio₅
      exact hio₅.trans (Nat.mul_le_mul_left 6 (sortIO_mono (by omega)))
    dsimp only [ioTot]; omega
  have hrun_all : (emColorAndCheckBip (W := W) (M := M) (B := B) hF8).Run
      ctx cfg res cfg₇ ioTot := by
    dsimp only [emColorAndCheckBip]
    have hp1 : (EMProg.pure (fun ctx : BipCtx W =>
        (ctx, (ctx.2.1.2.2.1, finOfNat W (numBlocks B (ctx.1.1.val + 1)),
          bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 6,
          (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
        |>.comp ((emScanMap (by omega : 3 ≤ M / B) (bipPtrInfoStep (W := W))).first (BipCtx W))
        |>.comp (EMProg.pure Prod.fst)).Run ctx cfg ctx cfg₁
        (numBlocks B (n + 1) + numBlocks B n) :=
      run_pure_first_fst hwf (by
        dsimp only [ctx, nF]; rw [hfn_qP]
        simpa only [ptrArray_length, hvInfo_eq, List.length_map, List.length_finRange] using hrun₁)
    have hp2 : (EMProg.pure (fun ctx : BipCtx W =>
        (ctx, (bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 6, finOfNat W (numBlocks B ctx.1.1.val),
          bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 4, finOfNat W (numBlocks B (2 * ctx.1.2.2.val)),
          bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 5, ())))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (bipColorJoinStep (W := W))).first (BipCtx W))
        |>.comp (EMProg.pure Prod.fst)).Run ctx cfg₁ ctx cfg₂
        (numBlocks B n + numBlocks B L + numBlocks B n) :=
      run_pure_first_fst hwf₁ (by
        dsimp only [ctx, nF, mTF]; rw [hfn_qN, hfn_qMT]
        simpa only [hvInfo_len, cycleRankArray_length,
          show (runTwoStream _ _ _ _).2 = _ from hcol_eq, bipartiteCertArray_length] using hrun₂)
    have hp3 : (EMProg.pure (fun ctx : BipCtx W =>
        (ctx, (ctx.2.1.1, finOfNat W (numBlocks B (ctx.1.1.val + 1)),
          ctx.2.1.2.1, finOfNat W (numBlocks B (2 * ctx.1.2.1.val)),
          bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 6,
          (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (matDirStep (W := W))).first (BipCtx W))
        |>.comp (EMProg.pure Prod.fst)).Run ctx cfg₂ ctx cfg₃ io₃ :=
      run_pure_first_fst hwf₂ (by dsimp only [ctx, nF, mGF]; rw [hfn_qP, hfn_qMG]; exact hrun₃)
    have hp4 : (EMProg.pure (fun ctx : BipCtx W =>
        (ctx, (bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 6,
          finOfNat W (numBlocks B (2 * ctx.1.2.1.val)),
          bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 5, finOfNat W (numBlocks B ctx.1.1.val),
          bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 7, ())))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (bipAnnotJoinStep comb1)).first (BipCtx W))
        |>.comp (EMProg.pure Prod.fst)).Run ctx cfg₃ ctx cfg₄
        (numBlocks B mG + numBlocks B n + numBlocks B mG) :=
      run_pure_first_fst hwf₃ (by
        dsimp only [ctx, nF, mGF]; rw [hfn_qMG, hfn_qN]
        simpa only [dirEdgeArray_length, bipartiteCertArray_length,
          show (runTwoStream _ _ _ _).2.length = mG from hlist4_len] using hrun₄)
    have hp5 : (EMProg.pure (fun ctx : BipCtx W =>
        (ctx, (bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 7,
          finOfNat W (numBlocks B (2 * ctx.1.2.1.val)),
          bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 9,
          bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 8)))
        |>.comp ((emSort (leF0 (W := W))).first (BipCtx W))
        |>.comp (EMProg.pure Prod.fst)).Run ctx cfg₄ ctx cfg₅ io₅ :=
      run_pure_first_fst hwf₄ (by
        dsimp only [ctx, mGF]; rw [hfn_qMG]; simpa only [hlist4_len] using hrun₅)
    have hp6 : (EMProg.pure (fun ctx : BipCtx W =>
        (ctx, (bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 8,
          finOfNat W (numBlocks B (2 * ctx.1.2.1.val)),
          bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 5, finOfNat W (numBlocks B ctx.1.1.val),
          bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 7, ())))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (bipAnnotJoinStep comb2)).first (BipCtx W))
        |>.comp (EMProg.pure Prod.fst)).Run ctx cfg₅ ctx cfg₆
        (numBlocks B mG + numBlocks B n + numBlocks B mG) :=
      run_pure_first_fst hwf₅ (by
        dsimp only [ctx, nF, mGF]; rw [hfn_qMG, hfn_qN]
        simpa only [hys₅_len, bipartiteCertArray_length,
          show (runTwoStream _ _ _ _).2.length = mG from hlist6_len] using hrun₆)
    have hp7 : (EMProg.pure (fun ctx : BipCtx W =>
        (bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 7,
          finOfNat W (numBlocks B (2 * ctx.1.2.1.val)),
          (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)))
        |>.comp (emScanFold (by omega : 0 < M / B) (bipSameColorStep (W := W)))).Run
        ctx cfg₆ res cfg₇ (numBlocks B mG) := by
      simpa only [Nat.zero_add] using
        EMProg.run_comp (io₁ := 0) (io₂ := numBlocks B mG) hwf₆ (EMProg.run_pure _ _ cfg₆) (by
          dsimp only [ctx, mGF]; rw [hfn_qMG]; simpa only [hlist6_len] using hrun₇)
    exact EMProg.run_comp hwf hp1
      (EMProg.run_comp hwf₁ hp2
        (EMProg.run_comp hwf₂ hp3
          (EMProg.run_comp hwf₃ hp4
            (EMProg.run_comp hwf₄ hp5
              (EMProg.run_comp hwf₅ hp6 hp7)))))
  refine ⟨res, cfg₇, _, hrun_all, hio_bound, hcol5_final, hres_false, hres_true, fun a ha => ?_⟩
  change cfg₆.disk a = cfg.disk a
  rw [hpres₆ a (by
        rw [show (runTwoStream _ _ _ _).2.length = mG from hlist6_len, hsl_val 7 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega),
      hpres₅ a (by
          rw [hlist4_len, hsl_val 8 (by omega)]
          rcases ha with h | h <;> [left; right] <;> omega)
        (by
          rw [hlist4_len, hsl_val 9 (by omega)]
          rcases ha with h | h <;> [left; right] <;> omega),
      hpres₄ a (by
        rw [show (runTwoStream _ _ _ _).2.length = mG from hlist4_len, hsl_val 7 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega),
      hpres₃ a (by rw [hsl_val 6 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega),
      hpres₂ a (by
        rw [show (runTwoStream _ _ _ _).2 = _ from hcol_eq, bipartiteCertArray_length,
          hsl_val 5 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega),
      hpres₁ a (by
        rw [hvInfo_eq, List.length_map, List.length_finRange, hsl_val 6 (by omega)]
        rcases ha with h | h <;> [left; right] <;> omega)]

/-- YES-certificate writer copying `bipartiteCertArray W n col` from slot `5` to `certBase` in
exact `2 * numBlocks B n ≤ 2 * scanIO B n` (`O(scan(n))`) I/Os. -/
def emWriteBipYes {W M B : ℕ} [NeZero W] (hF3 : 3 ≤ M / B) :
    EMProg W M B (BipCtx W) (BipartiteCert W) :=
  EMProg.pure (fun ctx : BipCtx W =>
    (bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 5,
     finOfNat W (numBlocks B ctx.1.1.val),
     ctx.2.2.1, ()))
  |>.comp (emScanMap hF3 (fun () e => ((), some e)))
  |>.comp (EMProg.pure (fun _ => BipartiteCert.yes))

theorem emWriteBipYes_run {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF3 : 3 ≤ M / B)
    {n mG mT : ℕ} (hnW : n < W) (hmGW : mG < W) (hmTW : mT < W)
    {ptrG edgeG ptrT edgeT certBase scrBase : Fin W}
    (hscrW : scrBase.val + 91 * numBlocks B (n + 1 + 2 * mG) < W)
    (hdisjC : certBase.val + numBlocks B (n + 1 + 2 * mG) ≤ scrBase.val ∨
      scrBase.val + 91 * numBlocks B (n + 1 + 2 * mG) ≤ certBase.val)
    {col : Fin n → Bool}
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hcol5 : DiskSlice cfg.disk B (scrBase.val + 5 * (2 * numBlocks B (n + 1 + 2 * mG)))
      (bipartiteCertArray W n col)) :
    let ctx : BipCtx W :=
      ((⟨n, hnW⟩, ⟨mG, hmGW⟩, ⟨mT, hmTW⟩), (ptrG, edgeG, ptrT, edgeT), (certBase, scrBase))
    ∃ cfg',
      (emWriteBipYes (W := W) (M := M) (B := B) hF3).Run ctx cfg BipartiteCert.yes cfg'
        (2 * numBlocks B n) ∧
      2 * numBlocks B n ≤ 2 * scanIO B n ∧
      DiskSlice cfg'.disk B certBase.val (bipartiteCertArray W n col) ∧
      (∀ a, a < certBase.val ∨ certBase.val + numBlocks B n ≤ a →
        cfg'.disk a = cfg.disk a) := by
  set Q := numBlocks B (n + 1 + 2 * mG)
  have hqN_le : numBlocks B n ≤ Q := numBlocks_mono (by omega)
  let sl5 : Fin W := bipSlot B ⟨n, hnW⟩ ⟨mG, hmGW⟩ scrBase 5
  have hsl5 : sl5.val = scrBase.val + 5 * (2 * Q) :=
    finOfNat_val (by change scrBase.val + 5 * (2 * Q) < W; omega)
  have hcol5' : DiskSlice cfg.disk B sl5.val (bipartiteCertArray W n col) := by rwa [hsl5]
  obtain ⟨cfg', hrun, hds, hpres⟩ :=
    emScanMap_run hB hF3 (fun () e => ((), some e))
      (inBase := sl5) (outBase := certBase) (xs := bipartiteCertArray W n col)
      (by rw [bipartiteCertArray_length]; exact hnW)
      (by rw [bipartiteCertArray_length, hsl5]
          rcases hdisjC with h | h <;> [left; right] <;> omega)
      () cfg hwf hcol5'
  have hid : ∀ xs : List (EMElem W), (stepBlock (fun () e => ((), some e)) () xs).2 = xs := by
    intro xs; induction xs with
    | nil => simp [stepBlock_nil]
    | cons x xt ih => rw [stepBlock_cons]; dsimp only; rw [ih]
  rw [hid] at hds hpres
  have hfn_qN : finOfNat W (numBlocks B n) =
      ⟨numBlocks B n, by have := numBlocks_le_self (B := B) (N := n) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n) hB; omega))
  refine ⟨cfg', ?_, Nat.mul_le_mul_left 2 (numBlocks_le_scanIO B n), hds,
    by simpa only [bipartiteCertArray_length] using hpres⟩
  dsimp only [emWriteBipYes]
  have hstep1 := EMProg.run_comp (io₁ := 0) (io₂ := 2 * numBlocks B n) hwf
    (EMProg.run_pure (fun ctx : BipCtx W =>
      (bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 5, finOfNat W (numBlocks B ctx.1.1.val),
        ctx.2.2.1, ()))
      ((⟨n, hnW⟩, ⟨mG, hmGW⟩, ⟨mT, hmTW⟩), (ptrG, edgeG, ptrT, edgeT), (certBase, scrBase)) cfg)
    (by dsimp only; rw [hfn_qN]
        simpa only [bipartiteCertArray_length, hid, Nat.two_mul] using hrun)
  simpa only [Nat.zero_add, Nat.add_zero] using
    EMProg.run_comp hwf hstep1
      (EMProg.run_pure (fun _ : Unit × Fin W => BipartiteCert.yes) _ cfg')

/-! ### Phase 3 (`emExtractOddCycle`) -/

/-- Phase 3 (NO branch): given `(ctx, (aF, bF))` where `G.Adj a b` and
`eulerColor T rank a = eulerColor T rank b`, extracts the simple `a–b` path in `T` by Euler-tour
arc cancellation and writes `oddCycleCertArray W cyc` to `certBase`. -/
def emExtractOddCycle {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (BipCtx W × (Fin W × Fin W)) (BipartiteCert W) :=
  let hF1 : 0 < M / B := by omega
  let hF3 : 3 ≤ M / B := by omega
  let hF4 : 4 ≤ M / B := by omega
  let Inp := BipCtx W × (Fin W × Fin W)
  let sl (ctx : BipCtx W) (idx : ℕ) : Fin W := bipSlot B ctx.1.1 ctx.1.2.1 ctx.2.2.2 idx
  let qP (ctx : BipCtx W) : Fin W := finOfNat W (numBlocks B (ctx.1.1.val + 1))
  let qMT (ctx : BipCtx W) : Fin W := finOfNat W (numBlocks B (2 * ctx.1.2.2.val))
  let z : Fin W := ⟨0, NeZero.pos W⟩
  -- 1. Read (idxA, idxB) from ptrT
  let St1 := Inp × (Fin W × Fin W)
  let p1 : EMProg W M B Inp St1 :=
    EMProg.pure (fun x : Inp => (x, (x.1.2.1.2.2.1, qP x.1, (x.2, (z, z, z)))))
    |>.comp ((emScanFold hF1 (bipReadPtrABFold (W := W))).first Inp)
    |>.comp (EMProg.pure fun p => (p.1, (p.2.2.2.1, p.2.2.2.2)))
  -- 2. Read (cidA, rankA, clenA, rankB) from s4 and compute posB
  let St2 := Inp × (Fin W × Fin W × Fin W × Fin W)
  let p2 : EMProg W M B St1 St2 :=
    EMProg.pure (fun st : St1 => (st.1, (sl st.1.1 4, qMT st.1.1, (st.2, (z, z, z, z)))))
    |>.comp ((emScanFold hF1 (bipReadRankABFold (W := W))).first Inp)
    |>.comp (EMProg.pure fun p =>
      let (cA, rA, clA, rB) := p.2.2
      (p.1, (cA, rA, clA, finOfNat W (eulerArcPos rA.val clA.val rB.val))))
  -- 3. Tag (s0, s4) -> s6 with (u, v, inA, pos)
  let p3 : EMProg W M B St2 Inp :=
    EMProg.pure (fun st : St2 =>
      (st.1, (sl st.1.1 0, qMT st.1.1, sl st.1.1 4, qMT st.1.1, sl st.1.1 6, st.2)))
    |>.comp ((emTwoStream hF4 (bipArcTagStep (W := W))).first Inp)
    |>.comp (EMProg.pure Prod.fst)
  -- 4. Sort s6 -> s7 (scratch s9) by leF1F0
  let p4 : EMProg W M B Inp Inp :=
    EMProg.pure (fun x : Inp => (x, (sl x.1 6, qMT x.1, sl x.1 9, sl x.1 7)))
    |>.comp ((emSort (leF1F0 (W := W))).first Inp)
    |>.comp (EMProg.pure Prod.fst)
  -- 5. Filter surviving arc edges (s6, s7) -> s8, returning lenPath
  let St5 := Inp × Fin W
  let p5 : EMProg W M B Inp St5 :=
    EMProg.pure (fun x : Inp => (x, (sl x.1 6, qMT x.1, sl x.1 7, qMT x.1, sl x.1 8, z)))
    |>.comp ((emTwoStream hF4 (bipArcSurvStep (W := W))).first Inp)
    |>.comp (EMProg.pure fun p => (p.1, p.2.2))
  -- 6. Sort s8 -> s6 (scratch s9) by leF0
  let p6 : EMProg W M B St5 St5 :=
    EMProg.pure (fun st : St5 =>
      (st, (sl st.1.1 8, finOfNat W (numBlocks B st.2.val), sl st.1.1 9, sl st.1.1 6)))
    |>.comp ((emSort (leF0 (W := W))).first St5)
    |>.comp (EMProg.pure Prod.fst)
  -- 7. Extract tail vertices s6 -> s7
  let p7 : EMProg W M B St5 St5 :=
    EMProg.pure (fun st : St5 =>
      (st, (sl st.1.1 6, finOfNat W (numBlocks B st.2.val), sl st.1.1 7, ())))
    |>.comp ((emScanMap hF3 (fun () e => ((), some (mkElem W e.f1.val 0 0 0)))).first St5)
    |>.comp (EMProg.pure Prod.fst)
  -- 8. Generate singleton [b] at s8
  let p8 : EMProg W M B St5 St5 :=
    EMProg.pure (fun st : St5 =>
      (st, (sl st.1.1 8, finOfNat W 1, st.1.2.2)))
    |>.comp ((emGenerate hF1 (fun bF : Fin W => (bF, mkElem W bF.val 0 0 0))).first St5)
    |>.comp (EMProg.pure Prod.fst)
  -- 9. Concatenate (s7, s8) -> certBase and return BipartiteCert.no (lenPath + 1)
  let p9 : EMProg W M B St5 (BipartiteCert W) :=
    EMProg.pure (fun st : St5 =>
      (st, (sl st.1.1 7, finOfNat W (numBlocks B st.2.val),
            sl st.1.1 8, finOfNat W (numBlocks B 1), st.1.1.2.2.1, ())))
    |>.comp ((emTwoStream hF4 (crConcatStep (W := W))).first St5)
    |>.comp (EMProg.pure fun p => BipartiteCert.no (finOfNat W (p.1.2.val + 1)))
  p1.comp (p2.comp (p3.comp (p4.comp (p5.comp (p6.comp (p7.comp (p8.comp p9)))))))

theorem emExtractOddCycle_run {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF8 : 8 ≤ M / B) (hW3 : 3 ≤ W)
    {n : ℕ} {G T : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hSF : IsSpanningForestOf T G)
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W)
    (h4mW : 4 * G.edgeFinset.card < W)
    {ptrG edgeG ptrT edgeT certBase scrBase : Fin W}
    (hscrW : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) < W)
    (hdisjC : certBase.val + numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ scrBase.val ∨
      scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ certBase.val)
    {cid rank clen : Fin (2 * T.edgeFinset.card) → ℕ}
    (hcr : IsCycleRanking (eulerSucc T) (fun _ => 1) (fun i => i.val) cid rank clen)
    {a b : Fin n} (hab : G.Adj a b) (hcol : eulerColor T rank a = eulerColor T rank b)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hptrT : DiskSlice cfg.disk B ptrT.val (ptrArray W T))
    (hdir0 : DiskSlice cfg.disk B
      (scrBase.val + 0 * (2 * numBlocks B (n + 1 + 2 * G.edgeFinset.card)))
      (dirEdgeArray W T))
    (hcr4 : DiskSlice cfg.disk B
      (scrBase.val + 4 * (2 * numBlocks B (n + 1 + 2 * G.edgeFinset.card)))
      (cycleRankArray W (2 * T.edgeFinset.card) cid rank clen)) :
    let Q := numBlocks B (n + 1 + 2 * G.edgeFinset.card)
    let ctx : BipCtx W :=
      ((⟨n, by omega⟩, ⟨G.edgeFinset.card, by omega⟩,
        ⟨T.edgeFinset.card, by have := card_edgeFinset_le_of_le hSF.1; omega⟩),
       (ptrG, edgeG, ptrT, edgeT), (certBase, scrBase))
    ∃ (cyc : List (Fin n)) (lenF : Fin W) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emExtractOddCycle (W := W) (M := M) (B := B) hF8).Run
        (ctx, (⟨a.val, by omega⟩, ⟨b.val, by omega⟩)) cfg (BipartiteCert.no lenF) cfg' io ∧
      io ≤ 30 * sortIO M B (n + 1 + 2 * G.edgeFinset.card) ∧
      IsSimpleOddCycle G cyc ∧
      lenF.val = cyc.length ∧
      DiskSlice cfg'.disk B certBase.val (oddCycleCertArray W cyc) ∧
      (∀ a_addr,
        (a_addr < certBase.val ∨ certBase.val + Q ≤ a_addr) →
        (a_addr < scrBase.val + 5 * (2 * Q) ∨ scrBase.val + 20 * Q ≤ a_addr) →
        cfg'.disk a_addr = cfg.disk a_addr) := by
  let L := 2 * T.edgeFinset.card
  set N := n + 1 + 2 * G.edgeFinset.card
  set Q := numBlocks B N
  have hmT_le : T.edgeFinset.card ≤ G.edgeFinset.card := card_edgeFinset_le_of_le hSF.1
  have hqP_le : numBlocks B (n + 1) ≤ Q := numBlocks_mono (by omega)
  have hqMT_le : numBlocks B L ≤ Q := numBlocks_mono (by omega)
  have hq1_le : numBlocks B 1 ≤ Q := numBlocks_mono (by omega)
  have hQ_le_scan : Q ≤ scanIO B N := numBlocks_le_scanIO B N
  have hscan_le_sort : scanIO B N ≤ sortIO M B N := by
    exact scanIO_le_sortIO _ _ _
  have ha_deg : 0 < T.degree a :=
    degree_pos_of_reachable_ne (hSF.2.2 a b hab.reachable) (G.ne_of_adj hab)
  have hb_deg : 0 < T.degree b :=
    degree_pos_of_reachable_ne (hSF.2.2 b a hab.symm.reachable) (G.ne_of_adj hab.symm)
  let ea : Fin L := firstOutEdge T a ha_deg
  let eb : Fin L := firstOutEdge T b hb_deg
  have hcidW : ∀ i : Fin L, cid i < W := fun i => by
    obtain ⟨j, hj⟩ := hcr.cid_mem i; rw [hj]; omega
  have hclen_le : ∀ i : Fin L, clen i ≤ L := fun i => by
    rw [hcr.clen_eq_sum]
    calc (Finset.univ.filter fun y : Fin L => cid y = cid i).sum (fun _ => 1)
        ≤ Finset.univ.sum (fun _ : Fin L => 1) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = L := by simp
  have hclenW : ∀ i : Fin L, clen i < W := fun i => lt_of_le_of_lt (hclen_le i) (by omega)
  have hrankW : ∀ i : Fin L, rank i < W := fun i => lt_trans (hcr.rank_lt i) (hclenW i)
  let P := clen ea
  have hP_pos : 0 < P := hcr.clen_pos ea
  let pos (e : Fin L) : ℕ := eulerArcPos (rank ea) P (rank e)
  have hposW : ∀ e : Fin L, pos e < W := fun e =>
    lt_trans (Nat.mod_lt _ hP_pos) (hclenW ea)
  let inA (e : Fin L) : Bool := eulerInArc (cid ea) (rank ea) P (pos eb) (cid e) (rank e)
  let nF : Fin W := ⟨n, by omega⟩
  let mGF : Fin W := ⟨G.edgeFinset.card, by omega⟩
  let mTF : Fin W := ⟨T.edgeFinset.card, by omega⟩
  let aF : Fin W := ⟨a.val, by omega⟩
  let bF : Fin W := ⟨b.val, by omega⟩
  let ctx : BipCtx W := ((nF, mGF, mTF), (ptrG, edgeG, ptrT, edgeT), (certBase, scrBase))
  let inp : BipCtx W × (Fin W × Fin W) := (ctx, (aF, bF))
  let slF (idx : ℕ) : Fin W := bipSlot B nF mGF scrBase idx
  have hsl_val : ∀ idx ≤ 10, (slF idx).val = scrBase.val + idx * (2 * Q) := fun idx hidx =>
    finOfNat_val (by
      change scrBase.val + idx * (2 * Q) < W
      have : idx * (2 * Q) ≤ 20 * Q := by nlinarith
      omega)
  have hfn_qP : finOfNat W (numBlocks B (n + 1)) =
      ⟨numBlocks B (n + 1), by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega))
  have hfn_qMT : finOfNat W (numBlocks B L) =
      ⟨numBlocks B L, by have := numBlocks_le_self (B := B) (N := L) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := L) hB; omega))
  have hfn_1 : finOfNat W 1 = ⟨1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
  have hfn_q1 : finOfNat W (numBlocks B 1) =
      ⟨numBlocks B 1, by have := numBlocks_le_self (B := B) (N := 1) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := 1) hB; omega))
  let z : Fin W := ⟨0, NeZero.pos W⟩
  -- Step 1: fold ptrT to read (idxA, idxB) = (ea.val, eb.val)
  obtain ⟨frames₁, hrun₁⟩ :=
    emScanFold_run hB (by omega : 0 < M / B) (bipReadPtrABFold (W := W))
      (base := ptrT) (xs := ptrArray W T)
      (by rw [ptrArray_length]; have := numBlocks_le_self (B := B) (N := n + 1) hB; omega)
      ((aF, bF), (z, z, z)) cfg hwf hptrT
  let cfg₁ : EMConfig W (M / B) := ⟨frames₁, cfg.disk⟩
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hptr_res := foldl_bipReadPtrAB (W := W) (by omega) T (by omega) a b
  have hfold1_eq : (ptrArray W T).foldl (bipReadPtrABFold (W := W)) ((aF, bF), (z, z, z)) =
      ((aF, bF), (ptrArray W T).foldl (bipReadPtrABStep aF bF) (z, z, z)) :=
    foldl_bipReadPtrABFold (aF, bF) (z, z, z) (ptrArray W T)
  let idxAF : Fin W := ⟨ea.val, by omega⟩
  let idxBF : Fin W := ⟨eb.val, by omega⟩
  have hidxA_eq : ((ptrArray W T).foldl (bipReadPtrABStep aF bF) (z, z, z)).2.1 = idxAF :=
    Fin.ext hptr_res.1
  have hidxB_eq : ((ptrArray W T).foldl (bipReadPtrABStep aF bF) (z, z, z)).2.2 = idxBF :=
    Fin.ext hptr_res.2
  -- Step 2: fold s4 to read (cid ea, rank ea, clen ea, rank eb)
  have hcr4_1 : DiskSlice cfg₁.disk B (slF 4).val (cycleRankArray W L cid rank clen) := by
    rw [hsl_val 4 (by omega)]; exact hcr4
  obtain ⟨frames₂, hrun₂⟩ :=
    emScanFold_run hB (by omega : 0 < M / B) (bipReadRankABFold (W := W))
      (base := slF 4) (xs := cycleRankArray W L cid rank clen)
      (by rw [cycleRankArray_length]; have := numBlocks_le_self (B := B) (N := L) hB; omega)
      ((idxAF, idxBF), (z, z, z, z)) cfg₁ hwf₁ hcr4_1
  let cfg₂ : EMConfig W (M / B) := ⟨frames₂, cfg.disk⟩
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hrank_res := foldl_bipReadRankAB (W := W) (by omega) hcidW hrankW hclenW ea eb
  have hfold2_eq : (cycleRankArray W L cid rank clen).foldl (bipReadRankABFold (W := W))
      ((idxAF, idxBF), (z, z, z, z)) =
      ((idxAF, idxBF), (cycleRankArray W L cid rank clen).foldl
        (bipReadRankABStep idxAF idxBF) (z, z, z, z)) :=
    foldl_bipReadRankABFold (idxAF, idxBF) (z, z, z, z) (cycleRankArray W L cid rank clen)
  let cidAF : Fin W := ⟨cid ea, hcidW ea⟩
  let rankAF : Fin W := ⟨rank ea, hrankW ea⟩
  let clenAF : Fin W := ⟨P, hclenW ea⟩
  let posBF : Fin W := ⟨pos eb, hposW eb⟩
  have hst2_eq :
      let r := (cycleRankArray W L cid rank clen).foldl (bipReadRankABStep idxAF idxBF) (z, z, z, z)
      (r.1, r.2.1, r.2.2.1, finOfNat W (eulerArcPos r.2.1.val r.2.2.1.val r.2.2.2.val)) =
        (cidAF, rankAF, clenAF, posBF) := by
    dsimp only
    refine Prod.ext (Fin.ext hrank_res.1) (Prod.ext (Fin.ext hrank_res.2.1)
      (Prod.ext (Fin.ext hrank_res.2.2.1) ?_))
    rw [hrank_res.2.1, hrank_res.2.2.1, hrank_res.2.2.2]
    exact Fin.ext (finOfNat_val (hposW eb))
  -- Step 3: two-stream zip (s0, s4) -> s6 tagging (inA, pos)
  have hdir0_2 : DiskSlice cfg₂.disk B (slF 0).val (dirEdgeArray W T) := by
    rw [hsl_val 0 (by omega)]; exact hdir0
  have hcr4_2 : DiskSlice cfg₂.disk B (slF 4).val (cycleRankArray W L cid rank clen) := by
    rw [hsl_val 4 (by omega)]; exact hcr4
  obtain ⟨cfg₃, hrun₃, hds₃, hpres₃⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (bipArcTagStep (W := W))
      (baseL := slF 0) (baseR := slF 4) (outBase := slF 6)
      (xs := dirEdgeArray W T) (ys := cycleRankArray W L cid rank clen)
      (by rw [dirEdgeArray_length, cycleRankArray_length]; omega)
      (by rw [dirEdgeArray_length, cycleRankArray_length, hsl_val 0 (by omega),
            hsl_val 6 (by omega)]
          have h1 : numBlocks B (2 * T.edgeFinset.card) ≤ Q := hqMT_le
          have : numBlocks B (2 * T.edgeFinset.card + L) ≤ 2 * Q :=
            (numBlocks_add_le hB).trans (by omega)
          right; omega)
      (by rw [dirEdgeArray_length, cycleRankArray_length, hsl_val 4 (by omega),
            hsl_val 6 (by omega)]
          have h1 : numBlocks B (2 * T.edgeFinset.card) ≤ Q := hqMT_le
          have : numBlocks B (2 * T.edgeFinset.card + L) ≤ 2 * Q :=
            (numBlocks_add_le hB).trans (by omega)
          right; omega)
      (cidAF, rankAF, clenAF, posBF) cfg₂ hwf₂ hdir0_2 hcr4_2
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  let tagArc : List (EMElem W) := (List.finRange L).map fun i =>
    mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
      (if inA i then 1 else 0) (pos i)
  have htag3_eq : (runTwoStream (bipArcTagStep (W := W)) (cidAF, rankAF, clenAF, posBF)
      (dirEdgeArray W T) (cycleRankArray W L cid rank clen)).2 = tagArc := by
    rw [runTwoStream_bipArcTag _ _ _ (by rw [dirEdgeArray_length, cycleRankArray_length])]
    rw [dirEdgeArray_eq_finRange]; rw [cycleRankArray_eq_map]
    rw [List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]
    have hmap : ((List.finRange L).map fun i =>
        bipArcTagFn cidAF rankAF clenAF posBF
          (mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val 0 0)
          (mkElem W i.val (cid i) (rank i) (clen i))).filterMap id =
        (List.finRange L).map fun i =>
          mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
            (if inA i then 1 else 0) (pos i) := by
      rw [List.filterMap_map]
      have hfm : ∀ xs : List (Fin L), (xs.filterMap fun i =>
          id (bipArcTagFn cidAF rankAF clenAF posBF
            (mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val 0 0)
            (mkElem W i.val (cid i) (rank i) (clen i)))) =
          xs.map fun i => mkElem W (dirEdgeEquiv T i).val.1.val (dirEdgeEquiv T i).val.2.val
            (if inA i then 1 else 0) (pos i) := by
        intro xs; induction xs with
        | nil => simp
        | cons i tl ih =>
            rw [List.filterMap_cons, List.map_cons, ih]
            simp only [id_eq, bipArcTagFn_eval]
            have hf0 : (mkElem W (dirEdgeEquiv T i).val.1.val
                (dirEdgeEquiv T i).val.2.val 0 0).f0.val =
                (dirEdgeEquiv T i).val.1.val := finOfNat_val (by omega)
            have hf1 : (mkElem W (dirEdgeEquiv T i).val.1.val
                (dirEdgeEquiv T i).val.2.val 0 0).f1.val =
                (dirEdgeEquiv T i).val.2.val := finOfNat_val (by omega)
            have hr1 : (mkElem W i.val (cid i) (rank i) (clen i)).f1.val = cid i :=
              finOfNat_val (hcidW i)
            have hr2 : (mkElem W i.val (cid i) (rank i) (clen i)).f2.val = rank i :=
              finOfNat_val (hrankW i)
            simp only [hf0, hf1, hr1, hr2]; rfl
      exact hfm (List.finRange L)
    exact hmap
  rw [htag3_eq] at hds₃
  have htagArc_len : tagArc.length = L := by simp [tagArc]
  -- Step 4: sort s6 -> s7 (scratch s9) by leF1F0
  obtain ⟨ys₄, cfg₄, io₄, hrun₄, hio₄, hperm₄, hpw₄, hds₄, hpres₄⟩ :=
    emSort_run hB (by omega : 6 ≤ M / B) (leF1F0 (W := W)) leF1F0_trans leF1F0_total
      (inBase := slF 6) (scratchBase := slF 9) (outBase := slF 7) (xs := tagArc)
      (by rw [htagArc_len]; omega)
      (by rw [htagArc_len, hsl_val 6 (by omega), hsl_val 7 (by omega)]; right; omega)
      (by rw [htagArc_len, hsl_val 6 (by omega), hsl_val 9 (by omega)]; right; omega)
      (by rw [htagArc_len, hsl_val 7 (by omega), hsl_val 9 (by omega)]; left; omega)
      hwf₃ hds₃
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  have hys₄_eq : ys₄ = (List.finRange L).map fun k =>
      mkElem W (dirEdgeEquiv T k).val.2.val (dirEdgeEquiv T k).val.1.val
        (if inA (revEdge T k) then 1 else 0) (pos (revEdge T k)) :=
    sort_leF1F0_dirEdge_eq (by omega) T (fun i => if inA i then 1 else 0) pos hperm₄ hpw₄
  rw [hys₄_eq] at hds₄
  have hds6_4 : DiskSlice cfg₄.disk B (slF 6).val tagArc := by
    intro j hj; rw [← hds₃ j hj]; rw [htagArc_len] at hj
    exact hpres₄ _ (by rw [htagArc_len, hsl_val 6 (by omega), hsl_val 7 (by omega)]; left; omega)
      (by rw [htagArc_len, hsl_val 6 (by omega), hsl_val 9 (by omega)]; left; omega)
  -- Step 5: filter surviving arc edges (s6, s7) -> s8
  let tagRev : List (EMElem W) := (List.finRange L).map fun k =>
    mkElem W (dirEdgeEquiv T k).val.2.val (dirEdgeEquiv T k).val.1.val
      (if inA (revEdge T k) then 1 else 0) (pos (revEdge T k))
  have htagRev_len : tagRev.length = L := by simp [tagRev]
  obtain ⟨cfg₅, hrun₅, hds₅, hpres₅⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (bipArcSurvStep (W := W))
      (baseL := slF 6) (baseR := slF 7) (outBase := slF 8)
      (xs := tagArc) (ys := tagRev)
      (by rw [htagArc_len, htagRev_len]; omega)
      (by rw [htagArc_len, htagRev_len, hsl_val 6 (by omega), hsl_val 8 (by omega)]; right; omega)
      (by rw [htagArc_len, htagRev_len, hsl_val 7 (by omega), hsl_val 8 (by omega)]; right; omega)
      z cfg₄ hwf₄ hds6_4 hds₄
  have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
  have hsurv5_eq : (runTwoStream (bipArcSurvStep (W := W)) z tagArc tagRev).2 =
      ((List.finRange L).filter fun i => inA i && !inA (revEdge T i)).map fun i =>
        mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0 :=
    runTwoStream_bipArcSurv (W := W) (by omega) (by omega) T (by omega) inA pos hposW
  let survFilt : List (Fin L) := (List.finRange L).filter fun i => inA i && !inA (revEdge T i)
  let survElems : List (EMElem W) := survFilt.map fun i =>
    mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0
  rw [show (runTwoStream (bipArcSurvStep (W := W)) z tagArc tagRev).2 = survElems from hsurv5_eq]
    at hds₅
  have hlenPath_le : survElems.length ≤ L := by
    simp only [survElems, survFilt, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  let lenPath := survElems.length
  let lenPathF : Fin W := ⟨lenPath, by omega⟩
  have hqPath_le : numBlocks B lenPath ≤ Q := numBlocks_mono (by omega)
  have hfn_qPath : finOfNat W (numBlocks B lenPath) =
      ⟨numBlocks B lenPath, by have := numBlocks_le_self (B := B) (N := lenPath) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := lenPath) hB; omega))
  have hqS_le : numBlocks B survElems.length ≤ Q := hqPath_le
  -- Step 6: sort s8 -> s6 (scratch s9) by leF0
  obtain ⟨ys₆, cfg₆, io₆, hrun₆, hio₆, hperm₆, hpw₆, hds₆, hpres₆⟩ :=
    emSort_run hB (by omega : 6 ≤ M / B) (leF0 (W := W)) leF0_trans leF0_total
      (inBase := slF 8) (scratchBase := slF 9) (outBase := slF 6) (xs := survElems)
      (by omega)
      (by rw [hsl_val 6 (by omega), hsl_val 8 (by omega)]; left; omega)
      (by rw [hsl_val 8 (by omega), hsl_val 9 (by omega)]; right; omega)
      (by rw [hsl_val 6 (by omega), hsl_val 9 (by omega)]; left; omega)
      hwf₅ hds₅
  have hwf₆ : cfg₆.WellFormed B := hrun₆.wellFormed hwf₅
  have hys₆_len : ys₆.length = lenPath := hperm₆.length_eq
  -- Recover pathEdges : List (Fin L) from ys₆
  have hys₆_mem : ∀ x ∈ ys₆, ∃ i ∈ survFilt,
      x = mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0 := fun x hx => by
    have hm := hperm₆.subset hx
    simp only [survElems, List.mem_map] at hm
    obtain ⟨i, hi, rfl⟩ := hm; exact ⟨i, hi, rfl⟩
  let pathEdges : List (Fin L) := ys₆.attach.map fun ⟨x, hx⟩ =>
    ⟨x.f2.val, by
      obtain ⟨i, _, rfl⟩ := hys₆_mem x hx
      simp only [mkElem_eq_mk,
        finOfNat_val (by omega : i.val < W)]; exact i.isLt⟩
  have hys₆_eq_map : ys₆ = pathEdges.map fun i =>
      mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0 := by
    dsimp only [pathEdges]; rw [List.map_map]
    have hattach : ys₆ = ys₆.attach.map Subtype.val := by
      have hgen : ∀ l : List (EMElem W), l = l.attach.map Subtype.val := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
            simp only [List.attach_cons, List.map_cons, List.map_map]
            exact congrArg (a :: ·) ih
      exact hgen ys₆
    conv_lhs => rw [hattach]
    apply List.map_congr_left
    rintro ⟨x, hx⟩ _
    obtain ⟨i, _, rfl⟩ := hys₆_mem x hx
    have hf2 : (mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0).f2.val = i.val :=
      finOfNat_val (by omega)
    have hfin : (⟨(mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0).f2.val, by
        rw [hf2]; exact i.isLt⟩ : Fin L) = i := Fin.ext hf2
    dsimp only [Function.comp_def]
    rw [hfin, hf2]
  have hpath_perm : pathEdges.Perm survFilt := by
    have hinj : Function.Injective (fun i : Fin L =>
        mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0) := fun i j h => by
      have hf2 := congrArg (fun e : EMElem W => e.f2.val) h
      simp only [mkElem_eq_mk, finOfNat_val (by omega : i.val < W),
        finOfNat_val (by omega : j.val < W)] at hf2
      exact Fin.ext hf2
    have hnd_s : survFilt.Nodup := (List.nodup_finRange L).filter _
    have hnd_y : ys₆.Nodup := hperm₆.nodup_iff.mpr (hnd_s.map hinj)
    have hnd_p : pathEdges.Nodup := by
      rw [hys₆_eq_map] at hnd_y; exact List.Nodup.of_map _ hnd_y
    refine (List.perm_ext_iff_of_nodup hnd_p hnd_s).mpr fun i => ?_
    have hmem_map := hperm₆.mem_iff (a := mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0)
    rw [hys₆_eq_map] at hmem_map
    simpa only [survElems, List.mem_map, hinj.eq_iff, exists_eq_right] using hmem_map
  have hpath_sorted : pathEdges.Pairwise fun e₁ e₂ => pos e₁ ≤ pos e₂ := by
    rw [hys₆_eq_map, List.pairwise_map] at hpw₆
    refine hpw₆.imp ?_
    intro e₁ e₂ h
    simp only [leF0_eq_true, mkElem_eq_mk, finOfNat_val (hposW e₁),
      finOfNat_val (hposW e₂)] at h
    exact h
  have hcyc_odd : IsSimpleOddCycle G ((pathEdges.map fun e => (dirEdgeEquiv T e).val.1) ++ [b]) :=
    eulerCancelCycle_isSimpleOddCycle hSF hcr hab hcol ha_deg hb_deg hpath_perm hpath_sorted
  -- Step 7: extract tail vertices s6 -> s7
  obtain ⟨cfg₇, hrun₇, hds₇, hpres₇⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) (fun () e => ((), some (mkElem W e.f1.val 0 0 0)))
      (inBase := slF 6) (outBase := slF 7) (xs := ys₆)
      (by rw [hys₆_len]; omega)
      (by rw [hys₆_len, hsl_val 6 (by omega), hsl_val 7 (by omega)]; right; omega)
      () cfg₆ hwf₆ hds₆
  have hwf₇ : cfg₇.WellFormed B := hrun₇.wellFormed hwf₆
  have hstep7_eq : (stepBlock (fun () e => ((), some (mkElem W e.f1.val 0 0 0))) () ys₆).2 =
      pathEdges.map fun e => mkElem W (dirEdgeEquiv T e).val.1.val 0 0 0 := by
    have hmap : ∀ xs : List (EMElem W),
        (stepBlock (fun () e => ((), some (mkElem W e.f1.val 0 0 0))) () xs).2 =
          xs.map fun e => mkElem W e.f1.val 0 0 0 := by
      intro xs; induction xs with
      | nil => simp [stepBlock_nil]
      | cons x xt ih => rw [stepBlock_cons]; dsimp only; rw [ih]; rfl
    rw [hmap, hys₆_eq_map, List.map_map]
    apply List.map_congr_left
    intro i _
    have hf1 : (mkElem W (pos i) (dirEdgeEquiv T i).val.1.val i.val 0).f1.val =
        (dirEdgeEquiv T i).val.1.val := finOfNat_val (by omega)
    simp only [Function.comp_def, hf1]
  rw [hstep7_eq] at hds₇
  have hpath_len : pathEdges.length = lenPath := by
    have := congrArg List.length hys₆_eq_map
    simp only [List.length_map] at this; omega
  -- Step 8: generate singleton [b] at s8
  obtain ⟨cfg₈, hrun₈, hds₈, hpres₈⟩ :=
    emGenerate_run hB (by omega : 0 < M / B) (fun x : Fin W => (x, mkElem W x.val 0 0 0))
      (outBase := slF 8) (len := 1) (by omega) bF cfg₇ hwf₇
  have hwf₈ : cfg₈.WellFormed B := hrun₈.wellFormed hwf₇
  have hgen8_eq : (genList (fun x : Fin W => (x, mkElem W x.val 0 0 0)) 1 bF).2 =
      [mkElem W b.val 0 0 0] := rfl
  rw [hgen8_eq] at hds₈
  have hds7_8 : DiskSlice cfg₈.disk B (slF 7).val
      (pathEdges.map fun e => mkElem W (dirEdgeEquiv T e).val.1.val 0 0 0) := by
    intro j hj; rw [← hds₇ j hj]; rw [List.length_map, hpath_len] at hj
    exact hpres₈ _ (by rw [hsl_val 7 (by omega), hsl_val 8 (by omega)]; left; omega)
  -- Step 9: concatenate (s7, s8) -> certBase
  obtain ⟨cfg₉, hrun₉, hds₉, hpres₉⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crConcatStep (W := W))
      (baseL := slF 7) (baseR := slF 8) (outBase := certBase)
      (xs := pathEdges.map fun e => mkElem W (dirEdgeEquiv T e).val.1.val 0 0 0)
      (ys := [mkElem W b.val 0 0 0])
      (by simp only [List.length_map, List.length_singleton, hpath_len]; omega)
      (by simp only [List.length_map, List.length_singleton, hpath_len, hsl_val 7 (by omega)]
          have : numBlocks B (lenPath + 1) ≤ Q := numBlocks_mono (by omega)
          rcases hdisjC with h | h <;> [left; right] <;> omega)
      (by simp only [List.length_map, List.length_singleton, hpath_len, hsl_val 8 (by omega)]
          have : numBlocks B (lenPath + 1) ≤ Q := numBlocks_mono (by omega)
          rcases hdisjC with h | h <;> [left; right] <;> omega)
      () cfg₈ hwf₈ hds7_8 hds₈
  let cyc : List (Fin n) := (pathEdges.map fun e => (dirEdgeEquiv T e).val.1) ++ [b]
  have hcat9_eq : (runTwoStream (crConcatStep (W := W)) ()
      (pathEdges.map fun e => mkElem W (dirEdgeEquiv T e).val.1.val 0 0 0)
      [mkElem W b.val 0 0 0]).2 = oddCycleCertArray W cyc := by
    rw [runTwoStream_crConcat]
    simp only [oddCycleCertArray_eq_map, cyc, List.map_append, List.map_map, List.map_singleton]
    rfl
  rw [hcat9_eq] at hds₉
  have hcyc_len : cyc.length = lenPath + 1 := by simp [cyc, hpath_len]
  -- Assemble Run and I/O bound
  have hqPath1_le : numBlocks B (lenPath + 1) ≤ Q := numBlocks_mono (by omega)
  let ioTot := numBlocks B (n + 1) + (numBlocks B L +
    ((numBlocks B L + numBlocks B L + numBlocks B L) +
      (io₄ + ((numBlocks B L + numBlocks B L + numBlocks B lenPath) +
        (io₆ + ((numBlocks B lenPath + numBlocks B lenPath) +
          (numBlocks B 1 + (numBlocks B lenPath + numBlocks B 1 +
            numBlocks B (lenPath + 1)))))))))
  have hio_bound : ioTot ≤ 30 * sortIO M B N := by
    have hio4_le : io₄ ≤ 6 * sortIO M B N := by
      rw [htagArc_len] at hio₄
      exact hio₄.trans (Nat.mul_le_mul_left 6 (sortIO_mono (by omega)))
    have hio6_le : io₆ ≤ 6 * sortIO M B N :=
      hio₆.trans (Nat.mul_le_mul_left 6 (sortIO_mono (by omega)))
    dsimp only [ioTot]; omega
  have hrun_all : (emExtractOddCycle (W := W) (M := M) (B := B) hF8).Run
      inp cfg (BipartiteCert.no (finOfNat W (lenPath + 1))) cfg₉ ioTot := by
    dsimp only [emExtractOddCycle]
    have hp1 : (EMProg.pure (fun x : BipCtx W × (Fin W × Fin W) =>
        (x, (x.1.2.1.2.2.1, finOfNat W (numBlocks B (x.1.1.1.val + 1)), (x.2, (z, z, z)))))
        |>.comp ((emScanFold (by omega : 0 < M / B) (bipReadPtrABFold (W := W))).first _)
        |>.comp (EMProg.pure fun p => (p.1, (p.2.2.2.1, p.2.2.2.2)))).Run
        inp cfg (inp, (idxAF, idxBF)) cfg₁ (numBlocks B (n + 1)) := by
      have hpair : (idxAF, idxBF) =
          let s := (ptrArray W T).foldl (bipReadPtrABFold (W := W)) ((aF, bF), (z, z, z))
          (s.2.2.1, s.2.2.2) := by simp only [hfold1_eq, hidxA_eq, hidxB_eq]
      rw [hpair]; refine run_pure_first_map hwf ?_
      dsimp only [inp, ctx, nF]; rw [hfn_qP]; simpa only [ptrArray_length] using hrun₁
    have hp2 : (EMProg.pure (fun st : (BipCtx W × (Fin W × Fin W)) × (Fin W × Fin W) =>
        (st.1, (bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 4,
          finOfNat W (numBlocks B (2 * st.1.1.1.2.2.val)), (st.2, (z, z, z, z)))))
        |>.comp ((emScanFold (by omega : 0 < M / B) (bipReadRankABFold (W := W))).first _)
        |>.comp (EMProg.pure fun p =>
          let (cA, rA, clA, rB) := p.2.2
          (p.1, (cA, rA, clA, finOfNat W (eulerArcPos rA.val clA.val rB.val))))).Run
        (inp, (idxAF, idxBF)) cfg₁ (inp, (cidAF, rankAF, clenAF, posBF)) cfg₂ (numBlocks B L) := by
      have hq : (cidAF, rankAF, clenAF, posBF) =
          let s := (cycleRankArray W L cid rank clen).foldl (bipReadRankABFold (W := W))
            ((idxAF, idxBF), (z, z, z, z))
          (s.2.1, s.2.2.1, s.2.2.2.1,
            finOfNat W (eulerArcPos s.2.2.1.val s.2.2.2.1.val s.2.2.2.2.val)) := by
        simp only [hfold2_eq, hst2_eq]
      rw [hq]; refine run_pure_first_map hwf₁ ?_
      dsimp only [inp, ctx, mTF]; rw [hfn_qMT]; simpa only [cycleRankArray_length] using hrun₂
    have hp3 : (EMProg.pure (fun st : (BipCtx W × (Fin W × Fin W)) ×
          (Fin W × Fin W × Fin W × Fin W) =>
        (st.1, (bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 0,
          finOfNat W (numBlocks B (2 * st.1.1.1.2.2.val)),
          bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 4,
          finOfNat W (numBlocks B (2 * st.1.1.1.2.2.val)),
          bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 6, st.2)))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (bipArcTagStep (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run
        (inp, (cidAF, rankAF, clenAF, posBF)) cfg₂ inp cfg₃
        (numBlocks B L + numBlocks B L + numBlocks B L) :=
      run_pure_first_map (g := Prod.fst) hwf₂ (by
        dsimp only [inp, ctx, mTF]; rw [hfn_qMT]
        simpa only [dirEdgeArray_length, cycleRankArray_length, htag3_eq, htagArc_len] using hrun₃)
    have hp4 : (EMProg.pure (fun x : BipCtx W × (Fin W × Fin W) =>
        (x, (bipSlot B x.1.1.1 x.1.1.2.1 x.1.2.2.2 6,
          finOfNat W (numBlocks B (2 * x.1.1.2.2.val)),
          bipSlot B x.1.1.1 x.1.1.2.1 x.1.2.2.2 9,
          bipSlot B x.1.1.1 x.1.1.2.1 x.1.2.2.2 7)))
        |>.comp ((emSort (leF1F0 (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run inp cfg₃ inp cfg₄ io₄ :=
      run_pure_first_fst hwf₃ (by
        dsimp only [inp, ctx, mTF]; rw [hfn_qMT]; simpa only [htagArc_len] using hrun₄)
    have hp5 : (EMProg.pure (fun x : BipCtx W × (Fin W × Fin W) =>
        (x, (bipSlot B x.1.1.1 x.1.1.2.1 x.1.2.2.2 6,
          finOfNat W (numBlocks B (2 * x.1.1.2.2.val)),
          bipSlot B x.1.1.1 x.1.1.2.1 x.1.2.2.2 7,
          finOfNat W (numBlocks B (2 * x.1.1.2.2.val)),
          bipSlot B x.1.1.1 x.1.1.2.1 x.1.2.2.2 8, z)))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (bipArcSurvStep (W := W))).first _)
        |>.comp (EMProg.pure fun p => (p.1, p.2.2))).Run
        inp cfg₄ (inp, lenPathF) cfg₅
        (numBlocks B L + numBlocks B L + numBlocks B lenPath) := by
      refine run_pure_first_map
        (c := ((runTwoStream (bipArcSurvStep (W := W)) z tagArc tagRev).1, lenPathF)) hwf₄ ?_
      dsimp only [inp, ctx, mTF]; rw [hfn_qMT]
      simpa only [htagArc_len, htagRev_len,
        show (runTwoStream _ _ _ _).2 = survElems from hsurv5_eq] using hrun₅
    have hp6 : (EMProg.pure (fun st : (BipCtx W × (Fin W × Fin W)) × Fin W =>
        (st, (bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 8,
          finOfNat W (numBlocks B st.2.val),
          bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 9,
          bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 6)))
        |>.comp ((emSort (leF0 (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run (inp, lenPathF) cfg₅ (inp, lenPathF) cfg₆ io₆ :=
      run_pure_first_fst hwf₅ (by dsimp only [lenPathF]; rw [hfn_qPath]; exact hrun₆)
    have hp7 : (EMProg.pure (fun st : (BipCtx W × (Fin W × Fin W)) × Fin W =>
        (st, (bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 6,
          finOfNat W (numBlocks B st.2.val),
          bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 7, ())))
        |>.comp ((emScanMap (by omega : 3 ≤ M / B)
          (fun () e => ((), some (mkElem W e.f1.val 0 0 0)))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run (inp, lenPathF) cfg₆ (inp, lenPathF) cfg₇
        (numBlocks B lenPath + numBlocks B lenPath) :=
      run_pure_first_fst hwf₆ (by
        dsimp only [lenPathF]; rw [hfn_qPath]
        simpa only [hys₆_len, hstep7_eq, List.length_map, hpath_len] using hrun₇)
    have hp8 : (EMProg.pure (fun st : (BipCtx W × (Fin W × Fin W)) × Fin W =>
        (st, (bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 8, finOfNat W 1, st.1.2.2)))
        |>.comp ((emGenerate (by omega : 0 < M / B)
          (fun x : Fin W => (x, mkElem W x.val 0 0 0))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run
        (inp, lenPathF) cfg₇ (inp, lenPathF) cfg₈ (numBlocks B 1) :=
      run_pure_first_fst hwf₇ (by rw [hfn_1]; exact hrun₈)
    have hp9 : (EMProg.pure (fun st : (BipCtx W × (Fin W × Fin W)) × Fin W =>
        (st, (bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 7,
          finOfNat W (numBlocks B st.2.val),
          bipSlot B st.1.1.1.1 st.1.1.1.2.1 st.1.1.2.2.2 8,
          finOfNat W (numBlocks B 1), st.1.1.2.2.1, ())))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (crConcatStep (W := W))).first _)
        |>.comp (EMProg.pure fun p => BipartiteCert.no (finOfNat W (p.1.2.val + 1)))).Run
        (inp, lenPathF) cfg₈ (BipartiteCert.no (finOfNat W (lenPath + 1))) cfg₉
        (numBlocks B lenPath + numBlocks B 1 + numBlocks B (lenPath + 1)) :=
      run_pure_first_map (g := fun p : ((BipCtx W × (Fin W × Fin W)) × Fin W) × (Unit × Fin W) =>
          BipartiteCert.no (finOfNat W (p.1.2.val + 1)))
        hwf₈ (by
          dsimp only [inp, ctx, lenPathF]; rw [hfn_qPath, hfn_q1]
          simpa only [List.length_map, List.length_singleton, hpath_len, hcat9_eq,
            oddCycleCertArray_length, hcyc_len] using hrun₉)
    exact EMProg.run_comp hwf hp1
      (EMProg.run_comp hwf₁ hp2
        (EMProg.run_comp hwf₂ hp3
          (EMProg.run_comp hwf₃ hp4
            (EMProg.run_comp hwf₄ hp5
              (EMProg.run_comp hwf₅ hp6
                (EMProg.run_comp hwf₆ hp7
                  (EMProg.run_comp hwf₇ hp8 hp9)))))))
  refine ⟨cyc, finOfNat W (lenPath + 1), cfg₉, _, hrun_all, hio_bound, hcyc_odd,
    by rw [finOfNat_val (by omega), hcyc_len], hds₉, fun a haC haS => ?_⟩
  rw [hpres₉ a (by
        rw [hcat9_eq, oddCycleCertArray_length, hcyc_len]
        rcases haC with h | h <;> [left; right] <;> omega),
      hpres₈ a (by rw [hsl_val 8 (by omega)]; rcases haS with h | h <;> [left; right] <;> omega),
      hpres₇ a (by
        rw [hstep7_eq, List.length_map, hpath_len, hsl_val 7 (by omega)]
        rcases haS with h | h <;> [left; right] <;> omega),
      hpres₆ a (by rw [hsl_val 6 (by omega)]; rcases haS with h | h <;> [left; right] <;> omega)
        (by rw [hsl_val 9 (by omega)]; rcases haS with h | h <;> [left; right] <;> omega),
      hpres₅ a (by
        rw [show (runTwoStream _ _ _ _).2 = survElems from hsurv5_eq, hsl_val 8 (by omega)]
        rcases haS with h | h <;> [left; right] <;> omega),
      hpres₄ a (by
          rw [htagArc_len, hsl_val 7 (by omega)]
          rcases haS with h | h <;> [left; right] <;> omega)
        (by
          rw [htagArc_len, hsl_val 9 (by omega)]
          rcases haS with h | h <;> [left; right] <;> omega),
      hpres₃ a (by
        rw [htag3_eq, htagArc_len, hsl_val 6 (by omega)]
        rcases haS with h | h <;> [left; right] <;> omega)]

/-! ### Top-level Bipartiteness Certifier (`emCertifyBipartite` and `lem_cycle`) -/

/-- Full deterministic external-memory bipartiteness certifier (`lem_cycle`, Lemma 4 of
`arXiv:2210.13057`): runs Phase 1 (`emBuildEulerAndRank`), Phase 2 (`emColorAndCheckBip`), and
dispatches to `emWriteBipYes` (YES, `O(scan(n))` I/Os) or `emExtractOddCycle` (NO). -/
def emCertifyBipartite {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (BipCtx W) (BipartiteCert W) :=
  let p1 : EMProg W M B (BipCtx W) (BipCtx W) :=
    EMProg.pure (fun ctx : BipCtx W =>
      (ctx, (ctx.1.1, ctx.1.2.1, ctx.1.2.2, ctx.2.1.2.2.1, ctx.2.1.2.2.2, ctx.2.2.2)))
    |>.comp ((emBuildEulerAndRank hF8).first (BipCtx W))
    |>.comp (EMProg.pure Prod.fst)
  let p2 : EMProg W M B (BipCtx W) (Sum (BipCtx W) (BipCtx W × (Fin W × Fin W))) :=
    EMProg.pure (fun ctx : BipCtx W => (ctx, ctx))
    |>.comp ((emColorAndCheckBip hF8).first (BipCtx W))
    |>.comp (EMProg.pure fun p =>
      if p.2.1 then Sum.inr (p.1, p.2.2) else Sum.inl p.1)
  p1.comp (p2.comp (EMProg.cond (emWriteBipYes (by omega : 3 ≤ M / B)) (emExtractOddCycle hF8)))

/-- **Lemma 4 (`lem_cycle`, `main.tex:480-500`)**:
Given a graph `G` with `n` vertices and `m` edges and a spanning forest `T` of `G` stored in
external memory (`AdjRowRep`), `emCertifyBipartite` certifies deterministically whether `G` is
bipartite in `≤ 1500 * sortIO M B (n + 1 + 2 * m)` I/Os (with `1 ≤ B`, `8 ≤ M / B`, zero
tall-cache assumption):
- In the YES case (`G.IsBipartite`), the final YES-certificate write phase writes a valid
  bipartition `(U, V \ U)` (`bipartiteCertArray W n col`) to `certBase` in
  `2 * numBlocks B n ≤ 2 * scanIO B n` (`O(scan(n))`) I/Os.
- In the NO case (`¬ G.IsBipartite`), it writes a simple odd cycle `cyc` (`oddCycleCertArray W cyc`)
  of length `lenF.val` to `certBase`. -/
theorem lem_cycle {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF8 : 8 ≤ M / B) (hW3 : 3 ≤ W)
    {n : ℕ} (G T : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hSF : IsSpanningForestOf T G)
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W)
    (h4mW : 4 * G.edgeFinset.card < W)
    {ptrG edgeG ptrT edgeT certBase scrBase : Fin W}
    (hscrW : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) < W)
    (hdisjPG : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ ptrG.val ∨
      ptrG.val + numBlocks B (n + 1) ≤ scrBase.val)
    (hdisjEG : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ edgeG.val ∨
      edgeG.val + numBlocks B (2 * G.edgeFinset.card) ≤ scrBase.val)
    (hdisjPT : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ ptrT.val ∨
      ptrT.val + numBlocks B (n + 1) ≤ scrBase.val)
    (hdisjET : scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ edgeT.val ∨
      edgeT.val + numBlocks B (2 * T.edgeFinset.card) ≤ scrBase.val)
    (hdisjC : certBase.val + numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ scrBase.val ∨
      scrBase.val + 91 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ certBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrepG : AdjRowRep W B G cfg.disk ptrG.val edgeG.val)
    (hrepT : AdjRowRep W B T cfg.disk ptrT.val edgeT.val) :
    let Q := numBlocks B (n + 1 + 2 * G.edgeFinset.card)
    let ctx : BipCtx W :=
      ((⟨n, by omega⟩, ⟨G.edgeFinset.card, by omega⟩,
        ⟨T.edgeFinset.card, by have := card_edgeFinset_le_of_le hSF.1; omega⟩),
       (ptrG, edgeG, ptrT, edgeT), (certBase, scrBase))
    ∃ (cert : BipartiteCert W) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emCertifyBipartite (W := W) (M := M) (B := B) hF8).Run ctx cfg cert cfg' io ∧
      io ≤ 1500 * sortIO M B (n + 1 + 2 * G.edgeFinset.card) ∧
      (match cert with
       | .yes =>
           G.IsBipartite ∧
           ∃ (col : Fin n → Bool) (cfgMid : EMConfig W (M / B)) (ioPre ioCert : ℕ),
             io = ioPre + ioCert ∧
             ioCert ≤ 2 * scanIO B n ∧
             (emWriteBipYes (W := W) (M := M) (B := B) (by omega : 3 ≤ M / B)).Run
               ctx cfgMid BipartiteCert.yes cfg' ioCert ∧
             (∀ u v : Fin n, G.Adj u v → col u ≠ col v) ∧
             DiskSlice cfg'.disk B certBase.val (bipartiteCertArray W n col)
       | .no lenF =>
           ¬ G.IsBipartite ∧
           ∃ cyc : List (Fin n),
             IsSimpleOddCycle G cyc ∧
             lenF.val = cyc.length ∧
             DiskSlice cfg'.disk B certBase.val (oddCycleCertArray W cyc)) ∧
      (∀ a,
        (a < certBase.val ∨ certBase.val + Q ≤ a) →
        (a < scrBase.val ∨ scrBase.val + 91 * Q ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  let N := n + 1 + 2 * G.edgeFinset.card
  let Q := numBlocks B N
  have hmT_le : T.edgeFinset.card ≤ G.edgeFinset.card := card_edgeFinset_le_of_le hSF.1
  let ctx : BipCtx W :=
    ((⟨n, by omega⟩, ⟨G.edgeFinset.card, by omega⟩, ⟨T.edgeFinset.card, by omega⟩),
     (ptrG, edgeG, ptrT, edgeT), (certBase, scrBase))
  -- Phase 1: Euler tour & cycle ranking
  obtain ⟨cid, rank, clen, cfg₁, io₁, hcr, hrun₁, hio₁, hdir0₁, hcr4₁, hpres₁⟩ :=
    emBuildEulerAndRank_run hB hF8 hW3 hSF.1 hnmW h4mW hscrW hdisjPT hdisjET hwf hrepT
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hclen_le : ∀ i : Fin (2 * T.edgeFinset.card), clen i ≤ 2 * T.edgeFinset.card := fun i => by
    rw [hcr.clen_eq_sum]
    calc (Finset.univ.filter fun y : Fin (2 * T.edgeFinset.card) => cid y = cid i).sum (fun _ => 1)
        ≤ Finset.univ.sum (fun _ : Fin (2 * T.edgeFinset.card) => 1) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = 2 * T.edgeFinset.card := by simp
  have hrankW : ∀ i, rank i < W := fun i =>
    lt_of_lt_of_le (hcr.rank_lt i) ((hclen_le i).trans (by omega))
  have hrepG₁ : AdjRowRep W B G cfg₁.disk ptrG.val edgeG.val := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [ptrArray_length] at hj
      rw [hpres₁ _ (by rcases hdisjPG with h | h <;> [right; left] <;> omega)]
      exact hrepG.1 j (by rw [ptrArray_length]; exact hj)
    · rw [edgeArray_length] at hj
      rw [hpres₁ _ (by rcases hdisjEG with h | h <;> [right; left] <;> omega)]
      exact hrepG.2 j (by rw [edgeArray_length]; exact hj)
  have hptrT₁ : DiskSlice cfg₁.disk B ptrT.val (ptrArray W T) := by
    intro j hj; rw [ptrArray_length] at hj
    rw [hpres₁ _ (by rcases hdisjPT with h | h <;> [right; left] <;> omega)]
    exact hrepT.1 j (by rw [ptrArray_length]; exact hj)
  -- Phase 2: 2-coloring & edge check
  obtain ⟨res, cfg₂, io₂, hrun₂, hio₂, hcol5₂, hres_f, hres_t, hpres₂⟩ :=
    emColorAndCheckBip_run hB hF8 (by omega) hSF.1 hnmW hscrW hdisjPG hdisjEG hdisjPT
      (certBase := certBase) (edgeT := edgeT) hrankW hwf₁ hrepG₁ hptrT₁ hcr4₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hp1_run : (EMProg.pure (fun ctx : BipCtx W =>
      (ctx, (ctx.1.1, ctx.1.2.1, ctx.1.2.2, ctx.2.1.2.2.1, ctx.2.1.2.2.2, ctx.2.2.2)))
      |>.comp ((emBuildEulerAndRank hF8).first (BipCtx W))
      |>.comp (EMProg.pure Prod.fst)).Run ctx cfg ctx cfg₁ io₁ :=
    run_pure_first_fst hwf hrun₁
  -- Branch on res.1
  cases hflag : res.1 with
  | false =>
      obtain ⟨cfg₃, hrun₃, hio₃_scan, hdsCert₃, hpres₃⟩ :=
        emWriteBipYes_run hB (by omega : 3 ≤ M / B) (by omega) (by omega)
          (mT := T.edgeFinset.card) (by omega)
          (ptrG := ptrG) (edgeG := edgeG) (ptrT := ptrT) (edgeT := edgeT)
          hscrW hdisjC hwf₂ hcol5₂
      have hvalid := hres_f hflag
      have hbipG : G.IsBipartite :=
        ⟨SimpleGraph.Coloring.mk (fun v => if eulerColor T rank v then 1 else 0) fun {u v} huv => by
          have hne := hvalid u v huv
          cases hu : eulerColor T rank u <;> cases hv : eulerColor T rank v <;> simp_all⟩
      have hqN_le_sort : numBlocks B n ≤ sortIO M B (n + 1 + 2 * G.edgeFinset.card) :=
        ((numBlocks_mono (by omega)).trans (numBlocks_le_scanIO B _)).trans (scanIO_le_sortIO ..)
      have hp2_run : (EMProg.pure (fun ctx : BipCtx W => (ctx, ctx))
          |>.comp ((emColorAndCheckBip hF8).first (BipCtx W))
          |>.comp (EMProg.pure fun p =>
            if p.2.1 then Sum.inr (p.1, p.2.2) else Sum.inl p.1)).Run
          ctx cfg₁ (Sum.inl ctx) cfg₂ io₂ := by
        have h := run_pure_first_map (f := fun ctx : BipCtx W => (ctx, ctx))
          (g := fun p : BipCtx W × (Bool × Fin W × Fin W) =>
            if p.2.1 then Sum.inr (p.1, p.2.2) else Sum.inl p.1) hwf₁ hrun₂
        simpa only [hflag, Bool.false_eq_true, ↓reduceIte] using h
      refine ⟨BipartiteCert.yes, cfg₃, io₁ + (io₂ + 2 * numBlocks B n), ?_, by omega,
        ⟨hbipG, eulerColor T rank, cfg₂, io₁ + io₂, 2 * numBlocks B n, by omega, hio₃_scan,
          hrun₃, hvalid, hdsCert₃⟩, fun a haC haS => ?_⟩
      · dsimp only [emCertifyBipartite]
        exact EMProg.run_comp hwf hp1_run
          (EMProg.run_comp hwf₁ hp2_run (EMProg.run_cond_inl hrun₃))
      · have hqN_le : numBlocks B n ≤ numBlocks B (n + 1 + 2 * G.edgeFinset.card) :=
          numBlocks_mono (by omega)
        rw [hpres₃ a (by rcases haC with h | h <;> [left; right] <;> omega),
            hpres₂ a (by rcases haS with h | h <;> [left; right] <;> omega),
            hpres₁ a haS]
  | true =>
      obtain ⟨ha, hb, hab, hcol⟩ := hres_t hflag
      let aV : Fin n := ⟨res.2.1.val, ha⟩
      let bV : Fin n := ⟨res.2.2.val, hb⟩
      have hptrT₂ : DiskSlice cfg₂.disk B ptrT.val (ptrArray W T) := by
        intro j hj; rw [← hptrT₁ j hj]; rw [ptrArray_length] at hj
        exact hpres₂ _ (by rcases hdisjPT with h | h <;> [right; left] <;> omega)
      have hqT_le : numBlocks B (2 * T.edgeFinset.card) ≤
          numBlocks B (n + 1 + 2 * G.edgeFinset.card) := numBlocks_mono (by omega)
      have hdir0₂ : DiskSlice cfg₂.disk B (scrBase.val + 0 * (2 * Q)) (dirEdgeArray W T) := by
        intro j hj; rw [← hdir0₁ j hj]; rw [dirEdgeArray_length] at hj
        exact hpres₂ _ (by left; omega)
      have hcr4₂ : DiskSlice cfg₂.disk B (scrBase.val + 4 * (2 * Q))
          (cycleRankArray W (2 * T.edgeFinset.card) cid rank clen) := by
        intro j hj; rw [← hcr4₁ j hj]; rw [cycleRankArray_length] at hj
        exact hpres₂ _ (by dsimp only [Q, N]; left; omega)
      obtain ⟨cyc, lenF, cfg₃, io₃, hrun₃, hio₃, hcyc_odd, hlen_eq, hdsCert₃, hpres₃⟩ :=
        emExtractOddCycle_run hB hF8 hW3 hSF hnmW h4mW hscrW hdisjC hcr hab hcol
          (ptrG := ptrG) (edgeG := edgeG) (edgeT := edgeT) hwf₂ hptrT₂ hdir0₂ hcr4₂
      have hrun₃' : (emExtractOddCycle (W := W) (M := M) (B := B) hF8).Run
          (ctx, res.2) cfg₂ (BipartiteCert.no lenF) cfg₃ io₃ := by
        rwa [← show (⟨aV.val, by omega⟩, ⟨bV.val, by omega⟩) = res.2 from
          Prod.ext (Fin.ext rfl) (Fin.ext rfl)]
      have hp2_run : (EMProg.pure (fun ctx : BipCtx W => (ctx, ctx))
          |>.comp ((emColorAndCheckBip hF8).first (BipCtx W))
          |>.comp (EMProg.pure fun p =>
            if p.2.1 then Sum.inr (p.1, p.2.2) else Sum.inl p.1)).Run
          ctx cfg₁ (Sum.inr (ctx, res.2)) cfg₂ io₂ := by
        have h := run_pure_first_map (f := fun ctx : BipCtx W => (ctx, ctx))
          (g := fun p : BipCtx W × (Bool × Fin W × Fin W) =>
            if p.2.1 then Sum.inr (p.1, p.2.2) else Sum.inl p.1) hwf₁ hrun₂
        simpa only [hflag, ↓reduceIte] using h
      refine ⟨BipartiteCert.no lenF, cfg₃, io₁ + (io₂ + io₃), ?_, by omega,
        ⟨hcyc_odd.not_isBipartite, cyc, hcyc_odd, hlen_eq, hdsCert₃⟩, fun a haC haS => ?_⟩
      · dsimp only [emCertifyBipartite]
        exact EMProg.run_comp hwf hp1_run
          (EMProg.run_comp hwf₁ hp2_run (EMProg.run_cond_inr hrun₃'))
      · rw [hpres₃ a haC (by rcases haS with h | h <;> [left; right] <;> omega),
            hpres₂ a (by rcases haS with h | h <;> [left; right] <;> omega),
            hpres₁ a haS]

end Papers.arxiv_2210_13057
