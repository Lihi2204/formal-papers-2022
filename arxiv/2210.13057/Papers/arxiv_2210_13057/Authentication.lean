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

public import Papers.arxiv_2210_13057.AuthSplitTP
public import Papers.arxiv_2210_13057.Bipartite
public import Papers.arxiv_2210_13057.Chain

import Mathlib.Tactic.Ring

/-!
# Appendix (Part 2): Authenticating Threshold and Bipartite Chain YES-Certificates

This module completes the Appendix of Meyer–Tran–Tsakalidis (`arXiv:2210.13057`,
`main.tex:602-611,620-626`):

- **`prop_auth_threshold`** (`prop:auth-threshold`, `main.tex:602-611`): `emAuthThreshold`
  authenticates any `k`-element vertex sequence `β : Fin k ↪ Fin n` (reading vertex IDs from `f0`
  or `f1`, thereby directly accepting `nnoCertArray W G σ k` as well as plain `[(β r, 0, 0, 0)]`)
  against `AdjRowRep W B G` in `≤ 45 * sortIO M B (n + 1 + 2 * m)` I/Os, returning
  `true ↔ G.IsSplitPartition (Set.range β)ᶜ (Set.range β) ∧ IsNNO G (Set.range β) βEquiv`
  (and hence `→ G.IsThresholdGraph`).
- **`prop_auth_chain`** (`main.tex:620-626`): `emAuthChain` authenticates any bipartition + dual
  NNO certificate `[(σ r, ...)]` with cut `s ≤ n` (including `chainCertArray W n σ s`) against
  `AdjRowRep W B G` in `≤ 45 * sortIO M B (n + 1 + 2 * m)` I/Os, returning
  `true ↔ G.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧ IsNNO G W βW ∧ IsNNO G U βU`
  (and hence `→ IsBipartiteChainGraph G`).
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Helper: Adjacent-pair NNO equivalence on a contiguous rank interval -/

private theorem adjacent_nno_iff_range {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (H : SimpleGraph (Fin n)) (hIndep : H.IsIndepSet {u : Fin n | a ≤ u.val ∧ u.val < b}) :
    (∀ (u v : Fin n), a ≤ u.val → ∀ (hub : u.val + 1 < b), H.Adj u v →
      H.Adj ⟨u.val + 1, by omega⟩ v) ↔
    (∀ i j : Fin (b - a), i ≤ j →
      H.neighborSet ⟨a + i.val, by omega⟩ \ {u : Fin n | a ≤ u.val ∧ u.val < b} ⊆
      H.neighborSet ⟨a + j.val, by omega⟩ \ {u : Fin n | a ≤ u.val ∧ u.val < b}) := by
  constructor
  · intro hadj i j hij v hv
    refine ⟨?_, hv.2⟩
    have hstep : ∀ (d r : ℕ) (hr : r + d < b - a),
        H.Adj ⟨a + r, by omega⟩ v → H.Adj ⟨a + (r + d), by omega⟩ v := by
      intro d; induction d with
      | zero => intro r _ h; simpa using h
      | succ d ih =>
          intro r hr h
          have h1 : H.Adj ⟨a + (r + d), by omega⟩ v := ih r (by omega) h
          have h2 := hadj ⟨a + (r + d), by omega⟩ v (by dsimp only; omega) (by dsimp only; omega) h1
          have heq : (⟨a + (r + d) + 1, by omega⟩ : Fin n) = ⟨a + (r + (d + 1)), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [heq] at h2
    have hle : i.val ≤ j.val := hij
    have h := hstep (j.val - i.val) i.val (by omega) hv.1
    have heq : (⟨a + (i.val + (j.val - i.val)), by omega⟩ : Fin n) = ⟨a + j.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [heq] at h
  · intro hnno u v hau hub huv
    have hv_not : v ∉ {w : Fin n | a ≤ w.val ∧ w.val < b} := fun hv_in =>
      hIndep ⟨hau, by omega⟩ hv_in (H.ne_of_adj huv) huv
    let i : Fin (b - a) := ⟨u.val - a, by omega⟩
    let j : Fin (b - a) := ⟨u.val + 1 - a, by omega⟩
    have hij : i ≤ j := by simp only [Fin.le_def, i, j]; omega
    have hu_eq : (⟨a + i.val, by omega⟩ : Fin n) = u := Fin.ext (by dsimp only [i]; omega)
    have hu1_eq : (⟨a + j.val, by omega⟩ : Fin n) = ⟨u.val + 1, by omega⟩ :=
      Fin.ext (by dsimp only [j]; omega)
    have hmem : v ∈ H.neighborSet ⟨a + i.val, by omega⟩ \ {w : Fin n | a ≤ w.val ∧ w.val < b} :=
      ⟨by rwa [hu_eq], hv_not⟩
    have hres := hnno i j hij hmem
    rw [hu1_eq] at hres
    exact hres.1

/-! ### Appendix Proposition 2: Threshold-Graph Authentication (`prop:auth-threshold`) -/

/-- External-memory authenticator for threshold-graph YES-certificates (`prop:auth-threshold`,
`main.tex:602-611`). Input is `(inp, kF)` where
`inp = (n, 2m, ptrG, edgeG, certBase, scrBase)` and `certBase` holds a `k`-element vertex ordering
`β = (u_0, ..., u_{k-1})` (reading vertex IDs from `f1` if `useF1 = true`, e.g. `nnoCertArray`,
or from `f0` if `useF1 = false`). -/
def emAuthThreshold {W M B : ℕ} [NeZero W] (hF6 : 6 ≤ M / B) (useF1 : Bool) :
    EMProg W M B (AuthIn W × Fin W) Bool :=
  let In := AuthIn W × Fin W
  let sl (st : In) (idx : ℕ) : Fin W := authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 idx
  -- 1: extend β (length k at certBase) -> rankArray W σ at s0 (scratch s1, s2, s7)
  let p1 : EMProg W M B In In :=
    EMProg.pure (fun st : In =>
      (st, (st.1.2.2.2.2.1, st.2, st.1.1, sl st 1, sl st 2, sl st 7, sl st 0)))
    |>.comp ((emAuthExtendToRank (W := W) (M := M) (B := B) hF6 useF1).first In)
    |>.comp (EMProg.pure Prod.fst)
  -- 2: materialize dirEdgeArray W G -> s1
  let p2 : EMProg W M B In In :=
    EMProg.pure (fun st : In =>
      (st, (st.1.2.2.1, finOfNat W (numBlocks B (st.1.1.val + 1)),
        st.1.2.2.2.1, finOfNat W (numBlocks B st.1.2.1.val), sl st 1,
        (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
    |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (matDirStep (W := W))).first In)
    |>.comp (EMProg.pure Prod.fst)
  -- 3: relabel dirEdgeArray W G by rankArray W σ -> s2 (scratch s3, s4, s7)
  let p3 : EMProg W M B In In :=
    EMProg.pure (fun st : In =>
      (st, (sl st 1, sl st 0, st.1.1, st.1.2.1, sl st 3, sl st 4, sl st 7, sl st 2)))
    |>.comp ((emRelabelDirEdges (W := W) (M := M) (B := B) hF6).first In)
    |>.comp (EMProg.pure Prod.fst)
  -- 4: fold authRelabSplitStep on s2 -> (st, splitOk)
  let p4 : EMProg W M B In (In × Bool) :=
    EMProg.pure (fun st : In =>
      (st, (sl st 2, finOfNat W (numBlocks B st.1.2.1.val),
        (st.2, (⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W)))))
    |>.comp ((emScanFold (by omega : 0 < M / B) (authRelabSplitStep (W := W))).first In)
    |>.comp (EMProg.pure fun (st, (_, badII, cntKK)) =>
      let kSize := st.1.1.val - st.2.val
      (st, decide (badII.val = 0 ∧ cntKK.val = kSize * (kSize - 1))))
  -- 5: scan-map authShiftNNOStep (kF, kF) on s2 -> s3, outputting shiftedLen
  let p5 : EMProg W M B (In × Bool) ((In × Bool) × Fin W) :=
    EMProg.pure (fun p : In × Bool =>
      (p, (sl p.1 2, finOfNat W (numBlocks B p.1.1.2.1.val), sl p.1 3, (p.1.2, p.1.2))))
    |>.comp ((emScanMap (by omega : 3 ≤ M / B) (authShiftNNOStep (W := W))).first (In × Bool))
    |>.comp (EMProg.pure fun (p, (_, lenSh)) => (p, lenSh))
  -- 6: two-stream authSubsetStep on (s3, s2) -> s4, returning splitOk && nnoOk
  let p6 : EMProg W M B ((In × Bool) × Fin W) Bool :=
    EMProg.pure (fun ((st, splitOk), lenSh) =>
      (splitOk, (sl st 3, finOfNat W (numBlocks B lenSh.val),
        sl st 2, finOfNat W (numBlocks B st.1.2.1.val), sl st 4, true)))
    |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (authSubsetStep (W := W))).first Bool)
    |>.comp (EMProg.pure fun (splitOk, (nnoOk, _)) => splitOk && nnoOk)
  p1.comp (p2.comp (p3.comp (p4.comp (p5.comp p6))))

/-- **Appendix Proposition (`prop:auth-threshold`, `main.tex:602-611`)**:
Authenticating any `k`-element vertex ordering `β : Fin k ↪ Fin n` (stored with vertex IDs in `f0`
if `useF1 = false`, or in `f1` if `useF1 = true`, directly covering `nnoCertArray W G σ k`) against
`AdjRowRep W B G` takes `≤ 45 * sortIO M B (n + 1 + 2 * m)` I/Os, returning
`true ↔ G.IsSplitPartition (Set.range β)ᶜ (Set.range β) ∧ IsNNO G (Set.range β) βEquiv`
(and hence `→ G.IsThresholdGraph`). -/
theorem prop_auth_threshold {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF6 : 6 ≤ M / B) (useF1 : Bool)
    {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (β : Fin k ↪ Fin n) (g0 g1 g2 g3 : Fin k → ℕ)
    (hv : ∀ r : Fin k, (if useF1 then g1 r else g0 r) = (β r).val)
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W)
    (h4mW : 4 * G.edgeFinset.card < W)
    (hnkW : n + k < W)
    {ptrG edgeG certBase scrBase : Fin W}
    (hscrW : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) < W)
    (hdisjP : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ ptrG.val ∨
      ptrG.val + numBlocks B (n + 1) ≤ scrBase.val)
    (hdisjE : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ edgeG.val ∨
      edgeG.val + numBlocks B (2 * G.edgeFinset.card) ≤ scrBase.val)
    (hdisjC : certBase.val + numBlocks B n ≤ scrBase.val ∨
      scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ certBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrG.val edgeG.val)
    (hcert : DiskSlice cfg.disk B certBase.val
      ((List.finRange k).map fun r => mkElem W (g0 r) (g1 r) (g2 r) (g3 r))) :
    let inp : AuthIn W :=
      (⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ptrG, edgeG, certBase, scrBase)
    let βEquiv : Fin k ≃ Set.range β := Equiv.ofInjective β β.injective
    ∃ (ans : Bool) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emAuthThreshold (W := W) (M := M) (B := B) hF6 useF1).Run
        (inp, ⟨k, by omega⟩) cfg ans cfg' io ∧
      io ≤ 45 * sortIO M B (n + 1 + 2 * G.edgeFinset.card) ∧
      (ans = true ↔
        G.IsSplitPartition (Set.range β)ᶜ (Set.range β) ∧ IsNNO G (Set.range β) βEquiv) ∧
      (ans = true → G.IsThresholdGraph) ∧
      (∀ a, a < scrBase.val ∨
        scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ a →
        cfg'.disk a = cfg.disk a) := by
  set twoM := 2 * G.edgeFinset.card
  set N := n + 1 + twoM
  set Q := numBlocks B N
  have hqN_le : numBlocks B n ≤ Q := numBlocks_mono (by omega)
  have hqP_le : numBlocks B (n + 1) ≤ Q := numBlocks_mono (by omega)
  have hqM_le : numBlocks B twoM ≤ Q := numBlocks_mono (by omega)
  have hq2m_eq : numBlocks B (2 * G.edgeFinset.card) = numBlocks B twoM := rfl
  have hqMN_le : numBlocks B (twoM + n) ≤ Q := numBlocks_mono (by omega)
  have hq2mn_eq : numBlocks B (2 * G.edgeFinset.card + n) = numBlocks B (twoM + n) := rfl
  have hQ_eq : numBlocks B (n + 1 + 2 * G.edgeFinset.card) = Q := rfl
  have hqNK_le : numBlocks B (n + k) ≤ 2 * Q := (numBlocks_add_le hB).trans (by
    have : numBlocks B k ≤ Q := numBlocks_mono (by omega); omega)
  have hQ_le_scan : Q ≤ scanIO B N := numBlocks_le_scanIO B N
  have hscan_le_sort : scanIO B N ≤ sortIO M B N := scanIO_le_sortIO M B N
  let nF : Fin W := ⟨n, by omega⟩
  let mF : Fin W := ⟨twoM, by omega⟩
  let kF : Fin W := ⟨k, by omega⟩
  let inp : AuthIn W := (nF, mF, ptrG, edgeG, certBase, scrBase)
  let st0 : AuthIn W × Fin W := (inp, kF)
  let slF (idx : ℕ) : Fin W := authSlot B nF mF scrBase idx
  have hsl_val : ∀ idx ≤ 7, (slF idx).val = scrBase.val + idx * (2 * Q) := fun idx hidx =>
    finOfNat_val (by
      change scrBase.val + idx * (2 * Q) < W
      have : idx * (2 * Q) ≤ 14 * Q := by nlinarith
      omega)
  have hfn_qP : finOfNat W (numBlocks B (n + 1)) =
      ⟨numBlocks B (n + 1), by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega))
  have hfn_qM : finOfNat W (numBlocks B twoM) =
      ⟨numBlocks B twoM, by have := numBlocks_le_self (B := B) (N := twoM) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := twoM) hB; omega))
  let σ : Fin n ≃ Fin n := extendEquiv hk β
  let H : SimpleGraph (Fin n) := G.comap σ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G σ
  have hlenH : (dirEdgeArray W H).length = twoM := by rw [dirEdgeArray_length, hmH]
  -- Step 1: extend β -> rankArray W σ at s0
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hrank₁, hpres₁⟩ :=
    emAuthExtendToRank_run hB hF6 useF1 (by omega) hk β g0 g1 g2 g3 hv
      (buf1 := slF 1) (buf2 := slF 2) (bufScr := slF 7) (outBase := slF 0)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjC with h | h <;> [right; left] <;> omega)
      (by rw [hsl_val 1 (by omega), hsl_val 2 (by omega)]; right; omega)
      (by rw [hsl_val 1 (by omega), hsl_val 7 (by omega)]; right; omega)
      (by rw [hsl_val 2 (by omega), hsl_val 7 (by omega)]; left; omega)
      (by rw [hsl_val 0 (by omega), hsl_val 1 (by omega)]; left; omega)
      (by rw [hsl_val 0 (by omega), hsl_val 2 (by omega)]; left; omega)
      hwf hcert
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ : AdjRowRep W B G cfg₁.disk ptrG.val edgeG.val := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [ptrArray_length] at hj
      rw [hpres₁ _ (by rw [hsl_val 1 (by omega)]
                       rcases hdisjP with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 2 (by omega)]; rcases hdisjP with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 7 (by omega)]; rcases hdisjP with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 0 (by omega)]; rcases hdisjP with h | h <;> [right; left] <;> omega)]
      exact hrep.1 j (by rw [ptrArray_length]; exact hj)
    · rw [edgeArray_length] at hj
      rw [hpres₁ _ (by rw [hsl_val 1 (by omega)]
                       rcases hdisjE with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 2 (by omega)]; rcases hdisjE with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 7 (by omega)]; rcases hdisjE with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 0 (by omega)]; rcases hdisjE with h | h <;> [right; left] <;> omega)]
      exact hrep.2 j (by rw [edgeArray_length]; exact hj)
  -- Step 2: materialize dirEdgeArray W G -> s1
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdir₂, hpres₂⟩ :=
    emMaterializeDirEdges_run hB (by omega : 4 ≤ M / B) G hnmW (outBase := slF 1)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjP with h | h <;> [left; right] <;> omega)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjE with h | h <;> [left; right] <;> omega)
      hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hrank₂ : DiskSlice cfg₂.disk B (slF 0).val (rankArray W σ) := by
    intro j hj; rw [← hrank₁ j hj]; rw [rankArray_length] at hj
    exact hpres₂ _ (by rw [hsl_val 0 (by omega), hsl_val 1 (by omega)]; left; omega)
  -- Step 3: relabel dirEdgeArray W G -> dirEdgeArray W H at s2
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdir₃, hpres₃⟩ :=
    emRelabelDirEdges_run hB hF6 G σ (by omega)
      (dirBase := slF 1) (rankBase := slF 0) (buf1 := slF 3) (buf2 := slF 4)
      (bufScr := slF 7) (outBase := slF 2)
      (by dsimp only
          rw [hsl_val 0 (by omega), hsl_val 1 (by omega), hsl_val 2 (by omega),
              hsl_val 3 (by omega), hsl_val 4 (by omega), hsl_val 7 (by omega)]
          exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
            Or.inl (by omega), Or.inr (by omega), Or.inr (by omega), Or.inl (by omega),
            Or.inl (by omega)⟩)
      hwf₂ hdir₂ hrank₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  -- Step 4: fold authRelabSplitStep on s2
  obtain ⟨fr₄, hrun₄⟩ := emScanFold_run hB (by omega : 0 < M / B) (authRelabSplitStep (W := W))
    (base := slF 2) (xs := dirEdgeArray W H)
    (by rw [hlenH]; have := numBlocks_le_self (B := B) (N := twoM) hB; omega)
    (kF, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩) cfg₃ hwf₃ hdir₃
  let cfg₄ : EMConfig W (M / B) := ⟨fr₄, cfg₃.disk⟩
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  let fold4 := (dirEdgeArray W H).foldl (authRelabSplitStep (W := W))
    (kF, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
  let splitOk : Bool := decide (fold4.2.1.val = 0 ∧ fold4.2.2.val = (n - k) * ((n - k) - 1))
  -- Step 5: shift NNO edges (kF, kF) on s2 -> s3
  obtain ⟨cfg₅, hrun₅, hds₅, hpres₅⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) (authShiftNNOStep (W := W))
      (inBase := slF 2) (outBase := slF 3) (xs := dirEdgeArray W H)
      (by rw [hlenH]; omega)
      (by rw [hlenH, hsl_val 2 (by omega), hsl_val 3 (by omega)]; right; omega)
      (kF, kF) cfg₄ hwf₄ hdir₃
  have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
  let shList := (stepBlock (authShiftNNOStep (W := W)) (kF, kF) (dirEdgeArray W H)).2
  have hsh_len_le : shList.length ≤ twoM := by
    have h1 := stepBlock_length_le (authShiftNNOStep (W := W)) (kF, kF) (dirEdgeArray W H)
    rw [hlenH] at h1; exact h1
  have hqSh_le : numBlocks B shList.length ≤ Q := numBlocks_mono (by omega)
  have hfn_qSh : finOfNat W (numBlocks B shList.length) =
      ⟨numBlocks B shList.length, by
        have := numBlocks_le_self (B := B) (N := shList.length) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := shList.length) hB; omega))
  have hdir2_5 : DiskSlice cfg₅.disk B (slF 2).val (dirEdgeArray W H) := by
    intro j hj; rw [← hdir₃ j hj]; rw [hlenH] at hj
    exact hpres₅ _ (by rw [hsl_val 2 (by omega), hsl_val 3 (by omega)]; left; omega)
  -- Step 6: two-stream authSubsetStep on (s3, s2) -> s4
  obtain ⟨cfg₆, hrun₆, _, hpres₆⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (authSubsetStep (W := W))
      (baseL := slF 3) (baseR := slF 2) (outBase := slF 4)
      (xs := shList) (ys := dirEdgeArray W H)
      (by rw [hlenH]; omega)
      (by rw [hlenH, hsl_val 3 (by omega), hsl_val 4 (by omega)]
          have : numBlocks B (shList.length + twoM) ≤ 2 * Q :=
            (numBlocks_add_le hB).trans (by omega)
          right; omega)
      (by rw [hlenH, hsl_val 2 (by omega), hsl_val 4 (by omega)]
          have : numBlocks B (shList.length + twoM) ≤ 2 * Q :=
            (numBlocks_add_le hB).trans (by omega)
          right; omega)
      true cfg₅ hwf₅ hds₅ hdir2_5
  let nnoOk : Bool := (runTwoStream (authSubsetStep (W := W)) true shList (dirEdgeArray W H)).1
  have hsub_nil : (runTwoStream (authSubsetStep (W := W)) true shList (dirEdgeArray W H)).2 = [] :=
    runTwoStream_authSubset_out_nil true shList (dirEdgeArray W H)
  -- Semantic equivalence: splitOk
  have hsplit_iff : splitOk = true ↔ G.IsSplitPartition (Set.range β)ᶜ (Set.range β) := by
    obtain ⟨hbad, hcnt⟩ := foldl_authRelabSplit kF (dirEdgeArray W H) (by omega)
    let isKH : Fin n → Bool := fun u => decide (k ≤ u.val)
    have hKf_card : (Finset.univ.filter fun u : Fin n => isKH u = true).card = n - k := by
      rw [← Finset.card_fin (n - k)]
      refine Finset.card_bij
        (fun u hu => ⟨u.val - k, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isKH, decide_eq_true_eq] at hu
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ h => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isKH, decide_eq_true_eq]
            at hu₁ hu₂
          have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
        (fun r _ => ⟨⟨k + r.val, by omega⟩, by simp [isKH], Fin.ext (by dsimp only; omega)⟩)
    have hbad_eq : fold4.2.1.val = ((List.finRange (2 * H.edgeFinset.card)).filter fun i =>
        decide ((dirEdgeEquiv H i).val.1.val < k ∧ (dirEdgeEquiv H i).val.2.val < k)).length := by
      rw [hbad, dirEdgeArray_eq_finRange, List.filter_map, List.length_map]
      congr 1; apply List.filter_congr; intro i _
      simp only [Function.comp_def, mkElem_eq_mk,
        finOfNat_val (by omega : (dirEdgeEquiv H i).val.1.val < W),
        finOfNat_val (by omega : (dirEdgeEquiv H i).val.2.val < W), kF]
    have hcnt_eq : fold4.2.2.val = ((List.finRange (2 * H.edgeFinset.card)).filter fun i =>
        isKH (dirEdgeEquiv H i).val.1 && isKH (dirEdgeEquiv H i).val.2).length := by
      rw [hcnt, dirEdgeArray_eq_finRange, List.filter_map, List.length_map]
      congr 1; apply List.filter_congr; intro i _
      simp only [Function.comp_def, mkElem_eq_mk, isKH,
        finOfNat_val (by omega : (dirEdgeEquiv H i).val.1.val < W),
        finOfNat_val (by omega : (dirEdgeEquiv H i).val.2.val < W), kF]
      by_cases h1 : k ≤ (dirEdgeEquiv H i).val.1.val <;>
        by_cases h2 : k ≤ (dirEdgeEquiv H i).val.2.val <;> simp [h1, h2]
    have hH_split : splitOk = true ↔
        H.IsSplitPartition {u : Fin n | k ≤ u.val} {u : Fin n | u.val < k} := by
      simp only [splitOk, decide_eq_true_eq, hbad_eq, hcnt_eq, ← hKf_card,
        card_clique_dirEdges_iff H isKH, List.length_eq_zero_iff, List.filter_eq_nil_iff,
        List.mem_finRange, true_imp_iff, decide_eq_true_eq]
      have hsetK : {u : Fin n | isKH u = true} = {u : Fin n | k ≤ u.val} := by
        ext u; simp [isKH]
      rw [hsetK]
      constructor
      · rintro ⟨hI0, hKcl⟩
        refine ⟨Set.disjoint_left.mpr fun u h1 h2 => by
            simp only [Set.mem_ofPred_eq] at h1 h2; omega,
          by ext u; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega,
          hKcl, fun u hu v hv _ huv => ?_⟩
        let i := (dirEdgeEquiv H).symm ⟨(u, v), huv⟩
        have hi := hI0 i; simp only [i, Equiv.apply_symm_apply] at hi
        exact hi ⟨hu, hv⟩
      · intro hsp
        exact ⟨fun i h => hsp.isIndepSet h.1 h.2 (H.ne_of_adj (dirEdgeEquiv H i).2)
          (dirEdgeEquiv H i).2, hsp.isClique⟩
    rw [hH_split]
    have hrange_eq : ∀ v : Fin n, v ∈ Set.range β ↔ (σ.symm v).val < k := fun v =>
      (extendEquiv_symm_lt_iff hk β v).symm
    constructor
    · intro hsp
      refine ⟨disjoint_compl_left, Set.compl_union_self _, fun u hu v hv hne => ?_,
        fun u hu v hv hne huv => ?_⟩
      · have hu' : k ≤ (σ.symm u).val := by
          have := mt (hrange_eq u).mpr hu; omega
        have hv' : k ≤ (σ.symm v).val := by
          have := mt (hrange_eq v).mpr hv; omega
        have hne' : σ.symm u ≠ σ.symm v := fun h => hne (σ.symm.injective h)
        have := hsp.isClique hu' hv' hne'
        simpa only [H, SimpleGraph.comap_adj, Equiv.apply_symm_apply] using this
      · have hu' : (σ.symm u).val < k := (hrange_eq u).mp hu
        have hv' : (σ.symm v).val < k := (hrange_eq v).mp hv
        have hne' : σ.symm u ≠ σ.symm v := fun h => hne (σ.symm.injective h)
        exact hsp.isIndepSet hu' hv' hne' (by simpa only [H, SimpleGraph.comap_adj,
          Equiv.apply_symm_apply] using huv)
    · intro hsp
      refine ⟨Set.disjoint_left.mpr fun u h1 h2 => by
          simp only [Set.mem_ofPred_eq] at h1 h2; omega,
        by ext u; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega,
        fun u hu v hv hne => ?_, fun u hu v hv hne huv => ?_⟩
      · have hu0 : k ≤ u.val := hu
        have hv0 : k ≤ v.val := hv
        have hu' : σ u ∈ (Set.range β)ᶜ := fun hm => by
          have := (hrange_eq (σ u)).mp hm; rw [Equiv.symm_apply_apply] at this; omega
        have hv' : σ v ∈ (Set.range β)ᶜ := fun hm => by
          have := (hrange_eq (σ v)).mp hm; rw [Equiv.symm_apply_apply] at this; omega
        exact hsp.isClique hu' hv' (fun h => hne (σ.injective h))
      · have hu' : σ u ∈ Set.range β := (hrange_eq (σ u)).mpr (by simpa using hu)
        have hv' : σ v ∈ Set.range β := (hrange_eq (σ v)).mpr (by simpa using hv)
        exact hsp.isIndepSet hu' hv' (fun h => hne (σ.injective h)) huv
  -- Semantic equivalence: nnoOk
  obtain ⟨hsh_pw, hsh_mem⟩ := stepBlock_authShiftNNO (W := W) (by omega) H hk hk
  have hnno_iff : nnoOk = true ↔
      ∀ (u v : Fin n) (huk : u.val + 1 < k), H.Adj u v → H.Adj ⟨u.val + 1, by omega⟩ v := by
    rw [show nnoOk = (runTwoStream (authSubsetStep (W := W)) true shList (dirEdgeArray W H)).1
      from rfl, runTwoStream_authSubset hsh_pw (dirEdgeArray_pairwise_ltF0F1 (by omega) H)]
    constructor
    · intro hall u v huk huv
      have hx : mkElem W (u.val + 1) v.val 0 0 ∈ shList :=
        (hsh_mem _).mpr ⟨u, v, huv, Or.inl huk, rfl⟩
      obtain ⟨y, hy, h0, h1⟩ := hall _ hx
      obtain ⟨u', v', hu'v', rfl⟩ := (mem_dirEdgeArray_iff H).mp hy
      have h0v := congrArg Fin.val h0; have h1v := congrArg Fin.val h1
      simp only [mkElem_eq_mk,
        finOfNat_val (by omega : u.val + 1 < W),
        finOfNat_val (by omega : v.val < W), finOfNat_val (by omega : u'.val < W),
        finOfNat_val (by omega : v'.val < W)] at h0v h1v
      have hu' : u' = ⟨u.val + 1, by omega⟩ := Fin.ext h0v.symm
      have hv' : v' = v := Fin.ext h1v.symm
      rwa [← hu', ← hv']
    · intro hadj x hx
      obtain ⟨u, v, huv, hc, rfl⟩ := (hsh_mem x).mp hx
      have huk : u.val + 1 < k := by omega
      refine ⟨mkElem W (u.val + 1) v.val 0 0,
        (mem_dirEdgeArray_iff H).mpr ⟨⟨u.val + 1, by omega⟩, v, hadj u v huk huv, rfl⟩,
        rfl, rfl⟩
  let βEquiv : Fin k ≃ Set.range β := Equiv.ofInjective β β.injective
  have hans_iff : (splitOk && nnoOk) = true ↔
      G.IsSplitPartition (Set.range β)ᶜ (Set.range β) ∧ IsNNO G (Set.range β) βEquiv := by
    rw [Bool.and_eq_true, hsplit_iff, hnno_iff]
    constructor
    · rintro ⟨hsp, hadj⟩
      refine ⟨hsp, ?_⟩
      have hIndH : H.IsIndepSet {u : Fin n | 0 ≤ u.val ∧ u.val < k} := fun u hu v hv hne huv => by
        have hu' : σ u ∈ Set.range β :=
          (extendEquiv_symm_lt_iff hk β (σ u)).mp (by simpa [σ] using hu.2)
        have hv' : σ v ∈ Set.range β :=
          (extendEquiv_symm_lt_iff hk β (σ v)).mp (by simpa [σ] using hv.2)
        exact hsp.isIndepSet hu' hv' (fun h => hne (σ.injective h)) huv
      have hH_nno := (adjacent_nno_iff_range (Nat.zero_le k) hk H hIndH).mp (fun u v _ => hadj u v)
      intro i j hij x hx
      have hx_adj : H.Adj ⟨0 + i.val, by omega⟩ (σ.symm x) := by
        have h1 : σ ⟨i.val, by omega⟩ = (βEquiv i).1 := by
          simpa only [βEquiv, Equiv.ofInjective_apply] using extendEquiv_apply_lt hk β i
        have hxG : G.Adj (βEquiv i).1 x := hx.1
        simpa only [Nat.zero_add, H, SimpleGraph.comap_adj, h1, Equiv.apply_symm_apply] using hxG
      have hx_not : σ.symm x ∉ {u : Fin n | 0 ≤ u.val ∧ u.val < k} := fun hm =>
        hx.2 ((extendEquiv_symm_lt_iff hk β x).mp hm.2)
      have hres := hH_nno ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij ⟨hx_adj, hx_not⟩
      have h2 : σ ⟨j.val, by omega⟩ = (βEquiv j).1 := by
        simpa only [βEquiv, Equiv.ofInjective_apply] using extendEquiv_apply_lt hk β j
      refine ⟨?_, hx.2⟩
      have hresH : H.Adj ⟨0 + j.val, by omega⟩ (σ.symm x) := hres.1
      change G.Adj (βEquiv j).1 x
      simpa only [Nat.zero_add, H, SimpleGraph.comap_adj, h2, Equiv.apply_symm_apply] using hresH
    · rintro ⟨hsp, hNNO⟩
      refine ⟨hsp, fun u v huk huv => ?_⟩
      let i : Fin k := ⟨u.val, by omega⟩
      let j : Fin k := ⟨u.val + 1, huk⟩
      have hij : i ≤ j := by simp only [Fin.le_def, i, j]; omega
      have h1 : σ u = (βEquiv i).1 := by
        have hu : u = ⟨i.val, by omega⟩ := Fin.ext rfl
        rw [hu]; simpa only [βEquiv, Equiv.ofInjective_apply] using extendEquiv_apply_lt hk β i
      have h2 : σ ⟨u.val + 1, by omega⟩ = (βEquiv j).1 := by
        simpa only [βEquiv, Equiv.ofInjective_apply, j] using extendEquiv_apply_lt hk β j
      have huvG : G.Adj (σ u) (σ v) := huv
      have huvB : G.Adj (βEquiv i).1 (σ v) := h1 ▸ huvG
      have hv_not : σ v ∉ Set.range β := fun hvm =>
        hsp.isIndepSet (βEquiv i).2 hvm (G.ne_of_adj huvB) huvB
      have hres := hNNO hij ⟨huvB, hv_not⟩
      change G.Adj (σ ⟨u.val + 1, by omega⟩) (σ v)
      rw [h2]; exact hres.1
  -- Assemble Run and I/O bound
  let ioTot := io₁ + (io₂ + (io₃ + (numBlocks B twoM +
    ((numBlocks B twoM + numBlocks B shList.length) +
      (numBlocks B shList.length + numBlocks B twoM + numBlocks B 0)))))
  have hio_bound : ioTot ≤ 45 * sortIO M B N := by
    have h1 : io₁ ≤ 12 * sortIO M B N :=
      hio₁.trans (Nat.mul_le_mul_left 12 (sortIO_mono (by omega)))
    have h2 : io₂ ≤ 3 * scanIO B N := by
      have : n + 2 * G.edgeFinset.card + 1 = N := by omega
      rwa [this] at hio₂
    have h3 : io₃ ≤ 20 * sortIO M B N := by
      have : n + 2 * G.edgeFinset.card + 1 = N := by omega
      rwa [this] at hio₃
    have h0 : numBlocks B 0 = 0 := numBlocks_zero B
    dsimp only [ioTot]; omega
  have hrun_all : (emAuthThreshold (W := W) (M := M) (B := B) hF6 useF1).Run
      st0 cfg (splitOk && nnoOk) cfg₆ ioTot := by
    dsimp only [emAuthThreshold]
    have hp1 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (st.1.2.2.2.2.1, st.2, st.1.1, authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 1,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 2, authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 7,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 0)))
        |>.comp ((emAuthExtendToRank (W := W) (M := M) (B := B) hF6 useF1).first _)
        |>.comp (EMProg.pure Prod.fst)).Run st0 cfg st0 cfg₁ io₁ :=
      run_pure_first_fst hwf hrun₁
    have hp2 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (st.1.2.2.1, finOfNat W (numBlocks B (st.1.1.val + 1)),
          st.1.2.2.2.1, finOfNat W (numBlocks B st.1.2.1.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 1,
          (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (matDirStep (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run st0 cfg₁ st0 cfg₂ io₂ :=
      run_pure_first_fst hwf₁ (by dsimp only [st0, inp, nF, mF]; rw [hfn_qP, hfn_qM]; exact hrun₂)
    have hp3 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 1,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 0, st.1.1, st.1.2.1,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 3, authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 4,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 7,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 2)))
        |>.comp ((emRelabelDirEdges (W := W) (M := M) (B := B) hF6).first _)
        |>.comp (EMProg.pure Prod.fst)).Run st0 cfg₂ st0 cfg₃ io₃ :=
      run_pure_first_fst hwf₂ hrun₃
    have hp4 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 2, finOfNat W (numBlocks B st.1.2.1.val),
          (st.2, (⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W)))))
        |>.comp ((emScanFold (by omega : 0 < M / B) (authRelabSplitStep (W := W))).first _)
        |>.comp (EMProg.pure fun (st, (_, badII, cntKK)) =>
          let kSize := st.1.1.val - st.2.val
          (st, decide (badII.val = 0 ∧ cntKK.val = kSize * (kSize - 1))))).Run
        st0 cfg₃ (st0, splitOk) cfg₄ (numBlocks B twoM) := by
      refine run_pure_first_map_auth hwf₃ ?_
      dsimp only [st0, inp, mF]; rw [hfn_qM]; simpa only [hlenH] using hrun₄
    let lenShF : Fin W := ⟨shList.length, by omega⟩
    have hp5 : (EMProg.pure (fun p : (AuthIn W × Fin W) × Bool =>
        (p, (authSlot B p.1.1.1 p.1.1.2.1 p.1.1.2.2.2.2.2 2,
          finOfNat W (numBlocks B p.1.1.2.1.val),
          authSlot B p.1.1.1 p.1.1.2.1 p.1.1.2.2.2.2.2 3, (p.1.2, p.1.2))))
        |>.comp ((emScanMap (by omega : 3 ≤ M / B) (authShiftNNOStep (W := W))).first _)
        |>.comp (EMProg.pure fun (p, (_, lenSh)) => (p, lenSh))).Run
        (st0, splitOk) cfg₄ ((st0, splitOk), lenShF) cfg₅
        (numBlocks B twoM + numBlocks B shList.length) := by
      refine run_pure_first_map_auth
        (c := ((stepBlock (authShiftNNOStep (W := W)) (kF, kF) (dirEdgeArray W H)).1, lenShF))
        hwf₄ ?_
      dsimp only [st0, inp, mF]; rw [hfn_qM]; simpa only [hlenH] using hrun₅
    have hp6 : (EMProg.pure (fun ((st, splitOk), lenSh) =>
        (splitOk, (authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 3, finOfNat W (numBlocks B lenSh.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 2, finOfNat W (numBlocks B st.1.2.1.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 4, true)))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (authSubsetStep (W := W))).first Bool)
        |>.comp (EMProg.pure fun (splitOk, (nnoOk, _)) => splitOk && nnoOk)).Run
        ((st0, splitOk), lenShF) cfg₅ (splitOk && nnoOk) cfg₆
        (numBlocks B shList.length + numBlocks B twoM + numBlocks B 0) := by
      refine run_pure_first_map_auth
        (c := (nnoOk, ⟨(runTwoStream (authSubsetStep (W := W)) true shList
          (dirEdgeArray W H)).2.length, by rw [hsub_nil]; simp; omega⟩))
        hwf₅ ?_
      dsimp only [st0, inp, mF, lenShF]; rw [hfn_qSh, hfn_qM]
      simpa only [hlenH, hsub_nil, List.length_nil] using hrun₆
    exact EMProg.run_comp hwf hp1
      (EMProg.run_comp hwf₁ hp2
        (EMProg.run_comp hwf₂ hp3
          (EMProg.run_comp hwf₃ hp4 (EMProg.run_comp hwf₄ hp5 hp6))))
  refine ⟨splitOk && nnoOk, cfg₆, ioTot, hrun_all, hio_bound, hans_iff, fun h => ?_,
    fun a ha => ?_⟩
  · obtain ⟨hsp, hNNO⟩ := hans_iff.mp h
    exact isThresholdGraph_iff_split_and_nno.mpr ⟨(Set.range β)ᶜ, Set.range β, hsp, k, βEquiv, hNNO⟩
  · rw [hpres₆ a (by
          rw [hsub_nil, List.length_nil, numBlocks_zero, hsl_val 4 (by omega)]
          rcases ha with h | h <;> [left; right] <;> omega),
        hpres₅ a (by
          change a < (slF 3).val ∨ (slF 3).val + numBlocks B shList.length ≤ a
          rw [hsl_val 3 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)]
    change cfg₃.disk a = cfg.disk a
    rw [hpres₃ a (by rw [hsl_val 3 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 4 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 7 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 2 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega),
        hpres₂ a (by rw [hsl_val 1 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega),
        hpres₁ a (by rw [hsl_val 1 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 2 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 7 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 0 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)]

/-! ### Appendix Proposition 4: Bipartite Chain Certificate Authentication (`prop_auth_chain`) -/

/-- External-memory authenticator for bipartite chain YES-certificates
(`main.tex:620-626`). Input is `(inp, sF)` where
`inp = (n, 2m, ptrG, edgeG, certBase, scrBase)` and `certBase` stores `[(σ r, ...)]` (including
`chainCertArray W n σ s`), with `W = {σ r | r < s}` and `U = {σ r | s ≤ r}` in NNO order. -/
def emAuthChain {W M B : ℕ} [NeZero W] (hF6 : 6 ≤ M / B) :
    EMProg W M B (AuthIn W × Fin W) Bool :=
  let In := AuthIn W × Fin W
  let sl (st : In) (idx : ℕ) : Fin W := authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 idx
  -- 1: convert certBase -> rankArray W σ at s0 (scratch s1, s7)
  let p1 : EMProg W M B In In :=
    EMProg.pure (fun st : In =>
      (st, (st.1.2.2.2.2.1, st.1.1, sl st 1, sl st 7, sl st 0)))
    |>.comp ((emAuthCertToRank (W := W) (M := M) (B := B) hF6).first In)
    |>.comp (EMProg.pure Prod.fst)
  -- 2: materialize dirEdgeArray W G -> s1
  let p2 : EMProg W M B In In :=
    EMProg.pure (fun st : In =>
      (st, (st.1.2.2.1, finOfNat W (numBlocks B (st.1.1.val + 1)),
        st.1.2.2.2.1, finOfNat W (numBlocks B st.1.2.1.val), sl st 1,
        (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
    |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (matDirStep (W := W))).first In)
    |>.comp (EMProg.pure Prod.fst)
  -- 3: relabel dirEdgeArray W G by rankArray W σ -> s2 (scratch s3, s4, s7)
  let p3 : EMProg W M B In In :=
    EMProg.pure (fun st : In =>
      (st, (sl st 1, sl st 0, st.1.1, st.1.2.1, sl st 3, sl st 4, sl st 7, sl st 2)))
    |>.comp ((emRelabelDirEdges (W := W) (M := M) (B := B) hF6).first In)
    |>.comp (EMProg.pure Prod.fst)
  -- 4: fold authRelabBipStep on s2 -> (st, bipOk)
  let p4 : EMProg W M B In (In × Bool) :=
    EMProg.pure (fun st : In =>
      (st, (sl st 2, finOfNat W (numBlocks B st.1.2.1.val), (st.2, true))))
    |>.comp ((emScanFold (by omega : 0 < M / B) (authRelabBipStep (W := W))).first In)
    |>.comp (EMProg.pure fun (st, (_, ok)) => (st, ok))
  -- 5: scan-map authShiftNNOStep (sF, nF) on s2 -> s3, outputting shiftedLen
  let p5 : EMProg W M B (In × Bool) ((In × Bool) × Fin W) :=
    EMProg.pure (fun p : In × Bool =>
      (p, (sl p.1 2, finOfNat W (numBlocks B p.1.1.2.1.val), sl p.1 3, (p.1.2, p.1.1.1))))
    |>.comp ((emScanMap (by omega : 3 ≤ M / B) (authShiftNNOStep (W := W))).first (In × Bool))
    |>.comp (EMProg.pure fun (p, (_, lenSh)) => (p, lenSh))
  -- 6: two-stream authSubsetStep on (s3, s2) -> s4, returning bipOk && nnoOk
  let p6 : EMProg W M B ((In × Bool) × Fin W) Bool :=
    EMProg.pure (fun ((st, bipOk), lenSh) =>
      (bipOk, (sl st 3, finOfNat W (numBlocks B lenSh.val),
        sl st 2, finOfNat W (numBlocks B st.1.2.1.val), sl st 4, true)))
    |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (authSubsetStep (W := W))).first Bool)
    |>.comp (EMProg.pure fun (bipOk, (nnoOk, _)) => bipOk && nnoOk)
  p1.comp (p2.comp (p3.comp (p4.comp (p5.comp p6))))

/-- **Appendix Proposition (`main.tex:620-626`)**:
Authenticating a bipartition `(U, V \ U)` together with two nested neighborhood orderings stored as
`[(σ r, g1 r, g2 r, g3 r)]` (including `chainCertArray W n σ s`) with `s ≤ n`,
`Wside = {σ r | r < s}`, `Uside = {σ r | s ≤ r}` against `AdjRowRep W B G` takes
`≤ 45 * sortIO M B (n + 1 + 2 * m)` I/Os, returning
`true ↔ G.IsBipartiteWith Uside Wside ∧ Uside ∪ Wside = Set.univ ∧ IsNNO G Wside βW ∧`
`IsNNO G Uside βU` (and hence `→ IsBipartiteChainGraph G`). -/
theorem prop_auth_chain {W M B : ℕ} [NeZero W]
    (hB : 1 ≤ B) (hF6 : 6 ≤ M / B)
    {n s : ℕ} (hs : s ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n ≃ Fin n) (g1 g2 g3 : Fin n → ℕ)
    (hnmW : n + 1 + 2 * G.edgeFinset.card < W)
    (h4mW : 4 * G.edgeFinset.card < W)
    {ptrG edgeG certBase scrBase : Fin W}
    (hscrW : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) < W)
    (hdisjP : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ ptrG.val ∨
      ptrG.val + numBlocks B (n + 1) ≤ scrBase.val)
    (hdisjE : scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ edgeG.val ∨
      edgeG.val + numBlocks B (2 * G.edgeFinset.card) ≤ scrBase.val)
    (hdisjC : certBase.val + numBlocks B n ≤ scrBase.val ∨
      scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ certBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrG.val edgeG.val)
    (hcert : DiskSlice cfg.disk B certBase.val
      ((List.finRange n).map fun r => mkElem W (σ r).val (g1 r) (g2 r) (g3 r))) :
    let inp : AuthIn W :=
      (⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ptrG, edgeG, certBase, scrBase)
    let Wside : Set (Fin n) := {v : Fin n | (σ.symm v).val < s}
    let Uside : Set (Fin n) := {v : Fin n | s ≤ (σ.symm v).val}
    let βW : Fin s ≃ Wside :=
      { toFun := fun r => ⟨σ ⟨r.val, by omega⟩, by simp [Wside]⟩
        invFun := fun v => ⟨(σ.symm v.1).val, v.2⟩
        left_inv := fun r => by ext; simp
        right_inv := fun v => by ext; simp }
    let βU : Fin (n - s) ≃ Uside :=
      { toFun := fun r => ⟨σ ⟨s + r.val, by omega⟩, by simp [Uside]⟩
        invFun := fun v => ⟨(σ.symm v.1).val - s, by
          have hv : s ≤ (σ.symm v.1).val := v.2
          have := (σ.symm v.1).isLt; omega⟩
        left_inv := fun r => by ext; simp
        right_inv := fun v => by
          ext; have hv : s ≤ (σ.symm v.1).val := v.2
          have hfin : (⟨s + ((σ.symm v.1).val - s), by omega⟩ : Fin n) = σ.symm v.1 :=
            Fin.ext (by dsimp only; omega)
          simp [hfin] }
    ∃ (ans : Bool) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emAuthChain (W := W) (M := M) (B := B) hF6).Run (inp, ⟨s, by omega⟩) cfg ans cfg' io ∧
      io ≤ 45 * sortIO M B (n + 1 + 2 * G.edgeFinset.card) ∧
      (ans = true ↔
        G.IsBipartiteWith Uside Wside ∧ Uside ∪ Wside = Set.univ ∧
          IsNNO G Wside βW ∧ IsNNO G Uside βU) ∧
      (ans = true → IsBipartiteChainGraph G) ∧
      (∀ a, a < scrBase.val ∨
        scrBase.val + 16 * numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ a →
        cfg'.disk a = cfg.disk a) := by
  set twoM := 2 * G.edgeFinset.card
  set N := n + 1 + twoM
  set Q := numBlocks B N
  have hqN_le : numBlocks B n ≤ Q := numBlocks_mono (by omega)
  have hqP_le : numBlocks B (n + 1) ≤ Q := numBlocks_mono (by omega)
  have hqM_le : numBlocks B twoM ≤ Q := numBlocks_mono (by omega)
  have hq2m_eq : numBlocks B (2 * G.edgeFinset.card) = numBlocks B twoM := rfl
  have hqMN_le : numBlocks B (twoM + n) ≤ Q := numBlocks_mono (by omega)
  have hq2mn_eq : numBlocks B (2 * G.edgeFinset.card + n) = numBlocks B (twoM + n) := rfl
  have hQ_eq : numBlocks B (n + 1 + 2 * G.edgeFinset.card) = Q := rfl
  have hQ_le_scan : Q ≤ scanIO B N := numBlocks_le_scanIO B N
  have hscan_le_sort : scanIO B N ≤ sortIO M B N := scanIO_le_sortIO M B N
  let nF : Fin W := ⟨n, by omega⟩
  let mF : Fin W := ⟨twoM, by omega⟩
  let sF : Fin W := ⟨s, by omega⟩
  let inp : AuthIn W := (nF, mF, ptrG, edgeG, certBase, scrBase)
  let st0 : AuthIn W × Fin W := (inp, sF)
  let slF (idx : ℕ) : Fin W := authSlot B nF mF scrBase idx
  have hsl_val : ∀ idx ≤ 7, (slF idx).val = scrBase.val + idx * (2 * Q) := fun idx hidx =>
    finOfNat_val (by
      change scrBase.val + idx * (2 * Q) < W
      have : idx * (2 * Q) ≤ 14 * Q := by nlinarith
      omega)
  have hfn_qP : finOfNat W (numBlocks B (n + 1)) =
      ⟨numBlocks B (n + 1), by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n + 1) hB; omega))
  have hfn_qM : finOfNat W (numBlocks B twoM) =
      ⟨numBlocks B twoM, by have := numBlocks_le_self (B := B) (N := twoM) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := twoM) hB; omega))
  let H : SimpleGraph (Fin n) := G.comap σ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G σ
  have hlenH : (dirEdgeArray W H).length = twoM := by rw [dirEdgeArray_length, hmH]
  -- Step 1: certBase -> rankArray W σ at s0
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hrank₁, hpres₁⟩ :=
    emAuthCertToRank_run hB hF6 (by omega) σ g1 g2 g3
      (buf1 := slF 1) (bufScr := slF 7) (outBase := slF 0)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjC with h | h <;> [right; left] <;> omega)
      (by rw [hsl_val 0 (by omega), hsl_val 1 (by omega)]; left; omega)
      (by rw [hsl_val 1 (by omega), hsl_val 7 (by omega)]; right; omega)
      (by rw [hsl_val 0 (by omega), hsl_val 7 (by omega)]; left; omega)
      hwf hcert
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ : AdjRowRep W B G cfg₁.disk ptrG.val edgeG.val := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [ptrArray_length] at hj
      rw [hpres₁ _ (by rw [hsl_val 1 (by omega)]
                       rcases hdisjP with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 7 (by omega)]; rcases hdisjP with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 0 (by omega)]; rcases hdisjP with h | h <;> [right; left] <;> omega)]
      exact hrep.1 j (by rw [ptrArray_length]; exact hj)
    · rw [edgeArray_length] at hj
      rw [hpres₁ _ (by rw [hsl_val 1 (by omega)]
                       rcases hdisjE with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 7 (by omega)]; rcases hdisjE with h | h <;> [right; left] <;> omega)
            (by rw [hsl_val 0 (by omega)]; rcases hdisjE with h | h <;> [right; left] <;> omega)]
      exact hrep.2 j (by rw [edgeArray_length]; exact hj)
  -- Step 2: materialize dirEdgeArray W G -> s1
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdir₂, hpres₂⟩ :=
    emMaterializeDirEdges_run hB (by omega : 4 ≤ M / B) G hnmW (outBase := slF 1)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjP with h | h <;> [left; right] <;> omega)
      (by rw [hsl_val 1 (by omega)]; rcases hdisjE with h | h <;> [left; right] <;> omega)
      hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hrank₂ : DiskSlice cfg₂.disk B (slF 0).val (rankArray W σ) := by
    intro j hj; rw [← hrank₁ j hj]; rw [rankArray_length] at hj
    exact hpres₂ _ (by rw [hsl_val 0 (by omega), hsl_val 1 (by omega)]; left; omega)
  -- Step 3: relabel dirEdgeArray W G -> dirEdgeArray W H at s2
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdir₃, hpres₃⟩ :=
    emRelabelDirEdges_run hB hF6 G σ (by omega)
      (dirBase := slF 1) (rankBase := slF 0) (buf1 := slF 3) (buf2 := slF 4)
      (bufScr := slF 7) (outBase := slF 2)
      (by dsimp only
          rw [hsl_val 0 (by omega), hsl_val 1 (by omega), hsl_val 2 (by omega),
              hsl_val 3 (by omega), hsl_val 4 (by omega), hsl_val 7 (by omega)]
          exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
            Or.inl (by omega), Or.inr (by omega), Or.inr (by omega), Or.inl (by omega),
            Or.inl (by omega)⟩)
      hwf₂ hdir₂ hrank₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  -- Step 4: fold authRelabBipStep on s2
  obtain ⟨fr₄, hrun₄⟩ := emScanFold_run hB (by omega : 0 < M / B) (authRelabBipStep (W := W))
    (base := slF 2) (xs := dirEdgeArray W H)
    (by rw [hlenH]; have := numBlocks_le_self (B := B) (N := twoM) hB; omega)
    (sF, true) cfg₃ hwf₃ hdir₃
  let cfg₄ : EMConfig W (M / B) := ⟨fr₄, cfg₃.disk⟩
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  let bipOk : Bool := ((dirEdgeArray W H).foldl (authRelabBipStep (W := W)) (sF, true)).2
  -- Step 5: shift NNO edges (sF, nF) on s2 -> s3
  obtain ⟨cfg₅, hrun₅, hds₅, hpres₅⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) (authShiftNNOStep (W := W))
      (inBase := slF 2) (outBase := slF 3) (xs := dirEdgeArray W H)
      (by rw [hlenH]; omega)
      (by rw [hlenH, hsl_val 2 (by omega), hsl_val 3 (by omega)]; right; omega)
      (sF, nF) cfg₄ hwf₄ hdir₃
  have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
  let shList := (stepBlock (authShiftNNOStep (W := W)) (sF, nF) (dirEdgeArray W H)).2
  have hsh_len_le : shList.length ≤ twoM := by
    have h1 := stepBlock_length_le (authShiftNNOStep (W := W)) (sF, nF) (dirEdgeArray W H)
    rw [hlenH] at h1; exact h1
  have hqSh_le : numBlocks B shList.length ≤ Q := numBlocks_mono (by omega)
  have hfn_qSh : finOfNat W (numBlocks B shList.length) =
      ⟨numBlocks B shList.length, by
        have := numBlocks_le_self (B := B) (N := shList.length) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := shList.length) hB; omega))
  have hdir2_5 : DiskSlice cfg₅.disk B (slF 2).val (dirEdgeArray W H) := by
    intro j hj; rw [← hdir₃ j hj]; rw [hlenH] at hj
    exact hpres₅ _ (by rw [hsl_val 2 (by omega), hsl_val 3 (by omega)]; left; omega)
  -- Step 6: two-stream authSubsetStep on (s3, s2) -> s4
  obtain ⟨cfg₆, hrun₆, _, hpres₆⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (authSubsetStep (W := W))
      (baseL := slF 3) (baseR := slF 2) (outBase := slF 4)
      (xs := shList) (ys := dirEdgeArray W H)
      (by rw [hlenH]; omega)
      (by rw [hlenH, hsl_val 3 (by omega), hsl_val 4 (by omega)]
          have : numBlocks B (shList.length + twoM) ≤ 2 * Q :=
            (numBlocks_add_le hB).trans (by omega)
          right; omega)
      (by rw [hlenH, hsl_val 2 (by omega), hsl_val 4 (by omega)]
          have : numBlocks B (shList.length + twoM) ≤ 2 * Q :=
            (numBlocks_add_le hB).trans (by omega)
          right; omega)
      true cfg₅ hwf₅ hds₅ hdir2_5
  let nnoOk : Bool := (runTwoStream (authSubsetStep (W := W)) true shList (dirEdgeArray W H)).1
  have hsub_nil : (runTwoStream (authSubsetStep (W := W)) true shList (dirEdgeArray W H)).2 = [] :=
    runTwoStream_authSubset_out_nil true shList (dirEdgeArray W H)
  -- Semantic equivalence: bipOk
  let Wside : Set (Fin n) := {v : Fin n | (σ.symm v).val < s}
  let Uside : Set (Fin n) := {v : Fin n | s ≤ (σ.symm v).val}
  have huniv : Uside ∪ Wside = Set.univ := by
    ext v; simp only [Set.mem_union, Uside, Wside, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  have hdisjUW : Disjoint Uside Wside := Set.disjoint_left.mpr fun v h1 h2 => by
    simp only [Uside, Wside, Set.mem_ofPred_eq] at h1 h2; omega
  have hbip_iff : bipOk = true ↔ G.IsBipartiteWith Uside Wside := by
    rw [show bipOk = ((dirEdgeArray W H).foldl (authRelabBipStep (W := W)) (sF, true)).2 from rfl,
      foldl_authRelabBip]
    constructor
    · intro hall
      refine ⟨hdisjUW, fun {u v} huv => ?_⟩
      have hm := hall _ ((mem_dirEdgeArray_iff H).mpr ⟨σ.symm u, σ.symm v,
        by simpa only [H, SimpleGraph.comap_adj, Equiv.apply_symm_apply] using huv, rfl⟩)
      simp only [mkElem_eq_mk,
        finOfNat_val (by omega : (σ.symm u).val < W),
        finOfNat_val (by omega : (σ.symm v).val < W), sF] at hm
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
    · intro hbip e he
      obtain ⟨u, v, huv, rfl⟩ := (mem_dirEdgeArray_iff H).mp he
      simp only [mkElem_eq_mk, finOfNat_val (by omega : u.val < W),
        finOfNat_val (by omega : v.val < W),
        sF]
      rcases hbip.mem_of_adj huv with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
      · right; simp only [Uside, Wside, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at huU hvW
        exact ⟨huU, hvW⟩
      · left; simp only [Uside, Wside, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at huW hvU
        exact ⟨huW, hvU⟩
  -- Semantic equivalence: nnoOk
  obtain ⟨hsh_pw, hsh_mem⟩ := stepBlock_authShiftNNO (W := W) (by omega) H hs le_rfl
  have hnno_iff : nnoOk = true ↔
      (∀ (u v : Fin n) (hus : u.val + 1 < s), H.Adj u v → H.Adj ⟨u.val + 1, by omega⟩ v) ∧
      (∀ (u v : Fin n), s ≤ u.val → ∀ (hun : u.val + 1 < n), H.Adj u v →
        H.Adj ⟨u.val + 1, by omega⟩ v) := by
    rw [show nnoOk = (runTwoStream (authSubsetStep (W := W)) true shList (dirEdgeArray W H)).1
      from rfl, runTwoStream_authSubset hsh_pw (dirEdgeArray_pairwise_ltF0F1 (by omega) H)]
    constructor
    · intro hall
      refine ⟨fun u v hus huv => ?_, fun u v hsu hun huv => ?_⟩
      · have hx : mkElem W (u.val + 1) v.val 0 0 ∈ shList :=
          (hsh_mem _).mpr ⟨u, v, huv, Or.inl hus, rfl⟩
        obtain ⟨y, hy, h0, h1⟩ := hall _ hx
        obtain ⟨u', v', hu'v', rfl⟩ := (mem_dirEdgeArray_iff H).mp hy
        have h0v := congrArg Fin.val h0; have h1v := congrArg Fin.val h1
        simp only [mkElem_eq_mk,
          finOfNat_val (by omega : u.val + 1 < W),
          finOfNat_val (by omega : v.val < W), finOfNat_val (by omega : u'.val < W),
          finOfNat_val (by omega : v'.val < W)] at h0v h1v
        rwa [← (Fin.ext h0v.symm : u' = ⟨u.val + 1, by omega⟩), ← (Fin.ext h1v.symm : v' = v)]
      · have hx : mkElem W (u.val + 1) v.val 0 0 ∈ shList :=
          (hsh_mem _).mpr ⟨u, v, huv, Or.inr ⟨hsu, hun⟩, rfl⟩
        obtain ⟨y, hy, h0, h1⟩ := hall _ hx
        obtain ⟨u', v', hu'v', rfl⟩ := (mem_dirEdgeArray_iff H).mp hy
        have h0v := congrArg Fin.val h0; have h1v := congrArg Fin.val h1
        simp only [mkElem_eq_mk,
          finOfNat_val (by omega : u.val + 1 < W),
          finOfNat_val (by omega : v.val < W), finOfNat_val (by omega : u'.val < W),
          finOfNat_val (by omega : v'.val < W)] at h0v h1v
        rwa [← (Fin.ext h0v.symm : u' = ⟨u.val + 1, by omega⟩), ← (Fin.ext h1v.symm : v' = v)]
    · rintro ⟨hW, hU⟩ x hx
      obtain ⟨u, v, huv, hc, rfl⟩ := (hsh_mem x).mp hx
      have hadj' : H.Adj ⟨u.val + 1, by omega⟩ v := by
        rcases hc with h1 | ⟨h1, h2⟩
        · exact hW u v h1 huv
        · exact hU u v h1 h2 huv
      exact ⟨mkElem W (u.val + 1) v.val 0 0,
        (mem_dirEdgeArray_iff H).mpr ⟨⟨u.val + 1, by omega⟩, v, hadj', rfl⟩, rfl, rfl⟩
  let βW : Fin s ≃ Wside :=
    { toFun := fun r => ⟨σ ⟨r.val, by omega⟩, by simp [Wside]⟩
      invFun := fun v => ⟨(σ.symm v.1).val, v.2⟩
      left_inv := fun r => by ext; simp
      right_inv := fun v => by ext; simp }
  let βU : Fin (n - s) ≃ Uside :=
    { toFun := fun r => ⟨σ ⟨s + r.val, by omega⟩, by simp [Uside]⟩
      invFun := fun v => ⟨(σ.symm v.1).val - s, by
        have hv : s ≤ (σ.symm v.1).val := v.2
        have hlt := (σ.symm v.1).isLt; omega⟩
      left_inv := fun r => by ext; simp
      right_inv := fun v => by
        ext; have hv : s ≤ (σ.symm v.1).val := v.2
        have hfin : (⟨s + ((σ.symm v.1).val - s), by omega⟩ : Fin n) = σ.symm v.1 :=
          Fin.ext (by dsimp only; omega)
        simp [hfin] }
  have hans_iff : (bipOk && nnoOk) = true ↔
      G.IsBipartiteWith Uside Wside ∧ Uside ∪ Wside = Set.univ ∧
        IsNNO G Wside βW ∧ IsNNO G Uside βU := by
    rw [Bool.and_eq_true, hbip_iff, hnno_iff]
    constructor
    · rintro ⟨hbip, hW, hU⟩
      refine ⟨hbip, huniv, ?_, ?_⟩
      · have hIndW : H.IsIndepSet {u : Fin n | 0 ≤ u.val ∧ u.val < s} :=
          fun u hu v hv _ huv => by
            have hu0 : u.val < s := hu.2; have hv0 : v.val < s := hv.2
            rcases hbip.mem_of_adj huv with ⟨h1, _⟩ | ⟨_, h2⟩
            · simp only [Uside, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h1; omega
            · simp only [Uside, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h2; omega
        have hH := (adjacent_nno_iff_range (Nat.zero_le s) hs H hIndW).mp (fun u v _ => hW u v)
        intro i j hij x hx
        have hxG : G.Adj (βW i).1 x := hx.1
        have hres := hH ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
          ⟨by simpa only [Nat.zero_add, SimpleGraph.mem_neighborSet, H, SimpleGraph.comap_adj, βW,
            Equiv.coe_fn_mk, Equiv.apply_symm_apply] using hxG, fun hm => hx.2 hm.2⟩
        refine ⟨?_, hx.2⟩
        have hresH : H.Adj ⟨0 + j.val, by omega⟩ (σ.symm x) := hres.1
        change G.Adj (βW j).1 x
        simpa only [Nat.zero_add, H, SimpleGraph.comap_adj, βW, Equiv.coe_fn_mk,
          Equiv.apply_symm_apply] using hresH
      · have hIndU : H.IsIndepSet {u : Fin n | s ≤ u.val ∧ u.val < n} :=
          fun u hu v hv _ huv => by
            have hu0 : s ≤ u.val := hu.1; have hv0 : s ≤ v.val := hv.1
            rcases hbip.mem_of_adj huv with ⟨_, h2⟩ | ⟨h1, _⟩
            · simp only [Wside, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h2; omega
            · simp only [Wside, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h1; omega
        have hH := (adjacent_nno_iff_range hs le_rfl H hIndU).mp hU
        intro i j hij x hx
        have hxG : G.Adj (βU i).1 x := hx.1
        have hres := hH i j hij
          ⟨by simpa only [SimpleGraph.mem_neighborSet, H, SimpleGraph.comap_adj, βU,
            Equiv.coe_fn_mk, Equiv.apply_symm_apply] using hxG, fun hm => hx.2 hm.1⟩
        refine ⟨?_, hx.2⟩
        have hresH : H.Adj ⟨s + j.val, by omega⟩ (σ.symm x) := hres.1
        change G.Adj (βU j).1 x
        simpa only [H, SimpleGraph.comap_adj, βU, Equiv.coe_fn_mk,
          Equiv.apply_symm_apply] using hresH
    · rintro ⟨hbip, _, hNW, hNU⟩
      refine ⟨hbip, fun u v hus huv => ?_, fun u v hsu hun huv => ?_⟩
      · let i : Fin s := ⟨u.val, by omega⟩; let j : Fin s := ⟨u.val + 1, hus⟩
        have hv_notW : σ v ∉ Wside := fun hm => by
          rcases hbip.mem_of_adj huv with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp only [Uside, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h1; omega
          · simp only [Wside, Uside, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hm h2; omega
        have hres := hNW (show i ≤ j by simp only [Fin.le_def, i, j]; omega) ⟨huv, hv_notW⟩
        exact hres.1
      · let i : Fin (n - s) := ⟨u.val - s, by omega⟩
        let j : Fin (n - s) := ⟨u.val + 1 - s, by omega⟩
        have hv_notU : σ v ∉ Uside := fun hm => by
          rcases hbip.mem_of_adj huv with ⟨_, h2⟩ | ⟨h1, _⟩
          · simp only [Uside, Wside, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hm h2; omega
          · simp only [Wside, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at h1; omega
        have hu_eq : (⟨s + i.val, by omega⟩ : Fin n) = u := Fin.ext (by dsimp only [i]; omega)
        have hu1_eq : (⟨s + j.val, by omega⟩ : Fin n) = ⟨u.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only [j]; omega)
        have huvG : G.Adj (σ u) (σ v) := huv
        have huvU : G.Adj (βU i).1 (σ v) := by simpa only [βU, Equiv.coe_fn_mk, hu_eq] using huvG
        have hres := hNU (show i ≤ j by simp only [Fin.le_def, i, j]; omega) ⟨huvU, hv_notU⟩
        have hresG : G.Adj (βU j).1 (σ v) := hres.1
        change G.Adj (σ ⟨u.val + 1, by omega⟩) (σ v)
        simpa only [βU, Equiv.coe_fn_mk, hu1_eq] using hresG
  -- Assemble Run and I/O bound
  let ioTot := io₁ + (io₂ + (io₃ + (numBlocks B twoM +
    ((numBlocks B twoM + numBlocks B shList.length) +
      (numBlocks B shList.length + numBlocks B twoM + numBlocks B 0)))))
  have hio_bound : ioTot ≤ 45 * sortIO M B N := by
    have h1 : io₁ ≤ 8 * sortIO M B N := hio₁.trans (Nat.mul_le_mul_left 8 (sortIO_mono (by omega)))
    have h2 : io₂ ≤ 3 * scanIO B N := by
      have : n + 2 * G.edgeFinset.card + 1 = N := by omega
      rwa [this] at hio₂
    have h3 : io₃ ≤ 20 * sortIO M B N := by
      have : n + 2 * G.edgeFinset.card + 1 = N := by omega
      rwa [this] at hio₃
    have h0 : numBlocks B 0 = 0 := numBlocks_zero B
    dsimp only [ioTot]; omega
  have hrun_all : (emAuthChain (W := W) (M := M) (B := B) hF6).Run
      st0 cfg (bipOk && nnoOk) cfg₆ ioTot := by
    dsimp only [emAuthChain]
    have hp1 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (st.1.2.2.2.2.1, st.1.1, authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 1,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 7,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 0)))
        |>.comp ((emAuthCertToRank (W := W) (M := M) (B := B) hF6).first _)
        |>.comp (EMProg.pure Prod.fst)).Run st0 cfg st0 cfg₁ io₁ :=
      run_pure_first_fst hwf hrun₁
    have hp2 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (st.1.2.2.1, finOfNat W (numBlocks B (st.1.1.val + 1)),
          st.1.2.2.2.1, finOfNat W (numBlocks B st.1.2.1.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 1,
          (false, ⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩))))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (matDirStep (W := W))).first _)
        |>.comp (EMProg.pure Prod.fst)).Run st0 cfg₁ st0 cfg₂ io₂ :=
      run_pure_first_fst hwf₁ (by dsimp only [st0, inp, nF, mF]; rw [hfn_qP, hfn_qM]; exact hrun₂)
    have hp3 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 1,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 0, st.1.1, st.1.2.1,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 3, authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 4,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 7,
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 2)))
        |>.comp ((emRelabelDirEdges (W := W) (M := M) (B := B) hF6).first _)
        |>.comp (EMProg.pure Prod.fst)).Run st0 cfg₂ st0 cfg₃ io₃ :=
      run_pure_first_fst hwf₂ hrun₃
    have hp4 : (EMProg.pure (fun st : AuthIn W × Fin W =>
        (st, (authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 2, finOfNat W (numBlocks B st.1.2.1.val),
          (st.2, true))))
        |>.comp ((emScanFold (by omega : 0 < M / B) (authRelabBipStep (W := W))).first _)
        |>.comp (EMProg.pure fun (st, (_, ok)) => (st, ok))).Run
        st0 cfg₃ (st0, bipOk) cfg₄ (numBlocks B twoM) := by
      refine run_pure_first_map_auth hwf₃ ?_
      dsimp only [st0, inp, mF]; rw [hfn_qM]; simpa only [hlenH] using hrun₄
    let lenShF : Fin W := ⟨shList.length, by omega⟩
    have hp5 : (EMProg.pure (fun p : (AuthIn W × Fin W) × Bool =>
        (p, (authSlot B p.1.1.1 p.1.1.2.1 p.1.1.2.2.2.2.2 2,
          finOfNat W (numBlocks B p.1.1.2.1.val),
          authSlot B p.1.1.1 p.1.1.2.1 p.1.1.2.2.2.2.2 3, (p.1.2, p.1.1.1))))
        |>.comp ((emScanMap (by omega : 3 ≤ M / B) (authShiftNNOStep (W := W))).first _)
        |>.comp (EMProg.pure fun (p, (_, lenSh)) => (p, lenSh))).Run
        (st0, bipOk) cfg₄ ((st0, bipOk), lenShF) cfg₅
        (numBlocks B twoM + numBlocks B shList.length) := by
      refine run_pure_first_map_auth
        (c := ((stepBlock (authShiftNNOStep (W := W)) (sF, nF) (dirEdgeArray W H)).1, lenShF))
        hwf₄ ?_
      dsimp only [st0, inp, mF]; rw [hfn_qM]; simpa only [hlenH] using hrun₅
    have hp6 : (EMProg.pure (fun ((st, bipOk), lenSh) =>
        (bipOk, (authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 3, finOfNat W (numBlocks B lenSh.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 2, finOfNat W (numBlocks B st.1.2.1.val),
          authSlot B st.1.1 st.1.2.1 st.1.2.2.2.2.2 4, true)))
        |>.comp ((emTwoStream (by omega : 4 ≤ M / B) (authSubsetStep (W := W))).first Bool)
        |>.comp (EMProg.pure fun (bipOk, (nnoOk, _)) => bipOk && nnoOk)).Run
        ((st0, bipOk), lenShF) cfg₅ (bipOk && nnoOk) cfg₆
        (numBlocks B shList.length + numBlocks B twoM + numBlocks B 0) := by
      refine run_pure_first_map_auth
        (c := (nnoOk, ⟨(runTwoStream (authSubsetStep (W := W)) true shList
          (dirEdgeArray W H)).2.length, by rw [hsub_nil]; simp; omega⟩))
        hwf₅ ?_
      dsimp only [st0, inp, mF, lenShF]; rw [hfn_qSh, hfn_qM]
      simpa only [hlenH, hsub_nil, List.length_nil] using hrun₆
    exact EMProg.run_comp hwf hp1
      (EMProg.run_comp hwf₁ hp2
        (EMProg.run_comp hwf₂ hp3
          (EMProg.run_comp hwf₃ hp4 (EMProg.run_comp hwf₄ hp5 hp6))))
  refine ⟨bipOk && nnoOk, cfg₆, ioTot, hrun_all, hio_bound, hans_iff, fun h => ?_,
    fun a ha => ?_⟩
  · obtain ⟨hbip, hun, _, hNU⟩ := hans_iff.mp h
    refine isBipartiteChainGraph_iff_exists_nestedBipartition.mpr ⟨Uside, Wside, ?_⟩
    refine isNestedBipartition_of_left hbip hun fun u₁ hu₁ u₂ hu₂ => ?_
    let i₁ := βU.symm ⟨u₁, hu₁⟩; let i₂ := βU.symm ⟨u₂, hu₂⟩
    have hns : ∀ u ∈ Uside, G.neighborSet u \ Uside = G.neighborSet u := fun u hu => by
      ext x; simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, and_iff_left_iff_imp]
      intro hux hxU
      rcases hbip.mem_of_adj hux with ⟨_, hxW⟩ | ⟨huW, _⟩
      · exact Set.disjoint_left.mp hdisjUW hxU hxW
      · exact Set.disjoint_left.mp hdisjUW hu huW
    rcases le_total i₁ i₂ with hle | hle
    · left
      have hsub := hNU hle
      simpa only [i₁, i₂, Equiv.apply_symm_apply, hns u₁ hu₁, hns u₂ hu₂] using hsub
    · right
      have hsub := hNU hle
      simpa only [i₁, i₂, Equiv.apply_symm_apply, hns u₁ hu₁, hns u₂ hu₂] using hsub
  · rw [hpres₆ a (by
          rw [hsub_nil, List.length_nil, numBlocks_zero, hsl_val 4 (by omega)]
          rcases ha with h | h <;> [left; right] <;> omega),
        hpres₅ a (by
          change a < (slF 3).val ∨ (slF 3).val + numBlocks B shList.length ≤ a
          rw [hsl_val 3 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)]
    change cfg₃.disk a = cfg.disk a
    rw [hpres₃ a (by rw [hsl_val 3 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 4 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 7 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 2 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega),
        hpres₂ a (by rw [hsl_val 1 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega),
        hpres₁ a (by rw [hsl_val 1 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 7 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)
          (by rw [hsl_val 0 (by omega)]; rcases ha with h | h <;> [left; right] <;> omega)]

end Papers.arxiv_2210_13057
