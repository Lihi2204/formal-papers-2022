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

public import Papers.arxiv_2210_13057.ChainOrder

/-!
# Section 3.4 (Part 3b): Deterministic Certifying Bipartite Chain Graphs (`lem:chain`, `cor:cycle2`)

This module completes Section 3.4 of `arXiv:2210.13057`:
- `emCertifyChain` and **Lemma 5** (`lem_chain`): deterministically certifies bipartite chain graphs
  in `O(sort(n + m))` I/Os (`≤ 120 * sortIO M B (n + 2m + 1)`), strictly strengthening the w.h.p.
  guarantee of `lem:chain` without randomization or spanning-tree computation.
- **Corollary 1** (`cor_cycle2`): deterministically extracts an explicit induced `C_3`, `C_5`, or
  `2K_2` whenever `G` contains one, in `O(sort(n + m))` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Step F: Bipartite chain check & complete `emCertifyChain` (`lem_chain`, `cor_cycle2`) -/

/-- Packed input `(ptrBase, edgeBase, n, 2m, certBase, workBase)` for `emCertifyChain`. -/
abbrev ChainIn (W : ℕ) := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W

private def emBipChainRelabel {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (ChainIn W × Fin W) ((ChainIn W × Fin W) × Option (Fin W × Fin W)) :=
  let sl (inp : ChainIn W) (idx : ℕ) : Fin W :=
    let (_, _, n, twoM, _, wb) := inp
    splitSlot B n twoM wb idx
  let ordP := emSideDegOrder (W := W) (M := M) (B := B) hF
  let tsMat := emTwoStream (W := W) (M := M) (B := B) (by omega) (matDirStep (W := W))
  let relP := emRelabelDirEdges (W := W) (M := M) (B := B) hF
  let adjP := emBuildAdjFromDir (W := W) (M := M) (B := B) (by omega)
  let fldGap := emScanFold (W := W) (M := M) (B := B) (by omega) (splitGapStep (W := W))
  let s1 : EMProg W M B (ChainIn W × Fin W) (ChainIn W × Fin W) :=
    (EMProg.pure fun st =>
        let ((pB, _, n, _, _, _), _) := st
        (st, ((pB, n), (sl st.1 0, sl st.1 4, sl st.1 5, sl st.1 6, sl st.1 7, sl st.1 8)))).comp
      ((ordP.first (ChainIn W × Fin W)).comp (EMProg.pure fun (st, ()) => st))
  let s2 : EMProg W M B (ChainIn W × Fin W) (ChainIn W × Fin W) :=
    (EMProg.pure fun st =>
        let ((pB, eB, n, twoM, _, _), _) := st
        (st, (pB, finOfNat W (numBlocks B (n.val + 1)),
          eB, finOfNat W (numBlocks B twoM.val), sl st.1 4,
          (false, (⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W))))).comp
      ((tsMat.first (ChainIn W × Fin W)).comp (EMProg.pure fun (st, _) => st))
  let s3 : EMProg W M B (ChainIn W × Fin W) (ChainIn W × Fin W) :=
    (EMProg.pure fun st =>
        let ((_, _, n, twoM, _, _), _) := st
        (st, (sl st.1 4, sl st.1 7, n, twoM, sl st.1 5, sl st.1 6, sl st.1 8, sl st.1 1))).comp
      ((relP.first (ChainIn W × Fin W)).comp (EMProg.pure fun (st, ()) => st))
  let s4 : EMProg W M B (ChainIn W × Fin W) (ChainIn W × Fin W) :=
    (EMProg.pure fun st =>
        let ((_, _, n, twoM, _, _), _) := st
        (st, (sl st.1 1, n, twoM, sl st.1 4, sl st.1 2, sl st.1 3))).comp
      ((adjP.first (ChainIn W × Fin W)).comp (EMProg.pure fun (st, ()) => st))
  let s5 : EMProg W M B (ChainIn W × Fin W) ((ChainIn W × Fin W) × Option (Fin W × Fin W)) :=
    (EMProg.pure fun st =>
        let ((_, _, _, twoM, _, _), sF) := st
        (st, (sl st.1 1, finOfNat W (numBlocks B twoM.val),
          (sF, (none : Option (Fin W × Fin W)), (none : Option (Fin W × Fin W)))))).comp
      ((fldGap.first (ChainIn W × Fin W)).comp
        (EMProg.pure fun (st, gst) => (st, splitGapFinalize gst)))
  s1.comp (s2.comp (s3.comp (s4.comp s5)))

private def emBipChainAfterGap {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B ((ChainIn W × Fin W) × Option (Fin W × Fin W)) (ChainCert W) :=
  let sl (inp : ChainIn W) (idx : ℕ) : Fin W :=
    let (_, _, n, twoM, _, wb) := inp
    splitSlot B n twoM wb idx
  let mapCert := emScanMap (W := W) (M := M) (B := B) (by omega) (splitCertMapStep (W := W))
  let branchYes : EMProg W M B (ChainIn W × Fin W) (ChainCert W) :=
    (EMProg.pure fun (inp, sF) =>
        let (_, _, n, _, cB, _) := inp
        (sF, (sl inp 0, finOfNat W (numBlocks B n.val), cB,
          ((⟨0, NeZero.pos W⟩ : Fin W), sF)))).comp
      ((mapCert.first (Fin W)).comp (EMProg.pure fun (sF, _) => ChainCert.yes sF))
  let branchNo : EMProg W M B ((ChainIn W × Fin W) × (Fin W × Fin W)) (ChainCert W) :=
    (EMProg.pure fun ((inp, _), (iF, wF)) =>
        ((sl inp 0, sl inp 2, sl inp 3), (iF, wF), (sl inp 4, sl inp 5, sl inp 6))).comp
      (emChain2K2 (W := W) (M := M) (B := B) (by omega))
  (EMProg.pure fun (st, opt) =>
      match opt with
      | none => Sum.inl st
      | some p => Sum.inr (st, p)).comp (EMProg.cond branchYes branchNo)

private def emCertifyChainDisp {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B
      ((ChainIn W × Fin W) × (Fin W × Fin W × Option (Bool × Fin W × Fin W))) (ChainCert W) :=
  let sl (inp : ChainIn W) (idx : ℕ) : Fin W :=
    let (_, _, n, twoM, _, wb) := inp
    splitSlot B n twoM wb idx
  let noBip := emNonBipChainNoCert (W := W) (M := M) (B := B) (by omega)
  let bipCh := (emBipChainRelabel (W := W) (M := M) (B := B) hF).comp
    (emBipChainAfterGap (W := W) (M := M) (B := B) hF)
  let branchC3 : EMProg W M B (Fin W × Fin W × Fin W) (ChainCert W) :=
    EMProg.pure fun (vF, xF, yF) => ChainCert.noC3 vF xF yF
  let branchNonBip : EMProg W M B
      ((ChainIn W × Fin W × Fin W) × (Fin W × Fin W)) (ChainCert W) :=
    (EMProg.pure fun ((inp, vF, dvF), (xF, yF)) =>
        let (pB, eB, _, _, _, _) := inp
        ((pB, eB, vF, dvF, xF, yF), (sl inp 4, sl inp 5, sl inp 6, sl inp 7, sl inp 8))).comp noBip
  (EMProg.pure fun ((inp, vF), (dvF, sF, opt)) =>
      match opt with
      | some (true, xF, yF) => Sum.inl (vF, xF, yF)
      | some (false, xF, yF) => Sum.inr (Sum.inl ((inp, vF, dvF), (xF, yF)))
      | none => Sum.inr (Sum.inr (inp, sF))).comp
    (EMProg.cond branchC3 (EMProg.cond branchNonBip bipCh))

private def emCertifyChainNonEmpty {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (ChainIn W) (ChainCert W) :=
  let sl (inp : ChainIn W) (idx : ℕ) : Fin W :=
    let (_, _, n, twoM, _, wb) := inp
    splitSlot B n twoM wb idx
  let maxD := emMaxDegVertex (W := W) (M := M) (B := B) (by omega)
  let chkB := emCheckMaxDegBip (W := W) (M := M) (B := B) hF
  let s1 : EMProg W M B (ChainIn W) (ChainIn W × Fin W) :=
    (EMProg.pure fun inp => let (pB, _, n, _, _, _) := inp; (inp, (pB, n))).comp
      (maxD.first (ChainIn W))
  let s2 : EMProg W M B (ChainIn W × Fin W)
      ((ChainIn W × Fin W) × (Fin W × Fin W × Option (Bool × Fin W × Fin W))) :=
    (EMProg.pure fun (inp, vF) =>
        let (pB, eB, n, twoM, _, _) := inp
        ((inp, vF), ((pB, eB, n, twoM, vF),
          (sl inp 0, sl inp 4, sl inp 5, sl inp 6, sl inp 7, sl inp 8)))).comp
      (chkB.first (ChainIn W × Fin W))
  s1.comp (s2.comp (emCertifyChainDisp (W := W) (M := M) (B := B) hF))

/-- Complete deterministic `O(sort(n + m))`-I/O certifying recognition algorithm for bipartite chain
graphs (`lem:chain` and `cor:cycle2` of `arXiv:2210.13057`).
Input: `(ptrBase, edgeBase, n, twoM, certBase, workBase)`.
Output: `ChainCert W` (`yes s` with `chainCertArray` at `certBase`, or `no2K2`/`noC3`/`noC5` on
original vertex IDs). -/
def emCertifyChain {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (ChainIn W) (ChainCert W) :=
  (EMProg.pure fun inp : ChainIn W =>
      if inp.2.2.1.val = 0 then Sum.inl () else Sum.inr inp).comp
    (EMProg.cond (EMProg.pure fun () => ChainCert.yes ⟨0, NeZero.pos W⟩)
      (emCertifyChainNonEmpty (W := W) (M := M) (B := B) hF))

private theorem emBipChainRelabel_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (hnmW : 4 * n + 4 * G.edgeFinset.card + 2 < W)
    {ptrBase edgeBase certBase workBase : Fin W}
    (hworkW : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) < W)
    (hdisj_wp : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ ptrBase.val ∨
      ptrBase.val + numBlocks B (n + 1) ≤ workBase.val)
    (hdisj_we : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ edgeBase.val ∨
      edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ workBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val)
    (htag : DiskSlice cfg.disk B (splitSlot B ⟨n, by omega⟩ ⟨2 * G.edgeFinset.card, by omega⟩
      workBase 0).val (tagArray W G v)) :
    let S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
    let inp : ChainIn W :=
      (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, certBase, workBase)
    let s := n - G.degree v
    let sF : Fin W := ⟨s, by omega⟩
    let b : ℕ → Fin W := fun idx =>
      splitSlot B ⟨n, by omega⟩ ⟨2 * G.edgeFinset.card, by omega⟩ workBase idx
    ∃ (σ : Fin n ≃ Fin n) (cfg' : EMConfig W (M / B)) (io : ℕ),
      let H := G.comap σ
      let optGap := splitGapFinalize
        ((dirEdgeArray W H).foldl (splitGapStep (W := W)) (sF, none, none))
      (emBipChainRelabel (W := W) (M := M) (B := B) hF).Run (inp, sF) cfg ((inp, sF), optGap)
        cfg' io ∧
      io ≤ 58 * sortIO M B (n + 2 * G.edgeFinset.card + 1) ∧
      (∀ r : Fin n, r.val < s ↔ ¬ G.Adj v (σ r)) ∧
      (∀ r₁ r₂ : Fin n, r₁.val < s → r₂.val < s → r₁ ≤ r₂ →
        G.degree (σ r₁) ≤ G.degree (σ r₂)) ∧
      (∀ r₁ r₂ : Fin n, s ≤ r₁.val → s ≤ r₂.val → r₁ ≤ r₂ →
        G.degree (σ r₁) ≤ G.degree (σ r₂)) ∧
      DiskSlice cfg'.disk B (b 0).val
        ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) ∧
      AdjRowRep W B H cfg'.disk (b 2).val (b 3).val ∧
      (∀ a, (a < workBase.val ∨ workBase.val + 9 * S ≤ a) → cfg'.disk a = cfg.disk a) := by
  dsimp only
  set S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
  change workBase.val + 9 * S < W at hworkW
  let inp : ChainIn W :=
    (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, certBase, workBase)
  let s := n - G.degree v
  let sF : Fin W := ⟨s, by omega⟩
  let b : ℕ → Fin W := fun idx =>
    splitSlot B ⟨n, by omega⟩ ⟨2 * G.edgeFinset.card, by omega⟩ workBase idx
  have hb_val : ∀ idx < 9, (b idx).val = workBase.val + idx * S := fun idx hidx => by
    have h4 : 4 * n + 2 * (2 * G.edgeFinset.card) + 1 = 4 * n + 4 * G.edgeFinset.card + 1 := by
      omega
    have heq : b idx = finOfNat W (workBase.val + idx * S) := by
      simp only [b, splitSlot_eq, h4]; rfl
    rw [heq]; exact finOfNat_val (by have := Nat.mul_le_mul_right S (show idx ≤ 8 by omega); omega)
  have hslot_lt : ∀ i j, i < j → j < 9 → (b i).val + S ≤ (b j).val := fun i j hij hj => by
    rw [hb_val i (by omega), hb_val j hj]
    have h1 : (i + 1) * S ≤ j * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hslot_in : ∀ idx < 9, ∀ a, a < workBase.val ∨ workBase.val + 9 * S ≤ a →
      a < (b idx).val ∨ (b idx).val + S ≤ a := fun idx hi a ha => by
    rw [hb_val idx hi]
    have h1 : (idx + 1) * S ≤ 9 * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; rcases ha with h | h <;> [left; right] <;> omega
  have hslot_pe : ∀ idx < 9,
      ((b idx).val + S ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ (b idx).val) ∧
      ((b idx).val + S ≤ edgeBase.val ∨
        edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ (b idx).val) := fun idx hi => by
    rw [hb_val idx hi]
    have h1 : (idx + 1) * S ≤ 9 * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact ⟨by rcases hdisj_wp with h | h <;> [left; right] <;> omega,
      by rcases hdisj_we with h | h <;> [left; right] <;> omega⟩
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2n1 : numBlocks B (2 * n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2mn : numBlocks B (2 * G.edgeFinset.card + n) ≤ S := numBlocks_mono (by omega)
  have hS_nm : numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  -- Step 1: emSideDegOrder
  have hdisj_ord :
      let S0 := numBlocks B (2 * n + 1)
      (∀ x ∈ ([b 0, b 4, b 5, b 6, b 7, b 8] : List (Fin W)),
        x.val + S0 ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ x.val) ∧
      ([b 0, b 4, b 5, b 6, b 7, b 8] : List (Fin W)).Pairwise fun x y =>
        x.val + S0 ≤ y.val ∨ y.val + S0 ≤ x.val := by
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (hslot_pe 0 (by omega)).1 with h | h <;> [left; right] <;> omega
      · rcases (hslot_pe 4 (by omega)).1 with h | h <;> [left; right] <;> omega
      · rcases (hslot_pe 5 (by omega)).1 with h | h <;> [left; right] <;> omega
      · rcases (hslot_pe 6 (by omega)).1 with h | h <;> [left; right] <;> omega
      · rcases (hslot_pe 7 (by omega)).1 with h | h <;> [left; right] <;> omega
      · rcases (hslot_pe 8 (by omega)).1 with h | h <;> [left; right] <;> omega
    · simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, false_implies, forall_const, and_true]
      refine ⟨⟨Or.inl (by have := hslot_lt 0 4 (by omega) (by omega); omega),
          Or.inl (by have := hslot_lt 0 5 (by omega) (by omega); omega),
          Or.inl (by have := hslot_lt 0 6 (by omega) (by omega); omega),
          Or.inl (by have := hslot_lt 0 7 (by omega) (by omega); omega),
          Or.inl (by have := hslot_lt 0 8 (by omega) (by omega); omega)⟩,
        ⟨Or.inl (by have := hslot_lt 4 5 (by omega) (by omega); omega),
          Or.inl (by have := hslot_lt 4 6 (by omega) (by omega); omega),
          Or.inl (by have := hslot_lt 4 7 (by omega) (by omega); omega),
          Or.inl (by have := hslot_lt 4 8 (by omega) (by omega); omega)⟩,
        ⟨Or.inl (by have := hslot_lt 5 6 (by omega) (by omega); omega),
          Or.inl (by have := hslot_lt 5 7 (by omega) (by omega); omega),
          Or.inl (by have := hslot_lt 5 8 (by omega) (by omega); omega)⟩,
        ⟨Or.inl (by have := hslot_lt 6 7 (by omega) (by omega); omega),
          Or.inl (by have := hslot_lt 6 8 (by omega) (by omega); omega)⟩,
        Or.inl (by have := hslot_lt 7 8 (by omega) (by omega); omega)⟩
  obtain ⟨σ, cfg₁, io₁, hrun₁, hio₁, hside, hlo, hhi, hord₁, hrank₁, hout₁⟩ :=
    emSideDegOrder_run hB hF G v (by omega) hdisj_ord hwf hrep.1 htag
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hout₁_w : ∀ a, a < workBase.val ∨ workBase.val + 9 * S ≤ a → cfg₁.disk a = cfg.disk a :=
    fun a haw => hout₁ a (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hslot_in 0 (by omega) a haw with h | h <;> [left; right] <;> omega
      · rcases hslot_in 4 (by omega) a haw with h | h <;> [left; right] <;> omega
      · rcases hslot_in 5 (by omega) a haw with h | h <;> [left; right] <;> omega
      · rcases hslot_in 6 (by omega) a haw with h | h <;> [left; right] <;> omega
      · rcases hslot_in 7 (by omega) a haw with h | h <;> [left; right] <;> omega
      · rcases hslot_in 8 (by omega) a haw with h | h <;> [left; right] <;> omega)
  have hrep₁ : AdjRowRep W B G cfg₁.disk ptrBase.val edgeBase.val :=
    ⟨hrep.1.frame_unchanged fun r hr => hout₁_w _ (by
        rw [ptrArray_length] at hr; rcases hdisj_wp with h | h <;> [right; left] <;> omega),
      hrep.2.frame_unchanged fun r hr => hout₁_w _ (by
        rw [edgeArray_length] at hr; rcases hdisj_we with h | h <;> [right; left] <;> omega)⟩
  -- Step 2: materialize dirEdgeArray W G -> b 4
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdirG₂, hout₂⟩ :=
    emMaterializeDirEdges_run hB (by omega) G (by omega)
      (ptrBase := ptrBase) (edgeBase := edgeBase) (outBase := b 4)
      (by have h := (hslot_pe 4 (by omega)).1; rcases h with h | h <;> [left; right] <;> omega)
      (by have h := (hslot_pe 4 (by omega)).2; rcases h with h | h <;> [left; right] <;> omega)
      hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hord₂ : DiskSlice cfg₂.disk B (b 0).val
      ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) :=
    hord₁.frame_unchanged fun r hr => hout₂ _ (by
      simp only [List.length_map, List.length_finRange] at hr
      have := hslot_lt 0 4 (by omega) (by omega); left; omega)
  have hrank₂ : DiskSlice cfg₂.disk B (b 7).val (rankArray W σ) :=
    hrank₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [rankArray_length] at hr; have := hslot_lt 4 7 (by omega) (by omega); right; omega)
  -- Step 3: emRelabelDirEdges (b 4, b 7 -> b 1, scratch b 5, b 6, b 8)
  set H := G.comap σ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G σ
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdirH₃, hout₃⟩ :=
    emRelabelDirEdges_run hB hF G σ (by omega)
      (dirBase := b 4) (rankBase := b 7) (buf1 := b 5) (buf2 := b 6) (bufScr := b 8)
      (outBase := b 1)
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have := hslot_lt 4 5 (by omega) (by omega); right; omega
          · have := hslot_lt 5 7 (by omega) (by omega); left; omega
          · have := hslot_lt 5 6 (by omega) (by omega); right; omega
          · have := hslot_lt 5 8 (by omega) (by omega); right; omega
          · have := hslot_lt 6 8 (by omega) (by omega); left; omega
          · have := hslot_lt 6 7 (by omega) (by omega); left; omega
          · have := hslot_lt 7 8 (by omega) (by omega); right; omega
          · have := hslot_lt 1 5 (by omega) (by omega); left; omega
          · have := hslot_lt 1 8 (by omega) (by omega); left; omega)
      hwf₂ hdirG₂ hrank₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have hord₃ : DiskSlice cfg₃.disk B (b 0).val
      ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) :=
    hord₂.frame_unchanged fun r hr => by
      simp only [List.length_map, List.length_finRange] at hr
      exact hout₃ ((b 0).val + r)
        (by have := hslot_lt 0 5 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 6 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 8 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 1 (by omega) (by omega); left; omega)
  -- Step 4: emBuildAdjFromDir (b 1 -> ptr b 2, edge b 3, tmp b 4)
  obtain ⟨cfg₄, io₄, hrun₄, hio₄, hrepH₄, hout₄⟩ :=
    emBuildAdjFromDir_run hB (by omega) H (by rw [hmH]; omega)
      (dirBase := b 1) (tmpBase := b 4) (ptrOut := b 2) (edgeOut := b 3)
      (by dsimp only; rw [hmH]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · have := hslot_lt 1 4 (by omega) (by omega); right; omega
          · have := hslot_lt 2 4 (by omega) (by omega); left; omega
          · have := hslot_lt 1 2 (by omega) (by omega); right; omega
          · have := hslot_lt 1 3 (by omega) (by omega); right; omega
          · have := hslot_lt 2 3 (by omega) (by omega); right; omega)
      hwf₃ hdirH₃
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  have hord₄ : DiskSlice cfg₄.disk B (b 0).val
      ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) :=
    hord₃.frame_unchanged fun r hr => by
      simp only [List.length_map, List.length_finRange] at hr
      exact hout₄ ((b 0).val + r)
        (by have := hslot_lt 0 4 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 2 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 3 (by omega) (by omega); left; omega)
  have hdirH₄ : DiskSlice cfg₄.disk B (b 1).val (dirEdgeArray W H) :=
    hdirH₃.frame_unchanged fun r hr => by
      rw [dirEdgeArray_length, hmH] at hr
      exact hout₄ ((b 1).val + r)
        (by have := hslot_lt 1 4 (by omega) (by omega); left; omega)
        (by have := hslot_lt 1 2 (by omega) (by omega); left; omega)
        (by have := hslot_lt 1 3 (by omega) (by omega); left; omega)
  -- Step 5: fold splitGapStep on b 1
  obtain ⟨fr₅, hrun₅⟩ := emScanFold_run hB (by omega) (splitGapStep (W := W))
    (base := b 1) (xs := dirEdgeArray W H)
    (by rw [dirEdgeArray_length, hmH]
        have := numBlocks_le_self (B := B) (N := 2 * G.edgeFinset.card) hB; omega)
    (sF, none, none) cfg₄ hwf₄ hdirH₄
  let cfg₅ : EMConfig W (M / B) := ⟨fr₅, cfg₄.disk⟩
  have hfn_nb : ∀ len (hle : len ≤ 2 * G.edgeFinset.card + n + 1), finOfNat W (numBlocks B len) =
      ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  have h2m_eq : (⟨2 * H.edgeFinset.card, by rw [hmH]; omega⟩ : Fin W) =
      ⟨2 * G.edgeFinset.card, by omega⟩ := Fin.ext (by dsimp only; rw [hmH])
  have hrun₄' : (emBuildAdjFromDir (W := W) (M := M) (B := B) (by omega)).Run
      (b 1, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, b 4, b 2, b 3) cfg₃ () cfg₄ io₄ := by
    rwa [h2m_eq] at hrun₄
  have hrun₅' := hrun₅; simp only [dirEdgeArray_length, hmH] at hrun₅'
  have hio_tot : io₁ + (io₂ + (io₃ + (io₄ + numBlocks B (2 * G.edgeFinset.card)))) ≤
      58 * sortIO M B (n + 2 * G.edgeFinset.card + 1) := by
    rw [hmH] at hio₄
    have h1 := sortIO_mono (M := M) (B := B)
      (show n + 1 ≤ n + 2 * G.edgeFinset.card + 1 by omega)
    have h2 := scanIO_le_sortIO M B (n + 2 * G.edgeFinset.card + 1)
    have h3 := (numBlocks_mono (B := B)
      (show 2 * G.edgeFinset.card ≤ n + 2 * G.edgeFinset.card + 1 by omega)).trans
      ((numBlocks_le_scanIO B _).trans h2)
    omega
  refine ⟨σ, cfg₅, io₁ + (io₂ + (io₃ + (io₄ + numBlocks B (2 * G.edgeFinset.card)))),
    ?_, hio_tot, hside, hlo, hhi, hord₄, hrepH₄, fun a haw => ?_⟩
  · dsimp only [emBipChainRelabel]
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp, sF)) ?_ ?_
    · rw [← Nat.zero_add io₁]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf (EMProg.run_first _ hrun₁) (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := (inp, sF)) ?_ ?_
      · rw [← Nat.zero_add io₂]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp, hfn_nb (n + 1) (by omega), hfn_nb (2 * G.edgeFinset.card) (by omega)]
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂) (EMProg.run_pure _ _ cfg₂)
      · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := (inp, sF)) ?_ ?_
        · rw [← Nat.zero_add io₃]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          simpa only [Nat.add_zero] using
            EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃) (EMProg.run_pure _ _ cfg₃)
        · refine EMProg.run_comp hwf₃ (cfg₁ := cfg₄) (c := (inp, sF)) ?_ ?_
          · rw [← Nat.zero_add io₄]
            refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
            simpa only [Nat.add_zero] using
              EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄') (EMProg.run_pure _ _ cfg₄)
          · rw [← Nat.zero_add (numBlocks B (2 * G.edgeFinset.card))]
            refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
            simp only [inp, hfn_nb (2 * G.edgeFinset.card) (by omega)]
            change EMProg.Run _ _ _ _ _ (numBlocks B (2 * G.edgeFinset.card) + 0)
            exact EMProg.run_comp hwf₄ (EMProg.run_first _ hrun₅') (EMProg.run_pure _ _ cfg₅)
  · change cfg₄.disk a = cfg.disk a
    rw [hout₄ a
          (by have h := hslot_in 4 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega)
          (by have h := hslot_in 2 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega)
          (by rw [hmH]; have h := hslot_in 3 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega),
      hout₃ a
          (by have h := hslot_in 5 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega)
          (by have h := hslot_in 6 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega)
          (by have h := hslot_in 8 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega)
          (by have h := hslot_in 1 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega),
      hout₂ a
          (by have h := hslot_in 4 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega),
      hout₁_w a haw]

/-- **Lemma 5 (`lem:chain`, Section 3.4 of `arXiv:2210.13057`) — Deterministic Strengthening**:
Any graph `G` on `n` vertices and `m` edges stored in `AdjRowRep` is deterministically certified
for being a bipartite chain graph in `≤ 120 * sortIO M B (n + 2m + 1)` I/Os (`O(sort(n + m))` I/Os,
requiring no randomization or spanning-tree computation).
- On YES instances (`cert = .yes s`), `G` is a bipartite chain graph, `(U, W)` with
  `W = {σ r | r < s}` and `U = {σ r | s ≤ r}` is a nested bipartition whose induced orderings on
  BOTH `W` and `U` are NNOs, and `chainCertArray W n σ s` is written to `certBase` (in `O(scan(n))`
  I/Os).
- On NO instances, `cert` is an `O(1)`-size explicit induced `2K_2`, `C_3`, or `C_5` in `G`. -/
theorem lem_chain {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnmW : 4 * n + 4 * G.edgeFinset.card + 2 < W)
    {ptrBase edgeBase certBase workBase : Fin W}
    (hworkW : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) < W)
    (hdisj_wp : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ ptrBase.val ∨
      ptrBase.val + numBlocks B (n + 1) ≤ workBase.val)
    (hdisj_we : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ edgeBase.val ∨
      edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ workBase.val)
    (hdisj_wc : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ certBase.val ∨
      certBase.val + numBlocks B n ≤ workBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val) :
    let S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
    ∃ (cert : ChainCert W) (σ : Fin n ≃ Fin n) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emCertifyChain (W := W) (M := M) (B := B) hF).Run
        (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩,
          certBase, workBase) cfg cert cfg' io ∧
      io ≤ 120 * sortIO M B (n + 2 * G.edgeFinset.card + 1) ∧
      (match cert with
        | .yes s =>
            IsBipartiteChainGraph G ∧ s.val ≤ n ∧
            (∃ hs : s.val ≤ n,
              let Wset : Set (Fin n) := {u : Fin n | (σ.symm u).val < s.val}
              let Uset : Set (Fin n) := {u : Fin n | s.val ≤ (σ.symm u).val}
              let βW : Fin s.val ≃ Wset :=
                { toFun := fun r => ⟨σ ⟨r.val, by omega⟩, by simp [Wset]⟩
                  invFun := fun u => ⟨(σ.symm u.1).val, u.2⟩
                  left_inv := fun r => by ext; simp
                  right_inv := fun u => by ext; simp }
              let βU : Fin (n - s.val) ≃ Uset :=
                { toFun := fun r => ⟨σ ⟨s.val + r.val, by omega⟩, by simp [Uset]⟩
                  invFun := fun u => ⟨(σ.symm u.1).val - s.val, by
                    have h1 : s.val ≤ (σ.symm u.1).val := u.2; omega⟩
                  left_inv := fun r => by ext; simp
                  right_inv := fun u => by
                    ext; have h1 : s.val ≤ (σ.symm u.1).val := u.2
                    have hadd : s.val + ((σ.symm u.1).val - s.val) = (σ.symm u.1).val := by omega
                    simp [hadd] }
              IsNestedBipartition G Uset Wset ∧ IsNNO G Wset βW ∧ IsNNO G Uset βU) ∧
            DiskSlice cfg'.disk B certBase.val (chainCertArray W n σ s.val)
        | _ => cert.IsValidNoCert G ∧ ¬ IsBipartiteChainGraph G) ∧
      (∀ a,
        (a < certBase.val ∨ certBase.val + numBlocks B n ≤ a) →
        (a < workBase.val ∨ workBase.val + 9 * S ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  set S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
  change workBase.val + 9 * S < W at hworkW
  let inp0 : ChainIn W :=
    (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, certBase, workBase)
  -- Special case n = 0
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨ChainCert.yes ⟨0, NeZero.pos W⟩, Equiv.refl (Fin 0), cfg, 0, ?_, Nat.zero_le _,
      ?_, fun _ _ _ => rfl⟩
    · dsimp only [emCertifyChain]
      change EMProg.Run _ _ _ _ _ (0 + 0)
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [↓reduceIte]
      exact EMProg.run_cond_inl (EMProg.run_pure _ () cfg)
    · refine ⟨⟨SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
          ⟨∅, ∅, Set.disjoint_empty _, fun {a} _ => (Fin.elim0 a)⟩,
        ⟨fun f => Fin.elim0 (f (.inl 0))⟩⟩, le_rfl,
        ⟨le_rfl, ⟨⟨Set.disjoint_left.mpr fun a => Fin.elim0 a, fun {a} _ => Fin.elim0 a⟩,
          Set.eq_univ_iff_forall.mpr fun a => Fin.elim0 a,
          fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun j hj => by simp [chainCertArray_length, numBlocks_zero] at hj⟩
  -- Main case: 0 < n
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let b : ℕ → Fin W := fun idx =>
    splitSlot B ⟨n, by omega⟩ ⟨2 * G.edgeFinset.card, by omega⟩ workBase idx
  have hb_val : ∀ idx < 9, (b idx).val = workBase.val + idx * S := fun idx hidx => by
    have h4 : 4 * n + 2 * (2 * G.edgeFinset.card) + 1 = 4 * n + 4 * G.edgeFinset.card + 1 := by
      omega
    have heq : b idx = finOfNat W (workBase.val + idx * S) := by
      simp only [b, splitSlot_eq, h4]; rfl
    rw [heq]; exact finOfNat_val (by have := Nat.mul_le_mul_right S (show idx ≤ 8 by omega); omega)
  have hslot_lt : ∀ i j, i < j → j < 9 → (b i).val + S ≤ (b j).val := fun i j hij hj => by
    rw [hb_val i (by omega), hb_val j hj]
    have h1 : (i + 1) * S ≤ j * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hslot_in : ∀ idx < 9, ∀ a, a < workBase.val ∨ workBase.val + 9 * S ≤ a →
      a < (b idx).val ∨ (b idx).val + S ≤ a := fun idx hi a ha => by
    rw [hb_val idx hi]
    have h1 : (idx + 1) * S ≤ 9 * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; rcases ha with h | h <;> [left; right] <;> omega
  have hslot_pe : ∀ idx < 9,
      ((b idx).val + S ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ (b idx).val) ∧
      ((b idx).val + S ≤ edgeBase.val ∨
        edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ (b idx).val) := fun idx hi => by
    rw [hb_val idx hi]
    have h1 : (idx + 1) * S ≤ 9 * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact ⟨by rcases hdisj_wp with h | h <;> [left; right] <;> omega,
      by rcases hdisj_we with h | h <;> [left; right] <;> omega⟩
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_3n2m : numBlocks B (3 * n + 2 * G.edgeFinset.card + 1) ≤ S := numBlocks_mono (by omega)
  have hscan_le_sort : ∀ len ≤ n + 2 * G.edgeFinset.card + 1,
      scanIO B len ≤ sortIO M B (n + 2 * G.edgeFinset.card + 1) := fun len hle =>
    (scanIO_mono hle).trans (scanIO_le_sortIO M B _)
  -- Step 1: max-degree vertex v
  obtain ⟨v, cfg₁, hrun₁, hvmax, hdisk₁⟩ :=
    emMaxDegVertex_run hB (by omega) hn_pos G (by omega) hwf hrep.1
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ : AdjRowRep W B G cfg₁.disk ptrBase.val edgeBase.val := by rw [hdisk₁]; exact hrep
  -- Step 2: emCheckMaxDegBip
  have hdisj_bip :
      (∀ x ∈ ([b 0, b 4, b 5, b 6, b 7, b 8] : List (Fin W)),
        (x.val + S ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ x.val) ∧
        (x.val + S ≤ edgeBase.val ∨ edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ x.val)) ∧
      ([b 0, b 4, b 5, b 6, b 7, b 8] : List (Fin W)).Pairwise fun x y =>
        x.val + S ≤ y.val ∨ y.val + S ≤ x.val := by
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hslot_pe _ (by omega)
    · simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, false_implies, forall_const, and_true]
      exact ⟨⟨Or.inl (hslot_lt 0 4 (by omega) (by omega)),
          Or.inl (hslot_lt 0 5 (by omega) (by omega)), Or.inl (hslot_lt 0 6 (by omega) (by omega)),
          Or.inl (hslot_lt 0 7 (by omega) (by omega)), Or.inl (hslot_lt 0 8 (by omega) (by omega))⟩,
        ⟨Or.inl (hslot_lt 4 5 (by omega) (by omega)), Or.inl (hslot_lt 4 6 (by omega) (by omega)),
          Or.inl (hslot_lt 4 7 (by omega) (by omega)), Or.inl (hslot_lt 4 8 (by omega) (by omega))⟩,
        ⟨Or.inl (hslot_lt 5 6 (by omega) (by omega)), Or.inl (hslot_lt 5 7 (by omega) (by omega)),
          Or.inl (hslot_lt 5 8 (by omega) (by omega))⟩,
        ⟨Or.inl (hslot_lt 6 7 (by omega) (by omega)), Or.inl (hslot_lt 6 8 (by omega) (by omega))⟩,
        Or.inl (hslot_lt 7 8 (by omega) (by omega))⟩
  obtain ⟨res, cfg₂, io₂, hrun₂, hio₂, hres_none, hres_true, hres_false, hdsT₂, hdsN₂, hout₂⟩ :=
    emCheckMaxDegBip_run hB hF G v hnmW hdisj_bip hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hdisk₂_out : ∀ a, a < workBase.val ∨ workBase.val + 9 * S ≤ a → cfg₂.disk a = cfg.disk a :=
    fun a haw => by
      rw [hout₂ a (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hslot_in _ (by omega) a haw),
        hdisk₁]
  have hrep₂ : AdjRowRep W B G cfg₂.disk ptrBase.val edgeBase.val :=
    ⟨hrep.1.frame_unchanged fun r hr => hdisk₂_out _ (by
        rw [ptrArray_length] at hr; rcases hdisj_wp with h | h <;> [right; left] <;> omega),
      hrep.2.frame_unchanged fun r hr => hdisk₂_out _ (by
        rw [edgeArray_length] at hr; rcases hdisj_we with h | h <;> [right; left] <;> omega)⟩
  have hdeg_le : G.degree v ≤ n := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by simp)
  let dvF : Fin W := ⟨G.degree v, by omega⟩
  let sF : Fin W := ⟨n - G.degree v, by omega⟩
  -- Helper composing emCertifyChain prefix through Step 2 into emCertifyChainDisp
  have hpre : ∀ {cert : ChainCert W} {cfgEnd : EMConfig W (M / B)} {ioTail : ℕ},
      (emCertifyChainDisp (W := W) (M := M) (B := B) hF).Run
        ((inp0, ⟨v.val, by omega⟩), (dvF, sF, res)) cfg₂ cert cfgEnd ioTail →
      (emCertifyChain (W := W) (M := M) (B := B) hF).Run inp0 cfg cert cfgEnd
        (numBlocks B (n + 1) + (io₂ + ioTail)) := by
    intro cert cfgEnd ioTail htail
    dsimp only [emCertifyChain]
    rw [← Nat.zero_add (numBlocks B (n + 1) + (io₂ + ioTail))]
    refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
    simp only [inp0, hn0, ↓reduceIte]
    apply EMProg.run_cond_inr
    dsimp only [emCertifyChainNonEmpty]
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp0, ⟨v.val, by omega⟩)) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B (n + 1))]
      exact EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) (EMProg.run_first _ hrun₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂)
          (c := ((inp0, ⟨v.val, by omega⟩), (dvF, sF, res))) ?_ htail
      rw [← Nat.zero_add io₂]
      exact EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) (EMProg.run_first _ hrun₂)
  -- Dispatch on res
  cases hres : res with
  | some p =>
      rcases p with ⟨isN, xF, yF⟩
      cases isN with
      | true =>
          -- Immediate C_3 = (v, x, y)
          obtain ⟨x, y, hxF, hyF, hvx, hvy, hxy⟩ := hres_true xF yF hres
          have hval : (ChainCert.noC3 ⟨v.val, by omega⟩ xF yF).IsValidNoCert G := by
            refine ⟨v.isLt, by rw [← hxF]; exact x.isLt, by rw [← hyF]; exact y.isLt, ?_⟩
            have hx_fin : (⟨xF.val, by rw [← hxF]; exact x.isLt⟩ : Fin n) = x := Fin.ext hxF.symm
            have hy_fin : (⟨yF.val, by rw [← hyF]; exact y.isLt⟩ : Fin n) = y := Fin.ext hyF.symm
            rw [hx_fin, hy_fin]; exact ⟨hvx, hxy, hvy.symm⟩
          have hnb1 := (numBlocks_le_scanIO B (n + 1)).trans (hscan_le_sort (n + 1) (by omega))
          refine ⟨ChainCert.noC3 ⟨v.val, by omega⟩ xF yF, Equiv.refl (Fin n), cfg₂,
            numBlocks B (n + 1) + (io₂ + 0), ?_, by omega,
            ⟨hval, hval.not_isBipartiteChainGraph.2⟩, fun a _ haw => hdisk₂_out a haw⟩
          refine hpre (show (emCertifyChainDisp (W := W) (M := M) (B := B) hF).Run
            ((inp0, ⟨v.val, by omega⟩), (dvF, sF, res)) cfg₂
            (ChainCert.noC3 ⟨v.val, by omega⟩ xF yF) cfg₂ (0 + 0) from ?_)
          dsimp only [emCertifyChainDisp]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          simp only [hres]
          exact EMProg.run_cond_inl (EMProg.run_pure _ _ cfg₂)
      | false =>
          -- Edge {x, y} in N(v)ᶜ while N(v) is independent -> emNonBipChainNoCert
          obtain ⟨hNind, x, y, hxF, hyF, hnvx, hnvy, hxy⟩ := hres_false xF yF hres
          have hdisj_nb :
              let S0 := numBlocks B (3 * n + 2 * G.edgeFinset.card + 1)
              (∀ z ∈ ([b 4, b 5, b 6, b 7, b 8] : List (Fin W)),
                (z.val + S0 ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ z.val) ∧
                (z.val + S0 ≤ edgeBase.val ∨
                  edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ z.val)) ∧
              ([b 4, b 5, b 6, b 7, b 8] : List (Fin W)).Pairwise fun a b =>
                a.val + S0 ≤ b.val ∨ b.val + S0 ≤ a.val := by
            refine ⟨fun z hz => ?_, ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl | rfl | rfl
              · have ⟨h1, h2⟩ := hslot_pe 4 (by omega)
                exact ⟨by rcases h1 with h | h <;> [left; right] <;> omega,
                  by rcases h2 with h | h <;> [left; right] <;> omega⟩
              · have ⟨h1, h2⟩ := hslot_pe 5 (by omega)
                exact ⟨by rcases h1 with h | h <;> [left; right] <;> omega,
                  by rcases h2 with h | h <;> [left; right] <;> omega⟩
              · have ⟨h1, h2⟩ := hslot_pe 6 (by omega)
                exact ⟨by rcases h1 with h | h <;> [left; right] <;> omega,
                  by rcases h2 with h | h <;> [left; right] <;> omega⟩
              · have ⟨h1, h2⟩ := hslot_pe 7 (by omega)
                exact ⟨by rcases h1 with h | h <;> [left; right] <;> omega,
                  by rcases h2 with h | h <;> [left; right] <;> omega⟩
              · have ⟨h1, h2⟩ := hslot_pe 8 (by omega)
                exact ⟨by rcases h1 with h | h <;> [left; right] <;> omega,
                  by rcases h2 with h | h <;> [left; right] <;> omega⟩
            · simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
                or_false, forall_eq_or_imp, forall_eq, false_implies, forall_const, and_true]
              exact ⟨⟨Or.inl (by have := hslot_lt 4 5 (by omega) (by omega); omega),
                  Or.inl (by have := hslot_lt 4 6 (by omega) (by omega); omega),
                  Or.inl (by have := hslot_lt 4 7 (by omega) (by omega); omega),
                  Or.inl (by have := hslot_lt 4 8 (by omega) (by omega); omega)⟩,
                ⟨Or.inl (by have := hslot_lt 5 6 (by omega) (by omega); omega),
                  Or.inl (by have := hslot_lt 5 7 (by omega) (by omega); omega),
                  Or.inl (by have := hslot_lt 5 8 (by omega) (by omega); omega)⟩,
                ⟨Or.inl (by have := hslot_lt 6 7 (by omega) (by omega); omega),
                  Or.inl (by have := hslot_lt 6 8 (by omega) (by omega); omega)⟩,
                Or.inl (by have := hslot_lt 7 8 (by omega) (by omega); omega)⟩
          obtain ⟨cert, cfg₃, io₃, hrun₃, hio₃, hval, hout₃⟩ :=
            emNonBipChainNoCert_run hB (by omega) G (by omega) v x y hvmax hNind hnvx hnvy hxy
              hdisj_nb hwf₂ hrep₂ hdsN₂
          have hxF_eq : (⟨x.val, by omega⟩ : Fin W) = xF := Fin.ext hxF
          have hyF_eq : (⟨y.val, by omega⟩ : Fin W) = yF := Fin.ext hyF
          have hrun₃' : (emNonBipChainNoCert (W := W) (M := M) (B := B) (by omega)).Run
              ((ptrBase, edgeBase, ⟨v.val, by omega⟩, dvF, xF, yF),
                (b 4, b 5, b 6, b 7, b 8)) cfg₂ cert cfg₃ io₃ := by
            rwa [hxF_eq, hyF_eq] at hrun₃
          have hnb1 := (numBlocks_le_scanIO B (n + 1)).trans (hscan_le_sort (n + 1) (by omega))
          have hsc_n := hscan_le_sort n (by omega)
          refine ⟨cert, Equiv.refl (Fin n), cfg₃, numBlocks B (n + 1) + (io₂ + io₃), ?_, by omega,
            ?_, fun a _ haw => ?_⟩
          · refine hpre ?_
            dsimp only [emCertifyChainDisp]
            rw [← Nat.zero_add io₃]
            refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
            simp only [hres]
            apply EMProg.run_cond_inr
            apply EMProg.run_cond_inl
            rw [← Nat.zero_add io₃]
            exact EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) hrun₃'
          · cases cert with
            | yes _ => exact False.elim hval
            | no2K2 _ _ _ _ => exact ⟨hval, hval.not_isBipartiteChainGraph.2⟩
            | noC3 _ _ _ => exact ⟨hval, hval.not_isBipartiteChainGraph.2⟩
            | noC5 _ _ _ _ _ => exact ⟨hval, hval.not_isBipartiteChainGraph.2⟩
          · rw [hout₃ a (fun z hz => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · rcases hslot_in 5 (by omega) a haw with h | h <;> [left; right] <;> omega
              · rcases hslot_in 6 (by omega) a haw with h | h <;> [left; right] <;> omega
              · rcases hslot_in 7 (by omega) a haw with h | h <;> [left; right] <;> omega),
              hdisk₂_out a haw]
  | none =>
      -- (N(v), N(v)ᶜ) IS a valid bipartition of G!
      have hbipG := hres_none hres
      obtain ⟨σ, cfg₃, io₃, hrun₃, hio₃, hside, hlo, hhi, hord₃, hrepH₃, hout₃⟩ :=
        emBipChainRelabel_run hB hF G v hnmW (certBase := certBase) hworkW hdisj_wp hdisj_we
          hwf₂ hrep₂ hdsT₂
      have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
      set H := G.comap σ
      set s := n - G.degree v
      have hsF_val : sF.val = s := rfl
      set optGap := splitGapFinalize
        ((dirEdgeArray W H).foldl (splitGapStep (W := W)) (sF, none, none))
      have hbipH : H.IsBipartiteWith {u : Fin n | u.val < s} {u : Fin n | s ≤ u.val} := by
        refine ⟨Set.disjoint_left.mpr fun u h1 h2 => by
          simp only [Set.mem_ofPred_eq] at h1 h2; omega, fun {x y} hxy => ?_⟩
        rcases hbipG.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · right
          have hx_ge : s ≤ x.val := by by_contra h; exact (hside x).mp (by omega) hx
          have hy_lt : y.val < s := (hside y).mpr hy
          exact ⟨hx_ge, hy_lt⟩
        · left
          have hx_lt : x.val < s := (hside x).mpr hx
          have hy_ge : s ≤ y.val := by by_contra h; exact (hside y).mp (by omega) hy
          exact ⟨hx_lt, hy_ge⟩
      have hspG := splitGap_spec (W := W) (by omega) H s (by omega)
      cases hgap : optGap with
      | none =>
          -- Both Wset = [0, s) and Uset = [s, n) are valid NNOs! Emit chainCertArray in O(scan(n))!
          have hW_nno : ∀ (i j : Fin n), i.val < s → j.val < s → i ≤ j →
              H.neighborSet i ⊆ H.neighborSet j := by
            intro i j hi hj hij x hx
            have hx_ge : s ≤ x.val := by
              rcases hbipH.mem_of_adj hx with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · simp only [Set.mem_ofPred_eq] at h; omega
            have hstep : ∀ d : ℕ, ∀ (r : Fin n) (hlt : r.val + d < s),
                H.Adj x r → H.Adj x ⟨r.val + d, by omega⟩ := by
              intro d; induction d with
              | zero => intro r _ h; simpa using h
              | succ d' ih =>
                  intro r hlt h
                  have h1 := ih r (by omega) h
                  have h2 := hspG.1 hgap x ⟨r.val + d', by omega⟩ hx_ge (by omega) h1
                  simpa [Nat.add_assoc] using h2
            have h1 := hstep (j.val - i.val) i (by have : i.val ≤ j.val := hij; omega) hx.symm
            have heq : (⟨i.val + (j.val - i.val), by have : i.val ≤ j.val := hij; omega⟩ : Fin n) =
                j := Fin.ext (by dsimp only; have : i.val ≤ j.val := hij; omega)
            rw [heq] at h1; exact h1.symm
          let Wset : Set (Fin n) := {u : Fin n | (σ.symm u).val < s}
          let Uset : Set (Fin n) := {u : Fin n | s ≤ (σ.symm u).val}
          have hbip_UW : G.IsBipartiteWith Uset Wset := by
            refine ⟨Set.disjoint_left.mpr fun u h1 h2 => by
              simp only [Uset, Wset, Set.mem_ofPred_eq] at h1 h2; omega, fun {x y} hxy => ?_⟩
            have hxyH : H.Adj (σ.symm x) (σ.symm y) := by
              simp only [H, SimpleGraph.comap_adj, σ.apply_symm_apply]; exact hxy
            rcases hbipH.mem_of_adj hxyH with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
          have huniv_UW : Uset ∪ Wset = Set.univ :=
            Set.eq_univ_iff_forall.mpr fun u => by
              simp only [Set.mem_union, Uset, Wset, Set.mem_ofPred_eq]; omega
          have hW_cmp : ∀ ⦃w₁⦄, w₁ ∈ Wset → ∀ ⦃w₂⦄, w₂ ∈ Wset →
              G.neighborSet w₁ ⊆ G.neighborSet w₂ ∨ G.neighborSet w₂ ⊆ G.neighborSet w₁ := by
            intro w₁ hw₁ w₂ hw₂
            have hcmp : ∀ a b : Fin n, a ∈ Wset → b ∈ Wset → σ.symm a ≤ σ.symm b →
                G.neighborSet a ⊆ G.neighborSet b := fun a b ha hb hle z hz => by
              have hH : H.Adj (σ.symm a) (σ.symm z) := by
                simp only [H, SimpleGraph.comap_adj, σ.apply_symm_apply]; exact hz
              have hH2 := hW_nno (σ.symm a) (σ.symm b) ha hb hle hH
              simpa only [SimpleGraph.mem_neighborSet, H, SimpleGraph.comap_adj,
                σ.apply_symm_apply] using hH2
            rcases le_total (σ.symm w₁) (σ.symm w₂) with hle | hle
            · exact Or.inl (hcmp w₁ w₂ hw₁ hw₂ hle)
            · exact Or.inr (hcmp w₂ w₁ hw₂ hw₁ hle)
          have hnested_WU : IsNestedBipartition G Wset Uset :=
            isNestedBipartition_of_left hbip_UW.symm
              (by rw [Set.union_comm]; exact huniv_UW) hW_cmp
          have hnested_UW : IsNestedBipartition G Uset Wset :=
            ⟨hbip_UW, huniv_UW, hnested_WU.2.2.2, hnested_WU.2.2.1⟩
          have hchainG : IsBipartiteChainGraph G :=
            isBipartiteChainGraph_iff_exists_nestedBipartition.mpr ⟨Uset, Wset, hnested_UW⟩
          -- Emit chainCertArray W n σ s -> certBase via splitCertMapStep (lim := s)
          set ordArr := (List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0
          have hlenO : ordArr.length = n := by simp [ordArr]
          have hcert_eq : (stepBlock (splitCertMapStep (W := W)) (⟨0, NeZero.pos W⟩, sF) ordArr).2 =
              chainCertArray W n σ s := by
            have h1 := stepBlock_splitCertMap (W := W) (by omega) G σ (n - s) (by omega)
            have hsub : n - (n - s) = s := by omega
            simpa only [hsub, sF, ordArr, splitCertArray_eq_map, chainCertArray_eq_map] using h1
          obtain ⟨cfg₄, hrun₄, hdsCert₄, hout₄⟩ := emScanMap_run hB (by omega)
            (splitCertMapStep (W := W)) (inBase := b 0) (outBase := certBase) (xs := ordArr)
            (by omega)
            (by rw [hlenO, hb_val 0 (by omega)]
                have h1 : 1 * S ≤ 9 * S := Nat.mul_le_mul_right S (by omega)
                rcases hdisj_wc with h | h <;> [right; left] <;> omega)
            (⟨0, NeZero.pos W⟩, sF) cfg₃ hwf₃ hord₃
          rw [hcert_eq] at hdsCert₄ hout₄
          have hlenC : (chainCertArray W n σ s).length = n := chainCertArray_length W n σ s
          have hrun₄' := hrun₄; simp only [hlenO, hcert_eq, hlenC] at hrun₄'
          have hfn_n : finOfNat W (numBlocks B n) =
              ⟨numBlocks B n, by have := numBlocks_le_self (B := B) (N := n) hB; omega⟩ := by
            ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := n) hB; omega)
          have hnb1 := (numBlocks_le_scanIO B (n + 1)).trans (hscan_le_sort (n + 1) (by omega))
          have hnb_n := (numBlocks_le_scanIO B n).trans (hscan_le_sort n (by omega))
          refine ⟨ChainCert.yes sF, σ, cfg₄,
            numBlocks B (n + 1) + (io₂ + (io₃ + (numBlocks B n + numBlocks B n))),
            ?_, by omega, ?_, fun a hac haw => ?_⟩
          · refine hpre ?_
            dsimp only [emCertifyChainDisp]
            rw [← Nat.zero_add (io₃ + (numBlocks B n + numBlocks B n))]
            refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
            simp only [hres]
            apply EMProg.run_cond_inr
            apply EMProg.run_cond_inr
            refine EMProg.run_comp hwf₂ hrun₃ ?_
            dsimp only [emBipChainAfterGap]
            rw [← Nat.zero_add (numBlocks B n + numBlocks B n)]
            refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
            simp only [hgap]
            apply EMProg.run_cond_inl
            rw [← Nat.zero_add (numBlocks B n + numBlocks B n)]
            refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
            simp only [hfn_n]
            change EMProg.Run _ _ _ _ _ ((numBlocks B n + numBlocks B n) + 0)
            exact EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄') (EMProg.run_pure _ _ cfg₄)
          · refine ⟨hchainG, by rw [hsF_val]; omega, ⟨by rw [hsF_val]; omega, hnested_UW, ?_, ?_⟩,
              hdsCert₄⟩
            · -- IsNNO G Wset βW
              intro i j hij x hx
              have hi_lt : i.val < s := by have := i.isLt; omega
              have hj_lt : j.val < s := by have := j.isLt; omega
              refine ⟨?_, hx.2⟩
              have hH : H.Adj ⟨i.val, by omega⟩ (σ.symm x) := by
                simpa only [Equiv.coe_fn_mk, SimpleGraph.mem_neighborSet, H, SimpleGraph.comap_adj,
                  σ.apply_symm_apply] using hx.1
              have hH2 := hW_nno ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hi_lt hj_lt
                (Fin.le_def.mpr hij) hH
              simpa only [Equiv.coe_fn_mk, SimpleGraph.mem_neighborSet, H, SimpleGraph.comap_adj,
                σ.apply_symm_apply] using hH2
            · -- IsNNO G Uset βU (from nestedness on Uset + non-decreasing degrees on [s, n)!)
              intro i j hij x hx
              have hi_lt : s + i.val < n := by have := i.isLt; omega
              have hj_lt : s + j.val < n := by have := j.isLt; omega
              refine ⟨?_, hx.2⟩
              let ui : Fin n := σ ⟨s + i.val, hi_lt⟩
              let uj : Fin n := σ ⟨s + j.val, hj_lt⟩
              have hui : ui ∈ Uset := by simp [Uset, ui]
              have huj : uj ∈ Uset := by simp [Uset, uj]
              rcases hnested_UW.2.2.1 hui huj with hsub | hsub
              · exact hsub hx.1
              · by_contra hnxj
                have hssub : G.neighborFinset uj ⊂ G.neighborFinset ui := by
                  rw [Finset.ssubset_iff_of_subset (fun z hz => by
                    rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact hsub hz)]
                  exact ⟨x, (SimpleGraph.mem_neighborFinset G ui x).mpr hx.1,
                    by simpa [SimpleGraph.mem_neighborFinset] using hnxj⟩
                have hlt := Finset.card_lt_card hssub
                rw [SimpleGraph.card_neighborFinset_eq_degree,
                  SimpleGraph.card_neighborFinset_eq_degree] at hlt
                have hdle := hhi ⟨s + i.val, hi_lt⟩ ⟨s + j.val, hj_lt⟩
                  (by simp) (by simp)
                  (Fin.le_def.mpr (by simp only [add_le_add_iff_left, Fin.val_fin_le]; exact hij))
                dsimp only [ui, uj] at hlt
                omega
          · rw [hout₄ a (by rw [hlenC]; exact hac), hout₃ a haw, hdisk₂_out a haw]
      | some p =>
          -- Gap (i, w) -> emChain2K2 extracts induced 2K_2!
          rcases p with ⟨iF, wF⟩
          obtain ⟨i, w, hi1_lt, hiF, hwF, hw_ge, hiw, hni1w⟩ := hspG.2 iF wF hgap
          have hdisj6 :
              ([b 0, b 2, b 3, b 4, b 5, b 6] : List (Fin W)).Pairwise fun a b =>
                a.val + S ≤ b.val ∨ b.val + S ≤ a.val := by
            simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq, false_implies, forall_const, and_true]
            exact ⟨⟨Or.inl (hslot_lt 0 2 (by omega) (by omega)),
                Or.inl (hslot_lt 0 3 (by omega) (by omega)),
                Or.inl (hslot_lt 0 4 (by omega) (by omega)),
                Or.inl (hslot_lt 0 5 (by omega) (by omega)),
                Or.inl (hslot_lt 0 6 (by omega) (by omega))⟩,
              ⟨Or.inl (hslot_lt 2 3 (by omega) (by omega)),
                Or.inl (hslot_lt 2 4 (by omega) (by omega)),
                Or.inl (hslot_lt 2 5 (by omega) (by omega)),
                Or.inl (hslot_lt 2 6 (by omega) (by omega))⟩,
              ⟨Or.inl (hslot_lt 3 4 (by omega) (by omega)),
                Or.inl (hslot_lt 3 5 (by omega) (by omega)),
                Or.inl (hslot_lt 3 6 (by omega) (by omega))⟩,
              ⟨Or.inl (hslot_lt 4 5 (by omega) (by omega)),
                Or.inl (hslot_lt 4 6 (by omega) (by omega))⟩,
              Or.inl (hslot_lt 5 6 (by omega) (by omega))⟩
          obtain ⟨cert, cfg₄, io₄, hrun₄, hio₄, hval, hout₄⟩ :=
            emChain2K2_run hB (by omega) G σ (by omega) hbipH hlo hi1_lt hw_ge hiw hni1w hnmW
              hdisj6 hwf₃ hord₃ hrepH₃
          have hiF_eq : (⟨i.val, by omega⟩ : Fin W) = iF := Fin.ext hiF
          have hwF_eq : (⟨w.val, by omega⟩ : Fin W) = wF := Fin.ext hwF
          have hrun₄' : (emChain2K2 (W := W) (M := M) (B := B) (by omega)).Run
              ((b 0, b 2, b 3), (iF, wF), (b 4, b 5, b 6)) cfg₃ cert cfg₄ io₄ := by
            rwa [hiF_eq, hwF_eq] at hrun₄
          have hnb1 := (numBlocks_le_scanIO B (n + 1)).trans (hscan_le_sort (n + 1) (by omega))
          have hsc_tot := hscan_le_sort (n + 2 * G.edgeFinset.card + 1) le_rfl
          refine ⟨cert, σ, cfg₄, numBlocks B (n + 1) + (io₂ + (io₃ + io₄)), ?_, by omega,
            ?_, fun a _ haw => ?_⟩
          · refine hpre ?_
            dsimp only [emCertifyChainDisp]
            rw [← Nat.zero_add (io₃ + io₄)]
            refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
            simp only [hres]
            apply EMProg.run_cond_inr
            apply EMProg.run_cond_inr
            refine EMProg.run_comp hwf₂ hrun₃ ?_
            dsimp only [emBipChainAfterGap]
            rw [← Nat.zero_add io₄]
            refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
            simp only [hgap]
            apply EMProg.run_cond_inr
            rw [← Nat.zero_add io₄]
            exact EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) hrun₄'
          · cases cert with
            | yes _ => exact False.elim hval
            | no2K2 _ _ _ _ => exact ⟨hval, hval.not_isBipartiteChainGraph.2⟩
            | noC3 _ _ _ => exact ⟨hval, hval.not_isBipartiteChainGraph.2⟩
            | noC5 _ _ _ _ _ => exact ⟨hval, hval.not_isBipartiteChainGraph.2⟩
          · rw [hout₄ a
                (by have h := hslot_in 4 (by omega) a haw
                    rcases h with h | h <;> [left; right] <;> omega)
                (by have h := hslot_in 5 (by omega) a haw
                    rcases h with h | h <;> [left; right] <;> omega),
              hout₃ a haw, hdisk₂_out a haw]

/-- **Corollary 1 (`cor:cycle2`, Section 3.4 of `arXiv:2210.13057`) — Deterministic Strengthening**:
Whenever a graph `G` contains an induced `C_3`, `C_5`, or `2K_2`, `emCertifyChain` deterministically
returns an explicit induced `C_3`, `C_5`, or `2K_2` in `≤ 120 * sortIO M B (n + 2m + 1)` I/Os
(holding unconditionally for arbitrary graphs, without requiring connectedness or a spanning tree).
-/
theorem cor_cycle2 {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hforb : Nonempty (SimpleGraph.cycleGraph 3 ↪g G) ∨
      Nonempty (SimpleGraph.cycleGraph 5 ↪g G) ∨
      Nonempty (SimpleGraph.twoK2Graph ↪g G))
    (hnmW : 4 * n + 4 * G.edgeFinset.card + 2 < W)
    {ptrBase edgeBase certBase workBase : Fin W}
    (hworkW : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) < W)
    (hdisj_wp : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ ptrBase.val ∨
      ptrBase.val + numBlocks B (n + 1) ≤ workBase.val)
    (hdisj_we : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ edgeBase.val ∨
      edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ workBase.val)
    (hdisj_wc : workBase.val + 9 * numBlocks B (4 * n + 4 * G.edgeFinset.card + 1) ≤ certBase.val ∨
      certBase.val + numBlocks B n ≤ workBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val) :
    ∃ (cert : ChainCert W) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emCertifyChain (W := W) (M := M) (B := B) hF).Run
        (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩,
          certBase, workBase) cfg cert cfg' io ∧
      io ≤ 120 * sortIO M B (n + 2 * G.edgeFinset.card + 1) ∧
      cert.IsValidNoCert G := by
  obtain ⟨cert, _, cfg', io, hrun, hio, hspec, _⟩ :=
    lem_chain hB hF G hnmW hworkW hdisj_wp hdisj_we hdisj_wc hwf hrep
  have hnotCh : ¬ IsBipartiteChainGraph G := by
    intro hch
    have ⟨h2K2, hC3C5⟩ := isBipartiteChainGraph_iff_forbidden.mp hch
    rcases hforb with h3 | h5 | h2
    · exact hC3C5.1 h3
    · exact hC3C5.2 h5
    · obtain ⟨f⟩ := h2; exact h2K2.false f
  refine ⟨cert, cfg', io, hrun, hio, ?_⟩
  cases cert with
  | yes _ => exact absurd hspec.1 hnotCh
  | no2K2 _ _ _ _ => exact hspec.1
  | noC3 _ _ _ => exact hspec.1
  | noC5 _ _ _ _ _ => exact hspec.1

end Papers.arxiv_2210_13057
