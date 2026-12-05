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

public import Papers.arxiv_2210_13057.SplitCertIndep

/-!
# Section 3.1: Certifying Split Graphs in `O(sort(n + m))` I/Os (`lem:split`)

This module assembles the complete first-order external-memory certifying algorithm for split
graphs (`emCertifySplit`) and proves **Lemma 1** (`lem_split`, Section 3.1 of `arXiv:2210.13057`):
given an undirected graph `G` on `Fin n` in `AdjRowRep`, `emCertifySplit` executes in
`O(sort(n + m))` I/Os (`≤ 110 * sortIO M B (n + 2 * m + 1)`) and either:
- certifies `G.IsSplit` by returning `SplitCert.yes ⟨G.cliqueNum, _⟩` and writing the `n`-element
  split-partition YES-certificate `(σ r, [n - ω(G) ≤ r])` to `certBase` in `O(scan(n))` I/Os
  (while leaving the degree-ordered relabeled graph `G.comap σ` ready on disk for downstream
  threshold-graph certification), or
- certifies `¬ G.IsSplit` by returning a constant-size induced forbidden subgraph (`C_4`, `C_5`, or
  `2K_2`) in `G`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Slot indexing and YES-certificate emission -/

/-- Slot address `workBase + idx * numBlocks B (4 * n + 2 * twoM + 1)` inside the 9-slot scratch
arena of `emCertifySplit`. -/
@[expose]
def splitSlot {W : ℕ} [NeZero W] (B : ℕ) (n twoM workBase : Fin W) (idx : ℕ) : Fin W :=
  finOfNat W (workBase.val + idx * numBlocks B (4 * n.val + 2 * twoM.val + 1))

theorem splitSlot_eq {W : ℕ} [NeZero W] (B : ℕ) (n twoM workBase : Fin W) (idx : ℕ) :
    splitSlot B n twoM workBase idx =
      finOfNat W (workBase.val + idx * numBlocks B (4 * n.val + 2 * twoM.val + 1)) := rfl

/-- Scan-map step converting `ordArray` (`(deg(σ r), σ r, 0, 0)`) into `splitCertArray W n σ k`
(`(σ r, [n - k ≤ r], 0, 0)`). State: `(idx, lim)`. -/
@[expose]
def splitCertMapStep {W : ℕ} [NeZero W] :
    (Fin W × Fin W) → EMElem W → (Fin W × Fin W) × Option (EMElem W)
  | (idx, lim), e =>
      ((finOfNat W (idx.val + 1), lim),
        some (mkElem W e.f1.val (if lim.val ≤ idx.val then 1 else 0) 0 0))

theorem stepBlock_splitCertMap {W n : ℕ} [NeZero W] (hnW : n < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
    (k : ℕ) (hk : k ≤ n) :
    (stepBlock (splitCertMapStep (W := W)) (⟨0, NeZero.pos W⟩, ⟨n - k, by omega⟩)
      ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0)).2 =
      splitCertArray W n σ k := by
  have hgen : ∀ (l : List (Fin n)) (start : ℕ) (hlen : start + l.length ≤ n),
      (∀ (j : ℕ) (hj : j < l.length), (l[j]'hj).val = start + j) →
      (stepBlock (splitCertMapStep (W := W)) (⟨start, by omega⟩, ⟨n - k, by omega⟩)
        (l.map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0)).2 =
        l.map fun r => mkElem W (σ r).val (if n - k ≤ r.val then 1 else 0) 0 0 := by
    intro l
    induction l with
    | nil => intro _ _ _; simp [stepBlock_nil]
    | cons a tl ih =>
        intro start hlen hidx
        have ha_val : a.val = start := by
          have := hidx 0 (by simp); simpa using this
        have hfn : finOfNat W (start + 1) = ⟨start + 1, by omega⟩ := by
          ext; exact finOfNat_val (by omega)
        have htail := ih (start + 1) (by simp at hlen; omega) (fun j hj => by
          have := hidx (j + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at this; omega)
        rw [List.map_cons, stepBlock_cons]
        dsimp only [splitCertMapStep]
        rw [hfn, htail]
        simp only [List.map_cons, mkElem_eq_mk,
          finOfNat_val (by omega : (σ a).val < W), ha_val]
  exact hgen (List.finRange n) 0 (by simp) (fun j hj => by simp)

/-! ### Complete first-order EM split-graph certifying program (`emCertifySplit`) -/

private def emSplitAfterIndep {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B
      (((Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) × Fin W) × Option (Fin W × Fin W))
      (SplitCert W) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let sl (inp : In) (idx : ℕ) : Fin W :=
    let (_, _, n, twoM, _, wb) := inp
    splitSlot B n twoM wb idx
  let dec := emDecodeSplitCert (W := W) (M := M) (B := B) (by omega)
  let branchNonIndep : EMProg W M B ((In × Fin W) × (Fin W × Fin W)) (SplitCert W) :=
    (EMProg.pure fun ((inp, k), (i, j)) =>
        let (_, _, n, _, _, _) := inp
        (sl inp 0, (sl inp 2, sl inp 3, n, k, i, j,
          sl inp 4, sl inp 5, sl inp 6, sl inp 7, sl inp 8))).comp
      (((emSplitNoCertNonIndep (W := W) (M := M) (B := B) (by omega)).first (Fin W)).comp dec)
  let mapCert := emScanMap (W := W) (M := M) (B := B) (by omega) (splitCertMapStep (W := W))
  let branchYes : EMProg W M B (In × Fin W) (SplitCert W) :=
    (EMProg.pure fun (inp, k) =>
        let (_, _, n, _, cB, _) := inp
        (k, (sl inp 0, finOfNat W (numBlocks B n.val), cB,
          ((⟨0, NeZero.pos W⟩ : Fin W), finOfNat W (n.val - k.val))))).comp
      ((mapCert.first (Fin W)).comp (EMProg.pure fun (k, _) => SplitCert.yes k))
  (EMProg.pure fun (ik, opt) =>
      match opt with
      | some p => Sum.inl (ik, p)
      | none => Sum.inr ik).comp (EMProg.cond branchNonIndep branchYes)

private def emSplitAfterClq {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B
      (((Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) × Fin W) × Option (Fin W × Fin W))
      (SplitCert W) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let sl (inp : In) (idx : ℕ) : Fin W :=
    let (_, _, n, twoM, _, wb) := inp
    splitSlot B n twoM wb idx
  let dec := emDecodeSplitCert (W := W) (M := M) (B := B) (by omega)
  let branchNonClq : EMProg W M B ((In × Fin W) × (Fin W × Fin W)) (SplitCert W) :=
    (EMProg.pure fun ((inp, _), (i, j)) =>
        (sl inp 0, (sl inp 2, sl inp 3, i, j, sl inp 4, sl inp 5))).comp
      (((emSplitNoCertNonClique (W := W) (M := M) (B := B) (by omega)).first (Fin W)).comp dec)
  let fldIndep := emScanFold (W := W) (M := M) (B := B) (by omega) (bottomIndepStep (W := W))
  let s8 : EMProg W M B (In × Fin W) ((In × Fin W) × Option (Fin W × Fin W)) :=
    (EMProg.pure fun (inp, k) =>
        let (_, _, n, twoM, _, _) := inp
        ((inp, k), (sl inp 1, finOfNat W (numBlocks B twoM.val),
          (finOfNat W (n.val - k.val), (none : Option (Fin W × Fin W)))))).comp
      ((fldIndep.first (In × Fin W)).comp (EMProg.pure fun (ik, (_, opt)) => (ik, opt)))
  (EMProg.pure fun (ik, opt) =>
      match opt with
      | some p => Sum.inl (ik, p)
      | none => Sum.inr ik).comp
    (EMProg.cond branchNonClq (s8.comp (emSplitAfterIndep (W := W) (M := M) (B := B) hF)))

/-- Complete first-order EM program certifying whether a graph `G` given in `AdjRowRep` at
`(ptrBase, edgeBase)` is a split graph (`lem:split`).
Input: `(ptrBase, edgeBase, n, twoM, certBase, workBase)`.
Output: `SplitCert W` (`yes k` with `splitCertArray` written at `certBase`, or `noC4`/`noC5`/
`no2K2` on original vertex IDs). -/
def emCertifySplit {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) (SplitCert W) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let sl (inp : In) (idx : ℕ) : Fin W :=
    let (_, _, n, twoM, _, wb) := inp
    splitSlot B n twoM wb idx
  -- Step 1: non-decreasing degree ordering -> b0 := ordArray, b7 := rankArray
  let s1 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (pB, _, n, _, _, _) := inp
        (inp, (pB, n, sl inp 4, sl inp 0, sl inp 5, sl inp 6, sl inp 7))).comp
      (((emDegOrder (W := W) (M := M) (B := B) hF true).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  -- Step 2: materialize dirEdgeArray W G -> b4
  let s2 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (pB, eB, n, twoM, _, _) := inp
        (inp, (pB, finOfNat W (numBlocks B (n.val + 1)),
          eB, finOfNat W (numBlocks B twoM.val), sl inp 4,
          (false, (⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W))))).comp
      (((emTwoStream (W := W) (M := M) (B := B) (by omega) (matDirStep (W := W))).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  -- Step 3: relabel dirEdgeArray W G -> b1 := dirEdgeArray W (G.comap σ)
  let s3 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (_, _, n, twoM, _, _) := inp
        (inp, (sl inp 4, sl inp 7, n, twoM, sl inp 5, sl inp 6, sl inp 8, sl inp 1))).comp
      (((emRelabelDirEdges (W := W) (M := M) (B := B) hF).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  -- Step 4: build AdjRowRep (G.comap σ) -> (b2, b3)
  let s4 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (_, _, n, twoM, _, _) := inp
        (inp, (sl inp 1, n, twoM, sl inp 4, sl inp 2, sl inp 3))).comp
      (((emBuildAdjFromDir (W := W) (M := M) (B := B) (by omega)).first In).comp
        (EMProg.pure fun (inp, _) => inp))
  -- Step 5: verify PEO on relabeled directed edges at b1
  let s5 : EMProg W M B In (In × Option (Fin W × Fin W × Fin W)) :=
    (EMProg.pure fun inp =>
        let (_, _, _, twoM, _, _) := inp
        (inp, (sl inp 1, twoM, sl inp 4, sl inp 5, sl inp 6))).comp
      ((emVerifyPEORelabeled (W := W) (M := M) (B := B) hF).first In)
  -- Branch A: non-PEO triple (i, j, k) -> extract C4/C5/2K2 in H and decode via b0
  let dec := emDecodeSplitCert (W := W) (M := M) (B := B) (by omega)
  let branchNonPEO : EMProg W M B (In × (Fin W × Fin W × Fin W)) (SplitCert W) :=
    (EMProg.pure fun (inp, (i, j, k)) =>
        (sl inp 0, (sl inp 2, sl inp 3, i, j, k,
          sl inp 4, sl inp 5, sl inp 6, sl inp 7, sl inp 8))).comp
      (((emSplitNoCertNonPEO (W := W) (M := M) (B := B) (by omega)).first (Fin W)).comp dec)
  -- Step 6: compute k = ω(H) = ω(G) via emMaxClique (b1 -> b5, scratch b4)
  let s6 : EMProg W M B In (In × Fin W) :=
    (EMProg.pure fun inp =>
        let (_, _, n, twoM, _, _) := inp
        (inp, (sl inp 1, n, twoM, sl inp 4, sl inp 5))).comp
      ((emMaxClique (W := W) (M := M) (B := B) hF).first In)
  -- Step 7: top-k clique check (generate K at b4, two-stream with b1, out b5, 0 writes)
  let gen := emGenerate (W := W) (M := M) (B := B) (by omega) (rangeGenStep (W := W))
  let tsClq := emTwoStream (W := W) (M := M) (B := B) (by omega) (topCliqueStep (W := W))
  let s7 : EMProg W M B (In × Fin W) ((In × Fin W) × Option (Fin W × Fin W)) :=
    ((EMProg.pure fun (inp, k) =>
        let (_, _, n, _, _, _) := inp
        ((inp, k), (sl inp 4, k, finOfNat W (n.val - k.val)))).comp
      ((gen.first (In × Fin W)).comp (EMProg.pure fun (ik, _) => ik))).comp
    ((EMProg.pure fun (inp, k) =>
        let (_, _, n, twoM, _, _) := inp
        ((inp, k), (sl inp 4, finOfNat W (numBlocks B k.val),
          sl inp 1, finOfNat W (numBlocks B twoM.val), sl inp 5,
          (n, finOfNat W (n.val - k.val + 1), (none : Option (Fin W × Fin W)))))).comp
      ((tsClq.first (In × Fin W)).comp (EMProg.pure fun (ik, ((_, _, opt), _)) => (ik, opt))))
  -- Assemble decision tree
  let afterPEO : EMProg W M B (In × Option (Fin W × Fin W × Fin W)) (SplitCert W) :=
    (EMProg.pure fun (inp, opt) =>
        match opt with
        | some t => Sum.inl (inp, t)
        | none => Sum.inr inp).comp
      (EMProg.cond branchNonPEO
        (s6.comp (s7.comp (emSplitAfterClq (W := W) (M := M) (B := B) hF))))
  s1.comp (s2.comp (s3.comp (s4.comp (s5.comp afterPEO))))

/-! ### Lemma 1 (`lem:split`): Certifying split graphs in `O(sort(n + m))` I/Os -/

/-- **Lemma 1** (`lem:split`, Section 3.1 of `arXiv:2210.13057`):
A graph `G` on `Fin n` in `AdjRowRep` is certified as a split graph (with YES-certificate
`(K, I)` written to `certBase` in `O(scan(n))` I/Os) or non-split graph (with an explicit
induced `C_4`, `C_5`, or `2K_2`) in `O(sort(n + m))` I/Os (`≤ 110 * sortIO M B (n + 2m + 1)`).
On a YES instance, the degree-ordered relabeled graph `G.comap σ` remains materialized in slots
`0..3` of `workBase` for downstream use by `emCertifyThreshold`. -/
theorem lem_split {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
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
    ∃ (cert : SplitCert W) (σ : Fin n ≃ Fin n) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emCertifySplit (W := W) (M := M) (B := B) hF).Run
        (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩,
          certBase, workBase) cfg cert cfg' io ∧
      io ≤ 110 * sortIO M B (n + 2 * G.edgeFinset.card + 1) ∧
      IsNonDecreasingDeg G σ ∧
      (match cert with
        | .yes k =>
            G.IsSplit ∧ k.val = G.cliqueNum ∧
            G.IsClique {v : Fin n | n - G.cliqueNum ≤ (σ.symm v).val} ∧
            G.IsIndepSet {v : Fin n | (σ.symm v).val < n - G.cliqueNum} ∧
            DiskSlice cfg'.disk B certBase.val (splitCertArray W n σ G.cliqueNum) ∧
            DiskSlice cfg'.disk B (workBase.val + 0 * S)
              ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) ∧
            DiskSlice cfg'.disk B (workBase.val + 1 * S) (dirEdgeArray W (G.comap σ)) ∧
            AdjRowRep W B (G.comap σ) cfg'.disk (workBase.val + 2 * S) (workBase.val + 3 * S)
        | _ => cert.IsValidNoCert G ∧ ¬ G.IsSplit) ∧
      (∀ a,
        (a < certBase.val ∨ certBase.val + numBlocks B n ≤ a) →
        (a < workBase.val ∨ workBase.val + 9 * S ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  set S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let inp0 : In :=
    (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, certBase, workBase)
  let b : ℕ → Fin W := fun idx => splitSlot B ⟨n, by omega⟩ ⟨2 * G.edgeFinset.card, by omega⟩
    workBase idx
  have hb_val : ∀ idx < 9, (b idx).val = workBase.val + idx * S := fun idx hidx => by
    have h4 : 4 * n + 2 * (2 * G.edgeFinset.card) + 1 = 4 * n + 4 * G.edgeFinset.card + 1 := by
      omega
    simp only [b, splitSlot, h4]
    exact finOfNat_val (by
      change workBase.val + idx * S < W
      have hmul : idx * S ≤ 8 * S := Nat.mul_le_mul_right S (by omega)
      omega)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_4m : numBlocks B (4 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_nm : numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_2mn : numBlocks B (2 * G.edgeFinset.card + n) ≤ S := numBlocks_mono (by omega)
  have hS_3n2m : numBlocks B (3 * n + 2 * G.edgeFinset.card + 1) ≤ S := numBlocks_mono (by omega)
  have hslot_lt : ∀ i j, i < j → j < 9 → (b i).val + S ≤ (b j).val := fun i j hij hj => by
    rw [hb_val i (by omega), hb_val j hj]
    have h1 : (i + 1) * S ≤ j * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hslot_ne : ∀ i j, i < 9 → j < 9 → i ≠ j →
      (b i).val + S ≤ (b j).val ∨ (b j).val + S ≤ (b i).val := fun i j hi hj hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (hslot_lt i j hlt hj)
    · exact Or.inr (hslot_lt j i hgt hi)
  have hslot_in : ∀ idx < 9, ∀ a, a < workBase.val ∨ workBase.val + 9 * S ≤ a →
      a < (b idx).val ∨ (b idx).val + S ≤ a := fun idx hi a ha => by
    rw [hb_val idx hi]
    have h1 : (idx + 1) * S ≤ 9 * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rcases ha with h | h <;> [left; right] <;> omega
  have hslot_pe : ∀ idx < 9,
      ((b idx).val + S ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ (b idx).val) ∧
      ((b idx).val + S ≤ edgeBase.val ∨
        edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ (b idx).val) := fun idx hi => by
    rw [hb_val idx hi]
    have h1 : (idx + 1) * S ≤ 9 * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact ⟨by rcases hdisj_wp with h | h <;> [left; right] <;> omega,
      by rcases hdisj_we with h | h <;> [left; right] <;> omega⟩
  have hslot_c : ∀ idx < 9,
      (b idx).val + S ≤ certBase.val ∨ certBase.val + numBlocks B n ≤ (b idx).val :=
    fun idx hi => by
    rw [hb_val idx hi]
    have h1 : (idx + 1) * S ≤ 9 * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rcases hdisj_wc with h | h <;> [left; right] <;> omega
  have hfn_nb : ∀ len (hle : len ≤ 4 * n + 4 * G.edgeFinset.card + 1),
      finOfNat W (numBlocks B len) =
        ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  have hsort1 : 1 ≤ sortIO M B (n + 2 * G.edgeFinset.card + 1) := one_le_sortIO M B _
  have hscan_le_sort : ∀ len ≤ n + 2 * G.edgeFinset.card + 1,
      scanIO B len ≤ sortIO M B (n + 2 * G.edgeFinset.card + 1) := fun len hle =>
    (scanIO_mono hle).trans (scanIO_le_sortIO M B _)
  have hnb_le_sort : ∀ len ≤ n + 2 * G.edgeFinset.card + 1,
      numBlocks B len ≤ sortIO M B (n + 2 * G.edgeFinset.card + 1) := fun len hle =>
    (numBlocks_le_scanIO B len).trans (hscan_le_sort len hle)
  -- Step 1: emDegOrder (asc := true)
  obtain ⟨σ, cfg₁, io₁, hrun₁, hio₁, hdeg_σ, hord₁, hrank₁, hout₁⟩ :=
    emDegOrder_run hB hF true G (by omega) (by omega)
      (ptrBase := ptrBase) (bufDeg := b 4) (bufOrd := b 0)
      (bufTmp := b 5) (bufScr := b 6) (bufRank := b 7)
      (by have := (hslot_pe 4 (by omega)).1; rcases this with h | h <;> [left; right] <;> omega)
      (by have := hslot_lt 0 4 (by omega) (by omega); left; omega)
      (by have := hslot_lt 4 6 (by omega) (by omega); right; omega)
      (by have := hslot_lt 0 6 (by omega) (by omega); left; omega)
      (by have := hslot_lt 0 5 (by omega) (by omega); right; omega)
      (by have := hslot_lt 5 7 (by omega) (by omega); right; omega)
      (by have := hslot_lt 5 6 (by omega) (by omega); right; omega)
      (by have := hslot_lt 6 7 (by omega) (by omega); right; omega)
      (by have := hslot_lt 0 7 (by omega) (by omega); right; omega)
      hwf hrep.1
  simp only [↓reduceIte] at hdeg_σ
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ : AdjRowRep W B G cfg₁.disk ptrBase.val edgeBase.val := by
    have hfr : ∀ a, (∀ idx ∈ ([4, 0, 5, 6, 7] : List ℕ), a < (b idx).val ∨ (b idx).val + S ≤ a) →
        cfg₁.disk a = cfg.disk a := fun a ha =>
      hout₁ a
        (by have h := ha 4 (by simp); rcases h with h | h <;> [left; right] <;> omega)
        (by have h := ha 0 (by simp); rcases h with h | h <;> [left; right] <;> omega)
        (by have h := ha 5 (by simp); rcases h with h | h <;> [left; right] <;> omega)
        (by have h := ha 6 (by simp); rcases h with h | h <;> [left; right] <;> omega)
        (by have h := ha 7 (by simp); rcases h with h | h <;> [left; right] <;> omega)
    refine ⟨hrep.1.frame_unchanged fun r hr => hfr _ (fun idx hidx => ?_),
      hrep.2.frame_unchanged fun r hr => hfr _ (fun idx hidx => ?_)⟩
    · rw [ptrArray_length] at hr
      have hi : idx < 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx; omega
      have hp := (hslot_pe idx hi).1; rcases hp with h | h <;> [right; left] <;> omega
    · rw [edgeArray_length] at hr
      have hi : idx < 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx; omega
      have he := (hslot_pe idx hi).2; rcases he with h | h <;> [right; left] <;> omega
  -- Step 2: materialize dirEdgeArray W G -> b 4
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdirG₂, hout₂⟩ :=
    emMaterializeDirEdges_run hB (by omega) G (by omega) (outBase := b 4)
      (by have hp := (hslot_pe 4 (by omega)).1; rcases hp with h | h <;> [left; right] <;> omega)
      (by have he := (hslot_pe 4 (by omega)).2; rcases he with h | h <;> [left; right] <;> omega)
      hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  set ordArr := (List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0
  have hord₂ : DiskSlice cfg₂.disk B (b 0).val ordArr :=
    hord₁.frame_unchanged fun r hr => hout₂ _ (by
      have hlen : ordArr.length = n := by simp [ordArr]
      rw [hlen] at hr; have := hslot_lt 0 4 (by omega) (by omega); left; omega)
  have hrank₂ : DiskSlice cfg₂.disk B (b 7).val (rankArray W σ) :=
    hrank₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [rankArray_length] at hr; have := hslot_lt 4 7 (by omega) (by omega); right; omega)
  -- Step 3: relabel dirEdgeArray W G -> b 1 := dirEdgeArray W H
  set H := G.comap σ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G σ
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdirH₃, hout₃⟩ :=
    emRelabelDirEdges_run hB hF G σ (by omega)
      (dirBase := b 4) (rankBase := b 7) (buf1 := b 5)
      (buf2 := b 6) (bufScr := b 8) (outBase := b 1)
      (by dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  have hord₃ : DiskSlice cfg₃.disk B (b 0).val ordArr :=
    hord₂.frame_unchanged fun r hr => by
      have hlen : ordArr.length = n := by simp [ordArr]
      rw [hlen] at hr
      exact hout₃ _
        (by have := hslot_lt 0 5 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 6 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 8 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 1 (by omega) (by omega); left; omega)
  -- Step 4: build AdjRowRep H at (b 2, b 3)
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
  have hord₄ : DiskSlice cfg₄.disk B (b 0).val ordArr :=
    hord₃.frame_unchanged fun r hr => by
      have hlen : ordArr.length = n := by simp [ordArr]
      rw [hlen] at hr
      exact hout₄ _
        (by have := hslot_lt 0 4 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 2 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 3 (by omega) (by omega); left; omega)
  have hdirH₄ : DiskSlice cfg₄.disk B (b 1).val (dirEdgeArray W H) :=
    hdirH₃.frame_unchanged fun r hr => by
      rw [dirEdgeArray_length, hmH] at hr
      exact hout₄ _
        (by have := hslot_lt 1 4 (by omega) (by omega); left; omega)
        (by have := hslot_lt 1 2 (by omega) (by omega); left; omega)
        (by have := hslot_lt 1 3 (by omega) (by omega); left; omega)
  -- Step 5: verify PEO on b 1
  obtain ⟨optPEO, cfg₅, io₅, hrun₅, hio₅, hpeo_iff, hpeo_some, hout₅⟩ :=
    emVerifyPEORelabeled_run hB hF H (by omega) (by rw [hmH]; omega)
      (dirBase := b 1) (bufMsg := b 4) (bufSort := b 5) (bufScr := b 6)
      (by dsimp only; rw [hmH]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · have := hslot_lt 1 4 (by omega) (by omega); right; omega
          · have := hslot_lt 1 5 (by omega) (by omega); right; omega
          · have := hslot_lt 1 6 (by omega) (by omega); right; omega
          · have := hslot_lt 4 5 (by omega) (by omega); right; omega
          · have := hslot_lt 4 6 (by omega) (by omega); right; omega
          · have := hslot_lt 5 6 (by omega) (by omega); left; omega)
      hwf₄ hdirH₄
  have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
  have hframe5 : ∀ idx < 4, ∀ r, (b idx).val ≤ r ∧ r < (b idx).val + S →
      cfg₅.disk r = cfg₄.disk r := fun idx hi r hr =>
    hout₅ r
      (by have := hslot_lt idx 4 (by omega) (by omega); left; omega)
      (by have := hslot_lt idx 5 (by omega) (by omega); left; omega)
      (by have := hslot_lt idx 6 (by omega) (by omega); left; omega)
  have hord₅ : DiskSlice cfg₅.disk B (b 0).val ordArr :=
    hord₄.frame_unchanged fun r hr => hframe5 0 (by omega) ((b 0).val + r) (by
      have hlen : ordArr.length = n := by simp [ordArr]
      rw [hlen] at hr; omega)
  have hdirH₅ : DiskSlice cfg₅.disk B (b 1).val (dirEdgeArray W H) :=
    hdirH₄.frame_unchanged fun r hr => hframe5 1 (by omega) ((b 1).val + r) (by
      rw [dirEdgeArray_length, hmH] at hr; omega)
  have hrepH₅ : AdjRowRep W B H cfg₅.disk (b 2).val (b 3).val :=
    ⟨hrepH₄.1.frame_unchanged fun r hr => hframe5 2 (by omega) ((b 2).val + r) (by
        rw [ptrArray_length] at hr; omega),
      hrepH₄.2.frame_unchanged fun r hr => hframe5 3 (by omega) ((b 3).val + r) (by
        rw [edgeArray_length, hmH] at hr; omega)⟩
  -- Common disk-frame invariance for Steps 1..5 outside [workBase, workBase + 9 * S)
  have hdisk_pre5 : ∀ a, a < workBase.val ∨ workBase.val + 9 * S ≤ a →
      cfg₅.disk a = cfg.disk a := fun a ha => by
    have h4 := hslot_in 4 (by omega) a ha
    have h5 := hslot_in 5 (by omega) a ha
    have h6 := hslot_in 6 (by omega) a ha
    have h0 := hslot_in 0 (by omega) a ha
    have h1 := hslot_in 1 (by omega) a ha
    have h2 := hslot_in 2 (by omega) a ha
    have h3 := hslot_in 3 (by omega) a ha
    have h7 := hslot_in 7 (by omega) a ha
    have h8 := hslot_in 8 (by omega) a ha
    rw [hout₅ a (by rw [hmH]; rcases h4 with h | h <;> [left; right] <;> omega)
          (by rw [hmH]; rcases h5 with h | h <;> [left; right] <;> omega)
          (by rw [hmH]; rcases h6 with h | h <;> [left; right] <;> omega),
      hout₄ a (by rcases h4 with h | h <;> [left; right] <;> omega)
          (by rcases h2 with h | h <;> [left; right] <;> omega)
          (by rw [hmH]; rcases h3 with h | h <;> [left; right] <;> omega),
      hout₃ a (by rcases h5 with h | h <;> [left; right] <;> omega)
          (by rcases h6 with h | h <;> [left; right] <;> omega)
          (by rcases h8 with h | h <;> [left; right] <;> omega)
          (by rcases h1 with h | h <;> [left; right] <;> omega),
      hout₂ a (by rcases h4 with h | h <;> [left; right] <;> omega),
      hout₁ a (by rcases h4 with h | h <;> [left; right] <;> omega)
          (by rcases h0 with h | h <;> [left; right] <;> omega)
          (by rcases h5 with h | h <;> [left; right] <;> omega)
          (by rcases h6 with h | h <;> [left; right] <;> omega)
          (by rcases h7 with h | h <;> [left; right] <;> omega)]
  have hio_pre5 : io₁ + (io₂ + (io₃ + (io₄ + io₅))) ≤
      57 * sortIO M B (n + 2 * G.edgeFinset.card + 1) := by
    have h1 := sortIO_mono (M := M) (B := B) (show n + 1 ≤ n + 2 * G.edgeFinset.card + 1 by omega)
    have h2 := hscan_le_sort (n + 2 * G.edgeFinset.card + 1) le_rfl
    have h5 := sortIO_mono (M := M) (B := B)
      (show 2 * H.edgeFinset.card ≤ n + 2 * G.edgeFinset.card + 1 by omega)
    rw [hmH] at hio₄
    omega
  -- Helper: pairwise disjointness of [b 4, b 5, b 6, b 7, b 8] from (b 2, b 3) for NO extractors
  have hdisj_no :
      let S' := numBlocks B (3 * n + 2 * H.edgeFinset.card + 1)
      (∀ x ∈ ([b 4, b 5, b 6, b 7, b 8] : List (Fin W)),
        (x.val + S' ≤ (b 2).val ∨ (b 2).val + numBlocks B (n + 1) ≤ x.val) ∧
        (x.val + S' ≤ (b 3).val ∨ (b 3).val + numBlocks B (2 * H.edgeFinset.card) ≤ x.val)) ∧
      ([b 4, b 5, b 6, b 7, b 8] : List (Fin W)).Pairwise fun x y =>
        x.val + S' ≤ y.val ∨ y.val + S' ≤ x.val := by
    dsimp only; rw [hmH]
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨Or.inr (by have := hslot_lt 2 4 (by omega) (by omega); omega),
          Or.inr (by have := hslot_lt 3 4 (by omega) (by omega); omega)⟩
      · exact ⟨Or.inr (by have := hslot_lt 2 5 (by omega) (by omega); omega),
          Or.inr (by have := hslot_lt 3 5 (by omega) (by omega); omega)⟩
      · exact ⟨Or.inr (by have := hslot_lt 2 6 (by omega) (by omega); omega),
          Or.inr (by have := hslot_lt 3 6 (by omega) (by omega); omega)⟩
      · exact ⟨Or.inr (by have := hslot_lt 2 7 (by omega) (by omega); omega),
          Or.inr (by have := hslot_lt 3 7 (by omega) (by omega); omega)⟩
      · exact ⟨Or.inr (by have := hslot_lt 2 8 (by omega) (by omega); omega),
          Or.inr (by have := hslot_lt 3 8 (by omega) (by omega); omega)⟩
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
  -- Helper: non-decreasing degree on H = G.comap σ
  have hdeg_H : IsNonDecreasingDeg H (Equiv.refl (Fin n)) := by
    intro u v huv
    dsimp only [Equiv.refl_apply]
    have hdeg_eq : ∀ x : Fin n,
        (H.neighborFinset x).card = (G.neighborFinset (σ x)).card := fun x => by
      refine Finset.card_bij (fun y _ => σ y) (fun y hy => ?_) (fun _ _ _ _ h => σ.injective h)
        (fun z hz => ⟨σ.symm z, ?_, σ.apply_symm_apply z⟩)
      · simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj] at hy ⊢; exact hy
      · simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
          σ.apply_symm_apply] at hz ⊢; exact hz
    have h1 := hdeg_σ huv
    simp only [← SimpleGraph.card_neighborFinset_eq_degree] at h1 ⊢
    convert h1 using 1 <;> [exact hdeg_eq u; exact hdeg_eq v]
  -- Common prefix composition for Steps 1..5
  have hpre5 : ∀ {tail : EMProg W M B (In × Option (Fin W × Fin W × Fin W)) (SplitCert W)}
      {cert : SplitCert W} {cfgEnd : EMConfig W (M / B)} {ioTail : ℕ},
      tail.Run (inp0, optPEO) cfg₅ cert cfgEnd ioTail →
      (let sl (inp : In) (idx : ℕ) : Fin W :=
        let (_, _, n, twoM, _, wb) := inp; splitSlot B n twoM wb idx
       (((EMProg.pure fun inp =>
           let (pB, _, n, _, _, _) := inp
           (inp, (pB, n, sl inp 4, sl inp 0, sl inp 5, sl inp 6, sl inp 7))).comp
         (((emDegOrder (W := W) (M := M) (B := B) hF true).first In).comp
           (EMProg.pure fun (inp, _) => inp))).comp
       (((EMProg.pure fun inp =>
           let (pB, eB, n, twoM, _, _) := inp
           (inp, (pB, finOfNat W (numBlocks B (n.val + 1)),
             eB, finOfNat W (numBlocks B twoM.val), sl inp 4,
             (false, (⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W))))).comp
         (((emTwoStream (W := W) (M := M) (B := B) (by omega)
           (matDirStep (W := W))).first In).comp
           (EMProg.pure fun (inp, _) => inp))).comp
       (((EMProg.pure fun inp =>
           let (_, _, n, twoM, _, _) := inp
           (inp, (sl inp 4, sl inp 7, n, twoM, sl inp 5, sl inp 6, sl inp 8, sl inp 1))).comp
         (((emRelabelDirEdges (W := W) (M := M) (B := B) hF).first In).comp
           (EMProg.pure fun (inp, _) => inp))).comp
       (((EMProg.pure fun inp =>
           let (_, _, n, twoM, _, _) := inp
           (inp, (sl inp 1, n, twoM, sl inp 4, sl inp 2, sl inp 3))).comp
         (((emBuildAdjFromDir (W := W) (M := M) (B := B) (by omega)).first In).comp
           (EMProg.pure fun (inp, _) => inp))).comp
       (((EMProg.pure fun inp =>
           let (_, _, _, twoM, _, _) := inp
           (inp, (sl inp 1, twoM, sl inp 4, sl inp 5, sl inp 6))).comp
         ((emVerifyPEORelabeled (W := W) (M := M) (B := B) hF).first In)).comp tail)))))).Run
        inp0 cfg cert cfgEnd (io₁ + (io₂ + (io₃ + (io₄ + (io₅ + ioTail))))) := by
    intro tail cert cfgEnd ioTail htail
    have h2m_eq : (⟨2 * H.edgeFinset.card, by rw [hmH]; omega⟩ : Fin W) =
        ⟨2 * G.edgeFinset.card, by omega⟩ := Fin.ext (by dsimp only; rw [hmH])
    have hrun₄' : (emBuildAdjFromDir (W := W) (M := M) (B := B) (by omega)).Run
        (b 1, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, b 4, b 2, b 3)
        cfg₃ () cfg₄ io₄ := by rwa [h2m_eq] at hrun₄
    have hrun₅' : (emVerifyPEORelabeled (W := W) (M := M) (B := B) hF).Run
        (b 1, ⟨2 * G.edgeFinset.card, by omega⟩, b 4, b 5, b 6) cfg₄ optPEO cfg₅ io₅ := by
      rwa [h2m_eq] at hrun₅
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := inp0) ?_ ?_
    · rw [← Nat.zero_add io₁]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf (EMProg.run_first _ hrun₁) (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := inp0) ?_ ?_
      · rw [← Nat.zero_add io₂]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp0, hfn_nb (n + 1) (by omega), hfn_nb (2 * G.edgeFinset.card) (by omega)]
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂) (EMProg.run_pure _ _ cfg₂)
      · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := inp0) ?_ ?_
        · rw [← Nat.zero_add io₃]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          simpa only [Nat.add_zero] using
            EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃) (EMProg.run_pure _ _ cfg₃)
        · refine EMProg.run_comp hwf₃ (cfg₁ := cfg₄) (c := inp0) ?_ ?_
          · rw [← Nat.zero_add io₄]
            refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
            simpa only [Nat.add_zero] using
              EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄') (EMProg.run_pure _ _ cfg₄)
          · refine EMProg.run_comp hwf₄ (cfg₁ := cfg₅) (c := (inp0, optPEO)) ?_ htail
            rw [← Nat.zero_add io₅]
            refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
            exact EMProg.run_first _ hrun₅'
  -- Dispatch on optPEO
  cases hoptPEO : optPEO with
  | some t =>
      rcases t with ⟨iF, jF, kF⟩
      obtain ⟨i, j, k, hiF, hjF, hkF, hij, hjk, h_ij, h_ik, hn_jk⟩ := hpeo_some iF jF kF hoptPEO
      obtain ⟨certH, cfg₆, io₆, hrun₆, hio₆, hvalH, hout₆⟩ :=
        emSplitNoCertNonPEO_run hB (by omega) H hdeg_H (by rw [hmH]; omega)
          i j k hij hjk h_ij h_ik hn_jk hdisj_no hwf₅ hrepH₅
      have hwf₆ : cfg₆.WellFormed B := hrun₆.wellFormed hwf₅
      have hord₆ : DiskSlice cfg₆.disk B (b 0).val ordArr :=
        hord₅.frame_unchanged fun r hr => hout₆ ((b 0).val + r) (fun x hx => by
          have hlen : ordArr.length = n := by simp [ordArr]
          rw [hlen] at hr; rw [hmH]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · have := hslot_lt 0 4 (by omega) (by omega); left; omega
          · have := hslot_lt 0 5 (by omega) (by omega); left; omega
          · have := hslot_lt 0 6 (by omega) (by omega); left; omega
          · have := hslot_lt 0 7 (by omega) (by omega); left; omega
          · have := hslot_lt 0 8 (by omega) (by omega); left; omega)
      obtain ⟨certG, cfg₇, io₇, hrun₇, hio₇, hvalG, hdisk₇⟩ :=
        emDecodeSplitCert_no_run hB (by omega) G σ (by omega) hvalH hwf₆ hord₆
      have hnot_sp : ¬ G.IsSplit := hvalG.not_isSplit.2
      have hrun₆' : (emSplitNoCertNonPEO (W := W) (M := M) (B := B) (by omega)).Run
          (b 2, b 3, iF, jF, kF, b 4, b 5, b 6, b 7, b 8) cfg₅ certH cfg₆ io₆ := by
        have h1 : (⟨i.val, by omega⟩ : Fin W) = iF := Fin.ext hiF
        have h2 : (⟨j.val, by omega⟩ : Fin W) = jF := Fin.ext hjF
        have h3 : (⟨k.val, by omega⟩ : Fin W) = kF := Fin.ext hkF
        rwa [h1, h2, h3] at hrun₆
      refine ⟨certG, σ, cfg₇, io₁ + (io₂ + (io₃ + (io₄ + (io₅ + (io₆ + io₇))))),
        ?_, ?_, hdeg_σ, ?_, fun a _ haw => ?_⟩
      · dsimp only [emCertifySplit]
        refine hpre5 ?_
        rw [← Nat.zero_add (io₆ + io₇)]
        refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
        simp only [hoptPEO]
        apply EMProg.run_cond_inl
        rw [← Nat.zero_add (io₆ + io₇)]
        refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
        exact EMProg.run_comp hwf₅ (EMProg.run_first _ hrun₆') hrun₇
      · have := hscan_le_sort n (by omega); omega
      · cases certG with
        | yes _ => exact False.elim hvalG
        | noC4 _ _ _ _ => exact ⟨hvalG, hnot_sp⟩
        | noC5 _ _ _ _ _ => exact ⟨hvalG, hnot_sp⟩
        | no2K2 _ _ _ _ => exact ⟨hvalG, hnot_sp⟩
      · rw [hdisk₇, hout₆ a (fun x hx => by
            rw [hmH]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · have h := hslot_in 4 (by omega) a haw; rcases h with h | h <;> [left; right] <;> omega
            · have h := hslot_in 5 (by omega) a haw; rcases h with h | h <;> [left; right] <;> omega
            · have h := hslot_in 6 (by omega) a haw; rcases h with h | h <;> [left; right] <;> omega
            · have h := hslot_in 7 (by omega) a haw; rcases h with h | h <;> [left; right] <;> omega
            · have h := hslot_in 8 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega),
          hdisk_pre5 a haw]
  | none =>
      have hpeoH : H.IsPerfectElimination (Equiv.refl (Fin n)) := hpeo_iff.mp hoptPEO
      have hpeoG : G.IsPerfectElimination σ := by
        rw [SimpleGraph.isPerfectElimination_iff] at hpeoH ⊢
        intro a b c hab hac hbc h1 h2
        exact hpeoH hab hac hbc h1 h2
      -- Step 6: compute k = ω(G) = ω(H) via emMaxClique (b 1 -> b 5, scratch b 4)
      set k := G.cliqueNum
      have hkH : H.cliqueNum = k := comap_cliqueNum_eq G σ
      have hk_le : k ≤ n := cliqueNum_le_n G
      obtain ⟨cfg₆, io₆, hrun₆, hio₆, _, hout₆⟩ :=
        prop_maximumclique hB hF G σ hpeoG (by omega) (by omega)
          (inBase := b 1) (scrBase := b 4) (outBase := b 5) (List.Perm.refl _)
          (by have := hslot_lt 1 5 (by omega) (by omega); right; omega)
          (by have := hslot_lt 1 4 (by omega) (by omega); right; omega)
          (by have := hslot_lt 4 5 (by omega) (by omega); right; omega)
          hwf₅ hdirH₅
      have hwf₆ : cfg₆.WellFormed B := hrun₆.wellFormed hwf₅
      have hframe6 : ∀ idx < 4, ∀ r, (b idx).val ≤ r ∧ r < (b idx).val + S →
          cfg₆.disk r = cfg₅.disk r := fun idx hi r hr =>
        hout₆ r
          (by have := hslot_lt idx 5 (by omega) (by omega); left; omega)
          (by have := hslot_lt idx 4 (by omega) (by omega); left; omega)
      have hord₆ : DiskSlice cfg₆.disk B (b 0).val ordArr :=
        hord₅.frame_unchanged fun r hr => hframe6 0 (by omega) ((b 0).val + r) (by
          have hlen : ordArr.length = n := by simp [ordArr]
          rw [hlen] at hr; omega)
      have hdirH₆ : DiskSlice cfg₆.disk B (b 1).val (dirEdgeArray W H) :=
        hdirH₅.frame_unchanged fun r hr => hframe6 1 (by omega) ((b 1).val + r) (by
          rw [dirEdgeArray_length, hmH] at hr; omega)
      have hrepH₆ : AdjRowRep W B H cfg₆.disk (b 2).val (b 3).val :=
        ⟨hrepH₅.1.frame_unchanged fun r hr => hframe6 2 (by omega) ((b 2).val + r) (by
            rw [ptrArray_length] at hr; omega),
          hrepH₅.2.frame_unchanged fun r hr => hframe6 3 (by omega) ((b 3).val + r) (by
            rw [edgeArray_length, hmH] at hr; omega)⟩
      -- Step 7a: generate K = [n - k .. n - 1] at b 4
      obtain ⟨cfg₇, hrun₇, hdsK₇, hout₇⟩ := emGenerate_run hB (by omega) (rangeGenStep (W := W))
        (outBase := b 4) (len := k) (by omega) ⟨n - k, by omega⟩ cfg₆ hwf₆
      have hwf₇ : cfg₇.WellFormed B := hrun₇.wellFormed hwf₆
      have hK_eq : (genList (rangeGenStep (W := W)) k ⟨n - k, by omega⟩).2 =
          (List.range (n - (n - k))).map fun r => mkElem W (n - k + r) 0 0 0 := by
        have hsub : n - (n - k) = k := by omega
        rw [hsub]
        have hgen : ∀ (m s : ℕ) (hs : s + m < W),
            (genList (rangeGenStep (W := W)) m ⟨s, by omega⟩).2 =
              (List.range m).map fun r => mkElem W (s + r) 0 0 0 := by
          intro m
          induction m with
          | zero => intro s _; simp [genList_zero]
          | succ m' ih =>
              intro s hs
              simp only [genList_succ, rangeGenStep_eval]
              have hfn : finOfNat W (s + 1) = ⟨s + 1, by omega⟩ := by
                ext; exact finOfNat_val (by omega)
              rw [hfn, ih (s + 1) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
              congr 1; apply List.map_congr_left; intro r _; simp [Nat.add_assoc, Nat.add_comm 1 r]
        exact hgen k (n - k) (by omega)
      set listK := (List.range (n - (n - k))).map fun r => mkElem W (n - k + r) 0 0 0
      rw [hK_eq] at hdsK₇
      have hlenK : listK.length = k := by simp [listK]; omega
      have hframe7 : ∀ idx < 4, ∀ r, (b idx).val ≤ r ∧ r < (b idx).val + S →
          cfg₇.disk r = cfg₆.disk r := fun idx hi r hr =>
        hout₇ r (by have := hslot_lt idx 4 (by omega) (by omega); left; omega)
      have hord₇ : DiskSlice cfg₇.disk B (b 0).val ordArr :=
        hord₆.frame_unchanged fun r hr => hframe7 0 (by omega) ((b 0).val + r) (by
          have hlen : ordArr.length = n := by simp [ordArr]
          rw [hlen] at hr; omega)
      have hdirH₇ : DiskSlice cfg₇.disk B (b 1).val (dirEdgeArray W H) :=
        hdirH₆.frame_unchanged fun r hr => hframe7 1 (by omega) ((b 1).val + r) (by
          rw [dirEdgeArray_length, hmH] at hr; omega)
      have hrepH₇ : AdjRowRep W B H cfg₇.disk (b 2).val (b 3).val :=
        ⟨hrepH₆.1.frame_unchanged fun r hr => hframe7 2 (by omega) ((b 2).val + r) (by
            rw [ptrArray_length] at hr; omega),
          hrepH₆.2.frame_unchanged fun r hr => hframe7 3 (by omega) ((b 3).val + r) (by
            rw [edgeArray_length, hmH] at hr; omega)⟩
      -- Step 7b: two-stream topCliqueStep on (b 4, b 1 -> out b 5, 0 writes)
      have hspecClq := runTwoStream_topClique_spec (W := W) (by omega) H (n - k) (by omega)
      have hnb_k : numBlocks B k ≤ S := numBlocks_mono (by omega)
      have hnb_k2m : numBlocks B (k + 2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
      obtain ⟨cfg₈, hrun₈, _, hout₈⟩ := emTwoStream_run hB (by omega) (topCliqueStep (W := W))
        (baseL := b 4) (baseR := b 1) (outBase := b 5) (xs := listK) (ys := dirEdgeArray W H)
        (by rw [hlenK, dirEdgeArray_length, hmH]; omega)
        (by rw [hlenK, dirEdgeArray_length, hmH]
            have := hslot_lt 4 5 (by omega) (by omega); right; omega)
        (by rw [hlenK, dirEdgeArray_length, hmH]
            have := hslot_lt 1 5 (by omega) (by omega); right; omega)
        (⟨n, by omega⟩, ⟨n - k + 1, by omega⟩, none) cfg₇ hwf₇ hdsK₇ hdirH₇
      have hwf₈ : cfg₈.WellFormed B := hrun₈.wellFormed hwf₇
      have hout8_nil : (runTwoStream (topCliqueStep (W := W))
          (⟨n, by omega⟩, ⟨n - k + 1, by omega⟩, none) listK (dirEdgeArray W H)).2 = [] :=
        hspecClq.1
      have hdisk₈ : cfg₈.disk = cfg₇.disk := by
        funext a; exact hout₈ a (by rw [hout8_nil, List.length_nil, numBlocks_zero]; omega)
      set optClq := (runTwoStream (topCliqueStep (W := W))
        (⟨n, by omega⟩, ⟨n - k + 1, by omega⟩, none) listK (dirEdgeArray W H)).1.2.2
      have hdisk_pre8 : ∀ a, a < workBase.val ∨ workBase.val + 9 * S ≤ a →
          cfg₈.disk a = cfg.disk a := fun a haw => by
        have h4 := hslot_in 4 (by omega) a haw
        have h5 := hslot_in 5 (by omega) a haw
        rw [hdisk₈,
          hout₇ a (by have := (numBlocks_mono (B := B) hk_le).trans hS_n
                      rcases h4 with h | h <;> [left; right] <;> omega),
          hout₆ a (by rcases h5 with h | h <;> [left; right] <;> omega)
            (by rcases h4 with h | h <;> [left; right] <;> omega),
          hdisk_pre5 a haw]
      have hio_pre8 : io₁ + (io₂ + (io₃ + (io₄ + (io₅ +
          (io₆ + (numBlocks B k + (numBlocks B k + numBlocks B (2 * G.edgeFinset.card)))))))) ≤
          67 * sortIO M B (n + 2 * G.edgeFinset.card + 1) := by
        have := sortIO_mono (M := M) (B := B)
          (show 2 * G.edgeFinset.card ≤ n + 2 * G.edgeFinset.card + 1 by omega)
        have := hnb_le_sort k (by omega)
        have := hnb_le_sort (2 * G.edgeFinset.card) (by omega)
        omega
      -- Helper wiring Steps 6..7 after optPEO = none
      have hpre8 : ∀ {cert : SplitCert W} {cfgEnd : EMConfig W (M / B)} {ioTail : ℕ},
          (emSplitAfterClq (W := W) (M := M) (B := B) hF).Run
            ((inp0, ⟨k, by omega⟩), optClq) cfg₈ cert cfgEnd ioTail →
          (emCertifySplit (W := W) (M := M) (B := B) hF).Run inp0 cfg cert cfgEnd
            (io₁ + (io₂ + (io₃ + (io₄ + (io₅ +
              (io₆ + ((numBlocks B k + (numBlocks B k + numBlocks B (2 * G.edgeFinset.card))) +
                ioTail))))))) := by
        intro cert cfgEnd ioTail htail
        have hrun₈' := hrun₈
        simp only [hlenK, dirEdgeArray_length, hmH, hout8_nil, List.length_nil, numBlocks_zero,
          Nat.add_zero] at hrun₈'
        have hfn_nk : finOfNat W (n - k) = ⟨n - k, by omega⟩ := by
          ext; exact finOfNat_val (by omega)
        have hfn_nk1 : finOfNat W (n - k + 1) = ⟨n - k + 1, by omega⟩ := by
          ext; exact finOfNat_val (by omega)
        dsimp only [emCertifySplit]
        refine hpre5 ?_
        rw [← Nat.zero_add (io₆ +
          ((numBlocks B k + (numBlocks B k + numBlocks B (2 * G.edgeFinset.card))) + ioTail))]
        refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
        simp only [hoptPEO]
        apply EMProg.run_cond_inr
        refine EMProg.run_comp hwf₅ (cfg₁ := cfg₆) (c := (inp0, ⟨k, by omega⟩)) ?_ ?_
        · rw [← Nat.zero_add io₆]
          refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
          exact EMProg.run_first _ hrun₆
        · refine EMProg.run_comp hwf₆ (cfg₁ := cfg₈) (c := ((inp0, ⟨k, by omega⟩), optClq))
            ?_ htail
          refine EMProg.run_comp hwf₆ (cfg₁ := cfg₇) (c := (inp0, ⟨k, by omega⟩)) ?_ ?_
          · rw [← Nat.zero_add (numBlocks B k)]
            refine EMProg.run_comp hwf₆ (EMProg.run_pure _ _ cfg₆) ?_
            simp only [inp0, hfn_nk]
            simpa only [Nat.add_zero] using
              EMProg.run_comp hwf₆ (EMProg.run_first _ hrun₇) (EMProg.run_pure _ _ cfg₇)
          · rw [← Nat.zero_add (numBlocks B k + numBlocks B (2 * G.edgeFinset.card))]
            refine EMProg.run_comp hwf₇ (EMProg.run_pure _ _ cfg₇) ?_
            simp only [inp0, hfn_nb k (by omega), hfn_nb (2 * G.edgeFinset.card) (by omega),
              hfn_nk1]
            simpa only [Nat.add_zero] using
              EMProg.run_comp hwf₇ (EMProg.run_first _ hrun₈') (EMProg.run_pure _ _ cfg₈)
      -- Dispatch on optClq
      cases hoptClq : optClq with
      | some p =>
          rcases p with ⟨iF, jF⟩
          obtain ⟨i, j, hiF, hjF, hi_ge, hij, hnadj⟩ := hspecClq.2.2 iF jF hoptClq
          obtain ⟨certH, cfg₉, io₉, hrun₉, hio₉, hvalH, hout₉⟩ :=
            emSplitNoCertNonClique_run hB (by omega) H hpeoH hdeg_H (by omega) (by rw [hmH]; omega)
              (ptrH := b 2) (edgeH := b 3) (b4 := b 4) (b5 := b 5)
              i j (by omega) hij hnadj
              ⟨Or.inr (by have := hslot_lt 2 4 (by omega) (by omega); omega),
                Or.inr (by rw [hmH]; have := hslot_lt 3 4 (by omega) (by omega); omega)⟩
              (Or.inr (by rw [hmH]; have := hslot_lt 3 5 (by omega) (by omega); omega))
              hwf₈ (by rw [hdisk₈]; exact hrepH₇)
          have hwf₉ : cfg₉.WellFormed B := hrun₉.wellFormed hwf₈
          have hord₉ : DiskSlice cfg₉.disk B (b 0).val ordArr :=
            (by rw [hdisk₈]; exact hord₇ : DiskSlice cfg₈.disk B (b 0).val ordArr).frame_unchanged
              fun r hr => hout₉ ((b 0).val + r)
                (by have hlen : ordArr.length = n := by simp [ordArr]
                    rw [hlen] at hr
                    have := hslot_lt 0 4 (by omega) (by omega); left; omega)
                (by have hlen : ordArr.length = n := by simp [ordArr]
                    rw [hlen] at hr
                    have := hslot_lt 0 5 (by omega) (by omega); left; omega)
          obtain ⟨certG, cfg₁₀, io₁₀, hrun₁₀, hio₁₀, hvalG, hdisk₁₀⟩ :=
            emDecodeSplitCert_no_run hB (by omega) G σ (by omega) hvalH hwf₉ hord₉
          have hnot_sp : ¬ G.IsSplit := hvalG.not_isSplit.2
          have hrun₉' : (emSplitNoCertNonClique (W := W) (M := M) (B := B) (by omega)).Run
              (b 2, b 3, iF, jF, b 4, b 5) cfg₈ certH cfg₉ io₉ := by
            have h1 : (⟨i.val, by omega⟩ : Fin W) = iF := Fin.ext hiF
            have h2 : (⟨j.val, by omega⟩ : Fin W) = jF := Fin.ext hjF
            rwa [h1, h2] at hrun₉
          refine ⟨certG, σ, cfg₁₀,
            io₁ + (io₂ + (io₃ + (io₄ + (io₅ +
              (io₆ + ((numBlocks B k + (numBlocks B k + numBlocks B (2 * G.edgeFinset.card))) +
                (io₉ + io₁₀))))))),
            ?_, ?_, hdeg_σ, ?_, fun a _ haw => ?_⟩
          · refine hpre8 ?_
            dsimp only [emSplitAfterClq]
            rw [← Nat.zero_add (io₉ + io₁₀)]
            refine EMProg.run_comp hwf₈ (EMProg.run_pure _ _ cfg₈) ?_
            simp only [hoptClq]
            apply EMProg.run_cond_inl
            rw [← Nat.zero_add (io₉ + io₁₀)]
            refine EMProg.run_comp hwf₈ (EMProg.run_pure _ _ cfg₈) ?_
            exact EMProg.run_comp hwf₈ (EMProg.run_first _ hrun₉') hrun₁₀
          · have := hscan_le_sort n (by omega); omega
          · cases certG with
            | yes _ => exact False.elim hvalG
            | noC4 _ _ _ _ => exact ⟨hvalG, hnot_sp⟩
            | noC5 _ _ _ _ _ => exact ⟨hvalG, hnot_sp⟩
            | no2K2 _ _ _ _ => exact ⟨hvalG, hnot_sp⟩
          · rw [hdisk₁₀,
              hout₉ a (by have h := hslot_in 4 (by omega) a haw
                          rcases h with h | h <;> [left; right] <;> omega)
                (by have h := hslot_in 5 (by omega) a haw
                    rcases h with h | h <;> [left; right] <;> omega),
              hdisk_pre8 a haw]
      | none =>
          have hKclqH : H.IsClique {v : Fin n | n - k ≤ v.val} := hspecClq.2.1 hoptClq
          -- Step 8: bottom-(n - k) independent-set check on b 1
          obtain ⟨fr₉, hrun₉⟩ := emScanFold_run hB (by omega) (bottomIndepStep (W := W))
            (base := b 1) (xs := dirEdgeArray W H)
            (by rw [dirEdgeArray_length, hmH]
                have := numBlocks_le_self (B := B) (N := 2 * G.edgeFinset.card) hB; omega)
            (⟨n - k, by omega⟩, none) cfg₈ hwf₈ (by rw [hdisk₈]; exact hdirH₇)
          let cfg₉ : EMConfig W (M / B) := ⟨fr₉, cfg₈.disk⟩
          have hwf₉ : cfg₉.WellFormed B := hrun₉.wellFormed hwf₈
          have hspecInd := foldl_bottomIndep_spec (W := W) (by omega) H (n - k) (by omega)
          set optInd := ((dirEdgeArray W H).foldl (bottomIndepStep (W := W))
            (⟨n - k, by omega⟩, none)).2
          have hrun₉' : (emScanFold (W := W) (M := M) (B := B) (by omega)
              (bottomIndepStep (W := W))).Run
              (b 1, ⟨numBlocks B (2 * G.edgeFinset.card), by
                have := numBlocks_le_self (B := B) (N := 2 * G.edgeFinset.card) hB; omega⟩,
                ⟨n - k, by omega⟩, none) cfg₈
              ((dirEdgeArray W H).foldl (bottomIndepStep (W := W)) (⟨n - k, by omega⟩, none))
              cfg₉ (numBlocks B (2 * G.edgeFinset.card)) := by
            simpa only [dirEdgeArray_length, hmH] using hrun₉
          -- Helper wiring Step 8 after optClq = none
          have hpre9 : ∀ {cert : SplitCert W} {cfgEnd : EMConfig W (M / B)} {ioTail : ℕ},
              (emSplitAfterIndep (W := W) (M := M) (B := B) hF).Run
                ((inp0, ⟨k, by omega⟩), optInd) cfg₉ cert cfgEnd ioTail →
              (emCertifySplit (W := W) (M := M) (B := B) hF).Run inp0 cfg cert cfgEnd
                (io₁ + (io₂ + (io₃ + (io₄ + (io₅ +
                  (io₆ + ((numBlocks B k + (numBlocks B k + numBlocks B (2 * G.edgeFinset.card))) +
                    (numBlocks B (2 * G.edgeFinset.card) + ioTail)))))))) := by
            intro cert cfgEnd ioTail htail
            have hfn_nk : finOfNat W (n - k) = ⟨n - k, by omega⟩ := by
              ext; exact finOfNat_val (by omega)
            refine hpre8 ?_
            dsimp only [emSplitAfterClq]
            rw [← Nat.zero_add (numBlocks B (2 * G.edgeFinset.card) + ioTail)]
            refine EMProg.run_comp hwf₈ (EMProg.run_pure _ _ cfg₈) ?_
            simp only [hoptClq]
            apply EMProg.run_cond_inr
            refine EMProg.run_comp hwf₈ (cfg₁ := cfg₉) (c := ((inp0, ⟨k, by omega⟩), optInd))
              ?_ htail
            rw [← Nat.zero_add (numBlocks B (2 * G.edgeFinset.card))]
            refine EMProg.run_comp hwf₈ (EMProg.run_pure _ _ cfg₈) ?_
            simp only [inp0, hfn_nb (2 * G.edgeFinset.card) (by omega), hfn_nk]
            simpa only [Nat.add_zero] using
              EMProg.run_comp hwf₈ (EMProg.run_first _ hrun₉') (EMProg.run_pure _ _ cfg₉)
          -- Dispatch on optInd
          cases hoptInd : optInd with
          | some p =>
              rcases p with ⟨iF, jF⟩
              obtain ⟨i, j, hiF, hjF, hij, hj_lt, hadj_ij, hrest⟩ := hspecInd.2.2 iF jF hoptInd
              obtain ⟨certH, cfg₁₀, io₁₀, hrun₁₀, hio₁₀, hvalH, hout₁₀⟩ :=
                emSplitNoCertNonIndep_run hB (by omega) H hpeoH hdeg_H
                  (by rw [hkH]; exact hKclqH) (by rw [hmH]; omega)
                  i j hij (by rw [hkH]; exact hj_lt) hadj_ij (by rw [hkH]; exact hrest)
                  hdisj_no hwf₉ (by change AdjRowRep W B H cfg₈.disk _ _; rw [hdisk₈]; exact hrepH₇)
              have hwf₁₀ : cfg₁₀.WellFormed B := hrun₁₀.wellFormed hwf₉
              have hord₉' : DiskSlice cfg₉.disk B (b 0).val ordArr := by
                change DiskSlice cfg₈.disk _ _ _; rw [hdisk₈]; exact hord₇
              have hord₁₀ : DiskSlice cfg₁₀.disk B (b 0).val ordArr :=
                hord₉'.frame_unchanged fun r hr => hout₁₀ ((b 0).val + r) (fun x hx => by
                    have hlen : ordArr.length = n := by simp [ordArr]
                    rw [hlen] at hr; rw [hmH]
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl | rfl | rfl
                    · have := hslot_lt 0 4 (by omega) (by omega); left; omega
                    · have := hslot_lt 0 5 (by omega) (by omega); left; omega
                    · have := hslot_lt 0 6 (by omega) (by omega); left; omega
                    · have := hslot_lt 0 7 (by omega) (by omega); left; omega
                    · have := hslot_lt 0 8 (by omega) (by omega); left; omega)
              obtain ⟨certG, cfg₁₁, io₁₁, hrun₁₁, hio₁₁, hvalG, hdisk₁₁⟩ :=
                emDecodeSplitCert_no_run hB (by omega) G σ (by omega) hvalH hwf₁₀ hord₁₀
              have hnot_sp : ¬ G.IsSplit := hvalG.not_isSplit.2
              have hrun₁₀' : (emSplitNoCertNonIndep (W := W) (M := M) (B := B) (by omega)).Run
                  (b 2, b 3, ⟨n, by omega⟩, ⟨k, by omega⟩, iF, jF, b 4, b 5, b 6, b 7, b 8)
                  cfg₉ certH cfg₁₀ io₁₀ := by
                have h1 : (⟨i.val, by omega⟩ : Fin W) = iF := Fin.ext hiF
                have h2 : (⟨j.val, by omega⟩ : Fin W) = jF := Fin.ext hjF
                have h3 : (⟨H.cliqueNum, by have := cliqueNum_le_n H; omega⟩ : Fin W) =
                    ⟨k, by omega⟩ := Fin.ext hkH
                rwa [h1, h2, h3] at hrun₁₀
              refine ⟨certG, σ, cfg₁₁,
                io₁ + (io₂ + (io₃ + (io₄ + (io₅ +
                  (io₆ + ((numBlocks B k + (numBlocks B k + numBlocks B (2 * G.edgeFinset.card))) +
                    (numBlocks B (2 * G.edgeFinset.card) + (io₁₀ + io₁₁)))))))),
                ?_, ?_, hdeg_σ, ?_, fun a _ haw => ?_⟩
              · refine hpre9 ?_
                dsimp only [emSplitAfterIndep]
                rw [← Nat.zero_add (io₁₀ + io₁₁)]
                refine EMProg.run_comp hwf₉ (EMProg.run_pure _ _ cfg₉) ?_
                simp only [hoptInd]
                apply EMProg.run_cond_inl
                rw [← Nat.zero_add (io₁₀ + io₁₁)]
                refine EMProg.run_comp hwf₉ (EMProg.run_pure _ _ cfg₉) ?_
                exact EMProg.run_comp hwf₉ (EMProg.run_first _ hrun₁₀') hrun₁₁
              · have := hscan_le_sort n (by omega)
                have := hnb_le_sort (2 * G.edgeFinset.card) (by omega)
                omega
              · cases certG with
                | yes _ => exact False.elim hvalG
                | noC4 _ _ _ _ => exact ⟨hvalG, hnot_sp⟩
                | noC5 _ _ _ _ _ => exact ⟨hvalG, hnot_sp⟩
                | no2K2 _ _ _ _ => exact ⟨hvalG, hnot_sp⟩
              · rw [hdisk₁₁, hout₁₀ a (fun x hx => by
                    rw [hmH]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl | rfl | rfl
                    · have h := hslot_in 4 (by omega) a haw
                      rcases h with h | h <;> [left; right] <;> omega
                    · have h := hslot_in 5 (by omega) a haw
                      rcases h with h | h <;> [left; right] <;> omega
                    · have h := hslot_in 6 (by omega) a haw
                      rcases h with h | h <;> [left; right] <;> omega
                    · have h := hslot_in 7 (by omega) a haw
                      rcases h with h | h <;> [left; right] <;> omega
                    · have h := hslot_in 8 (by omega) a haw
                      rcases h with h | h <;> [left; right] <;> omega)]
                exact hdisk_pre8 a haw
          | none =>
              -- YES branch!
              have hIindepH : H.IsIndepSet {v : Fin n | v.val < n - k} := hspecInd.2.1 hoptInd
              have hKclqG : G.IsClique {v : Fin n | n - k ≤ (σ.symm v).val} := by
                intro u hu v hv huv
                have h := hKclqH hu hv (fun heq => huv (σ.symm.injective heq))
                simpa only [H, SimpleGraph.comap_adj, σ.apply_symm_apply] using h
              have hIindepG : G.IsIndepSet {v : Fin n | (σ.symm v).val < n - k} := by
                intro u hu v hv huv hadj
                exact hIindepH hu hv (fun heq => huv (σ.symm.injective heq))
                  (by simpa only [H, SimpleGraph.comap_adj, σ.apply_symm_apply] using hadj)
              have hSplitG : G.IsSplit :=
                ⟨{v : Fin n | n - k ≤ (σ.symm v).val}, {v : Fin n | (σ.symm v).val < n - k},
                  Set.disjoint_left.mpr fun v hvK hvI => by
                    simp only [Set.mem_ofPred_eq] at hvK hvI; omega,
                  by ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                     omega,
                  hKclqG, hIindepG⟩
              -- Emit splitCertArray from b 0 to certBase via emScanMap
              have hord₉ : DiskSlice cfg₉.disk B (b 0).val ordArr := by
                change DiskSlice cfg₈.disk _ _ _; rw [hdisk₈]; exact hord₇
              have hlen_ord : ordArr.length = n := by simp [ordArr]
              obtain ⟨cfg₁₀, hrun₁₀, hdsCert₁₀, hout₁₀⟩ :=
                emScanMap_run hB (by omega) (splitCertMapStep (W := W))
                  (inBase := b 0) (outBase := certBase) (xs := ordArr) (by omega)
                  (by rw [hlen_ord]; have := hslot_c 0 (by omega)
                      rcases this with h | h <;> [right; left] <;> omega)
                  (⟨0, NeZero.pos W⟩, ⟨n - k, by omega⟩) cfg₉ hwf₉ hord₉
              have hcert_eq : (stepBlock (splitCertMapStep (W := W))
                  (⟨0, NeZero.pos W⟩, ⟨n - k, by omega⟩) ordArr).2 =
                  splitCertArray W n σ k := stepBlock_splitCertMap (by omega) G σ k hk_le
              rw [hcert_eq] at hdsCert₁₀ hout₁₀
              have hlen_cert : (splitCertArray W n σ k).length = n := by
                simp [splitCertArray_eq_map]
              have hframe10 : ∀ idx < 4, ∀ r, (b idx).val ≤ r ∧ r < (b idx).val + S →
                  cfg₁₀.disk r = cfg₉.disk r := fun idx hi r hr =>
                hout₁₀ r (by rw [hlen_cert]; have := hslot_c idx (by omega)
                             rcases this with h | h <;> [left; right] <;> omega)
              have hord₁₀ : DiskSlice cfg₁₀.disk B (workBase.val + 0 * S) ordArr := by
                rw [← hb_val 0 (by omega)]
                exact hord₉.frame_unchanged fun r hr => hframe10 0 (by omega) ((b 0).val + r) (by
                  rw [hlen_ord] at hr; omega)
              have hdirH₁₀ : DiskSlice cfg₁₀.disk B (workBase.val + 1 * S) (dirEdgeArray W H) := by
                rw [← hb_val 1 (by omega)]
                have hdir9 : DiskSlice cfg₉.disk B (b 1).val (dirEdgeArray W H) := by
                  change DiskSlice cfg₈.disk _ _ _; rw [hdisk₈]; exact hdirH₇
                exact hdir9.frame_unchanged fun r hr =>
                  hframe10 1 (by omega) ((b 1).val + r) (by
                    rw [dirEdgeArray_length, hmH] at hr; omega)
              have hrepH₁₀ : AdjRowRep W B H cfg₁₀.disk
                  (workBase.val + 2 * S) (workBase.val + 3 * S) := by
                rw [← hb_val 2 (by omega), ← hb_val 3 (by omega)]
                have hrep9 : AdjRowRep W B H cfg₉.disk (b 2).val (b 3).val := by
                  change AdjRowRep W B H cfg₈.disk _ _; rw [hdisk₈]; exact hrepH₇
                exact ⟨hrep9.1.frame_unchanged fun r hr => hframe10 2 (by omega) ((b 2).val + r)
                    (by rw [ptrArray_length] at hr; omega),
                  hrep9.2.frame_unchanged fun r hr => hframe10 3 (by omega) ((b 3).val + r)
                    (by rw [edgeArray_length, hmH] at hr; omega)⟩
              have hrun₁₀' : (emScanMap (W := W) (M := M) (B := B) (by omega)
                  (splitCertMapStep (W := W))).Run
                  (b 0, ⟨numBlocks B n, by have := numBlocks_le_self (B := B) (N := n) hB; omega⟩,
                    certBase, (⟨0, NeZero.pos W⟩, ⟨n - k, by omega⟩)) cfg₉
                  ((stepBlock (splitCertMapStep (W := W))
                    (⟨0, NeZero.pos W⟩, ⟨n - k, by omega⟩) ordArr).1,
                    ⟨n, by omega⟩) cfg₁₀ (numBlocks B n + numBlocks B n) := by
                simpa only [hlen_ord, hcert_eq, hlen_cert] using hrun₁₀
              refine ⟨SplitCert.yes ⟨k, by omega⟩, σ, cfg₁₀,
                io₁ + (io₂ + (io₃ + (io₄ + (io₅ +
                  (io₆ + ((numBlocks B k + (numBlocks B k + numBlocks B (2 * G.edgeFinset.card))) +
                    (numBlocks B (2 * G.edgeFinset.card) +
                      (numBlocks B n + numBlocks B n)))))))),
                ?_, ?_, hdeg_σ,
                ⟨hSplitG, rfl, hKclqG, hIindepG, hdsCert₁₀, hord₁₀, hdirH₁₀, hrepH₁₀⟩,
                fun a hac haw => ?_⟩
              · refine hpre9 ?_
                dsimp only [emSplitAfterIndep]
                have hfn_nk : finOfNat W (n - k) = ⟨n - k, by omega⟩ := by
                  ext; exact finOfNat_val (by omega)
                rw [← Nat.zero_add (numBlocks B n + numBlocks B n)]
                refine EMProg.run_comp hwf₉ (EMProg.run_pure _ _ cfg₉) ?_
                simp only [hoptInd]
                apply EMProg.run_cond_inr
                rw [← Nat.zero_add (numBlocks B n + numBlocks B n)]
                refine EMProg.run_comp hwf₉ (EMProg.run_pure _ _ cfg₉) ?_
                simp only [inp0, hfn_nb n (by omega), hfn_nk]
                set io10 := numBlocks B n + numBlocks B n
                rw [← Nat.add_zero io10]
                exact EMProg.run_comp hwf₉ (EMProg.run_first _ hrun₁₀')
                  (EMProg.run_pure _ _ cfg₁₀)
              · have := hnb_le_sort n (by omega)
                have := hnb_le_sort (2 * G.edgeFinset.card) (by omega)
                omega
              · rw [hout₁₀ a (by rw [hlen_cert]; exact hac)]
                exact hdisk_pre8 a haw

end Papers.arxiv_2210_13057
