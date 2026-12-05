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

public import Papers.arxiv_2210_13057.EMGraphRelabel

/-!
# External-Memory Single-Element, Adjacency-List, and Dynamic Set Queries

Reusable `O(1)` and `O(scan(n))` first-order EM query subroutines shared across the split,
threshold, trivially perfect, bipartite chain, and authentication modules:

- `emReadElem` & `emReadElem_run`: read `xs[idx]` from a `DiskSlice` in `1` I/O.
- `emExtractNbrs` & `emExtractNbrs_run`: extract `adjElemList W G v` from `AdjRowRep W B G`
  in `≤ 5 * scanIO B n` I/Os.
- `emIsAdj` & `emIsAdj_run`: decide `G.Adj v u` in `≤ 6 * scanIO B n` I/Os.
- `dynFindDiffSkipStep` & `runTwoStream_dynFindDiffSkip_spec`: two-stream set-difference search
  `(xs \ {skip}) \ ys` with `0` write I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Single-element disk lookup (`emReadElem`) -/

/-- First-order EM program reading a single element `xs[idx]` from a `DiskSlice` at `base`
in exactly `1` read I/O. Input: `(base, idx)`. Output: `EMElem W`. -/
@[expose]
def emReadElem {W M B : ℕ} [NeZero W] (hF : 0 < M / B) :
    EMProg W M B (Fin W × Fin W) (EMElem W) where
  Ctrl := Bool × Fin W × Fin W
  init x := (false, x.1, x.2)
  step
    | (false, base, idx), _ =>
        .read (base.val + idx.val / B) ⟨0, hF⟩ (true, base, idx)
    | (true, _, idx), frames =>
        .halt (((frames ⟨0, hF⟩)[idx.val % B]?).getD (zeroElem W))

/-- Exact operational specification of `emReadElem`: reads `xs[idx]` in `1` I/O without modifying
the disk. -/
theorem emReadElem_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 0 < M / B)
    {base : Fin W} {xs : List (EMElem W)} {idx : ℕ} (hidx : idx < xs.length) (hidxW : idx < W)
    {cfg : EMConfig W (M / B)} (hslice : DiskSlice cfg.disk B base.val xs) :
    ∃ cfg',
      (emReadElem (W := W) (M := M) (B := B) hF).Run
        (base, ⟨idx, hidxW⟩) cfg (xs[idx]'hidx) cfg' 1 ∧
      cfg'.disk = cfg.disk := by
  have hBpos : 0 < B := by omega
  have hj : idx / B < numBlocks B xs.length := div_lt_numBlocks hB hidx
  have hblk : cfg.disk (base.val + idx / B) = (xs.drop (idx / B * B)).take B := hslice (idx / B) hj
  have hget : ((cfg.disk (base.val + idx / B))[idx % B]?).getD (zeroElem W) = xs[idx]'hidx := by
    rw [hblk]
    have hmod_lt : idx % B < B := Nat.mod_lt idx hBpos
    have hrem : idx % B < ((xs.drop (idx / B * B)).take B).length := by
      rw [List.length_take, List.length_drop]
      have hdiv := Nat.div_add_mod idx B
      have hc := Nat.mul_comm B (idx / B)
      omega
    rw [List.getElem?_eq_getElem hrem, Option.getD_some, List.getElem_take, List.getElem_drop]
    congr 1
    have hdiv := Nat.div_add_mod idx B
    have hc := Nat.mul_comm B (idx / B)
    omega
  refine ⟨⟨updateAt cfg.frames ⟨0, hF⟩ (cfg.disk (base.val + idx / B)), cfg.disk⟩, ?_, rfl⟩
  exact EMExecFrom.of_read (p := emReadElem (W := W) (M := M) (B := B) hF)
    (c' := (true, base, ⟨idx, hidxW⟩)) (by simp [emReadElem])
    (EMExecFrom.halt (by simp [emReadElem, hget]))

/-! ### Single-vertex adjacency extraction (`emExtractNbrs`) -/

/-- Canonical sorted element list representing `N_G(v)` (`(u, 0, 0, 0)` for `u ∈ adjList G v`). -/
@[expose]
def adjElemList (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : List (EMElem W) :=
  (adjList G v).map fun u => mkElem W u.val 0 0 0

theorem adjElemList_length (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    (adjElemList W G v).length = G.degree v := by
  simp [adjElemList, adjList_length]

theorem adjElemList_eq_map (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    adjElemList W G v = (adjList G v).map fun u => mkElem W u.val 0 0 0 := rfl

theorem adjElemList_pairwise {W n : ℕ} [NeZero W] (hnW : n < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (adjElemList W G v).Pairwise fun a b => a.f0.val < b.f0.val := by
  unfold adjElemList
  rw [List.pairwise_map]
  refine (adjList_pairwise_lt G v).imp fun {a b} hab => ?_
  simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
    finOfNat_val (by omega : b.val < W)]
  exact hab

theorem mem_adjElemList_iff {W n : ℕ} [NeZero W] (hnW : n < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (w : Fin W) :
    (∃ e ∈ adjElemList W G v, e.f0 = w) ↔ ∃ u : Fin n, G.Adj v u ∧ u.val = w.val := by
  unfold adjElemList
  constructor
  · rintro ⟨e, he, rfl⟩
    simp only [List.mem_map] at he
    obtain ⟨u, hu, rfl⟩ := he
    exact ⟨u, (mem_adjList G).mp hu, by simp [finOfNat_val (by omega : u.val < W)]⟩
  · rintro ⟨u, huv, huw⟩
    refine ⟨mkElem W u.val 0 0 0,
      List.mem_map.mpr ⟨u, (mem_adjList G).mpr huv, rfl⟩, ?_⟩
    ext; rw [mkElem_f0, finOfNat_val (by omega : u.val < W), huw]

theorem mem_adjElemList_elem_iff {W n : ℕ} [NeZero W]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) (e : EMElem W) :
    e ∈ adjElemList W G v ↔ ∃ u : Fin n, G.Adj v u ∧ e = mkElem W u.val 0 0 0 := by
  unfold adjElemList
  simp only [List.mem_map, mem_adjList]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

/-- First-order EM program extracting the sorted adjacency list `adjElemList W G v` from
`AdjRowRep W B G` at `(ptrBase, edgeBase)` into `outBase`, returning `G.degree v`.
Input: `(ptrBase, edgeBase, v, outBase)`. Output: `Fin W`. -/
@[expose]
def emExtractNbrs {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W) (Fin W) :=
  let In := Fin W × Fin W × Fin W × Fin W
  let s1 : EMProg W M B In (In × Fin W) :=
    (EMProg.pure fun inp => let (ptrBase, _, v, _) := inp; (inp, (ptrBase, v))).comp
      (((emReadElem (W := W) (M := M) (B := B) (by omega)).first In).comp
        (EMProg.pure fun (inp, e) => (inp, e.f0)))
  let s2 : EMProg W M B (In × Fin W) (In × Fin W × Fin W) :=
    (EMProg.pure fun st =>
        let ((ptrBase, _, v, _), lo) := st
        (st, (ptrBase, finOfNat W (v.val + 1)))).comp
      (((emReadElem (W := W) (M := M) (B := B) (by omega)).first (In × Fin W)).comp
        (EMProg.pure fun ((inp, lo), e) => (inp, lo, e.f0)))
  let s3 : EMProg W M B (In × Fin W × Fin W) (Fin W) :=
    (EMProg.pure fun ((_, edgeBase, _, outBase), lo, hi) =>
        let deg := finOfNat W (hi.val - lo.val)
        (deg, (edgeBase, lo, deg, outBase))).comp
      (((emExtractRange (W := W) (M := M) (B := B) hF).first (Fin W)).comp
        (EMProg.pure fun (deg, _) => deg))
  s1.comp (s2.comp s3)

/-- Exact operational specification of `emExtractNbrs`: extracts `adjElemList W G v` to `outBase`
and returns `G.degree v` in at most `5 * scanIO B n` I/Os (`2 + 3 * scanIO B (G.degree v)`). -/
theorem emExtractNbrs_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnW : n + 1 < W) (hmW : 2 * G.edgeFinset.card < W)
    {ptrBase edgeBase outBase : Fin W} (v : Fin n)
    (hdisj : outBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ edgeBase.val ∨
      edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val) :
    ∃ cfg' io,
      (emExtractNbrs (W := W) (M := M) (B := B) hF).Run
        (ptrBase, edgeBase, ⟨v.val, by omega⟩, outBase) cfg
        ⟨G.degree v, by have := G.degree_lt_card_verts v; simp at this; omega⟩ cfg' io ∧
      io ≤ 2 + 3 * scanIO B (G.degree v) ∧
      DiskSlice cfg'.disk B outBase.val (adjElemList W G v) ∧
      (∀ a, a < outBase.val ∨ outBase.val + numBlocks B (G.degree v) ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hplen : (ptrArray W G).length = n + 1 := ptrArray_length W G
  have hlo_lt : v.val < (ptrArray W G).length := by rw [hplen]; omega
  have hhi_lt : v.val + 1 < (ptrArray W G).length := by rw [hplen]; omega
  have hloW : adjOffset G v.val < W := by
    have := adjOffset_le_twice_edges G (by omega : v.val ≤ n); omega
  have hhiW : adjOffset G (v.val + 1) < W := by
    have := adjOffset_le_twice_edges G (by omega : v.val + 1 ≤ n); omega
  have hdegW : G.degree v < W := by
    have := G.degree_lt_card_verts v; simp only [Fintype.card_fin] at this; omega
  have hptr_lo : ((ptrArray W G)[v.val]'hlo_lt).f0 = ⟨adjOffset G v.val, hloW⟩ := by
    ext; simp [ptrArray_eq_map, finOfNat_val hloW]
  have hptr_hi : ((ptrArray W G)[v.val + 1]'hhi_lt).f0 = ⟨adjOffset G (v.val + 1), hhiW⟩ := by
    ext; simp [ptrArray_eq_map, finOfNat_val hhiW]
  have hv1_fn : finOfNat W (v.val + 1) = ⟨v.val + 1, by omega⟩ := by
    ext; exact finOfNat_val (by omega)
  have hsub_deg : adjOffset G (v.val + 1) - adjOffset G v.val = G.degree v := by
    rw [adjOffset_succ G v.isLt]; simp only [Fin.eta]; omega
  have hdeg_fn : finOfNat W (adjOffset G (v.val + 1) - adjOffset G v.val) =
      ⟨G.degree v, hdegW⟩ := by
    ext; rw [hsub_deg, finOfNat_val hdegW]
  -- Step 1: read P[v]
  obtain ⟨cfg₁, hrun₁, hdisk₁⟩ := emReadElem_run hB (by omega) hlo_lt (by omega) hrep.1
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  -- Step 2: read P[v + 1]
  obtain ⟨cfg₂, hrun₂, hdisk₂⟩ := emReadElem_run hB (by omega) hhi_lt (by omega)
    (by rw [hdisk₁]; exact hrep.1 : DiskSlice cfg₁.disk B ptrBase.val (ptrArray W G))
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  -- Step 3: extract edgeArray[P[v] .. P[v + 1])
  have helen : (edgeArray W G).length = 2 * G.edgeFinset.card := edgeArray_length W G
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hds₃, hout₃⟩ := emExtractRange_run hB hF
    (inBase := edgeBase) (lo := ⟨adjOffset G v.val, hloW⟩) (len := ⟨G.degree v, hdegW⟩)
    (outBase := outBase) (xs := edgeArray W G)
    (by rw [helen]; exact hmW)
    (by rw [helen]
        have hle := adjOffset_le_twice_edges G (by omega : v.val + 1 ≤ n)
        have hsucc := adjOffset_succ G v.isLt
        simp only [Fin.eta] at hsucc; dsimp only; omega)
    (by rw [helen]; exact hdisj) hwf₂
    (by rw [hdisk₂, hdisk₁]; exact hrep.2)
  have hslice_eq : ((edgeArray W G).drop (adjOffset G v.val)).take (G.degree v) =
      adjElemList W G v := edgeArray_drop_take_vertex G v
  rw [hslice_eq] at hds₃ hout₃
  refine ⟨cfg₃, 1 + (1 + io₃), ?_, by dsimp only at hio₃; omega, hds₃, fun a ha => ?_⟩
  · dsimp only [emExtractNbrs]
    let inp0 := (ptrBase, edgeBase, (⟨v.val, by omega⟩ : Fin W), outBase)
    let loF : Fin W := ⟨adjOffset G v.val, hloW⟩
    let hiF : Fin W := ⟨adjOffset G (v.val + 1), hhiW⟩
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp0, loF)) ?_ ?_
    · rw [← Nat.zero_add 1]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      have hcomp := EMProg.run_comp hwf (EMProg.run_first _ hrun₁) (by
        simpa only [inp0, loF, hptr_lo] using
          EMProg.run_pure (W := W) (M := M) (B := B)
            (fun p : (Fin W × Fin W × Fin W × Fin W) × EMElem W => (p.1, p.2.f0))
            (inp0, (ptrArray W G)[v.val]'hlo_lt) cfg₁)
      simpa only [Nat.add_zero] using hcomp
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := (inp0, loF, hiF)) ?_ ?_
      · rw [← Nat.zero_add 1]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp0, hv1_fn]
        have hcomp := EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂) (by
          simpa only [hiF, hptr_hi] using
            EMProg.run_pure (W := W) (M := M) (B := B)
              (fun p : ((Fin W × Fin W × Fin W × Fin W) × Fin W) × EMElem W =>
                (p.1.1, p.1.2, p.2.f0)) ((inp0, loF), (ptrArray W G)[v.val + 1]'hhi_lt) cfg₂)
        simpa only [Nat.add_zero] using hcomp
      · rw [← Nat.zero_add io₃]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        simp only [inp0, loF, hiF, hdeg_fn]
        rw [← Nat.add_zero io₃]
        exact EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃) (EMProg.run_pure _ _ cfg₃)
  · rw [hout₃ a (by rwa [adjElemList_length]), hdisk₂, hdisk₁]

/-! ### Dynamic single-edge adjacency test (`emIsAdj`) -/

/-- Dynamic scan-fold step testing whether any element has `e.f0 = target`. -/
@[expose]
def dynScanMemStep {W : ℕ} : (Fin W × Bool) → EMElem W → (Fin W × Bool) :=
  fun (u, b) e => (u, b || decide (e.f0 = u))

theorem foldl_dynScanMemStep {W : ℕ} (u : Fin W) (xs : List (EMElem W)) :
    xs.foldl (dynScanMemStep (W := W)) (u, false) =
      (u, decide (∃ e ∈ xs, e.f0 = u)) := by
  have hgen : ∀ (b : Bool) (l : List (EMElem W)),
      l.foldl (dynScanMemStep (W := W)) (u, b) =
        (u, b || decide (∃ e ∈ l, e.f0 = u)) := by
    intro b l
    induction l generalizing b with
    | nil => simp
    | cons x xt ih =>
        simp only [List.foldl_cons, dynScanMemStep, ih, Bool.or_assoc]
        congr 2
        by_cases h1 : x.f0 = u <;> by_cases h2 : ∃ e ∈ xt, e.f0 = u <;> simp [h1, h2]
  simpa using hgen false xs

/-- First-order EM program testing `G.Adj v u` in `≤ 6 * scanIO B n` I/Os using scratch `scrBase`.
Input: `(ptrBase, edgeBase, v, u, scrBase)`. Output: `Bool`. -/
@[expose]
def emIsAdj {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W) Bool :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W
  let s1 : EMProg W M B In (In × Fin W) :=
    (EMProg.pure fun inp =>
        let (ptrBase, edgeBase, v, _, scrBase) := inp
        (inp, (ptrBase, edgeBase, v, scrBase))).comp
      ((emExtractNbrs (W := W) (M := M) (B := B) hF).first In)
  let s2 : EMProg W M B (In × Fin W) Bool :=
    (EMProg.pure fun ((_, _, _, u, scrBase), deg) =>
        (scrBase, finOfNat W (numBlocks B deg.val), (u, false))).comp
      ((emScanFold (W := W) (M := M) (B := B) (by omega) (dynScanMemStep (W := W))).comp
        (EMProg.pure fun (_, b) => b))
  s1.comp s2

/-- Exact operational specification of `emIsAdj`: returns `decide (G.Adj v u)` in at most
`2 + 4 * scanIO B (G.degree v)` I/Os, touching only `[scrBase, scrBase + numBlocks B (G.degree v))`.
-/
theorem emIsAdj_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnW : n + 1 < W) (hmW : 2 * G.edgeFinset.card < W)
    {ptrBase edgeBase scrBase : Fin W} (v u : Fin n)
    (hdisj : scrBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ edgeBase.val ∨
      edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ scrBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val) :
    ∃ cfg' io,
      (emIsAdj (W := W) (M := M) (B := B) hF).Run
        (ptrBase, edgeBase, ⟨v.val, by omega⟩, ⟨u.val, by omega⟩, scrBase) cfg
        (decide (G.Adj v u)) cfg' io ∧
      io ≤ 2 + 4 * scanIO B (G.degree v) ∧
      (∀ a, a < scrBase.val ∨ scrBase.val + numBlocks B (G.degree v) ≤ a →
        cfg'.disk a = cfg.disk a) := by
  have hdegW : G.degree v < W := by
    have := G.degree_lt_card_verts v; simp only [Fintype.card_fin] at this; omega
  have hnbW : numBlocks B (G.degree v) < W := by
    have := numBlocks_le_self (B := B) (N := G.degree v) hB; omega
  have hfn_nb : finOfNat W (numBlocks B (G.degree v)) = ⟨numBlocks B (G.degree v), hnbW⟩ := by
    ext; exact finOfNat_val hnbW
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hds₁, hout₁⟩ :=
    emExtractNbrs_run hB hF G hnW hmW v hdisj hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hlen : (adjElemList W G v).length = G.degree v := adjElemList_length W G v
  obtain ⟨frames₂, hrun₂⟩ := emScanFold_run hB (by omega) (dynScanMemStep (W := W))
    (base := scrBase) (xs := adjElemList W G v) (by rw [hlen]; exact hnbW)
    (⟨u.val, by omega⟩, false) cfg₁ hwf₁ hds₁
  have hfold : (adjElemList W G v).foldl (dynScanMemStep (W := W)) (⟨u.val, by omega⟩, false) =
      (⟨u.val, by omega⟩, decide (G.Adj v u)) := by
    rw [foldl_dynScanMemStep]
    congr 1
    apply decide_eq_decide.mpr
    rw [mem_adjElemList_iff (by omega) G v ⟨u.val, by omega⟩]
    constructor
    · rintro ⟨w, hvw, hwu⟩; exact (Fin.ext hwu : w = u) ▸ hvw
    · intro hvu; exact ⟨u, hvu, rfl⟩
  simp only [hfold, hlen] at hrun₂
  have hnb_le : numBlocks B (G.degree v) ≤ scanIO B (G.degree v) := numBlocks_le_scanIO B _
  refine ⟨⟨frames₂, cfg₁.disk⟩, io₁ + numBlocks B (G.degree v), ?_, by omega,
    fun a ha => hout₁ a ha⟩
  dsimp only [emIsAdj]
  let inp0 := (ptrBase, edgeBase, (⟨v.val, by omega⟩ : Fin W), (⟨u.val, by omega⟩ : Fin W), scrBase)
  let degF : Fin W := ⟨G.degree v, hdegW⟩
  refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp0, degF)) ?_ ?_
  · rw [← Nat.zero_add io₁]
    refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
    exact EMProg.run_first _ hrun₁
  · rw [← Nat.zero_add (numBlocks B (G.degree v))]
    refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
    simp only [inp0, degF, hfn_nb]
    simpa only [Nat.add_zero] using
      EMProg.run_comp hwf₁ hrun₂ (EMProg.run_pure _ _ ⟨frames₂, cfg₁.disk⟩)

/-! ### Dynamic sorted set-difference with optional excluded element (`dynFindDiffSkipStep`) -/

/-- Two-stream step finding the first element `x ∈ xs` (strictly sorted by `f0`) such that
`some x.f0 ≠ skip` and `x.f0` does not appear in `ys` (strictly sorted by `f0`), emitting nothing
to disk (`0` write I/Os). State: `(skip, ans)`. -/
@[expose]
def dynFindDiffSkipStep {W : ℕ} :
    (Option (Fin W) × Option (Fin W)) → Option (EMElem W) → Option (EMElem W) →
      (Option (Fin W) × Option (Fin W)) × Bool × Bool × Option (EMElem W)
  | (sk, some ans), some _, _ => ((sk, some ans), true, false, none)
  | (sk, some ans), none, some _ => ((sk, some ans), false, true, none)
  | (sk, some ans), none, none => ((sk, some ans), false, false, none)
  | (sk, none), some x, some y =>
      if some x.f0 = sk then ((sk, none), true, false, none)
      else if x.f0.val < y.f0.val then ((sk, some x.f0), true, false, none)
      else if x.f0.val = y.f0.val then ((sk, none), true, true, none)
      else ((sk, none), false, true, none)
  | (sk, none), some x, none =>
      if some x.f0 = sk then ((sk, none), true, false, none)
      else ((sk, some x.f0), true, false, none)
  | (sk, none), none, some _ => ((sk, none), false, true, none)
  | (sk, none), none, none => ((sk, none), false, false, none)

private theorem runTwoStream_dynFindDiffSkip_some {W : ℕ} (sk : Option (Fin W)) (ans : Fin W)
    (xs ys : List (EMElem W)) :
    runTwoStream (dynFindDiffSkipStep (W := W)) (sk, some ans) xs ys = ((sk, some ans), []) := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons y yt =>
              rw [runTwoStream_nil_cons]; simp only [dynFindDiffSkipStep]
              exact ih yt.length (by simp at hd; omega) [] yt (by simp)
      | cons x xt =>
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]; simp only [dynFindDiffSkipStep]
              exact ih xt.length (by simp at hd; omega) xt [] (by simp)
          | cons y yt =>
              rw [runTwoStream_cons_cons]
              simp only [dynFindDiffSkipStep, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
              exact ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega) xt (y :: yt) rfl

/-- Exact functional specification of `dynFindDiffSkipStep`: emits `[]` (`0` write I/Os) and
returns `some w` iff `w` is an `f0` value in `xs` with `some w ≠ sk` absent from `ys`, or `none`
iff every `x ∈ xs` with `some x.f0 ≠ sk` appears in `ys`. -/
theorem runTwoStream_dynFindDiffSkip_spec {W : ℕ} (sk : Option (Fin W))
    (xs ys : List (EMElem W))
    (hxs : xs.Pairwise fun a b => a.f0.val < b.f0.val)
    (hys : ys.Pairwise fun a b => a.f0.val < b.f0.val) :
    let r := runTwoStream (dynFindDiffSkipStep (W := W)) (sk, none) xs ys
    r.2 = [] ∧ r.1.1 = sk ∧
      (∀ w, r.1.2 = some w →
        some w ≠ sk ∧ (∃ x ∈ xs, x.f0 = w) ∧ ∀ y ∈ ys, y.f0 ≠ w) ∧
      (r.1.2 = none → ∀ x ∈ xs, some x.f0 ≠ sk → ∃ y ∈ ys, y.f0 = x.f0) := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      dsimp only
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons y yt =>
              rw [runTwoStream_nil_cons]; simp only [dynFindDiffSkipStep]
              rw [List.pairwise_cons] at hys
              have ⟨h2, hsk, hs, _⟩ := ih yt.length (by simp at hd; omega) [] yt
                List.Pairwise.nil hys.2 (by simp)
              exact ⟨h2, hsk, fun w hw => by
                exfalso; obtain ⟨_, ⟨x, hx, _⟩, _⟩ := hs w hw; simp at hx,
                fun _ x hx _ => by simp at hx⟩
      | cons x xt =>
          rw [List.pairwise_cons] at hxs
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]; simp only [dynFindDiffSkipStep]
              by_cases hxsk : some x.f0 = sk
              · simp only [hxsk, ↓reduceIte]
                have ⟨h2, hsk, hs, hn⟩ := ih xt.length (by simp at hd; omega) xt []
                  hxs.2 List.Pairwise.nil (by simp)
                refine ⟨h2, hsk, fun w hw => ?_, fun hnone z hz hzsk => ?_⟩
                · obtain ⟨hws, ⟨a, ha, rfl⟩, hnot⟩ := hs w hw
                  exact ⟨hws, ⟨a, List.mem_cons_of_mem x ha, rfl⟩, hnot⟩
                · rcases List.mem_cons.mp hz with rfl | hzt
                  · exact absurd hxsk hzsk
                  · exact hn hnone z hzt hzsk
              · simp only [hxsk, ↓reduceIte]
                rw [runTwoStream_dynFindDiffSkip_some]
                refine ⟨rfl, rfl, fun w hw => ?_, fun h => by simp at h⟩
                simp only [Option.some.injEq] at hw; subst hw
                exact ⟨hxsk, ⟨x, List.mem_cons_self, rfl⟩, fun _ hy => by simp at hy⟩
          | cons y yt =>
              rw [List.pairwise_cons] at hys
              rw [runTwoStream_cons_cons]; simp only [dynFindDiffSkipStep]
              by_cases hxsk : some x.f0 = sk
              · simp only [hxsk, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                have ⟨h2, hsk, hs, hn⟩ := ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega)
                  xt (y :: yt) hxs.2 (List.pairwise_cons.mpr hys) rfl
                refine ⟨h2, hsk, fun w hw => ?_, fun hnone z hz hzsk => ?_⟩
                · obtain ⟨hws, ⟨a, ha, rfl⟩, hnot⟩ := hs w hw
                  exact ⟨hws, ⟨a, List.mem_cons_of_mem x ha, rfl⟩, hnot⟩
                · rcases List.mem_cons.mp hz with rfl | hzt
                  · exact absurd hxsk hzsk
                  · exact hn hnone z hzt hzsk
              · simp only [hxsk, ↓reduceIte]
                by_cases hlt : x.f0.val < y.f0.val
                · simp only [hlt, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                  rw [runTwoStream_dynFindDiffSkip_some]
                  refine ⟨rfl, rfl, fun w hw => ?_, fun h => by simp at h⟩
                  simp only [Option.some.injEq] at hw; subst hw
                  refine ⟨hxsk, ⟨x, List.mem_cons_self, rfl⟩, fun z hz heq => ?_⟩
                  rcases List.mem_cons.mp hz with rfl | hzt
                  · omega
                  · have := hys.1 z hzt; omega
                · by_cases heq : x.f0.val = y.f0.val
                  · simp only [heq, lt_irrefl, ↓reduceIte, Bool.true_or]
                    have ⟨h2, hsk, hs, hn⟩ := ih (xt.length + yt.length) (by simp at hd ⊢; omega)
                      xt yt hxs.2 hys.2 rfl
                    refine ⟨h2, hsk, fun w hw => ?_, fun hnone z hz hzsk => ?_⟩
                    · obtain ⟨hws, ⟨a, ha, rfl⟩, hnot⟩ := hs w hw
                      refine ⟨hws, ⟨a, List.mem_cons_of_mem x ha, rfl⟩, fun b hb hba => ?_⟩
                      rcases List.mem_cons.mp hb with rfl | hbt
                      · have := hxs.1 a ha; omega
                      · exact hnot b hbt hba
                    · rcases List.mem_cons.mp hz with rfl | hzt
                      · exact ⟨y, List.mem_cons_self, Fin.ext heq.symm⟩
                      · obtain ⟨b, hbt, hbz⟩ := hn hnone z hzt hzsk
                        exact ⟨b, List.mem_cons_of_mem y hbt, hbz⟩
                  · simp only [hlt, heq, ↓reduceIte, Bool.or_false, Bool.not_true,
                      Bool.false_eq_true]
                    have ⟨h2, hsk, hs, hn⟩ := ih ((x :: xt).length + yt.length)
                      (by simp at hd ⊢; omega) (x :: xt) yt (List.pairwise_cons.mpr hxs) hys.2 rfl
                    refine ⟨h2, hsk, fun w hw => ?_, fun hnone z hz hzsk => ?_⟩
                    · obtain ⟨hws, ⟨a, ha, rfl⟩, hnot⟩ := hs w hw
                      refine ⟨hws, ⟨a, ha, rfl⟩, fun b hb hba => ?_⟩
                      rcases List.mem_cons.mp hb with rfl | hbt
                      · rcases List.mem_cons.mp ha with rfl | hat
                        · omega
                        · have := hxs.1 a hat; omega
                      · exact hnot b hbt hba
                    · obtain ⟨b, hbt, hbz⟩ := hn hnone z hz hzsk
                      exact ⟨b, List.mem_cons_of_mem y hbt, hbz⟩

end Papers.arxiv_2210_13057
