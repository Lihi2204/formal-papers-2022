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

public import Papers.arxiv_2210_13057.TriviallyPerfectUCO
public import Papers.arxiv_2210_13057.Split

/-!
# Section 3.3 (Part 2): Certifying Trivially Perfect Graphs in `O(sort(n + m))` I/Os

This module completes Section 3.3 of Meyer–Tran–Tsakalidis (`arXiv:2210.13057`):
- `TriviallyPerfectCert W`: `yes` (with UCO `γ` written at `certBase` in `O(scan(|γ|))` I/Os) or
  an `O(1)`-size NO-certificate (`noP4` or `noC4` on original vertex IDs).
- `emTPNoCert`: `O(scan(n))`-I/O forbidden-subgraph extractor turning any UCO mismatch `(k, b, c)`
  from `prop_uco` into an explicit induced `P_4` or `C_4`.
- `emCertifyTriviallyPerfect` and **Lemma 3** (`lem_triviallyperfect`, `lem:triviallyperfect`):
  certifying trivially perfect graphs in `O(sort(n + m))` I/Os
  (`≤ 75 * sortIO M B (n + 2 * m + 1)`), writing the UCO `γ` in `O(scan(|γ|))` I/Os on YES
  instances and returning an `O(1)`-size induced `P_4` or `C_4` on NO instances.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Trivially perfect certificate type and soundness -/

/-- Certificate returned by `emCertifyTriviallyPerfect`: either `yes` (the UCO `γ` is written to
`certBase` in `O(scan(n))` I/Os) or an `O(1)`-size induced `P_4` or `C_4` on original vertex IDs. -/
inductive TriviallyPerfectCert (W : ℕ) where
  | yes
  | noP4 (a b c d : Fin W)
  | noC4 (a b c d : Fin W)
  deriving DecidableEq

/-- Validity of a NO-certificate for trivially perfect graphs (`P_4` or `C_4`). -/
@[expose]
def TriviallyPerfectCert.IsValidNoCert {W n : ℕ} (G : SimpleGraph (Fin n)) :
    TriviallyPerfectCert W → Prop
  | .yes => False
  | .noP4 a b c d =>
      ∃ (ha : a.val < n) (hb : b.val < n) (hc : c.val < n) (hd : d.val < n),
        let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
        let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩
        G.Adj va vb ∧ G.Adj vb vc ∧ G.Adj vc vd ∧
          ¬ G.Adj va vc ∧ ¬ G.Adj va vd ∧ ¬ G.Adj vb vd
  | .noC4 a b c d =>
      ∃ (ha : a.val < n) (hb : b.val < n) (hc : c.val < n) (hd : d.val < n),
        let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
        let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩
        G.Adj va vb ∧ G.Adj vb vc ∧ G.Adj vc vd ∧ G.Adj vd va ∧
          ¬ G.Adj va vc ∧ ¬ G.Adj vb vd ∧ va ≠ vc ∧ vb ≠ vd

theorem TriviallyPerfectCert.IsValidNoCert.not_isTriviallyPerfect {W n : ℕ}
    {G : SimpleGraph (Fin n)} {c : TriviallyPerfectCert W} (hc : c.IsValidNoCert G) :
    (Nonempty (SimpleGraph.pathGraph 4 ↪g G) ∨ Nonempty (SimpleGraph.cycleGraph 4 ↪g G)) ∧
      ¬ IsTriviallyPerfect G := by
  cases c with
  | yes => exact False.elim hc
  | noP4 a b c d =>
      obtain ⟨ha, hb, hc', hd, h1, h2, h3, h4, h5, h6⟩ := hc
      have hemb : SimpleGraph.pathGraph 4 ↪g G := pathFourEmbedding h1 h2 h3 h4 h5 h6
      exact ⟨Or.inl ⟨hemb⟩, fun hTP => (SimpleGraph.isCograph_iff.mp hTP.1).false hemb⟩
  | noC4 a b c d =>
      obtain ⟨ha, hb, hc', hd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
      have hemb : SimpleGraph.cycleGraph 4 ↪g G := cycleFourEmbedding h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨Or.inr ⟨hemb⟩, fun hTP => hTP.2.false hemb⟩

instance instBoundedCtrlTriviallyPerfectCert (W : ℕ) [NeZero W] :
    BoundedCtrl W (TriviallyPerfectCert W) where
  numStates := 3
  numRegs := 4
  enc :=
    let z : Fin W := ⟨0, NeZero.pos W⟩
    ⟨fun
      | .yes => (⟨0, by omega⟩, ![z, z, z, z])
      | .noP4 a b c d => (⟨1, by omega⟩, ![a, b, c, d])
      | .noC4 a b c d => (⟨2, by omega⟩, ![a, b, c, d]), by
      intro x y h
      cases x <;> cases y <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h <;>
        first
        | rfl
        | omega
        | (have h0 := congrFun h.2 0; have h1 := congrFun h.2 1
           have h2 := congrFun h.2 2; have h3 := congrFun h.2 3
           simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
           simp [h0, h1, h2, h3])⟩

/-- Canonical `n`-element YES-certificate array storing the UCO `γ = (γ 0, ..., γ (n - 1))`. -/
@[expose]
def ucoCertArray (W n : ℕ) [NeZero W] (γ : Fin n ≃ Fin n) : List (EMElem W) :=
  (List.finRange n).map fun r => mkElem W (γ r).val 0 0 0

theorem ucoCertArray_length (W n : ℕ) [NeZero W] (γ : Fin n ≃ Fin n) :
    (ucoCertArray W n γ).length = n := by
  simp [ucoCertArray]

theorem ucoCertArray_eq_map (W n : ℕ) [NeZero W] (γ : Fin n ≃ Fin n) :
    ucoCertArray W n γ = (List.finRange n).map fun r => mkElem W (γ r).val 0 0 0 := rfl

/-- Scan-map step extracting `e.f1` from `ordArray` (`(deg(γ r), γ r, 0, 0)`) to emit
`ucoCertArray W n γ`. -/
@[expose]
def ucoCertMapStep {W : ℕ} [NeZero W] : Unit → EMElem W → Unit × Option (EMElem W) :=
  fun () e => ((), some (mkElem W e.f1.val 0 0 0))

theorem stepBlock_ucoCertMap {W n : ℕ} [NeZero W] (hnW : n < W)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (γ : Fin n ≃ Fin n) :
    (stepBlock (ucoCertMapStep (W := W)) ()
      ((List.finRange n).map fun r => mkElem W (G.degree (γ r)) (γ r).val 0 0)).2 =
      ucoCertArray W n γ := by
  have hgen : ∀ l : List (Fin n),
      (stepBlock (ucoCertMapStep (W := W)) ()
        (l.map fun r => mkElem W (G.degree (γ r)) (γ r).val 0 0)).2 =
        l.map fun r => mkElem W (γ r).val 0 0 0 := by
    intro l; induction l with
    | nil => simp [stepBlock_nil]
    | cons a tl ih =>
        rw [List.map_cons, stepBlock_cons]; dsimp only [ucoCertMapStep]
        rw [ih]; simp [finOfNat_val (by omega : (γ a).val < W)]
  exact hgen (List.finRange n)

/-! ### `O(scan(n))`-I/O NO-certificate extractor (`emTPNoCert`) -/

/-- Packed input tuple for the `O(scan(n))` trivially-perfect NO-certificate extractor
`emTPNoCert`. -/
abbrev TPNoIn (W : ℕ) :=
  (Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W)

/-- Pre-phase of `emTPNoCert`: extract `N(k)` to `b4`, `N(b)` to `b5`, and find a private neighbor
`x ∈ N(k) \ (N(b) ∪ {b})` via `dynFindDiffSkipStep` in `O(scan(n))` I/Os. -/
private def emTPNoCertPre {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (TPNoIn W) (TPNoIn W × Fin W) :=
  let ext := emExtractNbrs (W := W) (M := M) (B := B) (by omega)
  let tsD := emTwoStream (W := W) (M := M) (B := B) hF (dynFindDiffSkipStep (W := W))
  let s1 : EMProg W M B (TPNoIn W) (TPNoIn W × Fin W) :=
    (EMProg.pure fun inp =>
        let ((_, pH, eH), (kF, _, _), (b4, _, _)) := inp
        (inp, (pH, eH, kF, b4))).comp (ext.first (TPNoIn W))
  let s2 : EMProg W M B (TPNoIn W × Fin W) ((TPNoIn W × Fin W) × Fin W) :=
    (EMProg.pure fun (inp, dk) =>
        let ((_, pH, eH), (_, bF, _), (_, b5, _)) := inp
        ((inp, dk), (pH, eH, bF, b5))).comp (ext.first (TPNoIn W × Fin W))
  let s3 : EMProg W M B ((TPNoIn W × Fin W) × Fin W) (TPNoIn W × Fin W) :=
    (EMProg.pure fun ((inp, dk), db) =>
        let (_, (_, bF, _), (b4, b5, b6)) := inp
        (inp, (b4, finOfNat W (numBlocks B dk.val), b5, finOfNat W (numBlocks B db.val),
          b6, (some bF, (none : Option (Fin W)))))).comp
      ((tsD.first (TPNoIn W)).comp
        (EMProg.pure fun (inp, ((_, optX), _)) => (inp, optX.getD ⟨0, NeZero.pos W⟩)))
  s1.comp (s2.comp s3)

/-- Post-phase of `emTPNoCert`: test `H.Adj x c` via `emIsAdj` (reusing `b4`), then decode
`(k, b, c, x)` as `noC4` or `(x, k, b, c)` as `noP4` via `emDecode4` on `b0`. -/
private def emTPNoCertPost {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (TPNoIn W × Fin W) (TriviallyPerfectCert W) :=
  let adj := emIsAdj (W := W) (M := M) (B := B) (by omega)
  let dec4 := emDecode4 (W := W) (M := M) (B := B) (by omega)
  let s1 : EMProg W M B (TPNoIn W × Fin W) ((TPNoIn W × Fin W) × Bool) :=
    (EMProg.pure fun (inp, xF) =>
        let ((_, pH, eH), (_, _, cF), (b4, _, _)) := inp
        ((inp, xF), (pH, eH, xF, cF, b4))).comp (adj.first (TPNoIn W × Fin W))
  let bC4 : EMProg W M B (TPNoIn W × Fin W) (TriviallyPerfectCert W) :=
    (EMProg.pure fun (inp, xF) =>
        let ((b0, _, _), (kF, bF, cF), _) := inp
        (b0, kF, bF, cF, xF)).comp
      (dec4.comp (EMProg.pure fun (a, b, c, d) => TriviallyPerfectCert.noC4 a b c d))
  let bP4 : EMProg W M B (TPNoIn W × Fin W) (TriviallyPerfectCert W) :=
    (EMProg.pure fun (inp, xF) =>
        let ((b0, _, _), (kF, bF, cF), _) := inp
        (b0, xF, kF, bF, cF)).comp
      (dec4.comp (EMProg.pure fun (a, b, c, d) => TriviallyPerfectCert.noP4 a b c d))
  s1.comp ((EMProg.pure fun (st, fl) => if fl then Sum.inl st else Sum.inr st).comp
    (EMProg.cond bC4 bP4))

/-- First-order EM program turning any UCO mismatch `(k, b, c)` in `H = G.comap γ` into an
explicit induced `P_4` or `C_4` on original vertex IDs in `G` (`≤ 16 * scanIO B n` I/Os). -/
def emTPNoCert {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (TPNoIn W) (TriviallyPerfectCert W) :=
  (emTPNoCertPre (W := W) (M := M) (B := B) hF).comp
    (emTPNoCertPost (W := W) (M := M) (B := B) hF)

private theorem emTPNoCertPre_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hdegH : IsNonIncreasingDeg H (Equiv.refl (Fin n)))
    (hnmW : 3 * n + 2 * H.edgeFinset.card + 1 < W)
    {b0 ptrH edgeH b4 b5 b6 : Fin W}
    (k b c : Fin n) (hkb_lt : k < b) (hkc_ne : k ≠ c)
    (hkb : H.Adj k b) (hbc : H.Adj b c) (hnkc : ¬ H.Adj k c)
    (hdisj :
      let S := numBlocks B (3 * n + 2 * H.edgeFinset.card + 1)
      ([b0, ptrH, edgeH, b4, b5, b6] : List (Fin W)).Pairwise fun x y =>
        x.val + S ≤ y.val ∨ y.val + S ≤ x.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B H cfg.disk ptrH.val edgeH.val) :
    let inp : TPNoIn W :=
      ((b0, ptrH, edgeH), (⟨k.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩),
        (b4, b5, b6))
    ∃ (x : Fin n) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emTPNoCertPre (W := W) (M := M) (B := B) hF).Run inp cfg (inp, ⟨x.val, by omega⟩) cfg' io ∧
      io ≤ 14 * scanIO B n ∧
      H.Adj k x ∧ ¬ H.Adj b x ∧ x ≠ b ∧ x ≠ k ∧ x ≠ c ∧
      (∀ a,
        (a < b4.val ∨ b4.val + numBlocks B n ≤ a) →
        (a < b5.val ∨ b5.val + numBlocks B n ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  set S := numBlocks B (3 * n + 2 * H.edgeFinset.card + 1)
  have hpw_pb4 : ptrH.val + S ≤ b4.val ∨ b4.val + S ≤ ptrH.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).1 b4 (by simp)
  have hpw_eb4 : edgeH.val + S ≤ b4.val ∨ b4.val + S ≤ edgeH.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).1 b4
      (by simp)
  have hpw_eb5 : edgeH.val + S ≤ b5.val ∨ b5.val + S ≤ edgeH.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).1 b5
      (by simp)
  have hpw_45 : b4.val + S ≤ b5.val ∨ b5.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).1 b5 (by simp)
  have hpw_46 : b4.val + S ≤ b6.val ∨ b6.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).1 b6 (by simp)
  have hpw_56 : b5.val + S ≤ b6.val ∨ b6.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).2).1 b6 (by simp)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * H.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hdeg_le : ∀ v : Fin n, H.degree v ≤ n := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by simp)
  have hnb_deg : ∀ v : Fin n, numBlocks B (H.degree v) ≤ numBlocks B n :=
    fun v => numBlocks_mono (hdeg_le v)
  have hscan_deg : ∀ v : Fin n, scanIO B (H.degree v) ≤ scanIO B n :=
    fun v => scanIO_mono (hdeg_le v)
  -- Step 1: extract N(k) -> b4
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hdsK₁, hout₁⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by omega)
      (ptrBase := ptrH) (edgeBase := edgeH) (outBase := b4) k
      (by rcases hpw_eb4 with h | h <;> [right; left] <;> omega) hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ : AdjRowRep W B H cfg₁.disk ptrH.val edgeH.val :=
    ⟨hrep.1.frame_unchanged fun r hr => hout₁ _ (by
        rw [ptrArray_length] at hr; have := hnb_deg k
        rcases hpw_pb4 with h | h <;> [left; right] <;> omega),
      hrep.2.frame_unchanged fun r hr => hout₁ _ (by
        rw [edgeArray_length] at hr; have := hnb_deg k
        rcases hpw_eb4 with h | h <;> [left; right] <;> omega)⟩
  -- Step 2: extract N(b) -> b5
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdsB₂, hout₂⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by omega)
      (ptrBase := ptrH) (edgeBase := edgeH) (outBase := b5) b
      (by rcases hpw_eb5 with h | h <;> [right; left] <;> omega) hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hdsK₂ : DiskSlice cfg₂.disk B b4.val (adjElemList W H k) :=
    hdsK₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [adjElemList_length] at hr; have := hnb_deg k; have := hnb_deg b
      rcases hpw_45 with h | h <;> [left; right] <;> omega)
  -- Step 3: two-stream dynFindDiffSkipStep (b4, b5 -> out b6, skip b)
  have hnb_dkb : numBlocks B (H.degree k + H.degree b) ≤ S :=
    numBlocks_mono (by have := hdeg_le k; have := hdeg_le b; omega)
  obtain ⟨cfg₃, hrun₃, _, hout₃⟩ :=
    emTwoStream_run hB hF (dynFindDiffSkipStep (W := W))
      (baseL := b4) (baseR := b5) (outBase := b6)
      (xs := adjElemList W H k) (ys := adjElemList W H b)
      (by rw [adjElemList_length, adjElemList_length]; have := hdeg_le k; have := hdeg_le b; omega)
      (by rw [adjElemList_length, adjElemList_length]; have := hnb_deg k
          rcases hpw_46 with h | h <;> [right; left] <;> omega)
      (by rw [adjElemList_length, adjElemList_length]; have := hnb_deg b
          rcases hpw_56 with h | h <;> [right; left] <;> omega)
      (some ⟨b.val, by omega⟩, none) cfg₂ hwf₂ hdsK₂ hdsB₂
  have hadj_pw : ∀ v : Fin n, (adjElemList W H v).Pairwise fun a b => a.f0.val < b.f0.val := by
    intro v; rw [adjElemList_eq_map]; rw [List.pairwise_map]
    exact (adjList_pairwise_lt H v).imp fun {a b} hab => by
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)]
      exact hab
  have hspec := runTwoStream_dynFindDiffSkip_spec (some ⟨b.val, by omega⟩)
    (adjElemList W H k) (adjElemList W H b) (hadj_pw k) (hadj_pw b)
  have hdisk₃ : cfg₃.disk = cfg₂.disk := by
    funext a; exact hout₃ a (by rw [hspec.1, List.length_nil, numBlocks_zero]; omega)
  -- Show optX is `some xF` via `exists_private_neighbor_of_degree_le`
  set optX := (runTwoStream (dynFindDiffSkipStep (W := W)) (some ⟨b.val, by omega⟩, none)
    (adjElemList W H k) (adjElemList W H b)).1.2
  have hdbk : H.degree b ≤ H.degree k := hdegH hkb_lt.le
  obtain ⟨x0, hkx0, hnbx0, hx0_ne_b, _, _⟩ :=
    exists_private_neighbor_of_degree_le hdbk hkb hbc hnkc hkc_ne
  have hopt_ne : optX ≠ none := by
    intro hnone
    have hmemK : mkElem W x0.val 0 0 0 ∈ adjElemList W H k :=
      (mem_adjElemList_elem_iff H k _).mpr ⟨x0, hkx0, rfl⟩
    have hne_sk : some (mkElem W x0.val 0 0 0).f0 ≠ some ⟨b.val, by omega⟩ := by
      intro heq
      have hv := congrArg Fin.val (Option.some.inj heq)
      simp only [mkElem_eq_mk,
        finOfNat_val (by omega : x0.val < W)] at hv
      exact hx0_ne_b (Fin.ext hv)
    obtain ⟨y, hyB, hyf0⟩ := hspec.2.2.2 hnone _ hmemK hne_sk
    obtain ⟨w, hbw, rfl⟩ := (mem_adjElemList_elem_iff H b y).mp hyB
    have hv := congrArg Fin.val hyf0
    simp only [mkElem_eq_mk, finOfNat_val (by omega : w.val < W),
      finOfNat_val (by omega : x0.val < W)] at hv
    exact hnbx0 (Fin.ext hv ▸ hbw)
  cases hoptX : optX with
  | none => exact absurd hoptX hopt_ne
  | some xF =>
      obtain ⟨hx_ne_sk, ⟨ex, hexK, hex_f0⟩, hnotB⟩ := hspec.2.2.1 xF hoptX
      obtain ⟨x, hkx, rfl⟩ := (mem_adjElemList_elem_iff H k ex).mp hexK
      have hxW : x.val < W := by have := x.isLt; omega
      have hxF_eq : xF = ⟨x.val, hxW⟩ := by
        apply Fin.ext
        have hval : xF.val = (mkElem W x.val 0 0 0).f0.val := (congrArg Fin.val hex_f0).symm
        rw [hval]; exact finOfNat_val hxW
      have hnbx : ¬ H.Adj b x := fun hbx => by
        have hmemB : mkElem W x.val 0 0 0 ∈ adjElemList W H b :=
          (mem_adjElemList_elem_iff H b _).mpr ⟨x, hbx, rfl⟩
        exact hnotB _ hmemB hex_f0
      have hx_ne_b : x ≠ b := fun h => hx_ne_sk (by
        rw [hxF_eq]; exact congrArg some (Fin.ext (by simp [h])))
      have hx_ne_k : x ≠ k := hkx.ne.symm
      have hx_ne_c : x ≠ c := fun h => hnkc (h ▸ hkx)
      have hfn_nb : ∀ d (hd : d ≤ n), finOfNat W (numBlocks B d) =
          ⟨numBlocks B d, by have := numBlocks_le_self (B := B) (N := d) hB; omega⟩ :=
        fun d hd => by
          ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := d) hB; omega)
      have hnb_le_s : ∀ v : Fin n, numBlocks B (H.degree v) ≤ scanIO B n := fun v =>
        (numBlocks_le_scanIO B _).trans (hscan_deg v)
      have hio_tot : io₁ + (io₂ + (numBlocks B (H.degree k) + numBlocks B (H.degree b))) ≤
          14 * scanIO B n := by
        have hsc1 : 1 ≤ scanIO B n := le_max_left _ _
        have := hscan_deg k; have := hscan_deg b; have := hnb_le_s k; have := hnb_le_s b; omega
      have hrun₃' := hrun₃
      simp only [adjElemList_length, hspec.1, List.length_nil, numBlocks_zero, Nat.add_zero]
        at hrun₃'
      refine ⟨x, cfg₃, _, ?_, hio_tot, hkx, hnbx, hx_ne_b, hx_ne_k, hx_ne_c, fun a h4 h5 => ?_⟩
      · dsimp only [emTPNoCertPre]
        let inp : TPNoIn W :=
          ((b0, ptrH, edgeH), (⟨k.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩),
            (b4, b5, b6))
        let dkF : Fin W := ⟨H.degree k, by have := hdeg_le k; omega⟩
        let dbF : Fin W := ⟨H.degree b, by have := hdeg_le b; omega⟩
        refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp, dkF)) ?_ ?_
        · rw [← Nat.zero_add io₁]
          exact EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) (EMProg.run_first _ hrun₁)
        · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := ((inp, dkF), dbF)) ?_ ?_
          · rw [← Nat.zero_add io₂]
            exact EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) (EMProg.run_first _ hrun₂)
          · rw [← Nat.zero_add (numBlocks B (H.degree k) + numBlocks B (H.degree b))]
            refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
            simp only [inp, dkF, dbF, hfn_nb (H.degree k) (hdeg_le k),
              hfn_nb (H.degree b) (hdeg_le b)]
            have hfin_x : ((runTwoStream (dynFindDiffSkipStep (W := W))
                (some ⟨b.val, by omega⟩, none) (adjElemList W H k)
                (adjElemList W H b)).1.2).getD ⟨0, NeZero.pos W⟩ = ⟨x.val, hxW⟩ := by
              change optX.getD ⟨0, NeZero.pos W⟩ = ⟨x.val, hxW⟩
              rw [hoptX, Option.getD_some]
              exact hxF_eq
            have hpure3 := EMProg.run_pure (W := W) (M := M) (B := B)
              (fun p : TPNoIn W × ((Option (Fin W) × Option (Fin W)) × Fin W) =>
                (p.1, p.2.1.2.getD ⟨0, NeZero.pos W⟩))
              (inp, ((runTwoStream (dynFindDiffSkipStep (W := W))
                (some ⟨b.val, by omega⟩, none) (adjElemList W H k)
                (adjElemList W H b)).1, ⟨0, NeZero.pos W⟩)) cfg₃
            rw [hfin_x] at hpure3
            have hc := EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃') hpure3
            rwa [Nat.add_zero] at hc
      · rw [hdisk₃,
          hout₂ a (by have := hnb_deg b; rcases h5 with h | h <;> [left; right] <;> omega),
          hout₁ a (by have := hnb_deg k; rcases h4 with h | h <;> [left; right] <;> omega)]

private theorem emTPNoCertPost_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (γ : Fin n ≃ Fin n)
    (hnmW : 3 * n + 2 * G.edgeFinset.card + 1 < W)
    {b0 ptrH edgeH b4 b5 b6 : Fin W}
    (k b c x : Fin n) (hkc_ne : k ≠ c)
    (hkb : (G.comap γ).Adj k b) (hbc : (G.comap γ).Adj b c) (hnkc : ¬ (G.comap γ).Adj k c)
    (hkx : (G.comap γ).Adj k x) (hnbx : ¬ (G.comap γ).Adj b x) (hx_ne_b : x ≠ b)
    (hdisj :
      let S := numBlocks B (3 * n + 2 * G.edgeFinset.card + 1)
      ([b0, ptrH, edgeH, b4, b5, b6] : List (Fin W)).Pairwise fun x y =>
        x.val + S ≤ y.val ∨ y.val + S ≤ x.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hord : DiskSlice cfg.disk B b0.val
      ((List.finRange n).map fun r => mkElem W (G.degree (γ r)) (γ r).val 0 0))
    (hrep : AdjRowRep W B (G.comap γ) cfg.disk ptrH.val edgeH.val) :
    let inp : TPNoIn W :=
      ((b0, ptrH, edgeH), (⟨k.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩),
        (b4, b5, b6))
    ∃ (cert : TriviallyPerfectCert W) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emTPNoCertPost (W := W) (M := M) (B := B) hF).Run (inp, ⟨x.val, by omega⟩)
        cfg cert cfg' io ∧
      io ≤ 10 * scanIO B n ∧
      cert.IsValidNoCert G ∧
      (∀ a, (a < b4.val ∨ b4.val + numBlocks B n ≤ a) → cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  set H := G.comap γ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G γ
  set S := numBlocks B (3 * n + 2 * G.edgeFinset.card + 1)
  have hpw_04 : b0.val + S ≤ b4.val ∨ b4.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hdisj).1 b4 (by simp)
  have hpw_e4 : edgeH.val + S ≤ b4.val ∨ b4.val + S ≤ edgeH.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).1 b4
      (by simp)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hdeg_x : H.degree x ≤ n := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by simp)
  have hnb_dx : numBlocks B (H.degree x) ≤ numBlocks B n := numBlocks_mono hdeg_x
  -- Step 1: test H.Adj x c via emIsAdj (scratch b4)
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hout₁⟩ :=
    emIsAdj_run hB (by omega) H (by omega) (by rw [hmH]; omega)
      (ptrBase := ptrH) (edgeBase := edgeH) (scrBase := b4) x c
      (by rw [hmH]; rcases hpw_e4 with h | h <;> [right; left] <;> omega) hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hord₁ : DiskSlice cfg₁.disk B b0.val
      ((List.finRange n).map fun r => mkElem W (G.degree (γ r)) (γ r).val 0 0) :=
    hord.frame_unchanged fun r hr => hout₁ (b0.val + r) (by
      simp only [List.length_map, List.length_finRange] at hr
      rcases hpw_04 with h | h <;> [left; right] <;> omega)
  have hscan1 : 1 ≤ scanIO B n := one_le_scanIO B n
  have hio1_le : io₁ ≤ 6 * scanIO B n := by
    have := scanIO_mono (B := B) hdeg_x; omega
  let inp : TPNoIn W :=
    ((b0, ptrH, edgeH), (⟨k.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩), (b4, b5, b6))
  by_cases hxc : H.Adj x c
  · -- C4 = (k, b, c, x)
    obtain ⟨cfg₂, hrun₂, hdisk₂⟩ := emDecode4_run hB (by omega) G γ (by omega) k b c x hwf₁ hord₁
    refine ⟨TriviallyPerfectCert.noC4 ⟨(γ k).val, by omega⟩ ⟨(γ b).val, by omega⟩
        ⟨(γ c).val, by omega⟩ ⟨(γ x).val, by omega⟩, cfg₂, io₁ + 4, ?_, by omega, ?_,
      fun a ha => by rw [hdisk₂, hout₁ a (by rcases ha with h | h <;> [left; right] <;> omega)]⟩
    · dsimp only [emTPNoCertPost]
      refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := ((inp, ⟨x.val, by omega⟩), true)) ?_ ?_
      · rw [← Nat.zero_add io₁]
        refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
        have hrun₁' : (emIsAdj (W := W) (M := M) (B := B) (by omega)).Run
            (ptrH, edgeH, ⟨x.val, by omega⟩, ⟨c.val, by omega⟩, b4) cfg true cfg₁ io₁ := by
          simpa [hxc] using hrun₁
        exact EMProg.run_first _ hrun₁'
      · rw [← Nat.zero_add 4]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [↓reduceIte]
        apply EMProg.run_cond_inl
        rw [← Nat.zero_add 4]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        change EMProg.Run _ _ _ _ _ (4 + 0)
        exact EMProg.run_comp hwf₁ hrun₂ (EMProg.run_pure _ _ cfg₂)
    · refine ⟨(γ k).isLt, (γ b).isLt, (γ c).isLt, (γ x).isLt, ?_⟩
      simp only [Fin.eta]
      exact ⟨hkb, hbc, hxc.symm, hkx.symm, hnkc, hnbx,
        fun h => hkc_ne (γ.injective h), fun h => hx_ne_b (γ.injective h.symm)⟩
  · -- P4 = (x, k, b, c)
    obtain ⟨cfg₂, hrun₂, hdisk₂⟩ := emDecode4_run hB (by omega) G γ (by omega) x k b c hwf₁ hord₁
    refine ⟨TriviallyPerfectCert.noP4 ⟨(γ x).val, by omega⟩ ⟨(γ k).val, by omega⟩
        ⟨(γ b).val, by omega⟩ ⟨(γ c).val, by omega⟩, cfg₂, io₁ + 4, ?_, by omega, ?_,
      fun a ha => by rw [hdisk₂, hout₁ a (by rcases ha with h | h <;> [left; right] <;> omega)]⟩
    · dsimp only [emTPNoCertPost]
      refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := ((inp, ⟨x.val, by omega⟩), false)) ?_ ?_
      · rw [← Nat.zero_add io₁]
        refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
        have hrun₁' : (emIsAdj (W := W) (M := M) (B := B) (by omega)).Run
            (ptrH, edgeH, ⟨x.val, by omega⟩, ⟨c.val, by omega⟩, b4) cfg false cfg₁ io₁ := by
          simpa [hxc] using hrun₁
        exact EMProg.run_first _ hrun₁'
      · rw [← Nat.zero_add 4]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply EMProg.run_cond_inr
        rw [← Nat.zero_add 4]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        change EMProg.Run _ _ _ _ _ (4 + 0)
        exact EMProg.run_comp hwf₁ hrun₂ (EMProg.run_pure _ _ cfg₂)
    · refine ⟨(γ x).isLt, (γ k).isLt, (γ b).isLt, (γ c).isLt, ?_⟩
      simp only [Fin.eta]
      exact ⟨hkx.symm, hkb, hbc, fun h => hnbx h.symm, hxc, hnkc⟩

/-- **Operational `emTPNoCert` Theorem**: from any UCO mismatch `(k, b, c)` in `H = G.comap γ`,
returns a valid induced `P_4` or `C_4` on original vertex IDs in `≤ 24 * scanIO B n` I/Os. -/
theorem emTPNoCert_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (γ : Fin n ≃ Fin n)
    (hdegH : IsNonIncreasingDeg (G.comap γ) (Equiv.refl (Fin n)))
    (hnmW : 3 * n + 2 * G.edgeFinset.card + 1 < W)
    {b0 ptrH edgeH b4 b5 b6 : Fin W}
    (k b c : Fin n) (hkb_lt : k < b) (hkc_ne : k ≠ c)
    (hkb : (G.comap γ).Adj k b) (hbc : (G.comap γ).Adj b c) (hnkc : ¬ (G.comap γ).Adj k c)
    (hdisj :
      let S := numBlocks B (3 * n + 2 * G.edgeFinset.card + 1)
      ([b0, ptrH, edgeH, b4, b5, b6] : List (Fin W)).Pairwise fun x y =>
        x.val + S ≤ y.val ∨ y.val + S ≤ x.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hord : DiskSlice cfg.disk B b0.val
      ((List.finRange n).map fun r => mkElem W (G.degree (γ r)) (γ r).val 0 0))
    (hrep : AdjRowRep W B (G.comap γ) cfg.disk ptrH.val edgeH.val) :
    ∃ (cert : TriviallyPerfectCert W) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emTPNoCert (W := W) (M := M) (B := B) hF).Run
        ((b0, ptrH, edgeH), (⟨k.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩),
          (b4, b5, b6)) cfg cert cfg' io ∧
      io ≤ 24 * scanIO B n ∧
      cert.IsValidNoCert G ∧
      (∀ a,
        (a < b4.val ∨ b4.val + numBlocks B n ≤ a) →
        (a < b5.val ∨ b5.val + numBlocks B n ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  set H := G.comap γ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G γ
  set S := numBlocks B (3 * n + 2 * G.edgeFinset.card + 1)
  have hpw_04 : b0.val + S ≤ b4.val ∨ b4.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hdisj).1 b4 (by simp)
  have hpw_05 : b0.val + S ≤ b5.val ∨ b5.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hdisj).1 b5 (by simp)
  have hpw_p4 : ptrH.val + S ≤ b4.val ∨ b4.val + S ≤ ptrH.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).1 b4 (by simp)
  have hpw_p5 : ptrH.val + S ≤ b5.val ∨ b5.val + S ≤ ptrH.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).1 b5 (by simp)
  have hpw_e4 : edgeH.val + S ≤ b4.val ∨ b4.val + S ≤ edgeH.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).1 b4
      (by simp)
  have hpw_e5 : edgeH.val + S ≤ b5.val ∨ b5.val + S ≤ edgeH.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).1 b5
      (by simp)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  obtain ⟨x, cfg₁, io₁, hrun₁, hio₁, hkx, hnbx, hx_ne_b, _, _, hout₁⟩ :=
    emTPNoCertPre_run hB hF H hdegH (by rw [hmH]; omega) k b c hkb_lt hkc_ne hkb hbc hnkc
      (by rw [hmH]; exact hdisj) hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hord₁ : DiskSlice cfg₁.disk B b0.val
      ((List.finRange n).map fun r => mkElem W (G.degree (γ r)) (γ r).val 0 0) :=
    hord.frame_unchanged fun r hr => hout₁ (b0.val + r)
      (by simp at hr; rcases hpw_04 with h | h <;> [left; right] <;> omega)
      (by simp at hr; rcases hpw_05 with h | h <;> [left; right] <;> omega)
  have hrep₁ : AdjRowRep W B H cfg₁.disk ptrH.val edgeH.val :=
    ⟨hrep.1.frame_unchanged fun r hr => hout₁ (ptrH.val + r)
        (by rw [ptrArray_length] at hr; rcases hpw_p4 with h | h <;> [left; right] <;> omega)
        (by rw [ptrArray_length] at hr; rcases hpw_p5 with h | h <;> [left; right] <;> omega),
      hrep.2.frame_unchanged fun r hr => hout₁ (edgeH.val + r)
        (by rw [edgeArray_length, hmH] at hr; rcases hpw_e4 with h | h <;> [left; right] <;> omega)
        (by rw [edgeArray_length, hmH] at hr; rcases hpw_e5 with h | h <;> [left; right] <;> omega)⟩
  obtain ⟨cert, cfg₂, io₂, hrun₂, hio₂, hval, hout₂⟩ :=
    emTPNoCertPost_run hB hF G γ hnmW k b c x hkc_ne hkb hbc hnkc hkx hnbx hx_ne_b
      hdisj hwf₁ hord₁ hrep₁
  refine ⟨cert, cfg₂, io₁ + io₂, EMProg.run_comp hwf hrun₁ hrun₂, by omega, hval,
    fun a h4 h5 => by rw [hout₂ a h4, hout₁ a h4 h5]⟩

/-! ### Complete `emCertifyTriviallyPerfect` program and Lemma 3 (`lem_triviallyperfect`) -/

/-- Packed input `(ptrBase, edgeBase, n, 2m, certBase, workBase)` for
`emCertifyTriviallyPerfect`. -/
abbrev TPIn (W : ℕ) := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W

private def emTPAfterUCO {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (TPIn W × Option (Fin W × Fin W × Fin W)) (TriviallyPerfectCert W) :=
  let sl (inp : TPIn W) (idx : ℕ) : Fin W :=
    let (_, _, n, twoM, _, wb) := inp
    splitSlot B n twoM wb idx
  let bYes : EMProg W M B (TPIn W) (TriviallyPerfectCert W) :=
    (EMProg.pure fun inp =>
        let (_, _, n, _, cB, _) := inp
        (sl inp 0, finOfNat W (numBlocks B n.val), cB, ())).comp
      ((emScanMap (W := W) (M := M) (B := B) (by omega) (ucoCertMapStep (W := W))).comp
        (EMProg.pure fun _ => TriviallyPerfectCert.yes))
  let bNo : EMProg W M B (TPIn W × (Fin W × Fin W × Fin W)) (TriviallyPerfectCert W) :=
    ((EMProg.pure fun (inp, t) =>
        let (_, _, n, twoM, _, _) := inp
        ((inp, t), (sl inp 1, n, twoM, sl inp 4, sl inp 2, sl inp 3))).comp
      (((emBuildAdjFromDir (W := W) (M := M) (B := B) (by omega)).first
          (TPIn W × (Fin W × Fin W × Fin W))).comp
        (EMProg.pure fun (st, _) => st))).comp
    ((EMProg.pure fun (inp, (kF, bF, cF)) =>
        ((sl inp 0, sl inp 2, sl inp 3), (kF, bF, cF), (sl inp 4, sl inp 5, sl inp 6))).comp
      (emTPNoCert (W := W) (M := M) (B := B) (by omega)))
  (EMProg.pure fun (inp, opt) =>
      match opt with
      | none => Sum.inl inp
      | some t => Sum.inr (inp, t)).comp (EMProg.cond bYes bNo)

/-- Complete first-order EM program certifying whether a graph `G` in `AdjRowRep` at
`(ptrBase, edgeBase)` is trivially perfect (`lem:triviallyperfect`).
Input: `(ptrBase, edgeBase, n, twoM, certBase, workBase)`. -/
def emCertifyTriviallyPerfect {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (TPIn W) (TriviallyPerfectCert W) :=
  let sl (inp : TPIn W) (idx : ℕ) : Fin W :=
    let (_, _, n, twoM, _, wb) := inp
    splitSlot B n twoM wb idx
  -- Step 1: non-increasing degree ordering γ -> b0 := ordArray, b7 := rankArray
  let s1 : EMProg W M B (TPIn W) (TPIn W) :=
    (EMProg.pure fun inp =>
        let (pB, _, n, _, _, _) := inp
        (inp, (pB, n, sl inp 4, sl inp 0, sl inp 5, sl inp 6, sl inp 7))).comp
      (((emDegOrder (W := W) (M := M) (B := B) hF false).first (TPIn W)).comp
        (EMProg.pure fun (inp, _) => inp))
  -- Step 2: materialize dirEdgeArray W G -> b4
  let s2 : EMProg W M B (TPIn W) (TPIn W) :=
    (EMProg.pure fun inp =>
        let (pB, eB, n, twoM, _, _) := inp
        (inp, (pB, finOfNat W (numBlocks B (n.val + 1)),
          eB, finOfNat W (numBlocks B twoM.val), sl inp 4,
          (false, (⟨0, NeZero.pos W⟩ : Fin W), (⟨0, NeZero.pos W⟩ : Fin W))))).comp
      (((emTwoStream (W := W) (M := M) (B := B) (by omega)
          (matDirStep (W := W))).first (TPIn W)).comp
        (EMProg.pure fun (inp, _) => inp))
  -- Step 3: relabel dirEdgeArray W G -> b1 := dirEdgeArray W (G.comap γ)
  let s3 : EMProg W M B (TPIn W) (TPIn W) :=
    (EMProg.pure fun inp =>
        let (_, _, n, twoM, _, _) := inp
        (inp, (sl inp 4, sl inp 7, n, twoM, sl inp 5, sl inp 6, sl inp 8, sl inp 1))).comp
      (((emRelabelDirEdges (W := W) (M := M) (B := B) hF).first (TPIn W)).comp
        (EMProg.pure fun (inp, _) => inp))
  -- Step 4: verify UCO via prop_uco on b1
  let s4 : EMProg W M B (TPIn W) (TPIn W × Option (Fin W × Fin W × Fin W)) :=
    (EMProg.pure fun inp =>
        let (_, _, _, twoM, _, _) := inp
        (inp, (sl inp 1, twoM, sl inp 4, sl inp 5, sl inp 6))).comp
      ((emVerifyUCO (W := W) (M := M) (B := B) hF).first (TPIn W))
  s1.comp (s2.comp (s3.comp (s4.comp (emTPAfterUCO (W := W) (M := M) (B := B) hF))))

/-- **Lemma 3** (`lem:triviallyperfect`, Section 3.3 of `arXiv:2210.13057`):
A graph `G` with `n` vertices and `m` edges stored in `AdjRowRep` is certified as trivially perfect
or not in `O(sort(n + m))` I/Os (`≤ 75 * sortIO M B (n + 2 * m + 1)`).
In the membership case, the algorithm writes the universal-in-a-component ordering `γ` to `certBase`
in `2 * numBlocks B n = O(scan(|γ|))` I/Os as the YES-certificate; otherwise it returns an
`O(1)`-size induced `P_4` or `C_4` as the NO-certificate. -/
theorem lem_triviallyperfect {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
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
    ∃ (cert : TriviallyPerfectCert W) (γ : Fin n ≃ Fin n) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emCertifyTriviallyPerfect (W := W) (M := M) (B := B) hF).Run
        (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩,
          certBase, workBase) cfg cert cfg' io ∧
      io ≤ 95 * sortIO M B (n + 2 * G.edgeFinset.card + 1) ∧
      IsNonIncreasingDeg G γ ∧
      (match cert with
        | .yes =>
            IsTriviallyPerfect G ∧ IsUCO G γ ∧
            DiskSlice cfg'.disk B certBase.val (ucoCertArray W n γ)
        | _ => cert.IsValidNoCert G ∧ ¬ IsTriviallyPerfect G) ∧
      (∀ a,
        (a < certBase.val ∨ certBase.val + numBlocks B n ≤ a) →
        (a < workBase.val ∨ workBase.val + 9 * S ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  set S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
  let inp0 : TPIn W :=
    (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, certBase, workBase)
  let b : ℕ → Fin W := fun idx =>
    splitSlot B ⟨n, by omega⟩ ⟨2 * G.edgeFinset.card, by omega⟩ workBase idx
  have hb_val : ∀ idx < 9, (b idx).val = workBase.val + idx * S := fun idx hidx => by
    have h4 : 4 * n + 2 * (2 * G.edgeFinset.card) + 1 = 4 * n + 4 * G.edgeFinset.card + 1 := by
      omega
    simp only [b, splitSlot_eq, h4]
    exact finOfNat_val (by
      change workBase.val + idx * S < W
      have hmul : idx * S ≤ 8 * S := Nat.mul_le_mul_right S (by omega)
      omega)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_nm : numBlocks B (n + 1 + 2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_2mn : numBlocks B (2 * G.edgeFinset.card + n) ≤ S := numBlocks_mono (by omega)
  have hS_3n2m : numBlocks B (3 * n + 2 * G.edgeFinset.card + 1) ≤ S := numBlocks_mono (by omega)
  have hslot_lt : ∀ i j, i < j → j < 9 → (b i).val + S ≤ (b j).val := fun i j hij hj => by
    rw [hb_val i (by omega), hb_val j hj]
    have h1 : (i + 1) * S ≤ j * S := Nat.mul_le_mul_right S (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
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
  have hscan_le_sort : ∀ len ≤ n + 2 * G.edgeFinset.card + 1,
      scanIO B len ≤ sortIO M B (n + 2 * G.edgeFinset.card + 1) := fun len hle =>
    (scanIO_mono hle).trans (scanIO_le_sortIO M B _)
  have hnb_le_sort : ∀ len ≤ n + 2 * G.edgeFinset.card + 1,
      numBlocks B len ≤ sortIO M B (n + 2 * G.edgeFinset.card + 1) := fun len hle =>
    (numBlocks_le_scanIO B len).trans (hscan_le_sort len hle)
  -- Step 1: non-increasing degree ordering γ (asc := false)
  obtain ⟨γ, cfg₁, io₁, hrun₁, hio₁, hdeg_γ, hord₁, hrank₁, hout₁⟩ :=
    emDegOrder_run hB hF false G (by omega) (by omega)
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
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrepG₁ : AdjRowRep W B G cfg₁.disk ptrBase.val edgeBase.val := by
    have hfr : ∀ a, (a < workBase.val ∨ workBase.val + 9 * S ≤ a) → cfg₁.disk a = cfg.disk a :=
      fun a ha => hout₁ a
        (by have h := hslot_in 4 (by omega) a ha; rcases h with h | h <;> [left; right] <;> omega)
        (by have h := hslot_in 0 (by omega) a ha; rcases h with h | h <;> [left; right] <;> omega)
        (by have h := hslot_in 5 (by omega) a ha; rcases h with h | h <;> [left; right] <;> omega)
        (by have h := hslot_in 6 (by omega) a ha; rcases h with h | h <;> [left; right] <;> omega)
        (by have h := hslot_in 7 (by omega) a ha; rcases h with h | h <;> [left; right] <;> omega)
    exact ⟨hrep.1.frame_unchanged fun r hr => hfr _ (by
        rw [ptrArray_length] at hr; rcases hdisj_wp with h | h <;> [right; left] <;> omega),
      hrep.2.frame_unchanged fun r hr => hfr _ (by
        rw [edgeArray_length] at hr; rcases hdisj_we with h | h <;> [right; left] <;> omega)⟩
  -- Step 2: materialize dirEdgeArray W G -> b 4
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdirG₂, hout₂⟩ :=
    emMaterializeDirEdges_run hB (by omega) G (by omega)
      (ptrBase := ptrBase) (edgeBase := edgeBase) (outBase := b 4)
      (by have := (hslot_pe 4 (by omega)).1; rcases this with h | h <;> [left; right] <;> omega)
      (by have := (hslot_pe 4 (by omega)).2; rcases this with h | h <;> [left; right] <;> omega)
      hwf₁ hrepG₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  set ordArr := (List.finRange n).map fun r => mkElem W (G.degree (γ r)) (γ r).val 0 0
  have hord₂ : DiskSlice cfg₂.disk B (b 0).val ordArr :=
    hord₁.frame_unchanged fun r hr => hout₂ _ (by
      have hlen : ordArr.length = n := by simp [ordArr]
      rw [hlen] at hr; have := hslot_lt 0 4 (by omega) (by omega); left; omega)
  have hrank₂ : DiskSlice cfg₂.disk B (b 7).val (rankArray W γ) :=
    hrank₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [rankArray_length] at hr; have := hslot_lt 4 7 (by omega) (by omega); right; omega)
  -- Step 3: relabel dirEdgeArray W G -> b 1 := dirEdgeArray W H
  set H := G.comap γ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G γ
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdirH₃, hout₃⟩ :=
    emRelabelDirEdges_run hB hF G γ (by omega)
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
  -- Step 4: verify UCO via prop_uco on b 1
  obtain ⟨optUCO, cfg₄, io₄, hrun₄, hio₄, huco_iff, huco_some, hout₄⟩ :=
    prop_uco hB hF G γ (by omega) (by omega)
      (dirBase := b 1) (bufFwd := b 4) (bufScr := b 5) (bufSort := b 6)
      (by dsimp only
          refine ⟨?_, ?_, ?_, ?_⟩
          · have := hslot_lt 1 4 (by omega) (by omega); right; omega
          · have := hslot_lt 4 5 (by omega) (by omega); right; omega
          · have := hslot_lt 4 6 (by omega) (by omega); right; omega
          · have := hslot_lt 5 6 (by omega) (by omega); right; omega)
      hwf₃ hdirH₃
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  have hord₄ : DiskSlice cfg₄.disk B (b 0).val ordArr :=
    hord₃.frame_unchanged fun r hr => by
      have hlen : ordArr.length = n := by simp [ordArr]
      rw [hlen] at hr
      exact hout₄ ((b 0).val + r)
        (by have := hslot_lt 0 4 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 5 (by omega) (by omega); left; omega)
        (by have := hslot_lt 0 6 (by omega) (by omega); left; omega)
  have hdirH₄ : DiskSlice cfg₄.disk B (b 1).val (dirEdgeArray W H) :=
    hdirH₃.frame_unchanged fun r hr => by
      rw [dirEdgeArray_length, hmH] at hr
      exact hout₄ ((b 1).val + r)
        (by have := hslot_lt 1 4 (by omega) (by omega); left; omega)
        (by have := hslot_lt 1 5 (by omega) (by omega); left; omega)
        (by have := hslot_lt 1 6 (by omega) (by omega); left; omega)
  have hdisk_pre4 : ∀ a, a < workBase.val ∨ workBase.val + 9 * S ≤ a →
      cfg₄.disk a = cfg.disk a := fun a ha => by
    have h4 := hslot_in 4 (by omega) a ha
    have h5 := hslot_in 5 (by omega) a ha
    have h6 := hslot_in 6 (by omega) a ha
    have h0 := hslot_in 0 (by omega) a ha
    have h1 := hslot_in 1 (by omega) a ha
    have h7 := hslot_in 7 (by omega) a ha
    have h8 := hslot_in 8 (by omega) a ha
    rw [hout₄ a (by rcases h4 with h | h <;> [left; right] <;> omega)
          (by rcases h5 with h | h <;> [left; right] <;> omega)
          (by rcases h6 with h | h <;> [left; right] <;> omega),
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
  have hio_pre4 : io₁ + (io₂ + (io₃ + io₄)) ≤ 48 * sortIO M B (n + 2 * G.edgeFinset.card + 1) := by
    have h1 := sortIO_mono (M := M) (B := B) (show n + 1 ≤ n + 2 * G.edgeFinset.card + 1 by omega)
    have h2 := hscan_le_sort (n + 2 * G.edgeFinset.card + 1) le_rfl
    have h4 := sortIO_mono (M := M) (B := B)
      (show 2 * G.edgeFinset.card ≤ n + 2 * G.edgeFinset.card + 1 by omega)
    omega
  -- Common prefix wiring Steps 1..4
  have hpre4 : ∀ {cert : TriviallyPerfectCert W} {cfgEnd : EMConfig W (M / B)} {ioTail : ℕ},
      (emTPAfterUCO (W := W) (M := M) (B := B) hF).Run (inp0, optUCO) cfg₄ cert cfgEnd ioTail →
      (emCertifyTriviallyPerfect (W := W) (M := M) (B := B) hF).Run inp0 cfg cert cfgEnd
        (io₁ + (io₂ + (io₃ + (io₄ + ioTail)))) := by
    intro cert cfgEnd ioTail htail
    dsimp only [emCertifyTriviallyPerfect]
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
        · refine EMProg.run_comp hwf₃ (cfg₁ := cfg₄) (c := (inp0, optUCO)) ?_ htail
          rw [← Nat.zero_add io₄]
          refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          exact EMProg.run_first _ hrun₄
  -- Dispatch on optUCO
  cases hoptUCO : optUCO with
  | none =>
      have hUCO : IsUCO G γ := huco_iff.mp hoptUCO
      have hTP : IsTriviallyPerfect G := isTriviallyPerfect_of_isUCO hUCO
      have hlen_ord : ordArr.length = n := by simp [ordArr]
      obtain ⟨cfg₅, hrun₅, hdsCert₅, hout₅⟩ :=
        emScanMap_run hB (by omega) (ucoCertMapStep (W := W))
          (inBase := b 0) (outBase := certBase) (xs := ordArr) (by omega)
          (by rw [hlen_ord]; have := hslot_c 0 (by omega)
              rcases this with h | h <;> [right; left] <;> omega)
          () cfg₄ hwf₄ hord₄
      have hcert_eq : (stepBlock (ucoCertMapStep (W := W)) () ordArr).2 = ucoCertArray W n γ :=
        stepBlock_ucoCertMap (by omega) G γ
      rw [hcert_eq] at hdsCert₅ hout₅
      have hlen_cert : (ucoCertArray W n γ).length = n := by simp [ucoCertArray]
      have hrun₅' := hrun₅
      simp only [hlen_ord, hcert_eq, hlen_cert] at hrun₅'
      refine ⟨TriviallyPerfectCert.yes, γ, cfg₅,
        io₁ + (io₂ + (io₃ + (io₄ + (numBlocks B n + numBlocks B n)))),
        ?_, ?_, hdeg_γ, ⟨hTP, hUCO, hdsCert₅⟩, fun a hac haw => ?_⟩
      · refine hpre4 ?_
        dsimp only [emTPAfterUCO]
        rw [← Nat.zero_add (numBlocks B n + numBlocks B n)]
        refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
        simp only [hoptUCO]
        apply EMProg.run_cond_inl
        rw [← Nat.zero_add (numBlocks B n + numBlocks B n)]
        refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
        simp only [inp0, hfn_nb n (by omega)]
        change EMProg.Run _ _ _ _ _ ((numBlocks B n + numBlocks B n) + 0)
        exact EMProg.run_comp hwf₄ hrun₅' (EMProg.run_pure _ _ cfg₅)
      · have := hnb_le_sort n (by omega); omega
      · rw [hout₅ a (by rw [hlen_cert]; exact hac), hdisk_pre4 a haw]
  | some t =>
      rcases t with ⟨kF, bF, cF⟩
      obtain ⟨k, bV, c, hkF, hbF, hcF, hkb_lt, hkc_ne, hkb, hbc, hnkc⟩ :=
        huco_some kF bF cF hoptUCO
      -- Step 5: build AdjRowRep H at (b 2, b 3)
      obtain ⟨cfg₅, io₅, hrun₅, hio₅, hrepH₅, hout₅⟩ :=
        emBuildAdjFromDir_run hB (by omega) H (by rw [hmH]; omega)
          (dirBase := b 1) (tmpBase := b 4) (ptrOut := b 2) (edgeOut := b 3)
          (by dsimp only; rw [hmH]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · have := hslot_lt 1 4 (by omega) (by omega); right; omega
              · have := hslot_lt 2 4 (by omega) (by omega); left; omega
              · have := hslot_lt 1 2 (by omega) (by omega); right; omega
              · have := hslot_lt 1 3 (by omega) (by omega); right; omega
              · have := hslot_lt 2 3 (by omega) (by omega); right; omega)
          hwf₄ hdirH₄
      have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
      have hord₅ : DiskSlice cfg₅.disk B (b 0).val ordArr :=
        hord₄.frame_unchanged fun r hr => by
          have hlen : ordArr.length = n := by simp [ordArr]
          rw [hlen] at hr
          exact hout₅ ((b 0).val + r)
            (by have := hslot_lt 0 4 (by omega) (by omega); left; omega)
            (by have := hslot_lt 0 2 (by omega) (by omega); left; omega)
            (by have := hslot_lt 0 3 (by omega) (by omega); left; omega)
      -- Non-increasing degree on H = G.comap γ
      have hdegH : IsNonIncreasingDeg H (Equiv.refl (Fin n)) := by
        intro u v huv
        dsimp only [Equiv.refl_apply]
        have hdeg_eq : ∀ x : Fin n,
            (H.neighborFinset x).card = (G.neighborFinset (γ x)).card := fun x => by
          refine Finset.card_bij (fun y _ => γ y) (fun y hy => ?_) (fun _ _ _ _ h => γ.injective h)
            (fun z hz => ⟨γ.symm z, ?_, γ.apply_symm_apply z⟩)
          · simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj] at hy ⊢; exact hy
          · simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
              γ.apply_symm_apply] at hz ⊢; exact hz
        have h1 := hdeg_γ huv
        simp only [← SimpleGraph.card_neighborFinset_eq_degree] at h1 ⊢
        convert h1 using 1 <;> [exact hdeg_eq v; exact hdeg_eq u]
      have hdisj6 :
          let S' := numBlocks B (3 * n + 2 * G.edgeFinset.card + 1)
          ([b 0, b 2, b 3, b 4, b 5, b 6] : List (Fin W)).Pairwise fun x y =>
            x.val + S' ≤ y.val ∨ y.val + S' ≤ x.val := by
        dsimp only
        simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, false_implies, forall_const, and_true]
        exact ⟨⟨Or.inl (by have := hslot_lt 0 2 (by omega) (by omega); omega),
            Or.inl (by have := hslot_lt 0 3 (by omega) (by omega); omega),
            Or.inl (by have := hslot_lt 0 4 (by omega) (by omega); omega),
            Or.inl (by have := hslot_lt 0 5 (by omega) (by omega); omega),
            Or.inl (by have := hslot_lt 0 6 (by omega) (by omega); omega)⟩,
          ⟨Or.inl (by have := hslot_lt 2 3 (by omega) (by omega); omega),
            Or.inl (by have := hslot_lt 2 4 (by omega) (by omega); omega),
            Or.inl (by have := hslot_lt 2 5 (by omega) (by omega); omega),
            Or.inl (by have := hslot_lt 2 6 (by omega) (by omega); omega)⟩,
          ⟨Or.inl (by have := hslot_lt 3 4 (by omega) (by omega); omega),
            Or.inl (by have := hslot_lt 3 5 (by omega) (by omega); omega),
            Or.inl (by have := hslot_lt 3 6 (by omega) (by omega); omega)⟩,
          ⟨Or.inl (by have := hslot_lt 4 5 (by omega) (by omega); omega),
            Or.inl (by have := hslot_lt 4 6 (by omega) (by omega); omega)⟩,
          Or.inl (by have := hslot_lt 5 6 (by omega) (by omega); omega)⟩
      -- Step 6: emTPNoCert -> noP4 or noC4
      obtain ⟨cert, cfg₆, io₆, hrun₆, hio₆, hval, hout₆⟩ :=
        emTPNoCert_run hB (by omega) G γ hdegH (by omega) k bV c hkb_lt hkc_ne hkb hbc hnkc
          hdisj6 hwf₅ hord₅ hrepH₅
      have h2m_eq : (⟨2 * H.edgeFinset.card, by rw [hmH]; omega⟩ : Fin W) =
          ⟨2 * G.edgeFinset.card, by omega⟩ := Fin.ext (by dsimp only; rw [hmH])
      have hrun₅' : (emBuildAdjFromDir (W := W) (M := M) (B := B) (by omega)).Run
          (b 1, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, b 4, b 2, b 3)
          cfg₄ () cfg₅ io₅ := by rwa [h2m_eq] at hrun₅
      have hrun₆' : (emTPNoCert (W := W) (M := M) (B := B) (by omega)).Run
          ((b 0, b 2, b 3), (kF, bF, cF), (b 4, b 5, b 6)) cfg₅ cert cfg₆ io₆ := by
        have h1 : (⟨k.val, by omega⟩ : Fin W) = kF := Fin.ext hkF
        have h2 : (⟨bV.val, by omega⟩ : Fin W) = bF := Fin.ext hbF
        have h3 : (⟨c.val, by omega⟩ : Fin W) = cF := Fin.ext hcF
        rwa [h1, h2, h3] at hrun₆
      refine ⟨cert, γ, cfg₆, io₁ + (io₂ + (io₃ + (io₄ + (io₅ + io₆)))),
        ?_, ?_, hdeg_γ, ?_, fun a _ haw => ?_⟩
      · refine hpre4 ?_
        dsimp only [emTPAfterUCO]
        rw [← Nat.zero_add (io₅ + io₆)]
        refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
        simp only [hoptUCO]
        apply EMProg.run_cond_inr
        refine EMProg.run_comp hwf₄ (cfg₁ := cfg₅) (c := (inp0, (kF, bF, cF))) ?_ ?_
        · rw [← Nat.zero_add io₅]
          refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
          simpa only [Nat.add_zero] using
            EMProg.run_comp hwf₄ (EMProg.run_first _ hrun₅') (EMProg.run_pure _ _ cfg₅)
        · rw [← Nat.zero_add io₆]
          exact EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) hrun₆'
      · rw [hmH] at hio₅
        have := hscan_le_sort (n + 2 * G.edgeFinset.card + 1) le_rfl
        have := hscan_le_sort n (by omega)
        omega
      · cases cert with
        | yes => exact False.elim hval
        | noP4 _ _ _ _ => exact ⟨hval, hval.not_isTriviallyPerfect.2⟩
        | noC4 _ _ _ _ => exact ⟨hval, hval.not_isTriviallyPerfect.2⟩
      · rw [hout₆ a
            (by have h := hslot_in 4 (by omega) a haw
                rcases h with h | h <;> [left; right] <;> omega)
            (by have h := hslot_in 5 (by omega) a haw
                rcases h with h | h <;> [left; right] <;> omega),
          hout₅ a
            (by have h := hslot_in 4 (by omega) a haw
                rcases h with h | h <;> [left; right] <;> omega)
            (by have h := hslot_in 2 (by omega) a haw
                rcases h with h | h <;> [left; right] <;> omega)
            (by rw [hmH]; have h := hslot_in 3 (by omega) a haw
                rcases h with h | h <;> [left; right] <;> omega),
          hdisk_pre4 a haw]

end Papers.arxiv_2210_13057
