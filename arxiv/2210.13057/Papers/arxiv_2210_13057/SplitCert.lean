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

public import Papers.arxiv_2210_13057.SplitMaxClique

/-!
# Section 3.1: Split-Graph Certificate Types and `O(scan(n))` NO-Certificate Extractors

This module defines the first-order bounded-control certificate type `SplitCert W` and implements
the three `O(scan(n))` external-memory NO-certificate extractors of Section 3.1:

- `emSplitNoCertNonPEO`: extracts an explicit induced `C_4`, `C_5`, or `2K_2` from a non-PEO
  triple `i < j < k` in `≤ 45 * scanIO B n` I/Os.
- `emSplitNoCertNonClique`: extracts an explicit induced `2K_2` from a missing edge in the top
  `ω(G)` vertices in `≤ 15 * scanIO B n` I/Os.
- `emSplitNoCertNonIndep`: extracts an explicit induced `2K_2` from an edge in the bottom
  `n - ω(G)` vertices in `≤ 35 * scanIO B n` I/Os.
- `emDecodeSplitCert`: maps relabeled vertex indices in a `SplitCert W` back to original graph
  vertex IDs via `bufOrd` in at most `5` read I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Bounded-control certificate type `SplitCert W` -/

/-- First-order output of the certifying split-graph algorithm (`lem:split`). -/
inductive SplitCert (W : ℕ) where
  /-- YES-certificate: split partition `(K, I)` written to `certBase` (length `n`, `|K| = k`). -/
  | yes (k : Fin W)
  /-- NO-certificate: induced `C_4` on `(a, b, c, d)` (`a~b~c~d~a`). -/
  | noC4 (a b c d : Fin W)
  /-- NO-certificate: induced `C_5` on `(a, b, c, d, e)` (`a~b~c~d~e~a`). -/
  | noC5 (a b c d e : Fin W)
  /-- NO-certificate: induced `2K_2` on `(a, b, c, d)` (`a~b`, `c~d`, no cross edges). -/
  | no2K2 (a b c d : Fin W)
  deriving DecidableEq

/-- Semantics of a `SplitCert W` as an induced forbidden subgraph of `G : SimpleGraph (Fin n)`. -/
@[expose]
def SplitCert.IsValidNoCert {W n : ℕ} (G : SimpleGraph (Fin n)) : SplitCert W → Prop
  | .yes _ => False
  | .noC4 a b c d =>
      ∃ (ha : a.val < n) (hb : b.val < n) (hc : c.val < n) (hd : d.val < n),
        let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
        let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩
        G.Adj va vb ∧ G.Adj vb vc ∧ G.Adj vc vd ∧ G.Adj vd va ∧
          ¬ G.Adj va vc ∧ ¬ G.Adj vb vd ∧ va ≠ vc ∧ vb ≠ vd
  | .noC5 a b c d e =>
      ∃ (ha : a.val < n) (hb : b.val < n) (hc : c.val < n) (hd : d.val < n) (he : e.val < n),
        let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
        let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩; let ve : Fin n := ⟨e.val, he⟩
        G.Adj va vb ∧ G.Adj vb vc ∧ G.Adj vc vd ∧ G.Adj vd ve ∧ G.Adj ve va ∧
          ¬ G.Adj va vc ∧ ¬ G.Adj va vd ∧ ¬ G.Adj vb vd ∧ ¬ G.Adj vb ve ∧ ¬ G.Adj vc ve
  | .no2K2 a b c d =>
      ∃ (ha : a.val < n) (hb : b.val < n) (hc : c.val < n) (hd : d.val < n),
        let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
        let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩
        G.Adj va vb ∧ G.Adj vc vd ∧
          ¬ G.Adj va vc ∧ ¬ G.Adj va vd ∧ ¬ G.Adj vb vc ∧ ¬ G.Adj vb vd

theorem SplitCert.IsValidNoCert.not_isSplit {W n : ℕ} {G : SimpleGraph (Fin n)}
    {c : SplitCert W} (hc : c.IsValidNoCert G) :
    (Nonempty (SimpleGraph.cycleGraph 4 ↪g G) ∨
      Nonempty (SimpleGraph.cycleGraph 5 ↪g G) ∨
      Nonempty (SimpleGraph.twoK2Graph ↪g G)) ∧ ¬ G.IsSplit := by
  cases c with
  | yes _ => exact False.elim hc
  | noC4 a b c d =>
      obtain ⟨ha, hb, hc', hd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
      have hemb : SimpleGraph.cycleGraph 4 ↪g G := cycleFourEmbedding h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨Or.inl ⟨hemb⟩, fun hsp => hsp.isEmpty_cycleGraph_four_embedding.false hemb⟩
  | noC5 a b c d e =>
      obtain ⟨ha, hb, hc', hd, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hc
      have hemb : SimpleGraph.cycleGraph 5 ↪g G :=
        cycleFiveEmbedding h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact ⟨Or.inr (Or.inl ⟨hemb⟩), fun hsp => hsp.isEmpty_cycleGraph_five_embedding.false hemb⟩
  | no2K2 a b c d =>
      obtain ⟨ha, hb, hc', hd, h1, h2, h3, h4, h5, h6⟩ := hc
      have hemb : SimpleGraph.twoK2Graph ↪g G := twoK2GraphEmbedding h1 h2 h3 h4 h5 h6
      exact ⟨Or.inr (Or.inr ⟨hemb⟩), fun hsp => hsp.isEmpty_twoK2Graph_embedding.false hemb⟩

instance instBoundedCtrlSplitCert (W : ℕ) [NeZero W] : BoundedCtrl W (SplitCert W) where
  numStates := 4
  numRegs := 5
  enc :=
    let z : Fin W := ⟨0, NeZero.pos W⟩
    ⟨fun
      | .yes k => (⟨0, by omega⟩, ![k, z, z, z, z])
      | .noC4 a b c d => (⟨1, by omega⟩, ![a, b, c, d, z])
      | .noC5 a b c d e => (⟨2, by omega⟩, ![a, b, c, d, e])
      | .no2K2 a b c d => (⟨3, by omega⟩, ![a, b, c, d, z]), by
      intro x y h
      cases x <;> cases y <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h <;>
        first
        | omega
        | (have h0 := congrFun h.2 0; have h1 := congrFun h.2 1; have h2 := congrFun h.2 2
           have h3 := congrFun h.2 3; have h4 := congrFun h.2 4
           simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
           simp [h0, h1, h2, h3, h4])⟩

/-- Canonical `n`-element YES-certificate array for a split partition `(K, I)` induced by
ordering `σ` and clique size `k`: `(σ r, if n - k ≤ r then 1 else 0, 0, 0)`. -/
@[expose]
def splitCertArray (W n : ℕ) [NeZero W] (σ : Fin n ≃ Fin n) (k : ℕ) : List (EMElem W) :=
  (List.finRange n).map fun r => mkElem W (σ r).val (if n - k ≤ r.val then 1 else 0) 0 0

theorem splitCertArray_length (W n : ℕ) [NeZero W] (σ : Fin n ≃ Fin n) (k : ℕ) :
    (splitCertArray W n σ k).length = n := by
  simp [splitCertArray]

theorem splitCertArray_eq_map (W n : ℕ) [NeZero W] (σ : Fin n ≃ Fin n) (k : ℕ) :
    splitCertArray W n σ k =
      (List.finRange n).map fun r =>
        mkElem W (σ r).val (if n - k ≤ r.val then 1 else 0) 0 0 := rfl

/-! ### Decoding relabeled `SplitCert W` via `bufOrd` (`emDecodeSplitCert`) -/

/-- Helper reading 4 vertex IDs from `ordBase` (4 read I/Os). -/
@[expose]
def emDecode4 {W M B : ℕ} [NeZero W] (hF : 0 < M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W) (Fin W × Fin W × Fin W × Fin W) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W
  let r1 : EMProg W M B In (In × Fin W) :=
    (EMProg.pure fun inp => (inp, (inp.1, inp.2.1))).comp
      (((emReadElem (W := W) (M := M) (B := B) hF).first In).comp
        (EMProg.pure fun (inp, e) => (inp, e.f1)))
  let r2 : EMProg W M B (In × Fin W) (In × Fin W × Fin W) :=
    (EMProg.pure fun (inp, a') => ((inp, a'), (inp.1, inp.2.2.1))).comp
      (((emReadElem (W := W) (M := M) (B := B) hF).first (In × Fin W)).comp
        (EMProg.pure fun ((inp, a'), e) => (inp, a', e.f1)))
  let r3 : EMProg W M B (In × Fin W × Fin W) (In × Fin W × Fin W × Fin W) :=
    (EMProg.pure fun (inp, a', b') => ((inp, a', b'), (inp.1, inp.2.2.2.1))).comp
      (((emReadElem (W := W) (M := M) (B := B) hF).first (In × Fin W × Fin W)).comp
        (EMProg.pure fun ((inp, a', b'), e) => (inp, a', b', e.f1)))
  let r4 : EMProg W M B (In × Fin W × Fin W × Fin W) (Fin W × Fin W × Fin W × Fin W) :=
    (EMProg.pure fun (inp, a', b', c') => ((a', b', c'), (inp.1, inp.2.2.2.2))).comp
      (((emReadElem (W := W) (M := M) (B := B) hF).first (Fin W × Fin W × Fin W)).comp
        (EMProg.pure fun ((a', b', c'), e) => (a', b', c', e.f1)))
  r1.comp (r2.comp (r3.comp r4))

theorem emDecode4_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 0 < M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
    (hnW : n < W) {ordBase : Fin W} (a b c d : Fin n)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hord : DiskSlice cfg.disk B ordBase.val
      ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0)) :
    ∃ cfg',
      (emDecode4 (W := W) (M := M) (B := B) hF).Run
        (ordBase, ⟨a.val, by omega⟩, ⟨b.val, by omega⟩, ⟨c.val, by omega⟩, ⟨d.val, by omega⟩) cfg
        (⟨(σ a).val, by omega⟩, ⟨(σ b).val, by omega⟩,
          ⟨(σ c).val, by omega⟩, ⟨(σ d).val, by omega⟩) cfg' 4 ∧
      cfg'.disk = cfg.disk := by
  set ord := (List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0
  have holen : ord.length = n := by simp [ord]
  have hget : ∀ r : Fin n, (ord[r.val]'(by omega)).f1 = ⟨(σ r).val, by omega⟩ := fun r =>
    Fin.ext (by simp [ord, finOfNat_val (by omega : (σ r).val < W)])
  obtain ⟨cfg₁, h1, hd1⟩ := emReadElem_run hB hF (xs := ord) (idx := a.val)
    (by have := a.isLt; omega) (by omega) hord
  have hwf₁ : cfg₁.WellFormed B := h1.wellFormed hwf
  obtain ⟨cfg₂, h2, hd2⟩ := emReadElem_run hB hF (xs := ord) (idx := b.val)
    (by have := b.isLt; omega) (by omega) (by rw [hd1]; exact hord)
  have hwf₂ : cfg₂.WellFormed B := h2.wellFormed hwf₁
  obtain ⟨cfg₃, h3, hd3⟩ := emReadElem_run hB hF (xs := ord) (idx := c.val)
    (by have := c.isLt; omega) (by omega) (by rw [hd2, hd1]; exact hord)
  have hwf₃ : cfg₃.WellFormed B := h3.wellFormed hwf₂
  obtain ⟨cfg₄, h4, hd4⟩ := emReadElem_run hB hF (xs := ord) (idx := d.val)
    (by have := d.isLt; omega) (by omega) (by rw [hd3, hd2, hd1]; exact hord)
  refine ⟨cfg₄, ?_, by rw [hd4, hd3, hd2, hd1]⟩
  dsimp only [emDecode4]
  let inp0 := (ordBase, (⟨a.val, by omega⟩ : Fin W), (⟨b.val, by omega⟩ : Fin W),
    (⟨c.val, by omega⟩ : Fin W), (⟨d.val, by omega⟩ : Fin W))
  let a' : Fin W := ⟨(σ a).val, by omega⟩
  let b' : Fin W := ⟨(σ b).val, by omega⟩
  let c' : Fin W := ⟨(σ c).val, by omega⟩
  let d' : Fin W := ⟨(σ d).val, by omega⟩
  change EMProg.Run _ inp0 cfg (a', b', c', d') cfg₄ (1 + (1 + (1 + 1)))
  refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp0, a')) ?_ ?_
  · rw [← Nat.zero_add 1]
    refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
    simpa only [Nat.add_zero] using
      EMProg.run_comp hwf (EMProg.run_first _ h1) (by
        simpa only [a', hget a] using EMProg.run_pure (W := W) (M := M) (B := B)
          (fun p : (Fin W × Fin W × Fin W × Fin W × Fin W) × EMElem W => (p.1, p.2.f1))
          (inp0, ord[a.val]'(by omega)) cfg₁)
  · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := (inp0, a', b')) ?_ ?_
    · rw [← Nat.zero_add 1]
      refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf₁ (EMProg.run_first _ h2) (by
          simpa only [b', hget b] using EMProg.run_pure (W := W) (M := M) (B := B)
            (fun p : ((Fin W × Fin W × Fin W × Fin W × Fin W) × Fin W) × EMElem W =>
              (p.1.1, p.1.2, p.2.f1)) ((inp0, a'), ord[b.val]'(by omega)) cfg₂)
    · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := (inp0, a', b', c')) ?_ ?_
      · rw [← Nat.zero_add 1]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₂ (EMProg.run_first _ h3) (by
            simpa only [c', hget c] using EMProg.run_pure (W := W) (M := M) (B := B)
              (fun p : ((Fin W × Fin W × Fin W × Fin W × Fin W) × Fin W × Fin W) × EMElem W =>
                (p.1.1, p.1.2.1, p.1.2.2, p.2.f1))
              ((inp0, a', b'), ord[c.val]'(by omega)) cfg₃)
      · rw [← Nat.zero_add 1]
        refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₃ (EMProg.run_first _ h4) (by
            simpa only [d', hget d] using EMProg.run_pure (W := W) (M := M) (B := B)
              (fun p : (Fin W × Fin W × Fin W) × EMElem W => (p.1.1, p.1.2.1, p.1.2.2, p.2.f1))
              ((a', b', c'), ord[d.val]'(by omega)) cfg₄)

/-- Decode a `SplitCert W` from `σ`-ranks back to original vertex IDs via `ordBase` (`≤ 5` I/Os). -/
@[expose]
def emDecodeSplitCert {W M B : ℕ} [NeZero W] (hF : 0 < M / B) :
    EMProg W M B (Fin W × SplitCert W) (SplitCert W) :=
  let dec4 := emDecode4 (W := W) (M := M) (B := B) hF
  let dec5 : EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) (SplitCert W) :=
    (EMProg.pure fun (ob, a, b, c, d, e) => ((ob, e), (ob, a, b, c, d))).comp
      ((dec4.first (Fin W × Fin W)).comp
        ((EMProg.pure fun ((ob, e), (a', b', c', d')) => ((a', b', c', d'), (ob, e))).comp
          (((emReadElem (W := W) (M := M) (B := B) hF).first
              (Fin W × Fin W × Fin W × Fin W)).comp
            (EMProg.pure fun ((a', b', c', d'), ev) => SplitCert.noC5 a' b' c' d' ev.f1))))
  let split := EMProg.pure (W := W) (M := M) (B := B) fun (ob, cert) =>
    match cert with
    | .yes k => Sum.inl (SplitCert.yes k)
    | .noC4 a b c d => Sum.inr (Sum.inl (ob, a, b, c, d))
    | .noC5 a b c d e => Sum.inr (Sum.inr (Sum.inl (ob, a, b, c, d, e)))
    | .no2K2 a b c d => Sum.inr (Sum.inr (Sum.inr (ob, a, b, c, d)))
  split.comp (EMProg.cond (EMProg.pure id)
    (EMProg.cond (dec4.comp (EMProg.pure fun (a, b, c, d) => SplitCert.noC4 a b c d))
      (EMProg.cond dec5 (dec4.comp (EMProg.pure fun (a, b, c, d) => SplitCert.no2K2 a b c d)))))

theorem emDecodeSplitCert_no_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 0 < M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
    (hnW : n < W) {ordBase : Fin W} {certH : SplitCert W}
    (hvalid : certH.IsValidNoCert (G.comap σ))
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hord : DiskSlice cfg.disk B ordBase.val
      ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0)) :
    ∃ certG cfg' io,
      (emDecodeSplitCert (W := W) (M := M) (B := B) hF).Run (ordBase, certH) cfg certG cfg' io ∧
      io ≤ 5 ∧
      certG.IsValidNoCert G ∧
      cfg'.disk = cfg.disk := by
  cases certH with
  | yes _ => exact False.elim hvalid
  | noC4 a b c d =>
      obtain ⟨ha, hb, hc, hd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hvalid
      let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
      let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩
      obtain ⟨cfg', hrun4, hdisk⟩ := emDecode4_run hB hF G σ hnW va vb vc vd hwf hord
      have hrun : (emDecodeSplitCert (W := W) (M := M) (B := B) hF).Run
          (ordBase, SplitCert.noC4 a b c d) cfg
          (SplitCert.noC4 ⟨(σ va).val, by omega⟩ ⟨(σ vb).val, by omega⟩
            ⟨(σ vc).val, by omega⟩ ⟨(σ vd).val, by omega⟩) cfg' 4 := by
        dsimp only [emDecodeSplitCert]
        rw [← Nat.zero_add 4]
        refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
        apply EMProg.run_cond_inr
        apply EMProg.run_cond_inl
        have hae : (⟨va.val, by omega⟩ : Fin W) = a := Fin.ext rfl
        have hbe : (⟨vb.val, by omega⟩ : Fin W) = b := Fin.ext rfl
        have hce : (⟨vc.val, by omega⟩ : Fin W) = c := Fin.ext rfl
        have hde : (⟨vd.val, by omega⟩ : Fin W) = d := Fin.ext rfl
        rw [hae, hbe, hce, hde] at hrun4
        simpa only [Nat.add_zero] using EMProg.run_comp hwf hrun4 (EMProg.run_pure _ _ cfg')
      refine ⟨_, cfg', 4, hrun, by omega, ?_, hdisk⟩
      refine ⟨(σ va).isLt, (σ vb).isLt, (σ vc).isLt, (σ vd).isLt, ?_⟩
      simpa only [SimpleGraph.comap_adj, Fin.eta] using
        And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4
          (And.intro h5 (And.intro h6 ⟨fun h => h7 (σ.injective h),
            fun h => h8 (σ.injective h)⟩)))))
  | no2K2 a b c d =>
      obtain ⟨ha, hb, hc, hd, h1, h2, h3, h4, h5, h6⟩ := hvalid
      let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
      let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩
      obtain ⟨cfg', hrun4, hdisk⟩ := emDecode4_run hB hF G σ hnW va vb vc vd hwf hord
      have hrun : (emDecodeSplitCert (W := W) (M := M) (B := B) hF).Run
          (ordBase, SplitCert.no2K2 a b c d) cfg
          (SplitCert.no2K2 ⟨(σ va).val, by omega⟩ ⟨(σ vb).val, by omega⟩
            ⟨(σ vc).val, by omega⟩ ⟨(σ vd).val, by omega⟩) cfg' 4 := by
        dsimp only [emDecodeSplitCert]
        rw [← Nat.zero_add 4]
        refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
        apply EMProg.run_cond_inr; apply EMProg.run_cond_inr; apply EMProg.run_cond_inr
        have hae : (⟨va.val, by omega⟩ : Fin W) = a := Fin.ext rfl
        have hbe : (⟨vb.val, by omega⟩ : Fin W) = b := Fin.ext rfl
        have hce : (⟨vc.val, by omega⟩ : Fin W) = c := Fin.ext rfl
        have hde : (⟨vd.val, by omega⟩ : Fin W) = d := Fin.ext rfl
        rw [hae, hbe, hce, hde] at hrun4
        simpa only [Nat.add_zero] using EMProg.run_comp hwf hrun4 (EMProg.run_pure _ _ cfg')
      refine ⟨_, cfg', 4, hrun, by omega, ?_, hdisk⟩
      refine ⟨(σ va).isLt, (σ vb).isLt, (σ vc).isLt, (σ vd).isLt, ?_⟩
      simpa only [SimpleGraph.comap_adj, Fin.eta] using
        And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 ⟨h5, h6⟩)))
  | noC5 a b c d e =>
      obtain ⟨ha, hb, hc, hd, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hvalid
      let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
      let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩; let ve : Fin n := ⟨e.val, he⟩
      set ord := (List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0
      have holen : ord.length = n := by simp [ord]
      have hgete : (ord[ve.val]'(by omega)).f1 = ⟨(σ ve).val, by omega⟩ :=
        Fin.ext (by simp [ord, finOfNat_val (by omega : (σ ve).val < W)])
      obtain ⟨cfg₁, hrun4, hd1⟩ := emDecode4_run hB hF G σ hnW va vb vc vd hwf hord
      have hwf₁ : cfg₁.WellFormed B := hrun4.wellFormed hwf
      obtain ⟨cfg₂, hrun5, hd2⟩ := emReadElem_run hB hF (xs := ord) (idx := ve.val)
        (by have := ve.isLt; omega) (by omega) (by rw [hd1]; exact hord)
      have hae : (⟨va.val, by omega⟩ : Fin W) = a := Fin.ext rfl
      have hbe : (⟨vb.val, by omega⟩ : Fin W) = b := Fin.ext rfl
      have hce : (⟨vc.val, by omega⟩ : Fin W) = c := Fin.ext rfl
      have hde : (⟨vd.val, by omega⟩ : Fin W) = d := Fin.ext rfl
      have hee : (⟨ve.val, by omega⟩ : Fin W) = e := Fin.ext rfl
      rw [hae, hbe, hce, hde] at hrun4
      rw [hee] at hrun5
      have hrun : (emDecodeSplitCert (W := W) (M := M) (B := B) hF).Run
          (ordBase, SplitCert.noC5 a b c d e) cfg
          (SplitCert.noC5 ⟨(σ va).val, by omega⟩ ⟨(σ vb).val, by omega⟩
            ⟨(σ vc).val, by omega⟩ ⟨(σ vd).val, by omega⟩ ⟨(σ ve).val, by omega⟩) cfg₂ 5 := by
        dsimp only [emDecodeSplitCert]
        rw [← Nat.zero_add 5]
        refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
        apply EMProg.run_cond_inr; apply EMProg.run_cond_inr; apply EMProg.run_cond_inl
        rw [← Nat.zero_add 5]
        refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
        change EMProg.Run _ ((ordBase, e), (ordBase, a, b, c, d)) cfg _ cfg₂ (4 + 1)
        refine EMProg.run_comp hwf (EMProg.run_first _ hrun4) ?_
        rw [← Nat.zero_add 1]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun5) (by
            simpa only [hgete] using EMProg.run_pure (W := W) (M := M) (B := B)
              (fun p : (Fin W × Fin W × Fin W × Fin W) × EMElem W =>
                SplitCert.noC5 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.f1)
              ((⟨(σ va).val, by omega⟩, ⟨(σ vb).val, by omega⟩,
                ⟨(σ vc).val, by omega⟩, ⟨(σ vd).val, by omega⟩), ord[ve.val]'(by omega)) cfg₂)
      refine ⟨_, cfg₂, 5, hrun, le_rfl, ?_, by rw [hd2, hd1]⟩
      refine ⟨(σ va).isLt, (σ vb).isLt, (σ vc).isLt, (σ vd).isLt, (σ ve).isLt, ?_⟩
      simpa only [SimpleGraph.comap_adj, Fin.eta] using
        And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4
          (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h8 ⟨h9, h10⟩)))))))

private theorem sortedUnion_length_le {W : ℕ} (xs ys : List (EMElem W))
    (hxs : xs.Pairwise fun a b => a.f0.val < b.f0.val)
    (hys : ys.Pairwise fun a b => a.f0.val < b.f0.val) :
    (runTwoStream (sortedUnionStep (W := W)) () xs ys).2.length ≤ xs.length + ys.length := by
  have hspec := runTwoStream_sortedUnion_spec xs ys hxs hys
  set out := (runTwoStream (sortedUnionStep (W := W)) () xs ys).2
  have hnd : (out.map (·.f0)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hspec.1.imp fun {a b} hab h => by rw [h] at hab; omega
  have hsub : (out.map (·.f0)).toFinset ⊆
      (xs.map (·.f0)).toFinset ∪ (ys.map (·.f0)).toFinset := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, List.mem_map, List.mem_map]
    exact (hspec.2 w).mp hw
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at hc
  have hcU := Finset.card_union_le (xs.map (·.f0)).toFinset (ys.map (·.f0)).toFinset
  have hcX := List.toFinset_card_le (xs.map (·.f0))
  have hcY := List.toFinset_card_le (ys.map (·.f0))
  rw [List.length_map] at hcX hcY
  omega

/-! ### NO-certificate extractor 1: Non-PEO triple (`emSplitNoCertNonPEO`) -/

/-- First-order EM program extracting an explicit `C_4`, `C_5`, or `2K_2` in `H` from a non-PEO
triple `(i, j, k)` using `AdjRowRep` at `(ptrH, edgeH)` and 5 scratch slots `(b4, b5, b6, b7, b8)`.
Input: `(ptrH, edgeH, i, j, k, b4, b5, b6, b7, b8)`. Output: `SplitCert W`. -/
@[expose]
def emSplitNoCertNonPEO {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B
      (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W)
      (SplitCert W) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let ex := emExtractNbrs (W := W) (M := M) (B := B) (by omega)
  let tsInter := emTwoStream (W := W) (M := M) (B := B) hF (sortedInterStep (W := W))
  let tsUnion := emTwoStream (W := W) (M := M) (B := B) hF (sortedUnionStep (W := W))
  let tsDiff := emTwoStream (W := W) (M := M) (B := B) hF (dynFindDiffSkipStep (W := W))
  -- Step 1..3: extract N(i) -> b4, N(j) -> b5, N(k) -> b6
  let s1 : EMProg W M B In (In × Fin W) :=
    (EMProg.pure fun inp =>
        let (pH, eH, i, _, _, b4, _, _, _, _) := inp; (inp, (pH, eH, i, b4))).comp (ex.first In)
  let s2 : EMProg W M B (In × Fin W) (In × Fin W × Fin W) :=
    (EMProg.pure fun (inp, dI) =>
        let (pH, eH, _, j, _, _, b5, _, _, _) := inp; ((inp, dI), (pH, eH, j, b5))).comp
      ((ex.first (In × Fin W)).comp (EMProg.pure fun ((inp, dI), dJ) => (inp, dI, dJ)))
  let s3 : EMProg W M B (In × Fin W × Fin W) (In × Fin W × Fin W × Fin W) :=
    (EMProg.pure fun (inp, dI, dJ) =>
        let (pH, eH, _, _, k, _, _, b6, _, _) := inp; ((inp, dI, dJ), (pH, eH, k, b6))).comp
      ((ex.first (In × Fin W × Fin W)).comp
        (EMProg.pure fun ((inp, dI, dJ), dK) => (inp, dI, dJ, dK)))
  -- Step 4: b7 := N(j) ∩ N(k), then check (b7 \ {i}) \ N(i)
  let St := In × Fin W × Fin W × Fin W
  let s4 : EMProg W M B St (St × Fin W) :=
    (EMProg.pure fun st =>
        let ((_, _, _, _, _, _, b5, b6, b7, _), _, dJ, dK) := st
        (st, (b5, finOfNat W (numBlocks B dJ.val),
          b6, finOfNat W (numBlocks B dK.val), b7, ()))).comp
      ((tsInter.first St).comp (EMProg.pure fun (st, (_, lenI)) => (st, lenI)))
  let s5 : EMProg W M B (St × Fin W) (St × Option (Fin W)) :=
    (EMProg.pure fun (st, lenI) =>
        let ((_, _, i, _, _, b4, _, _, b7, b8), dI, _, _) := st
        (st, (b7, finOfNat W (numBlocks B lenI.val), b4, finOfNat W (numBlocks B dI.val), b8,
          (some i, (none : Option (Fin W)))))).comp
      ((tsDiff.first St).comp (EMProg.pure fun (st, ((_, ans), _)) => (st, ans)))
  -- Branch B (no C_4): find x ∈ (N(j) \ {i}) \ (N(i) ∪ N(k)) and y ∈ (N(k) \ {i}) \ (N(i) ∪ N(j))
  let sB1 : EMProg W M B St (St × Fin W) :=
    (EMProg.pure fun st =>
        let ((_, _, _, _, _, b4, _, b6, b7, _), dI, _, dK) := st
        (st, (b4, finOfNat W (numBlocks B dI.val),
          b6, finOfNat W (numBlocks B dK.val), b7, ()))).comp
      ((tsUnion.first St).comp (EMProg.pure fun (st, (_, lenU)) => (st, lenU)))
  let sB2 : EMProg W M B (St × Fin W) (St × Fin W) :=
    (EMProg.pure fun (st, lenU) =>
        let ((_, _, i, _, _, _, b5, _, b7, b8), _, dJ, _) := st
        (st, (b5, finOfNat W (numBlocks B dJ.val), b7, finOfNat W (numBlocks B lenU.val), b8,
          (some i, (none : Option (Fin W)))))).comp
      ((tsDiff.first St).comp
        (EMProg.pure fun (st, ((_, ans), _)) => (st, ans.getD ⟨0, NeZero.pos W⟩)))
  let sB3 : EMProg W M B (St × Fin W) ((St × Fin W) × Fin W) :=
    (EMProg.pure fun (st, x) =>
        let ((_, _, _, _, _, b4, b5, _, b7, _), dI, dJ, _) := st
        ((st, x), (b4, finOfNat W (numBlocks B dI.val), b5, finOfNat W (numBlocks B dJ.val), b7,
          ()))).comp
      ((tsUnion.first (St × Fin W)).comp (EMProg.pure fun (stx, (_, lenU)) => (stx, lenU)))
  let sB4 : EMProg W M B ((St × Fin W) × Fin W) (St × Fin W × Fin W) :=
    (EMProg.pure fun ((st, x), lenU) =>
        let ((_, _, i, _, _, _, _, b6, b7, b8), _, _, dK) := st
        ((st, x), (b6, finOfNat W (numBlocks B dK.val), b7, finOfNat W (numBlocks B lenU.val), b8,
          (some i, (none : Option (Fin W)))))).comp
      ((tsDiff.first (St × Fin W)).comp
        (EMProg.pure fun ((st, x), ((_, ans), _)) => (st, x, ans.getD ⟨0, NeZero.pos W⟩)))
  let sB5 : EMProg W M B (St × Fin W × Fin W) (SplitCert W) :=
    (EMProg.pure fun (st, x, y) =>
        let ((pH, eH, i, j, k, _, _, _, b7, _), _, _, _) := st
        ((i, j, k, x, y), (pH, eH, x, y, b7))).comp
      (((emIsAdj (W := W) (M := M) (B := B) (by omega)).first
          (Fin W × Fin W × Fin W × Fin W × Fin W)).comp
        (EMProg.pure fun ((i, j, k, x, y), adj) =>
          if adj then SplitCert.noC5 j i k y x else SplitCert.no2K2 j x k y))
  let dispatch : EMProg W M B (St × Option (Fin W)) (SplitCert W) :=
    (EMProg.pure fun (st, optZ) =>
        match optZ with
        | some z =>
            let ((_, _, i, j, k, _, _, _, _, _), _, _, _) := st
            Sum.inl (SplitCert.noC4 i j z k)
        | none => Sum.inr st).comp
      (EMProg.cond (EMProg.pure id) (sB1.comp (sB2.comp (sB3.comp (sB4.comp sB5)))))
  s1.comp (s2.comp (s3.comp (s4.comp (s5.comp dispatch))))

theorem emSplitNoCertNonPEO_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hdeg : IsNonDecreasingDeg H (Equiv.refl (Fin n)))
    (hnW : 3 * n + 2 * H.edgeFinset.card + 1 < W)
    {ptrH edgeH b4 b5 b6 b7 b8 : Fin W}
    (i j k : Fin n) (hij : i < j) (hjk : j < k)
    (h_ij : H.Adj i j) (h_ik : H.Adj i k) (hn_jk : ¬ H.Adj j k)
    (hdisj :
      let S := numBlocks B (3 * n + 2 * H.edgeFinset.card + 1)
      (∀ b ∈ ([b4, b5, b6, b7, b8] : List (Fin W)),
        (b.val + S ≤ ptrH.val ∨ ptrH.val + numBlocks B (n + 1) ≤ b.val) ∧
        (b.val + S ≤ edgeH.val ∨ edgeH.val + numBlocks B (2 * H.edgeFinset.card) ≤ b.val)) ∧
      ([b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun a b =>
        a.val + S ≤ b.val ∨ b.val + S ≤ a.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B H cfg.disk ptrH.val edgeH.val) :
    ∃ cert cfg' io,
      (emSplitNoCertNonPEO (W := W) (M := M) (B := B) hF).Run
        (ptrH, edgeH, ⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ⟨k.val, by omega⟩, b4, b5, b6, b7, b8)
        cfg cert cfg' io ∧
      io ≤ 45 * scanIO B n ∧
      cert.IsValidNoCert H ∧
      (∀ a,
        (∀ b ∈ ([b4, b5, b6, b7, b8] : List (Fin W)),
          a < b.val ∨ b.val + numBlocks B (3 * n + 2 * H.edgeFinset.card + 1) ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  set S := numBlocks B (3 * n + 2 * H.edgeFinset.card + 1)
  rcases hdisj with ⟨hdisj_pe, hdisj_pw⟩
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_2n : numBlocks B (2 * n) ≤ S := numBlocks_mono (by omega)
  have hS_3n : numBlocks B (3 * n) ≤ S := numBlocks_mono (by omega)
  have hS_m : numBlocks B (2 * H.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hdeg_le : ∀ v : Fin n, H.degree v ≤ n := fun v => by
    have := H.degree_lt_card_verts v; simp only [Fintype.card_fin] at this; omega
  have hnb_deg : ∀ v : Fin n, numBlocks B (H.degree v) ≤ S := fun v =>
    (numBlocks_mono (hdeg_le v)).trans hS_n
  have hpw45 : b4.val + S ≤ b5.val ∨ b5.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hdisj_pw).1 b5 (by simp)
  have hpw46 : b4.val + S ≤ b6.val ∨ b6.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hdisj_pw).1 b6 (by simp)
  have hpw47 : b4.val + S ≤ b7.val ∨ b7.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hdisj_pw).1 b7 (by simp)
  have hpw48 : b4.val + S ≤ b8.val ∨ b8.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hdisj_pw).1 b8 (by simp)
  have hpw56 : b5.val + S ≤ b6.val ∨ b6.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pw).2).1 b6 (by simp)
  have hpw57 : b5.val + S ≤ b7.val ∨ b7.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pw).2).1 b7 (by simp)
  have hpw58 : b5.val + S ≤ b8.val ∨ b8.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pw).2).1 b8 (by simp)
  have hpw67 : b6.val + S ≤ b7.val ∨ b7.val + S ≤ b6.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pw).2).2).1 b7
      (by simp)
  have hpw68 : b6.val + S ≤ b8.val ∨ b8.val + S ≤ b6.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pw).2).2).1 b8
      (by simp)
  have hpw78 : b7.val + S ≤ b8.val ∨ b8.val + S ≤ b7.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj_pw).2).2).2).1 b8 (by simp)
  have hrep_frame : ∀ {d₁ d₂ : ℕ → List (EMElem W)} {b : Fin W}
      (hb : b ∈ ([b4, b5, b6, b7, b8] : List (Fin W))) (hlen : ℕ), numBlocks B hlen ≤ S →
      (∀ a, a < b.val ∨ b.val + numBlocks B hlen ≤ a → d₂ a = d₁ a) →
      AdjRowRep W B H d₁ ptrH.val edgeH.val → AdjRowRep W B H d₂ ptrH.val edgeH.val := by
    intro d₁ d₂ b hb hlen hle hout hr
    have ⟨hp, he⟩ := hdisj_pe b hb
    refine ⟨hr.1.frame_unchanged fun r hr' => hout _ ?_,
      hr.2.frame_unchanged fun r hr' => hout _ ?_⟩
    · rw [ptrArray_length] at hr'; rcases hp with h | h <;> [right; left] <;> omega
    · rw [edgeArray_length] at hr'; rcases he with h | h <;> [right; left] <;> omega
  -- Step 1..3: extract N(i) -> b4, N(j) -> b5, N(k) -> b6
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hdsI₁, hout₁⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by omega)
      (ptrBase := ptrH) (edgeBase := edgeH) (outBase := b4) i
      (by have he := (hdisj_pe b4 (by simp)).2; have := hS_m
          rcases he with h | h <;> [left; right] <;> omega)
      hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ := hrep_frame (by simp) _ (hnb_deg i) hout₁ hrep
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdsJ₂, hout₂⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by omega)
      (ptrBase := ptrH) (edgeBase := edgeH) (outBase := b5) j
      (by have he := (hdisj_pe b5 (by simp)).2; have := hS_m
          rcases he with h | h <;> [left; right] <;> omega)
      hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hrep₂ := hrep_frame (by simp) _ (hnb_deg j) hout₂ hrep₁
  have hdsI₂ : DiskSlice cfg₂.disk B b4.val (adjElemList W H i) :=
    hdsI₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [adjElemList_length] at hr; have := hnb_deg i; have := hnb_deg j
      rcases hpw45 with h | h <;> [left; right] <;> omega)
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdsK₃, hout₃⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by omega)
      (ptrBase := ptrH) (edgeBase := edgeH) (outBase := b6) k
      (by have he := (hdisj_pe b6 (by simp)).2; have := hS_m
          rcases he with h | h <;> [left; right] <;> omega)
      hwf₂ hrep₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have hrep₃ := hrep_frame (by simp) _ (hnb_deg k) hout₃ hrep₂
  have hdsI₃ : DiskSlice cfg₃.disk B b4.val (adjElemList W H i) :=
    hdsI₂.frame_unchanged fun r hr => hout₃ _ (by
      rw [adjElemList_length] at hr; have := hnb_deg i; have := hnb_deg k
      rcases hpw46 with h | h <;> [left; right] <;> omega)
  have hdsJ₃ : DiskSlice cfg₃.disk B b5.val (adjElemList W H j) :=
    hdsJ₂.frame_unchanged fun r hr => hout₃ _ (by
      rw [adjElemList_length] at hr; have := hnb_deg j; have := hnb_deg k
      rcases hpw56 with h | h <;> [left; right] <;> omega)
  -- Step 4: I_jk = N(j) ∩ N(k) -> b7
  have hlenI := adjElemList_length W H i
  have hlenJ := adjElemList_length W H j
  have hlenK := adjElemList_length W H k
  have hpwI := adjElemList_pairwise (W := W) (by omega) H i
  have hpwJ := adjElemList_pairwise (W := W) (by omega) H j
  have hpwK := adjElemList_pairwise (W := W) (by omega) H k
  have hspecIjk := runTwoStream_sortedInter_spec (adjElemList W H j) (adjElemList W H k) hpwJ hpwK
  set listIjk := (runTwoStream (sortedInterStep (W := W)) ()
    (adjElemList W H j) (adjElemList W H k)).2
  have hlenIjk_le : listIjk.length ≤ 2 * n := by
    have hnd : listIjk.Nodup := hspecIjk.1.imp fun {a b} hab h => by rw [h] at hab; omega
    have hsub : listIjk.toFinset ⊆ (adjElemList W H j).toFinset := fun e he => by
      rw [List.mem_toFinset] at he ⊢; exact ((hspecIjk.2 e).mp he).1
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hc
    have hle := List.toFinset_card_le (adjElemList W H j)
    have := hdeg_le j; omega
  have hnbIjk : numBlocks B listIjk.length ≤ S := (numBlocks_mono hlenIjk_le).trans hS_2n
  obtain ⟨cfg₄, hrun₄, hdsIjk₄, hout₄⟩ := emTwoStream_run hB hF (sortedInterStep (W := W))
    (baseL := b5) (baseR := b6) (outBase := b7)
    (xs := adjElemList W H j) (ys := adjElemList W H k)
    (by rw [hlenJ, hlenK]; have := hdeg_le j; have := hdeg_le k; omega)
    (by rw [hlenJ, hlenK]; have := hdeg_le j; have := hdeg_le k
        have := (numBlocks_mono (B := B) (show H.degree j + H.degree k ≤ 2 * n by omega)).trans
          hS_2n
        have := hnb_deg j; rcases hpw57 with h | h <;> [right; left] <;> omega)
    (by rw [hlenJ, hlenK]; have := hdeg_le j; have := hdeg_le k
        have := (numBlocks_mono (B := B) (show H.degree j + H.degree k ≤ 2 * n by omega)).trans
          hS_2n
        have := hnb_deg k; rcases hpw67 with h | h <;> [right; left] <;> omega)
    () cfg₃ hwf₃ hdsJ₃ hdsK₃
  change ∀ a, a < b7.val ∨ b7.val + numBlocks B listIjk.length ≤ a → cfg₄.disk a = cfg₃.disk a
    at hout₄
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  have hrep₄ := hrep_frame (by simp) _ hnbIjk hout₄ hrep₃
  have hdsI₄ : DiskSlice cfg₄.disk B b4.val (adjElemList W H i) :=
    hdsI₃.frame_unchanged fun r hr => hout₄ _ (by
      rw [hlenI] at hr; have := hnb_deg i; have := hnbIjk
      rcases hpw47 with h | h <;> [left; right] <;> omega)
  have hdsJ₄ : DiskSlice cfg₄.disk B b5.val (adjElemList W H j) :=
    hdsJ₃.frame_unchanged fun r hr => hout₄ _ (by
      rw [hlenJ] at hr; have := hnb_deg j; have := hnbIjk
      rcases hpw57 with h | h <;> [left; right] <;> omega)
  have hdsK₄ : DiskSlice cfg₄.disk B b6.val (adjElemList W H k) :=
    hdsK₃.frame_unchanged fun r hr => hout₄ _ (by
      rw [hlenK] at hr; have := hnb_deg k; have := hnbIjk
      rcases hpw67 with h | h <;> [left; right] <;> omega)
  -- Step 5: check (listIjk \ {i}) \ N(i)
  have hspecZ := runTwoStream_dynFindDiffSkip_spec (some ⟨i.val, by omega⟩) listIjk
    (adjElemList W H i) hspecIjk.1 hpwI
  obtain ⟨cfg₅, hrun₅, _, hout₅⟩ := emTwoStream_run hB hF (dynFindDiffSkipStep (W := W))
    (baseL := b7) (baseR := b4) (outBase := b8) (xs := listIjk) (ys := adjElemList W H i)
    (by rw [hlenI]; have := hdeg_le i; omega)
    (by rw [hlenI]; have := hdeg_le i
        have := (numBlocks_mono (B := B)
          (show listIjk.length + H.degree i ≤ 3 * n by omega)).trans hS_3n
        have := hnbIjk; rcases hpw78 with h | h <;> [right; left] <;> omega)
    (by rw [hlenI]; have := hdeg_le i
        have := (numBlocks_mono (B := B)
          (show listIjk.length + H.degree i ≤ 3 * n by omega)).trans hS_3n
        have := hnb_deg i; rcases hpw48 with h | h <;> [right; left] <;> omega)
    (some ⟨i.val, by omega⟩, none) cfg₄ hwf₄ hdsIjk₄ hdsI₄
  have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
  have hout5_nil : (runTwoStream (dynFindDiffSkipStep (W := W)) (some ⟨i.val, by omega⟩, none)
      listIjk (adjElemList W H i)).2 = [] := hspecZ.1
  have hdisk₅ : cfg₅.disk = cfg₄.disk := by
    funext a; exact hout₅ a (by rw [hout5_nil, List.length_nil, numBlocks_zero]; omega)
  -- Helper lemmas for finOfNat on block counts
  have hfn_nb : ∀ len (hle : len ≤ 3 * n), finOfNat W (numBlocks B len) =
      ⟨numBlocks B len, by
        have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  have hio_scan_le : ∀ len ≤ 2 * n, numBlocks B len ≤ 2 * scanIO B n := fun len hle => by
    have h1 := numBlocks_mono (B := B) hle
    have h2 : numBlocks B (2 * n) ≤ 2 * numBlocks B n := by
      rw [two_mul, two_mul]; exact numBlocks_add_le hB
    have h3 := numBlocks_le_scanIO B n
    omega
  have hscan1 : 1 ≤ scanIO B n := one_le_scanIO B n
  have hio_deg : ∀ v : Fin n, scanIO B (H.degree v) ≤ scanIO B n := fun v =>
    scanIO_mono (hdeg_le v)
  have hnb_deg_le : ∀ v : Fin n, numBlocks B (H.degree v) ≤ scanIO B n := fun v =>
    (numBlocks_mono (hdeg_le v)).trans (numBlocks_le_scanIO B n)
  let inp0 := (ptrH, edgeH, (⟨i.val, by omega⟩ : Fin W), (⟨j.val, by omega⟩ : Fin W),
    (⟨k.val, by omega⟩ : Fin W), b4, b5, b6, b7, b8)
  let dIF : Fin W := ⟨H.degree i, by have := hdeg_le i; omega⟩
  let dJF : Fin W := ⟨H.degree j, by have := hdeg_le j; omega⟩
  let dKF : Fin W := ⟨H.degree k, by have := hdeg_le k; omega⟩
  let st0 := (inp0, dIF, dJF, dKF)
  have hio15 : io₁ + (io₂ + (io₃ +
      ((numBlocks B (H.degree j) + numBlocks B (H.degree k) + numBlocks B listIjk.length) +
        (numBlocks B listIjk.length + numBlocks B (H.degree i))))) ≤ 22 * scanIO B n := by
    have := hio_deg i; have := hio_deg j; have := hio_deg k
    have := hnb_deg_le i; have := hnb_deg_le j; have := hnb_deg_le k
    have := hio_scan_le listIjk.length hlenIjk_le
    omega
  -- Common prefix run for Steps 1..5
  set optZ := (runTwoStream (dynFindDiffSkipStep (W := W)) (some ⟨i.val, by omega⟩, none)
    listIjk (adjElemList W H i)).1.2
  have hpre : ∀ {tail : EMProg W M B
      (((Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) ×
        Fin W × Fin W × Fin W) × Option (Fin W)) (SplitCert W)}
      {cert : SplitCert W} {cfgEnd : EMConfig W (M / B)} {ioTail : ℕ},
      tail.Run (st0, optZ) cfg₅ cert cfgEnd ioTail →
      (let ex := emExtractNbrs (W := W) (M := M) (B := B) (by omega)
       let tsInter := emTwoStream (W := W) (M := M) (B := B) hF (sortedInterStep (W := W))
       let tsDiff := emTwoStream (W := W) (M := M) (B := B) hF (dynFindDiffSkipStep (W := W))
       let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
       let St := In × Fin W × Fin W × Fin W
       ((EMProg.pure fun inp =>
           let (pH, eH, i, _, _, b4, _, _, _, _) := inp
           (inp, (pH, eH, i, b4))).comp (ex.first In)).comp
         (((EMProg.pure fun (inp, dI) =>
             let (pH, eH, _, j, _, _, b5, _, _, _) := inp; ((inp, dI), (pH, eH, j, b5))).comp
           ((ex.first (In × Fin W)).comp (EMProg.pure fun ((inp, dI), dJ) => (inp, dI, dJ)))).comp
           (((EMProg.pure fun (inp, dI, dJ) =>
               let (pH, eH, _, _, k, _, _, b6, _, _) := inp; ((inp, dI, dJ), (pH, eH, k, b6))).comp
             ((ex.first (In × Fin W × Fin W)).comp
               (EMProg.pure fun ((inp, dI, dJ), dK) => (inp, dI, dJ, dK)))).comp
             (((EMProg.pure fun st =>
                 let ((_, _, _, _, _, _, b5, b6, b7, _), _, dJ, dK) := st
                 (st, (b5, finOfNat W (numBlocks B dJ.val),
                   b6, finOfNat W (numBlocks B dK.val), b7, ()))).comp
               ((tsInter.first St).comp (EMProg.pure fun (st, (_, lenI)) => (st, lenI)))).comp
               (((EMProg.pure fun (st, lenI) =>
                   let ((_, _, i, _, _, b4, _, _, b7, b8), dI, _, _) := st
                   (st, (b7, finOfNat W (numBlocks B lenI.val),
                     b4, finOfNat W (numBlocks B dI.val), b8,
                     (some i, (none : Option (Fin W)))))).comp
                 ((tsDiff.first St).comp
                   (EMProg.pure fun (st, ((_, ans), _)) => (st, ans)))).comp tail))))).Run
        inp0 cfg cert cfgEnd
        (io₁ + (io₂ + (io₃ +
          ((numBlocks B (H.degree j) + numBlocks B (H.degree k) + numBlocks B listIjk.length) +
            ((numBlocks B listIjk.length + numBlocks B (H.degree i)) + ioTail))))) := by
    intro tail cert cfgEnd ioTail htail
    have hrun₄' := hrun₄; simp only [hlenJ, hlenK] at hrun₄'
    have hrun₅' := hrun₅
    simp only [hlenI, hout5_nil, List.length_nil, numBlocks_zero, Nat.add_zero] at hrun₅'
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp0, dIF)) ?_ ?_
    · rw [← Nat.zero_add io₁]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      exact EMProg.run_first _ hrun₁
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := (inp0, dIF, dJF)) ?_ ?_
      · rw [← Nat.zero_add io₂]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simpa only [Nat.add_zero] using EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂)
          (EMProg.run_pure _ _ cfg₂)
      · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := st0) ?_ ?_
        · rw [← Nat.zero_add io₃]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          simpa only [Nat.add_zero] using EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃)
            (EMProg.run_pure _ _ cfg₃)
        · refine EMProg.run_comp hwf₃ (cfg₁ := cfg₄) (c := (st0, ⟨listIjk.length, by omega⟩)) ?_ ?_
          · rw [← Nat.zero_add (numBlocks B (H.degree j) + numBlocks B (H.degree k) +
              numBlocks B listIjk.length)]
            refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
            simp only [st0, inp0, dJF, dKF, hfn_nb (H.degree j) (by have := hdeg_le j; omega),
              hfn_nb (H.degree k) (by have := hdeg_le k; omega)]
            simpa only [Nat.add_zero] using EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄')
              (EMProg.run_pure _ _ cfg₄)
          · refine EMProg.run_comp hwf₄ (cfg₁ := cfg₅) (c := (st0, optZ)) ?_ htail
            rw [← Nat.zero_add (numBlocks B listIjk.length + numBlocks B (H.degree i))]
            refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
            simp only [st0, inp0, dIF, hfn_nb listIjk.length (by omega),
              hfn_nb (H.degree i) (by have := hdeg_le i; omega)]
            simpa only [Nat.add_zero] using EMProg.run_comp hwf₄ (EMProg.run_first _ hrun₅')
              (EMProg.run_pure _ _ cfg₅)
  -- Dispatch on optZ
  cases hoptZ : optZ with
  | some zF =>
      obtain ⟨hz_ne_i, ⟨ez, hez, hzeq⟩, hnot_i⟩ := hspecZ.2.2.1 zF hoptZ
      have ⟨hezJ, ezk, hezk, hf0k⟩ := (hspecIjk.2 ez).mp hez
      obtain ⟨z, hzj, rfl⟩ := (mem_adjElemList_elem_iff H j ez).mp hezJ
      have hz_val : z.val = zF.val := by
        rw [← hzeq]; simp [finOfNat_val (by omega : z.val < W)]
      have hzk : H.Adj k z := by
        obtain ⟨z', hkz', heq'⟩ := (mem_adjElemList_elem_iff H k ezk).mp hezk
        rw [heq'] at hf0k
        have hzz' : z' = z := Fin.ext (by
          have h := congrArg Fin.val hf0k
          simpa only [mkElem_eq_mk,
            finOfNat_val (by omega : z'.val < W),
            finOfNat_val (by omega : z.val < W)] using h)
        rwa [← hzz']
      have hniz : ¬ H.Adj i z := fun hiz =>
        hnot_i (mkElem W z.val 0 0 0) ((mem_adjElemList_elem_iff H i _).mpr ⟨z, hiz, rfl⟩) hzeq
      have hiz_ne : i ≠ z := fun h => by
        have hv : i.val = z.val := congrArg Fin.val h
        exact hz_ne_i (congrArg some (Fin.ext (by dsimp only; omega)))
      set ioZero : ℕ := 0
      refine ⟨SplitCert.noC4 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ zF ⟨k.val, by omega⟩,
        cfg₅,
        io₁ + (io₂ + (io₃ +
          ((numBlocks B (H.degree j) + numBlocks B (H.degree k) + numBlocks B listIjk.length) +
            ((numBlocks B listIjk.length + numBlocks B (H.degree i)) + ioZero)))),
        ?_, by omega, ?_, fun a ha => ?_⟩
      · dsimp only [emSplitNoCertNonPEO]
        refine hpre ?_
        rw [← Nat.zero_add ioZero]
        refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
        simp only [hoptZ, st0, inp0, ioZero]
        exact EMProg.run_cond_inl (EMProg.run_pure id _ cfg₅)
      · refine ⟨i.isLt, j.isLt, by omega, k.isLt, ?_⟩
        have hz_fin : (⟨zF.val, by omega⟩ : Fin n) = z := Fin.ext hz_val.symm
        simp only [Fin.eta, hz_fin]
        exact ⟨h_ij, hzj, hzk.symm, h_ik.symm, hniz, hn_jk, hiz_ne, hjk.ne⟩
      · rw [hdisk₅,
          hout₄ a (by have hb := ha b7 (by simp); have := hnbIjk
                      rcases hb with h | h <;> [left; right] <;> omega),
          hout₃ a (by have hb := ha b6 (by simp); have := hnb_deg k
                      rcases hb with h | h <;> [left; right] <;> omega),
          hout₂ a (by have hb := ha b5 (by simp); have := hnb_deg j
                      rcases hb with h | h <;> [left; right] <;> omega),
          hout₁ a (by have hb := ha b4 (by simp); have := hnb_deg i
                      rcases hb with h | h <;> [left; right] <;> omega)]
  | none =>
      -- Every common neighbor z ≠ i of j and k is adjacent to i.
      have hnoC4 : ∀ z : Fin n, z ≠ i → H.Adj j z → H.Adj k z → H.Adj i z := by
        intro z hzi hzj hzk
        have hz_mem : mkElem W z.val 0 0 0 ∈ listIjk := (hspecIjk.2 _).mpr
          ⟨(mem_adjElemList_elem_iff H j _).mpr ⟨z, hzj, rfl⟩,
            mkElem W z.val 0 0 0, (mem_adjElemList_elem_iff H k _).mpr ⟨z, hzk, rfl⟩, rfl⟩
        have hz_sk : some (mkElem W z.val 0 0 0).f0 ≠ some ⟨i.val, by omega⟩ := fun h => by
          have hv := congrArg Fin.val (Option.some.inj h)
          simp only [mkElem_eq_mk,
            finOfNat_val (by omega : z.val < W)] at hv
          exact hzi (Fin.ext hv)
        obtain ⟨e, he, hfe⟩ := hspecZ.2.2.2 hoptZ _ hz_mem hz_sk
        obtain ⟨u, hiu, rfl⟩ := (mem_adjElemList_elem_iff H i e).mp he
        have huz : u = z := Fin.ext (by
          have hv := congrArg Fin.val hfe
          simpa only [mkElem_eq_mk,
            finOfNat_val (by omega : u.val < W),
            finOfNat_val (by omega : z.val < W)] using hv)
        rwa [← huz]
      -- Step B1: U_ik = N(i) ∪ N(k) -> b7
      have hspecUik :=
        runTwoStream_sortedUnion_spec (adjElemList W H i) (adjElemList W H k) hpwI hpwK
      set listUik := (runTwoStream (sortedUnionStep (W := W)) ()
        (adjElemList W H i) (adjElemList W H k)).2
      have hlenUik_le : listUik.length ≤ 2 * n := by
        have h := sortedUnion_length_le (adjElemList W H i) (adjElemList W H k) hpwI hpwK
        change listUik.length ≤ _ at h
        rw [hlenI, hlenK] at h
        have := hdeg_le i; have := hdeg_le k; omega
      have hnbUik : numBlocks B listUik.length ≤ S := (numBlocks_mono hlenUik_le).trans hS_2n
      obtain ⟨cfg₆, hrun₆, hdsUik₆, hout₆⟩ := emTwoStream_run hB hF (sortedUnionStep (W := W))
        (baseL := b4) (baseR := b6) (outBase := b7)
        (xs := adjElemList W H i) (ys := adjElemList W H k)
        (by rw [hlenI, hlenK]; have := hdeg_le i; have := hdeg_le k; omega)
        (by rw [hlenI, hlenK]; have := hdeg_le i; have := hdeg_le k
            have := (numBlocks_mono (B := B)
              (show H.degree i + H.degree k ≤ 2 * n by omega)).trans hS_2n
            have := hnb_deg i; rcases hpw47 with h | h <;> [right; left] <;> omega)
        (by rw [hlenI, hlenK]; have := hdeg_le i; have := hdeg_le k
            have := (numBlocks_mono (B := B)
              (show H.degree i + H.degree k ≤ 2 * n by omega)).trans hS_2n
            have := hnb_deg k; rcases hpw67 with h | h <;> [right; left] <;> omega)
        () cfg₅ hwf₅ (by rw [hdisk₅]; exact hdsI₄) (by rw [hdisk₅]; exact hdsK₄)
      change ∀ a, a < b7.val ∨ b7.val + numBlocks B listUik.length ≤ a → cfg₆.disk a = cfg₅.disk a
        at hout₆
      have hwf₆ : cfg₆.WellFormed B := hrun₆.wellFormed hwf₅
      have hrep₆ := hrep_frame (by simp) _ hnbUik hout₆ (by rw [hdisk₅]; exact hrep₄)
      have hdsI₆ : DiskSlice cfg₆.disk B b4.val (adjElemList W H i) :=
        (by rw [hdisk₅]; exact hdsI₄ : DiskSlice cfg₅.disk B b4.val _).frame_unchanged fun r hr =>
          hout₆ _ (by rw [hlenI] at hr; have := hnb_deg i; have := hnbUik
                      rcases hpw47 with h | h <;> [left; right] <;> omega)
      have hdsJ₆ : DiskSlice cfg₆.disk B b5.val (adjElemList W H j) :=
        (by rw [hdisk₅]; exact hdsJ₄ : DiskSlice cfg₅.disk B b5.val _).frame_unchanged fun r hr =>
          hout₆ _ (by rw [hlenJ] at hr; have := hnb_deg j; have := hnbUik
                      rcases hpw57 with h | h <;> [left; right] <;> omega)
      have hdsK₆ : DiskSlice cfg₆.disk B b6.val (adjElemList W H k) :=
        (by rw [hdisk₅]; exact hdsK₄ : DiskSlice cfg₅.disk B b6.val _).frame_unchanged fun r hr =>
          hout₆ _ (by rw [hlenK] at hr; have := hnb_deg k; have := hnbUik
                      rcases hpw67 with h | h <;> [left; right] <;> omega)
      -- Step B2: x ∈ (N(j) \ {i}) \ U_ik
      have hspecX := runTwoStream_dynFindDiffSkip_spec (some ⟨i.val, by omega⟩)
        (adjElemList W H j) listUik hpwJ hspecUik.1
      obtain ⟨cfg₇, hrun₇, _, hout₇⟩ := emTwoStream_run hB hF (dynFindDiffSkipStep (W := W))
        (baseL := b5) (baseR := b7) (outBase := b8) (xs := adjElemList W H j) (ys := listUik)
        (by rw [hlenJ]; have := hdeg_le j; omega)
        (by rw [hlenJ]; have := hdeg_le j
            have := (numBlocks_mono (B := B)
              (show H.degree j + listUik.length ≤ 3 * n by omega)).trans hS_3n
            have := hnb_deg j; rcases hpw58 with h | h <;> [right; left] <;> omega)
        (by rw [hlenJ]; have := hdeg_le j
            have := (numBlocks_mono (B := B)
              (show H.degree j + listUik.length ≤ 3 * n by omega)).trans hS_3n
            have := hnbUik; rcases hpw78 with h | h <;> [right; left] <;> omega)
        (some ⟨i.val, by omega⟩, none) cfg₆ hwf₆ hdsJ₆ hdsUik₆
      have hwf₇ : cfg₇.WellFormed B := hrun₇.wellFormed hwf₆
      have hout7_nil : (runTwoStream (dynFindDiffSkipStep (W := W)) (some ⟨i.val, by omega⟩, none)
          (adjElemList W H j) listUik).2 = [] := hspecX.1
      have hdisk₇ : cfg₇.disk = cfg₆.disk := by
        funext a; exact hout₇ a (by rw [hout7_nil, List.length_nil, numBlocks_zero]; omega)
      -- Prove optX = some xF!
      have hexX : ∃ xF : Fin W, (runTwoStream (dynFindDiffSkipStep (W := W))
          (some ⟨i.val, by omega⟩, none) (adjElemList W H j) listUik).1.2 = some xF := by
        cases hox : (runTwoStream (dynFindDiffSkipStep (W := W))
            (some ⟨i.val, by omega⟩, none) (adjElemList W H j) listUik).1.2 with
        | some xF => exact ⟨xF, rfl⟩
        | none =>
            exfalso
            obtain ⟨x₀, hxj, hnxi, hxne_i, _, _⟩ :=
              exists_private_neighbor_of_degree_le (hdeg (le_of_lt hij))
                h_ij.symm h_ik hn_jk hjk.ne
            have hnxk : ¬ H.Adj x₀ k := fun hxk => hnxi (hnoC4 x₀ hxne_i hxj hxk.symm)
            have hx_sk : some (mkElem W x₀.val 0 0 0).f0 ≠ some ⟨i.val, by omega⟩ := fun h => by
              have hv := congrArg Fin.val (Option.some.inj h)
              simp only [mkElem_eq_mk,
                finOfNat_val (by omega : x₀.val < W)] at hv
              exact hxne_i (Fin.ext hv)
            obtain ⟨e, he, hfe⟩ := hspecX.2.2.2 hox _
              ((mem_adjElemList_elem_iff H j _).mpr ⟨x₀, hxj, rfl⟩) hx_sk
            rcases (hspecUik.2 (mkElem W x₀.val 0 0 0).f0).mp ⟨e, he, hfe⟩ with
              ⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩
            · obtain ⟨u, hiu, rfl⟩ := (mem_adjElemList_elem_iff H i a).mp ha
              have : u = x₀ := Fin.ext (by
                have hv := congrArg Fin.val hfa
                simpa only [mkElem_eq_mk,
                  finOfNat_val (by omega : u.val < W),
                  finOfNat_val (by omega : x₀.val < W)] using hv)
              exact hnxi (this ▸ hiu)
            · obtain ⟨u, hku, rfl⟩ := (mem_adjElemList_elem_iff H k a).mp ha
              have : u = x₀ := Fin.ext (by
                have hv := congrArg Fin.val hfa
                simpa only [mkElem_eq_mk,
                  finOfNat_val (by omega : u.val < W),
                  finOfNat_val (by omega : x₀.val < W)] using hv)
              exact hnxk (this ▸ hku.symm)
      obtain ⟨xF, hxF_eq⟩ := hexX
      obtain ⟨hx_nei, ⟨ex, hexJ, hxeq⟩, hx_notU⟩ := hspecX.2.2.1 xF hxF_eq
      obtain ⟨x, hjx, rfl⟩ := (mem_adjElemList_elem_iff H j ex).mp hexJ
      have hx_val : x.val = xF.val := by
        rw [← hxeq]; simp [finOfNat_val (by omega : x.val < W)]
      have hnix : ¬ H.Adj i x := fun hix => by
        obtain ⟨e, he, hfe⟩ := (hspecUik.2 xF).mpr
          (Or.inl ⟨mkElem W x.val 0 0 0, (mem_adjElemList_elem_iff H i _).mpr ⟨x, hix, rfl⟩, hxeq⟩)
        exact hx_notU e he hfe
      have hnkx : ¬ H.Adj k x := fun hkx => by
        obtain ⟨e, he, hfe⟩ := (hspecUik.2 xF).mpr
          (Or.inr ⟨mkElem W x.val 0 0 0, (mem_adjElemList_elem_iff H k _).mpr ⟨x, hkx, rfl⟩, hxeq⟩)
        exact hx_notU e he hfe
      -- Step B3: U_ij = N(i) ∪ N(j) -> b7
      have hspecUij :=
        runTwoStream_sortedUnion_spec (adjElemList W H i) (adjElemList W H j) hpwI hpwJ
      set listUij := (runTwoStream (sortedUnionStep (W := W)) ()
        (adjElemList W H i) (adjElemList W H j)).2
      have hlenUij_le : listUij.length ≤ 2 * n := by
        have h := sortedUnion_length_le (adjElemList W H i) (adjElemList W H j) hpwI hpwJ
        change listUij.length ≤ _ at h
        rw [hlenI, hlenJ] at h
        have := hdeg_le i; have := hdeg_le j; omega
      have hnbUij : numBlocks B listUij.length ≤ S := (numBlocks_mono hlenUij_le).trans hS_2n
      obtain ⟨cfg₈, hrun₈, hdsUij₈, hout₈⟩ := emTwoStream_run hB hF (sortedUnionStep (W := W))
        (baseL := b4) (baseR := b5) (outBase := b7)
        (xs := adjElemList W H i) (ys := adjElemList W H j)
        (by rw [hlenI, hlenJ]; have := hdeg_le i; have := hdeg_le j; omega)
        (by rw [hlenI, hlenJ]; have := hdeg_le i; have := hdeg_le j
            have := (numBlocks_mono (B := B)
              (show H.degree i + H.degree j ≤ 2 * n by omega)).trans hS_2n
            have := hnb_deg i; rcases hpw47 with h | h <;> [right; left] <;> omega)
        (by rw [hlenI, hlenJ]; have := hdeg_le i; have := hdeg_le j
            have := (numBlocks_mono (B := B)
              (show H.degree i + H.degree j ≤ 2 * n by omega)).trans hS_2n
            have := hnb_deg j; rcases hpw57 with h | h <;> [right; left] <;> omega)
        () cfg₇ hwf₇ (by rw [hdisk₇]; exact hdsI₆) (by rw [hdisk₇]; exact hdsJ₆)
      change ∀ a, a < b7.val ∨ b7.val + numBlocks B listUij.length ≤ a → cfg₈.disk a = cfg₇.disk a
        at hout₈
      have hwf₈ : cfg₈.WellFormed B := hrun₈.wellFormed hwf₇
      have hrep₈ := hrep_frame (by simp) _ hnbUij hout₈ (by rw [hdisk₇]; exact hrep₆)
      have hdsK₈ : DiskSlice cfg₈.disk B b6.val (adjElemList W H k) :=
        (by rw [hdisk₇]; exact hdsK₆ : DiskSlice cfg₇.disk B b6.val _).frame_unchanged fun r hr =>
          hout₈ _ (by rw [hlenK] at hr; have := hnb_deg k; have := hnbUij
                      rcases hpw67 with h | h <;> [left; right] <;> omega)
      -- Step B4: y ∈ (N(k) \ {i}) \ U_ij
      have hspecY := runTwoStream_dynFindDiffSkip_spec (some ⟨i.val, by omega⟩)
        (adjElemList W H k) listUij hpwK hspecUij.1
      obtain ⟨cfg₉, hrun₉, _, hout₉⟩ := emTwoStream_run hB hF (dynFindDiffSkipStep (W := W))
        (baseL := b6) (baseR := b7) (outBase := b8) (xs := adjElemList W H k) (ys := listUij)
        (by rw [hlenK]; have := hdeg_le k; omega)
        (by rw [hlenK]; have := hdeg_le k
            have := (numBlocks_mono (B := B)
              (show H.degree k + listUij.length ≤ 3 * n by omega)).trans hS_3n
            have := hnb_deg k; rcases hpw68 with h | h <;> [right; left] <;> omega)
        (by rw [hlenK]; have := hdeg_le k
            have := (numBlocks_mono (B := B)
              (show H.degree k + listUij.length ≤ 3 * n by omega)).trans hS_3n
            have := hnbUij; rcases hpw78 with h | h <;> [right; left] <;> omega)
        (some ⟨i.val, by omega⟩, none) cfg₈ hwf₈ hdsK₈ hdsUij₈
      have hwf₉ : cfg₉.WellFormed B := hrun₉.wellFormed hwf₈
      have hout9_nil : (runTwoStream (dynFindDiffSkipStep (W := W)) (some ⟨i.val, by omega⟩, none)
          (adjElemList W H k) listUij).2 = [] := hspecY.1
      have hdisk₉ : cfg₉.disk = cfg₈.disk := by
        funext a; exact hout₉ a (by rw [hout9_nil, List.length_nil, numBlocks_zero]; omega)
      have hexY : ∃ yF : Fin W, (runTwoStream (dynFindDiffSkipStep (W := W))
          (some ⟨i.val, by omega⟩, none) (adjElemList W H k) listUij).1.2 = some yF := by
        cases hoy : (runTwoStream (dynFindDiffSkipStep (W := W))
            (some ⟨i.val, by omega⟩, none) (adjElemList W H k) listUij).1.2 with
        | some yF => exact ⟨yF, rfl⟩
        | none =>
            exfalso
            obtain ⟨y₀, hyk, hnyi, hyne_i, _, _⟩ :=
              exists_private_neighbor_of_degree_le (hdeg (le_of_lt (hij.trans hjk))) h_ik.symm h_ij
                (fun h => hn_jk h.symm) hjk.ne.symm
            have hnyj : ¬ H.Adj y₀ j := fun hyj => hnyi (hnoC4 y₀ hyne_i hyj.symm hyk)
            have hy_sk : some (mkElem W y₀.val 0 0 0).f0 ≠ some ⟨i.val, by omega⟩ := fun h => by
              have hv := congrArg Fin.val (Option.some.inj h)
              simp only [mkElem_eq_mk,
                finOfNat_val (by omega : y₀.val < W)] at hv
              exact hyne_i (Fin.ext hv)
            obtain ⟨e, he, hfe⟩ := hspecY.2.2.2 hoy _
              ((mem_adjElemList_elem_iff H k _).mpr ⟨y₀, hyk, rfl⟩) hy_sk
            rcases (hspecUij.2 (mkElem W y₀.val 0 0 0).f0).mp ⟨e, he, hfe⟩ with
              ⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩
            · obtain ⟨u, hiu, rfl⟩ := (mem_adjElemList_elem_iff H i a).mp ha
              have : u = y₀ := Fin.ext (by
                have hv := congrArg Fin.val hfa
                simpa only [mkElem_eq_mk,
                  finOfNat_val (by omega : u.val < W),
                  finOfNat_val (by omega : y₀.val < W)] using hv)
              exact hnyi (this ▸ hiu)
            · obtain ⟨u, hju, rfl⟩ := (mem_adjElemList_elem_iff H j a).mp ha
              have : u = y₀ := Fin.ext (by
                have hv := congrArg Fin.val hfa
                simpa only [mkElem_eq_mk,
                  finOfNat_val (by omega : u.val < W),
                  finOfNat_val (by omega : y₀.val < W)] using hv)
              exact hnyj (this ▸ hju.symm)
      obtain ⟨yF, hyF_eq⟩ := hexY
      obtain ⟨hy_nei, ⟨ey, heyK, hyeq⟩, hy_notU⟩ := hspecY.2.2.1 yF hyF_eq
      obtain ⟨y, hky, rfl⟩ := (mem_adjElemList_elem_iff H k ey).mp heyK
      have hy_val : y.val = yF.val := by
        rw [← hyeq]; simp [finOfNat_val (by omega : y.val < W)]
      have hniy : ¬ H.Adj i y := fun hiy => by
        obtain ⟨e, he, hfe⟩ := (hspecUij.2 yF).mpr
          (Or.inl ⟨mkElem W y.val 0 0 0, (mem_adjElemList_elem_iff H i _).mpr ⟨y, hiy, rfl⟩, hyeq⟩)
        exact hy_notU e he hfe
      have hnjy : ¬ H.Adj j y := fun hjy => by
        obtain ⟨e, he, hfe⟩ := (hspecUij.2 yF).mpr
          (Or.inr ⟨mkElem W y.val 0 0 0, (mem_adjElemList_elem_iff H j _).mpr ⟨y, hjy, rfl⟩, hyeq⟩)
        exact hy_notU e he hfe
      -- Step B5: test H.Adj x y via emIsAdj (scratch := b7)
      obtain ⟨cfg₁₀, io₁₀, hrun₁₀, hio₁₀, hout₁₀⟩ :=
        emIsAdj_run hB (by omega) H (by omega) (by omega)
          (ptrBase := ptrH) (edgeBase := edgeH) (scrBase := b7) x y
          (by have he := (hdisj_pe b7 (by simp)).2; have := hS_m
              rcases he with h | h <;> [left; right] <;> omega)
          hwf₉ (by rw [hdisk₉]; exact hrep₈)
      have hxF_fin : (⟨x.val, by omega⟩ : Fin W) = xF := Fin.ext hx_val
      have hyF_fin : (⟨y.val, by omega⟩ : Fin W) = yF := Fin.ext hy_val
      rw [hxF_fin, hyF_fin] at hrun₁₀
      set certOut : SplitCert W :=
        if decide (H.Adj x y) then
          SplitCert.noC5 ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ yF xF
        else
          SplitCert.no2K2 ⟨j.val, by omega⟩ xF ⟨k.val, by omega⟩ yF
      have hvalid_out : certOut.IsValidNoCert H := by
        dsimp only [certOut]
        by_cases hxy : H.Adj x y
        · simp only [hxy, decide_true, ↓reduceIte]
          refine ⟨j.isLt, i.isLt, k.isLt, by omega, by omega, ?_⟩
          have hxf : (⟨xF.val, by omega⟩ : Fin n) = x := Fin.ext hx_val.symm
          have hyf : (⟨yF.val, by omega⟩ : Fin n) = y := Fin.ext hy_val.symm
          simp only [Fin.eta, hxf, hyf]
          exact ⟨h_ij.symm, h_ik, hky, hxy.symm, hjx.symm, hn_jk, hnjy, hniy, hnix, hnkx⟩
        · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨j.isLt, by omega, k.isLt, by omega, ?_⟩
          have hxf : (⟨xF.val, by omega⟩ : Fin n) = x := Fin.ext hx_val.symm
          have hyf : (⟨yF.val, by omega⟩ : Fin n) = y := Fin.ext hy_val.symm
          simp only [Fin.eta, hxf, hyf]
          exact ⟨hjx, hky, hn_jk, hnjy, fun h => hnkx h.symm, hxy⟩
      -- Wire B1..B5 run
      have hrun₆' := hrun₆; simp only [hlenI, hlenK] at hrun₆'
      have hrun₇' := hrun₇
      simp only [hlenJ, hout7_nil, List.length_nil, numBlocks_zero, Nat.add_zero] at hrun₇'
      have hrun₈' := hrun₈; simp only [hlenI, hlenJ] at hrun₈'
      have hrun₉' := hrun₉
      simp only [hlenK, hout9_nil, List.length_nil, numBlocks_zero, Nat.add_zero] at hrun₉'
      set ioTail :=
        (numBlocks B (H.degree i) + numBlocks B (H.degree k) + numBlocks B listUik.length) +
          ((numBlocks B (H.degree j) + numBlocks B listUik.length) +
            ((numBlocks B (H.degree i) + numBlocks B (H.degree j) + numBlocks B listUij.length) +
              ((numBlocks B (H.degree k) + numBlocks B listUij.length) + io₁₀)))
      have hio_tail : ioTail ≤ 23 * scanIO B n := by
        have := hnb_deg_le i; have := hnb_deg_le j; have := hnb_deg_le k
        have := hio_scan_le listUik.length hlenUik_le
        have := hio_scan_le listUij.length hlenUij_le
        have := hio_deg x
        omega
      refine ⟨certOut, cfg₁₀,
        io₁ + (io₂ + (io₃ +
          ((numBlocks B (H.degree j) + numBlocks B (H.degree k) + numBlocks B listIjk.length) +
            ((numBlocks B listIjk.length + numBlocks B (H.degree i)) + ioTail)))),
        ?_, by omega, hvalid_out, fun a ha => ?_⟩
      · dsimp only [emSplitNoCertNonPEO]
        refine hpre ?_
        rw [← Nat.zero_add ioTail]
        refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
        simp only [hoptZ]
        apply EMProg.run_cond_inr
        refine EMProg.run_comp hwf₅ (cfg₁ := cfg₆) (c := (st0, ⟨listUik.length, by omega⟩)) ?_ ?_
        · rw [← Nat.zero_add (numBlocks B (H.degree i) + numBlocks B (H.degree k) +
            numBlocks B listUik.length)]
          refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
          simp only [st0, inp0, dIF, dKF, hfn_nb (H.degree i) (by have := hdeg_le i; omega),
            hfn_nb (H.degree k) (by have := hdeg_le k; omega)]
          simpa only [Nat.add_zero] using EMProg.run_comp hwf₅ (EMProg.run_first _ hrun₆')
            (EMProg.run_pure _ _ cfg₆)
        · refine EMProg.run_comp hwf₆ (cfg₁ := cfg₇) (c := (st0, xF)) ?_ ?_
          · rw [← Nat.zero_add (numBlocks B (H.degree j) + numBlocks B listUik.length)]
            refine EMProg.run_comp hwf₆ (EMProg.run_pure _ _ cfg₆) ?_
            simp only [st0, inp0, dJF, hfn_nb (H.degree j) (by have := hdeg_le j; omega),
              hfn_nb listUik.length (by omega)]
            have hc7 := EMProg.run_comp hwf₆ (EMProg.run_first _ hrun₇') (by
              simpa only [st0, inp0, hxF_eq, Option.getD_some] using
                EMProg.run_pure (W := W) (M := M) (B := B)
                  (fun p : ((Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W ×
                    Fin W × Fin W) × Fin W × Fin W × Fin W) ×
                    ((Option (Fin W) × Option (Fin W)) × Fin W) =>
                    (p.1, p.2.1.2.getD ⟨0, NeZero.pos W⟩))
                  (st0, ((runTwoStream (dynFindDiffSkipStep (W := W))
                    (some ⟨i.val, by omega⟩, none) (adjElemList W H j) listUik).1,
                    ⟨0, NeZero.pos W⟩)) cfg₇)
            rwa [Nat.add_zero] at hc7
          · refine EMProg.run_comp hwf₇ (cfg₁ := cfg₈)
                (c := ((st0, xF), ⟨listUij.length, by omega⟩)) ?_ ?_
            · rw [← Nat.zero_add (numBlocks B (H.degree i) + numBlocks B (H.degree j) +
                numBlocks B listUij.length)]
              refine EMProg.run_comp hwf₇ (EMProg.run_pure _ _ cfg₇) ?_
              simp only [st0, inp0, dIF, dJF, hfn_nb (H.degree i) (by have := hdeg_le i; omega),
                hfn_nb (H.degree j) (by have := hdeg_le j; omega)]
              simpa only [Nat.add_zero] using EMProg.run_comp hwf₇ (EMProg.run_first _ hrun₈')
                (EMProg.run_pure _ _ cfg₈)
            · refine EMProg.run_comp hwf₈ (cfg₁ := cfg₉) (c := (st0, xF, yF)) ?_ ?_
              · rw [← Nat.zero_add (numBlocks B (H.degree k) + numBlocks B listUij.length)]
                refine EMProg.run_comp hwf₈ (EMProg.run_pure _ _ cfg₈) ?_
                simp only [st0, inp0, dKF, hfn_nb (H.degree k) (by have := hdeg_le k; omega),
                  hfn_nb listUij.length (by omega)]
                have hc9 := EMProg.run_comp hwf₈ (EMProg.run_first _ hrun₉') (by
                  simpa only [st0, inp0, hyF_eq, Option.getD_some] using
                    EMProg.run_pure (W := W) (M := M) (B := B)
                      (fun p : (((Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W ×
                        Fin W × Fin W) × Fin W × Fin W × Fin W) × Fin W) ×
                        ((Option (Fin W) × Option (Fin W)) × Fin W) =>
                        (p.1.1, p.1.2, p.2.1.2.getD ⟨0, NeZero.pos W⟩))
                      ((st0, xF), ((runTwoStream (dynFindDiffSkipStep (W := W))
                        (some ⟨i.val, by omega⟩, none) (adjElemList W H k) listUij).1,
                        ⟨0, NeZero.pos W⟩)) cfg₉)
                rwa [Nat.add_zero] at hc9
              · rw [← Nat.zero_add io₁₀]
                refine EMProg.run_comp hwf₉ (EMProg.run_pure _ _ cfg₉) ?_
                simp only [st0, inp0]
                simpa only [Nat.add_zero] using EMProg.run_comp hwf₉ (EMProg.run_first _ hrun₁₀)
                  (EMProg.run_pure _ _ cfg₁₀)
      · rw [hout₁₀ a (by have hb := ha b7 (by simp); have := hnb_deg x
                         rcases hb with h | h <;> [left; right] <;> omega),
          hdisk₉,
          hout₈ a (by have hb := ha b7 (by simp); have := hnbUij
                      rcases hb with h | h <;> [left; right] <;> omega),
          hdisk₇,
          hout₆ a (by have hb := ha b7 (by simp); have := hnbUik
                      rcases hb with h | h <;> [left; right] <;> omega),
          hdisk₅,
          hout₄ a (by have hb := ha b7 (by simp); have := hnbIjk
                      rcases hb with h | h <;> [left; right] <;> omega),
          hout₃ a (by have hb := ha b6 (by simp); have := hnb_deg k
                      rcases hb with h | h <;> [left; right] <;> omega),
          hout₂ a (by have hb := ha b5 (by simp); have := hnb_deg j
                      rcases hb with h | h <;> [left; right] <;> omega),
          hout₁ a (by have hb := ha b4 (by simp); have := hnb_deg i
                      rcases hb with h | h <;> [left; right] <;> omega)]

/-! ### NO-certificate extractor 2: Non-clique top `k` (`emSplitNoCertNonClique`) -/

/-- Dynamic scan-fold finding the first `e` with `e.f0.val < bound.val`. -/
@[expose]
def dynFindLtStep {W : ℕ} : (Fin W × Option (Fin W)) → EMElem W → (Fin W × Option (Fin W))
  | (b, some a), _ => (b, some a)
  | (b, none), e => if e.f0.val < b.val then (b, some e.f0) else (b, none)

theorem foldl_dynFindLt_spec {W : ℕ} (b : Fin W) (xs : List (EMElem W)) :
    let r := xs.foldl (dynFindLtStep (W := W)) (b, none)
    r.1 = b ∧
      (∀ w, r.2 = some w → w.val < b.val ∧ ∃ e ∈ xs, e.f0 = w) ∧
      (r.2 = none → ∀ e ∈ xs, ¬ e.f0.val < b.val) := by
  have hsome : ∀ (a : Fin W) (l : List (EMElem W)),
      l.foldl (dynFindLtStep (W := W)) (b, some a) = (b, some a) := by
    intro a l; induction l with
    | nil => rfl
    | cons _ tl ih => exact ih
  induction xs with
  | nil => simp
  | cons x xt ih =>
      dsimp only
      rw [List.foldl_cons]
      by_cases hlt : x.f0.val < b.val
      · simp only [dynFindLtStep, hlt, ↓reduceIte, hsome]
        refine ⟨trivial, fun w hw => ?_, fun h => by simp at h⟩
        simp only [Option.some.injEq] at hw; subst hw
        exact ⟨hlt, x, List.mem_cons_self, rfl⟩
      · simp only [dynFindLtStep, hlt, ↓reduceIte]
        refine ⟨ih.1, fun w hw => ?_, fun hn e he => ?_⟩
        · obtain ⟨h1, e, het, h2⟩ := ih.2.1 w hw
          exact ⟨h1, e, List.mem_cons_of_mem x het, h2⟩
        · rcases List.mem_cons.mp he with rfl | het
          · exact hlt
          · exact ih.2.2 hn e het

/-- First-order EM program extracting `2K_2` `(i, x, j, z)` when `n - ω(H) ≤ i < j` and
`¬ H.Adj i j`, in `≤ 15 * scanIO B n` I/Os. Input: `(ptrH, edgeH, i, j, b4, b5)`. -/
@[expose]
def emSplitNoCertNonClique {W M B : ℕ} [NeZero W] (hF : 3 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) (SplitCert W) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let ex := emExtractNbrs (W := W) (M := M) (B := B) hF
  let fld := emScanFold (W := W) (M := M) (B := B) (by omega) (dynFindLtStep (W := W))
  let s1 : EMProg W M B In (In × Fin W) :=
    (EMProg.pure fun inp => let (pH, eH, i, _, b4, _) := inp; (inp, (pH, eH, i, b4))).comp
      (ex.first In)
  let s2 : EMProg W M B (In × Fin W) (In × Fin W) :=
    (EMProg.pure fun (inp, dI) =>
        let (_, _, i, _, b4, _) := inp
        (inp, (b4, finOfNat W (numBlocks B dI.val), (i, (none : Option (Fin W)))))).comp
      ((fld.first In).comp (EMProg.pure fun (inp, (_, optX)) => (inp, optX.getD ⟨0, NeZero.pos W⟩)))
  let s3 : EMProg W M B (In × Fin W) ((In × Fin W) × Fin W) :=
    (EMProg.pure fun (inp, x) =>
        let (pH, eH, _, j, _, b5) := inp; ((inp, x), (pH, eH, j, b5))).comp
      (ex.first (In × Fin W))
  let s4 : EMProg W M B ((In × Fin W) × Fin W) (SplitCert W) :=
    (EMProg.pure fun ((inp, x), dJ) =>
        let (_, _, i, j, _, b5) := inp
        ((i, x, j), (b5, finOfNat W (numBlocks B dJ.val), (i, (none : Option (Fin W)))))).comp
      ((fld.first (Fin W × Fin W × Fin W)).comp
        (EMProg.pure fun ((i, x, j), (_, optZ)) =>
          SplitCert.no2K2 i x j (optZ.getD ⟨0, NeZero.pos W⟩)))
  s1.comp (s2.comp (s3.comp s4))

theorem emSplitNoCertNonClique_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 3 ≤ M / B)
    {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hpeo : H.IsPerfectElimination (Equiv.refl (Fin n)))
    (hdeg : IsNonDecreasingDeg H (Equiv.refl (Fin n)))
    (hnW : n + 1 < W) (hmW : 2 * H.edgeFinset.card < W)
    {ptrH edgeH b4 b5 : Fin W}
    (i j : Fin n) (hi : n - H.cliqueNum ≤ i.val) (hij : i < j) (hnadj : ¬ H.Adj i j)
    (hdisj4 : (b4.val + numBlocks B n ≤ ptrH.val ∨ ptrH.val + numBlocks B (n + 1) ≤ b4.val) ∧
      (b4.val + numBlocks B (2 * H.edgeFinset.card) ≤ edgeH.val ∨
        edgeH.val + numBlocks B (2 * H.edgeFinset.card) ≤ b4.val))
    (hdisj5 : b5.val + numBlocks B (2 * H.edgeFinset.card) ≤ edgeH.val ∨
      edgeH.val + numBlocks B (2 * H.edgeFinset.card) ≤ b5.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B H cfg.disk ptrH.val edgeH.val) :
    ∃ cert cfg' io,
      (emSplitNoCertNonClique (W := W) (M := M) (B := B) hF).Run
        (ptrH, edgeH, ⟨i.val, by omega⟩, ⟨j.val, by omega⟩, b4, b5) cfg cert cfg' io ∧
      io ≤ 15 * scanIO B n ∧
      cert.IsValidNoCert H ∧
      (∀ a,
        (a < b4.val ∨ b4.val + numBlocks B n ≤ a) →
        (a < b5.val ∨ b5.val + numBlocks B n ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  have hdeg_le : ∀ v : Fin n, H.degree v ≤ n := fun v => by
    have := H.degree_lt_card_verts v; simp only [Fintype.card_fin] at this; omega
  have hnb_deg : ∀ v : Fin n, numBlocks B (H.degree v) ≤ numBlocks B n := fun v =>
    numBlocks_mono (hdeg_le v)
  have hnb_le_s : ∀ v : Fin n, numBlocks B (H.degree v) ≤ scanIO B n := fun v =>
    (hnb_deg v).trans (numBlocks_le_scanIO B n)
  have hfn_nb : ∀ v : Fin n, finOfNat W (numBlocks B (H.degree v)) =
      ⟨numBlocks B (H.degree v), by
        have := numBlocks_le_self (B := B) (N := H.degree v) hB; have := hdeg_le v; omega⟩ :=
    fun v => by
      ext
      exact finOfNat_val (by
        have := numBlocks_le_self (B := B) (N := H.degree v) hB; have := hdeg_le v; omega)
  -- Existence of x < i and z < i from nonClique_top_twoK2
  obtain ⟨x₀, z₀, hx₀i, hz₀i, hix₀, hjz₀, _⟩ := nonClique_top_twoK2 hpeo hdeg hi hij hnadj
  -- Step 1: extract N(i) -> b4
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hdsI₁, hout₁⟩ :=
    emExtractNbrs_run hB hF H hnW hmW i hdisj4.2 hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ : AdjRowRep W B H cfg₁.disk ptrH.val edgeH.val := by
    refine ⟨hrep.1.frame_unchanged fun r hr => hout₁ _ ?_,
      hrep.2.frame_unchanged fun r hr => hout₁ _ ?_⟩
    · rw [ptrArray_length] at hr; have := hnb_deg i
      rcases hdisj4.1 with h | h <;> [right; left] <;> omega
    · rw [edgeArray_length] at hr
      have hdm : H.degree i ≤ 2 * H.edgeFinset.card := by
        have hsucc := adjOffset_succ H i.isLt
        have hle := adjOffset_le_twice_edges H (by omega : i.val + 1 ≤ n)
        simp only [Fin.eta] at hsucc; omega
      have := numBlocks_mono (B := B) hdm
      rcases hdisj4.2 with h | h <;> [right; left] <;> omega
  -- Step 2: fold dynFindLt on N(i)
  have hlenI := adjElemList_length W H i
  obtain ⟨fr₂, hrun₂⟩ := emScanFold_run hB (by omega) (dynFindLtStep (W := W))
    (base := b4) (xs := adjElemList W H i)
    (by rw [hlenI]; have := numBlocks_le_self (B := B) (N := H.degree i) hB
        have := hdeg_le i; omega)
    (⟨i.val, by omega⟩, none) cfg₁ hwf₁ hdsI₁
  let cfg₂ : EMConfig W (M / B) := ⟨fr₂, cfg₁.disk⟩
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hspX := foldl_dynFindLt_spec ⟨i.val, by omega⟩ (adjElemList W H i)
  have hexX : ∃ xF, ((adjElemList W H i).foldl (dynFindLtStep (W := W))
      (⟨i.val, by omega⟩, none)).2 = some xF := by
    cases hx : ((adjElemList W H i).foldl (dynFindLtStep (W := W)) (⟨i.val, by omega⟩, none)).2 with
    | some xF => exact ⟨xF, rfl⟩
    | none =>
        exfalso
        have hbad := hspX.2.2 hx _ ((mem_adjElemList_elem_iff H i _).mpr ⟨x₀, hix₀, rfl⟩)
        simp only [mkElem_eq_mk,
          finOfNat_val (by omega : x₀.val < W)] at hbad
        exact hbad hx₀i
  obtain ⟨xF, hxF_eq⟩ := hexX
  obtain ⟨hxi_val, ex, hexI, hxeq⟩ := hspX.2.1 xF hxF_eq
  obtain ⟨x, hix, rfl⟩ := (mem_adjElemList_elem_iff H i ex).mp hexI
  have hx_val : x.val = xF.val := by
    rw [← hxeq]; simp [finOfNat_val (by omega : x.val < W)]
  dsimp only at hxi_val
  have hx_lt_i : x < i := Fin.lt_def.mpr (by omega)
  -- Step 3: extract N(j) -> b5
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdsJ₃, hout₃⟩ :=
    emExtractNbrs_run hB hF H hnW hmW j hdisj5 hwf₂ (by exact hrep₁)
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  -- Step 4: fold dynFindLt on N(j)
  have hlenJ := adjElemList_length W H j
  obtain ⟨fr₄, hrun₄⟩ := emScanFold_run hB (by omega) (dynFindLtStep (W := W))
    (base := b5) (xs := adjElemList W H j)
    (by rw [hlenJ]; have := numBlocks_le_self (B := B) (N := H.degree j) hB
        have := hdeg_le j; omega)
    (⟨i.val, by omega⟩, none) cfg₃ hwf₃ hdsJ₃
  let cfg₄ : EMConfig W (M / B) := ⟨fr₄, cfg₃.disk⟩
  have hspZ := foldl_dynFindLt_spec ⟨i.val, by omega⟩ (adjElemList W H j)
  have hexZ : ∃ zF, ((adjElemList W H j).foldl (dynFindLtStep (W := W))
      (⟨i.val, by omega⟩, none)).2 = some zF := by
    cases hz : ((adjElemList W H j).foldl (dynFindLtStep (W := W))
        (⟨i.val, by omega⟩, none)).2 with
    | some zF => exact ⟨zF, rfl⟩
    | none =>
        exfalso
        have hbad := hspZ.2.2 hz _ ((mem_adjElemList_elem_iff H j _).mpr ⟨z₀, hjz₀, rfl⟩)
        simp only [mkElem_eq_mk,
          finOfNat_val (by omega : z₀.val < W)] at hbad
        exact hbad hz₀i
  obtain ⟨zF, hzF_eq⟩ := hexZ
  obtain ⟨hzi_val, ez, hezJ, hzeq⟩ := hspZ.2.1 zF hzF_eq
  obtain ⟨z, hjz, rfl⟩ := (mem_adjElemList_elem_iff H j ez).mp hezJ
  have hz_val : z.val = zF.val := by
    rw [← hzeq]; simp [finOfNat_val (by omega : z.val < W)]
  dsimp only at hzi_val
  have hz_lt_i : z < i := Fin.lt_def.mpr (by omega)
  -- PEO forces all 4 non-edges of `{i, x, j, z}`!
  have hnxj : ¬ H.Adj x j := fun hxj =>
    hnadj ((SimpleGraph.isPerfectElimination_iff.mp hpeo) hx_lt_i (hx_lt_i.trans hij) hij.ne
      hix.symm hxj)
  have hnzi : ¬ H.Adj z i := fun hzi =>
    hnadj ((SimpleGraph.isPerfectElimination_iff.mp hpeo) hz_lt_i (hz_lt_i.trans hij) hij.ne
      hzi hjz.symm)
  have hnxz : ¬ H.Adj x z := by
    intro hxz
    rcases lt_trichotomy x z with hlt | rfl | hgt
    · exact hnzi ((SimpleGraph.isPerfectElimination_iff.mp hpeo)
        hlt hx_lt_i hz_lt_i.ne hxz hix.symm)
    · exact hnxj hjz.symm
    · exact hnxj ((SimpleGraph.isPerfectElimination_iff.mp hpeo) hgt (hz_lt_i.trans hij)
        (hx_lt_i.trans hij).ne hxz.symm hjz.symm)
  have hio_tot : io₁ + (numBlocks B (H.degree i) + (io₃ + numBlocks B (H.degree j))) ≤
      15 * scanIO B n := by
    have := scanIO_mono (B := B) (hdeg_le i); have := scanIO_mono (B := B) (hdeg_le j)
    have := hnb_le_s i; have := hnb_le_s j
    have : 1 ≤ scanIO B n := one_le_scanIO B n
    omega
  have hrun₂' := hrun₂; simp only [hlenI] at hrun₂'
  have hrun₄' := hrun₄; simp only [hlenJ] at hrun₄'
  refine ⟨SplitCert.no2K2 ⟨i.val, by omega⟩ xF ⟨j.val, by omega⟩ zF, cfg₄, _, ?_, hio_tot, ?_,
    fun a h4 h5 => ?_⟩
  · dsimp only [emSplitNoCertNonClique]
    let inp0 := (ptrH, edgeH, (⟨i.val, by omega⟩ : Fin W), (⟨j.val, by omega⟩ : Fin W), b4, b5)
    let dIF : Fin W := ⟨H.degree i, by have := hdeg_le i; omega⟩
    let dJF : Fin W := ⟨H.degree j, by have := hdeg_le j; omega⟩
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp0, dIF)) ?_ ?_
    · rw [← Nat.zero_add io₁]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      exact EMProg.run_first _ hrun₁
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := (inp0, xF)) ?_ ?_
      · rw [← Nat.zero_add (numBlocks B (H.degree i))]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp0, dIF, hfn_nb i]
        have hc2 := EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂') (by
          simpa only [inp0, hxF_eq, Option.getD_some] using
            EMProg.run_pure (W := W) (M := M) (B := B)
            (fun p : (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) × (Fin W × Option (Fin W)) =>
              (p.1, p.2.2.getD ⟨0, NeZero.pos W⟩))
            (inp0, (adjElemList W H i).foldl (dynFindLtStep (W := W))
              (⟨i.val, by omega⟩, none)) cfg₂)
        rwa [Nat.add_zero] at hc2
      · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := ((inp0, xF), dJF)) ?_ ?_
        · rw [← Nat.zero_add io₃]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          exact EMProg.run_first _ hrun₃
        · rw [← Nat.zero_add (numBlocks B (H.degree j))]
          refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          simp only [inp0, dJF, hfn_nb j]
          have hc4 := EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄') (by
            simpa only [hzF_eq, Option.getD_some] using EMProg.run_pure (W := W) (M := M) (B := B)
              (fun p : (Fin W × Fin W × Fin W) × (Fin W × Option (Fin W)) =>
                SplitCert.no2K2 p.1.1 p.1.2.1 p.1.2.2 (p.2.2.getD ⟨0, NeZero.pos W⟩))
              ((⟨i.val, by omega⟩, xF, ⟨j.val, by omega⟩),
                (adjElemList W H j).foldl (dynFindLtStep (W := W))
                  (⟨i.val, by omega⟩, none)) cfg₄)
          rwa [Nat.add_zero] at hc4
  · refine ⟨i.isLt, by omega, j.isLt, by omega, ?_⟩
    have hxf : (⟨xF.val, by omega⟩ : Fin n) = x := Fin.ext hx_val.symm
    have hzf : (⟨zF.val, by omega⟩ : Fin n) = z := Fin.ext hz_val.symm
    simp only [Fin.eta, hxf, hzf]
    exact ⟨hix, hjz, hnadj, fun h => hnzi h.symm, hnxj, hnxz⟩
  · change cfg₃.disk a = cfg.disk a
    have := hnb_deg i; have := hnb_deg j
    rw [hout₃ a (by rcases h5 with h | h <;> [left; right] <;> omega),
      hout₁ a (by rcases h4 with h | h <;> [left; right] <;> omega)]

end Papers.arxiv_2210_13057
