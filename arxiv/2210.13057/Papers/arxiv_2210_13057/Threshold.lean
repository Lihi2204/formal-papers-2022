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

public import Papers.arxiv_2210_13057.ThresholdPeel

/-!
# Section 3.2 (Part 2): Certifying Threshold Graphs in `O(sort(n + m))` I/Os (`lem:threshold`)

This module defines the first-order bounded-control certificate type `ThresholdCert W`, implements
the `O(scan(n + m))` induced-`P_4` extractor for non-threshold split graphs (`emThresholdNoCertP4`),
assembles `emCertifyThreshold`, and proves **Lemma 2** (`lem_threshold`, Section 3.2 of
`arXiv:2210.13057`):
- Total I/O complexity is `O(sort(n + m))` (`≤ 155 * sortIO M B (n + 2m + 1)`).
- On a YES instance, an explicit nested neighborhood ordering `β` on `I` is written to `certBase`
  in `O(scan(|β|))` I/Os (`≤ 3 * scanIO B (n - ω(G))`).
- On a NO instance, a constant-size explicit induced forbidden subgraph (`P_4`, `C_4`, or `2K_2`)
  in `G` is returned.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Bounded-control certificate type `ThresholdCert W` -/

/-- First-order output of the certifying threshold-graph algorithm (`lem:threshold`). -/
inductive ThresholdCert (W : ℕ) where
  /-- YES-certificate: NNO `β` of length `len = n - ω(G)` written to `certBase`. -/
  | yes (len : Fin W)
  /-- NO-certificate: induced `P_4` (`a ~ b ~ c ~ d`). -/
  | noP4 (a b c d : Fin W)
  /-- NO-certificate: induced `C_4` (`a ~ b ~ c ~ d ~ a`). -/
  | noC4 (a b c d : Fin W)
  /-- NO-certificate: induced `2K_2` (`a ~ b`, `c ~ d`, no cross edges). -/
  | no2K2 (a b c d : Fin W)
  deriving DecidableEq

/-- Semantics of a `ThresholdCert W` as an induced forbidden subgraph of `G`. -/
@[expose]
def ThresholdCert.IsValidNoCert {W n : ℕ} (G : SimpleGraph (Fin n)) : ThresholdCert W → Prop
  | .yes _ => False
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
  | .no2K2 a b c d =>
      ∃ (ha : a.val < n) (hb : b.val < n) (hc : c.val < n) (hd : d.val < n),
        let va : Fin n := ⟨a.val, ha⟩; let vb : Fin n := ⟨b.val, hb⟩
        let vc : Fin n := ⟨c.val, hc⟩; let vd : Fin n := ⟨d.val, hd⟩
        G.Adj va vb ∧ G.Adj vc vd ∧
          ¬ G.Adj va vc ∧ ¬ G.Adj va vd ∧ ¬ G.Adj vb vc ∧ ¬ G.Adj vb vd

theorem ThresholdCert.IsValidNoCert.not_isThresholdGraph {W n : ℕ} {G : SimpleGraph (Fin n)}
    {c : ThresholdCert W} (hc : c.IsValidNoCert G) :
    (Nonempty (SimpleGraph.pathGraph 4 ↪g G) ∨
      Nonempty (SimpleGraph.cycleGraph 4 ↪g G) ∨
      Nonempty (SimpleGraph.twoK2Graph ↪g G)) ∧ ¬ G.IsThresholdGraph := by
  cases c with
  | yes _ => exact False.elim hc
  | noP4 a b c d =>
      obtain ⟨ha, hb, hc', hd, h1, h2, h3, h4, h5, h6⟩ := hc
      have hemb : SimpleGraph.pathGraph 4 ↪g G := pathFourEmbedding h1 h2 h3 h4 h5 h6
      exact ⟨Or.inl ⟨hemb⟩, fun hT =>
        (isThresholdGraph_iff_forbidden_and_elim.1.mp hT).1.false hemb⟩
  | noC4 a b c d =>
      obtain ⟨ha, hb, hc', hd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
      have hemb : SimpleGraph.cycleGraph 4 ↪g G := cycleFourEmbedding h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨Or.inr (Or.inl ⟨hemb⟩), fun hT =>
        (isThresholdGraph_iff_forbidden_and_elim.1.mp hT).2.1.false hemb⟩
  | no2K2 a b c d =>
      obtain ⟨ha, hb, hc', hd, h1, h2, h3, h4, h5, h6⟩ := hc
      have hemb : SimpleGraph.twoK2Graph ↪g G := twoK2GraphEmbedding h1 h2 h3 h4 h5 h6
      exact ⟨Or.inr (Or.inr ⟨hemb⟩), fun hT =>
        (isThresholdGraph_iff_forbidden_and_elim.1.mp hT).2.2.false hemb⟩

instance instBoundedCtrlThresholdCert (W : ℕ) [NeZero W] :
    BoundedCtrl W (ThresholdCert W) where
  numStates := 4
  numRegs := 4
  enc :=
    let z : Fin W := ⟨0, NeZero.pos W⟩
    ⟨fun
      | .yes len => (⟨0, by omega⟩, ![len, z, z, z])
      | .noP4 a b c d => (⟨1, by omega⟩, ![a, b, c, d])
      | .noC4 a b c d => (⟨2, by omega⟩, ![a, b, c, d])
      | .no2K2 a b c d => (⟨3, by omega⟩, ![a, b, c, d]), by
      intro x y h
      cases x <;> cases y <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h <;>
        first
        | omega
        | (have h0 := congrFun h.2 0; have h1 := congrFun h.2 1
           have h2 := congrFun h.2 2; have h3 := congrFun h.2 3
           simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
             at h0 h1 h2 h3
           simp [h0, h1, h2, h3])⟩

/-- Canonical `|β|`-element YES-certificate array for a threshold graph's NNO `β` on `I`:
`(G.degree (σ r), (σ r).val, 0, 0)` for `r = 0, ..., n - k - 1` (the `n - k`-prefix of
`ordArray`). -/
@[expose]
def nnoCertArray (W : ℕ) [NeZero W] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Fin n ≃ Fin n) (k : ℕ) : List (EMElem W) :=
  ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0).take (n - k)

/-- If a threshold graph has split partition `(K, I)` induced by a non-decreasing degree ordering
`σ`, then `r ↦ σ r` (`r < n - k`) is already an NNO on `I`. -/
theorem isNNO_prefix_of_isThresholdGraph {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {σ : Fin n ≃ Fin n} (hdeg : IsNonDecreasingDeg G σ) {k : ℕ} (hk : k ≤ n)
    (hK : G.IsClique {v : Fin n | n - k ≤ (σ.symm v).val})
    (hI : G.IsIndepSet {v : Fin n | (σ.symm v).val < n - k})
    (hT : G.IsThresholdGraph) :
    let I : Set (Fin n) := {v : Fin n | (σ.symm v).val < n - k}
    let β : Fin (n - k) ≃ I :=
      { toFun := fun r => ⟨σ ⟨r.val, by omega⟩, by simp [I]⟩
        invFun := fun v => ⟨(σ.symm v.1).val, v.2⟩
        left_inv := fun r => by ext; simp
        right_inv := fun v => by ext; simp }
    IsNNO G I β := by
  intro I β i j hij x hx
  have hP4 := (isThresholdGraph_iff_forbidden_and_elim.1.mp hT).1
  have hx_adj_i : G.Adj (β i).1 x := hx.1
  have hx_notI : x ∉ I := hx.2
  have hxK : n - k ≤ (σ.symm x).val := by
    simp only [I, Set.mem_ofPred_eq, not_lt] at hx_notI; exact hx_notI
  refine ⟨?_, hx_notI⟩
  by_contra hnxj
  have hdeg_le : G.degree (β i).1 ≤ G.degree (β j).1 :=
    hdeg (Fin.le_def.mpr (by simpa [β] using Fin.le_def.mp hij))
  have hnot_sub : ¬ (G.neighborFinset (β j).1 ⊆ G.neighborFinset (β i).1) := by
    intro hsub
    have hssub : G.neighborFinset (β j).1 ⊂ G.neighborFinset (β i).1 :=
      (Finset.ssubset_iff_of_subset hsub).mpr
        ⟨x, (SimpleGraph.mem_neighborFinset G (β i).1 x).mpr hx_adj_i,
          by simpa [SimpleGraph.mem_neighborFinset] using hnxj⟩
    have hlt := Finset.card_lt_card hssub
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hlt
    omega
  obtain ⟨y, hyj, hnyi⟩ := Finset.not_subset.mp hnot_sub
  rw [SimpleGraph.mem_neighborFinset] at hyj hnyi
  have hyK : n - k ≤ (σ.symm y).val := by
    by_contra hlt
    exact hI (β j).2 (not_le.mp hlt) hyj.ne hyj
  have hxy : x ≠ y := fun h => hnyi (h ▸ hx_adj_i)
  have hxy_adj : G.Adj x y := hK hxK hyK hxy
  have hnij : ¬ G.Adj (β i).1 (β j).1 := fun h => hI (β i).2 (β j).2 h.ne h
  exact hP4.false (pathFourEmbedding hx_adj_i hxy_adj hyj.symm hnyi hnij (fun h => hnxj h.symm))

/-! ### 1-pass `O(scan(m))` gap finder for non-threshold split graphs (`splitGapStep`) -/

/-- Scan-fold step over `dirEdgeArray W H` detecting a pair `(i, w)` with `i + 1 < lim`,
`lim ≤ w`, `H.Adj i w`, and `¬ H.Adj (i + 1) w` whenever `N_H(w) ∩ [0, lim)` fails to be a
suffix of `[0, lim)`. State: `(limF, curU, found)`. -/
@[expose]
def splitGapStep {W : ℕ} :
    (Fin W × Option (Fin W × Fin W) × Option (Fin W × Fin W)) → EMElem W →
      (Fin W × Option (Fin W × Fin W) × Option (Fin W × Fin W))
  | (lim, cur, some p), _ => (lim, cur, some p)
  | (lim, cur, none), e =>
      if lim.val ≤ e.f0.val ∧ e.f1.val < lim.val then
        match cur with
        | none => (lim, some (e.f0, e.f1), none)
        | some (u, lv) =>
            if e.f0 = u then
              if lv.val + 1 < e.f1.val then
                (lim, some (u, lv), some (lv, u))
              else
                (lim, some (u, e.f1), none)
            else if lv.val + 1 < lim.val then
              (lim, some (u, lv), some (lv, u))
            else
              (lim, some (e.f0, e.f1), none)
      else
        match cur with
        | some (u, lv) =>
            if lv.val + 1 < lim.val then (lim, none, some (lv, u)) else (lim, none, none)
        | none => (lim, none, none)

/-- Finalize the `splitGapStep` fold state into an `Option (Fin W × Fin W)`. -/
@[expose]
def splitGapFinalize {W : ℕ} :
    (Fin W × Option (Fin W × Fin W) × Option (Fin W × Fin W)) → Option (Fin W × Fin W)
  | (_, _, some p) => some p
  | (lim, some (u, lv), none) => if lv.val + 1 < lim.val then some (lv, u) else none
  | (_, none, none) => none

private theorem splitGapStep_foldl_some {W : ℕ} (lim : Fin W)
    (cur : Option (Fin W × Fin W)) (p : Fin W × Fin W) (es : List (EMElem W)) :
    splitGapFinalize (es.foldl (splitGapStep (W := W)) (lim, cur, some p)) = some p := by
  have hgen : ∀ (l : List (EMElem W)),
      (l.foldl (splitGapStep (W := W)) (lim, cur, some p)).2.2 = some p := by
    intro l; induction l with
    | nil => rfl
    | cons _ tl ih => exact ih
  have h := hgen es
  rcases hst : es.foldl (splitGapStep (W := W)) (lim, cur, some p) with ⟨a, b, c⟩
  rw [hst] at h; dsimp only at h; subst h; rfl

theorem splitGap_spec {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (lim : ℕ) (hlim : lim ≤ n) :
    let res := splitGapFinalize
      ((dirEdgeArray W H).foldl (splitGapStep (W := W)) (⟨lim, by omega⟩, none, none))
    (res = none → ∀ (u i : Fin n), lim ≤ u.val → (hi : i.val + 1 < lim) →
      H.Adj u i → H.Adj u ⟨i.val + 1, by omega⟩) ∧
    (∀ iF wF, res = some (iF, wF) →
      ∃ (i w : Fin n) (hi : i.val + 1 < lim), i.val = iF.val ∧ w.val = wF.val ∧
        lim ≤ w.val ∧ H.Adj i w ∧ ¬ H.Adj ⟨i.val + 1, by omega⟩ w) := by
  let ltE (a b : EMElem W) : Prop :=
    a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val < b.f1.val)
  have hgen : ∀ (es : List (EMElem W)),
      es.Pairwise ltE →
      (∀ e ∈ es, ∃ a b : Fin n, H.Adj a b ∧ e = mkElem W a.val b.val 0 0) →
      (∀ e₁ e₂ : EMElem W, e₁ ∈ es → ltE e₁ e₂ → e₂ ∈ dirEdgeArray W H → e₂ ∈ es) →
      ∀ (cur : Option (Fin W × Fin W)),
        (∀ u lv, cur = some (u, lv) →
          lim ≤ u.val ∧ lv.val < lim ∧
          (∃ w i : Fin n, w.val = u.val ∧ i.val = lv.val ∧ H.Adj w i) ∧
          (∀ e ∈ es, u.val < e.f0.val ∨ (e.f0.val = u.val ∧ lv.val < e.f1.val)) ∧
          (∀ e ∈ dirEdgeArray W H,
            u.val < e.f0.val ∨ (e.f0.val = u.val ∧ lv.val < e.f1.val) → e ∈ es)) →
        let res := splitGapFinalize (es.foldl (splitGapStep (W := W)) (⟨lim, by omega⟩, cur, none))
        (res = none →
          (∀ u lv, cur = some (u, lv) → lv.val + 1 < lim →
            ∃ e ∈ es, e.f0 = u ∧ e.f1.val = lv.val + 1) ∧
          (∀ e ∈ es, lim ≤ e.f0.val → e.f1.val + 1 < lim →
            ∃ e' ∈ es, e'.f0 = e.f0 ∧ e'.f1.val = e.f1.val + 1)) ∧
        (∀ iF wF, res = some (iF, wF) →
          ∃ (i w : Fin n) (hi : i.val + 1 < lim), i.val = iF.val ∧ w.val = wF.val ∧
            lim ≤ w.val ∧ H.Adj i w ∧ ¬ H.Adj ⟨i.val + 1, by omega⟩ w) := by
    intro es
    induction es with
    | nil =>
        intro _ _ _ cur hcur
        dsimp only [List.foldl_nil]
        cases cur with
        | none => simp [splitGapFinalize]
        | some p =>
            rcases p with ⟨u, lv⟩
            obtain ⟨hu_ge, hlv_lt, ⟨w, i, hwu, hilv, hwi⟩, _, hup⟩ := hcur u lv rfl
            by_cases hgap : lv.val + 1 < lim
            · simp only [splitGapFinalize, hgap, ↓reduceIte]
              refine ⟨fun h => by simp at h, fun iF wF hs => ?_⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              refine ⟨i, w, by omega, hilv, hwu, by omega, hwi.symm, fun hadj => ?_⟩
              have hmem := hup (mkElem W w.val (i.val + 1) 0 0)
                ((mem_dirEdgeArray_iff H).mpr ⟨w, ⟨i.val + 1, by omega⟩, hadj.symm, rfl⟩)
                (Or.inr ⟨by simp [hwu],
                  by simp [finOfNat_val (by omega : i.val + 1 < W)]; omega⟩)
              simp at hmem
            · simp only [splitGapFinalize, hgap, ↓reduceIte]
              refine ⟨fun _ => ⟨fun u' lv' heq hlt => ?_, fun _ h => by simp at h⟩,
                fun _ _ h => by simp at h⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩; omega
    | cons x xt ih =>
        intro hpw_x hsub_x hclosed_x cur hcur
        rw [List.pairwise_cons] at hpw_x
        obtain ⟨ax, bx, haxbx, rfl⟩ := hsub_x x List.mem_cons_self
        have hsub_t : ∀ e ∈ xt, ∃ a b : Fin n, H.Adj a b ∧ e = mkElem W a.val b.val 0 0 :=
          fun e he => hsub_x e (List.mem_cons_of_mem _ he)
        have hclosed_t : ∀ e₁ e₂ : EMElem W, e₁ ∈ xt → ltE e₁ e₂ → e₂ ∈ dirEdgeArray W H →
            e₂ ∈ xt := by
          intro e₁ e₂ he₁ hlt he₂
          have hm := hclosed_x e₁ e₂ (List.mem_cons_of_mem _ he₁) hlt he₂
          rcases List.mem_cons.mp hm with rfl | het
          · exfalso; have h1 := hpw_x.1 e₁ he₁; dsimp only [ltE] at h1 hlt; omega
          · exact het
        have haxW : ax.val < W := by omega
        have hbxW : bx.val < W := by omega
        have hup_x : ∀ e ∈ dirEdgeArray W H,
            (mkElem W ax.val bx.val 0 0).f0.val < e.f0.val ∨
              (e.f0.val = (mkElem W ax.val bx.val 0 0).f0.val ∧
                (mkElem W ax.val bx.val 0 0).f1.val < e.f1.val) → e ∈ xt := by
          intro e he hgt
          have hlt : ltE (mkElem W ax.val bx.val 0 0) e := by
            dsimp only [ltE]
            rcases hgt with h | ⟨h1, h2⟩
            · exact Or.inl h
            · exact Or.inr ⟨h1.symm, h2⟩
          have hm := hclosed_x _ e List.mem_cons_self hlt he
          rcases List.mem_cons.mp hm with rfl | het
          · exfalso; dsimp only [ltE] at hlt; omega
          · exact het
        dsimp only
        rw [List.foldl_cons]
        by_cases hki : lim ≤ ax.val ∧ bx.val < lim
        · have hcond : lim ≤ (mkElem W ax.val bx.val 0 0).f0.val ∧
              (mkElem W ax.val bx.val 0 0).f1.val < lim := by
            simp only [mkElem_eq_mk, finOfNat_val haxW,
              finOfNat_val hbxW]; exact hki
          have hcur_x : ∀ u lv, some ((mkElem W ax.val bx.val 0 0).f0,
              (mkElem W ax.val bx.val 0 0).f1) = some (u, lv) →
              lim ≤ u.val ∧ lv.val < lim ∧
              (∃ w i : Fin n, w.val = u.val ∧ i.val = lv.val ∧ H.Adj w i) ∧
              (∀ e ∈ xt, u.val < e.f0.val ∨ (e.f0.val = u.val ∧ lv.val < e.f1.val)) ∧
              (∀ e ∈ dirEdgeArray W H,
                u.val < e.f0.val ∨ (e.f0.val = u.val ∧ lv.val < e.f1.val) → e ∈ xt) := by
            intro u lv heq
            simp only [Option.some.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨hcond.1, hcond.2,
              ⟨ax, bx, by simp [finOfNat_val haxW],
                by simp [finOfNat_val hbxW], haxbx⟩,
              fun e he => by have h := hpw_x.1 e he; dsimp only [ltE] at h; omega, hup_x⟩
          cases cur with
          | none =>
              have hst : splitGapStep (⟨lim, by omega⟩, none, none)
                  (mkElem W ax.val bx.val 0 0) =
                  (⟨lim, by omega⟩, some ((mkElem W ax.val bx.val 0 0).f0,
                    (mkElem W ax.val bx.val 0 0).f1), none) := by
                simp only [splitGapStep, hcond, and_self, ↓reduceIte]
              rw [hst]
              have ⟨hn, hs⟩ := ih hpw_x.2 hsub_t hclosed_t _ hcur_x
              refine ⟨fun hnone => ⟨fun _ _ h => by simp at h, fun e he h1 h2 => ?_⟩, hs⟩
              rcases List.mem_cons.mp he with rfl | het
              · obtain ⟨e', he', hf0, hf1⟩ := (hn hnone).1 _ _ rfl h2
                exact ⟨e', List.mem_cons_of_mem _ he', hf0, hf1⟩
              · obtain ⟨e', he', hf0, hf1⟩ := (hn hnone).2 e het h1 h2
                exact ⟨e', List.mem_cons_of_mem _ he', hf0, hf1⟩
          | some p =>
              rcases p with ⟨u, lv⟩
              obtain ⟨hu_ge, hlv_lt, ⟨w, i, hwu, hilv, hwi⟩, hlt_es, hup_cur⟩ := hcur u lv rfl
              have hord_x : u.val < ax.val ∨ (ax.val = u.val ∧ lv.val < bx.val) := by
                have h := hlt_es _ List.mem_cons_self
                simpa only [mkElem_eq_mk, finOfNat_val haxW,
                  finOfNat_val hbxW] using h
              by_cases hequ : (mkElem W ax.val bx.val 0 0).f0 = u
              · have hax_eq : ax.val = u.val := by
                  have h := congrArg Fin.val hequ
                  simpa only [mkElem_eq_mk, finOfNat_val haxW] using h
                have hlv_lt_bx : lv.val < bx.val := by omega
                by_cases hgap : lv.val + 1 < (mkElem W ax.val bx.val 0 0).f1.val
                · have hst : splitGapStep (⟨lim, by omega⟩, some (u, lv), none)
                      (mkElem W ax.val bx.val 0 0) =
                      (⟨lim, by omega⟩, some (u, lv), some (lv, u)) := by
                    simp only [splitGapStep, hcond.1, hcond.2, and_self, ↓reduceIte]
                    simp only [hequ, hgap, ↓reduceIte]
                  rw [hst, splitGapStep_foldl_some]
                  refine ⟨fun h => by simp at h, fun iF wF hs => ?_⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl⟩
                  simp only [mkElem_eq_mk, finOfNat_val hbxW] at hgap
                  refine ⟨i, w, by omega, hilv, hwu, by omega, hwi.symm, fun hadj => ?_⟩
                  have hmem := hup_cur (mkElem W w.val (i.val + 1) 0 0)
                    ((mem_dirEdgeArray_iff H).mpr ⟨w, ⟨i.val + 1, by omega⟩, hadj.symm, rfl⟩)
                    (Or.inr ⟨by simp [hwu],
                      by simp [finOfNat_val (by omega : i.val + 1 < W)]; omega⟩)
                  rcases List.mem_cons.mp hmem with heq | het
                  · have hf1 := congrArg (fun e : EMElem W => e.f1.val) heq
                    simp only [mkElem_eq_mk,
                      finOfNat_val (by omega : i.val + 1 < W),
                      finOfNat_val hbxW] at hf1
                    omega
                  · have hpw1 := hpw_x.1 _ het
                    dsimp only [ltE] at hpw1
                    simp only [mkElem_eq_mk,
                      finOfNat_val (by omega : w.val < W),
                      finOfNat_val (by omega : i.val + 1 < W),
                      finOfNat_val haxW, finOfNat_val hbxW] at hpw1
                    omega
                · have hst : splitGapStep (⟨lim, by omega⟩, some (u, lv), none)
                      (mkElem W ax.val bx.val 0 0) =
                      (⟨lim, by omega⟩, some (u, (mkElem W ax.val bx.val 0 0).f1), none) := by
                    simp only [splitGapStep, hcond.1, hcond.2, and_self, ↓reduceIte]
                    simp only [hequ, hgap, ↓reduceIte]
                  rw [hst, ← hequ]
                  have ⟨hn, hs⟩ := ih hpw_x.2 hsub_t hclosed_t _ hcur_x
                  refine ⟨fun hnone => ⟨fun u' lv' heq hlt => ?_, fun e he h1 h2 => ?_⟩, hs⟩
                  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl⟩
                    simp only [mkElem_eq_mk,
                      finOfNat_val hbxW] at hgap
                    exact ⟨mkElem W ax.val bx.val 0 0, List.mem_cons_self, rfl,
                      by simp only [mkElem_eq_mk,
                        finOfNat_val hbxW]; omega⟩
                  · rcases List.mem_cons.mp he with rfl | het
                    · obtain ⟨e', he', hf0, hf1⟩ := (hn hnone).1 _ _ rfl h2
                      exact ⟨e', List.mem_cons_of_mem _ he', hf0, hf1⟩
                    · obtain ⟨e', he', hf0, hf1⟩ := (hn hnone).2 e het h1 h2
                      exact ⟨e', List.mem_cons_of_mem _ he', hf0, hf1⟩
              · have hu_lt_ax : u.val < ax.val := by
                  rcases hord_x with h1 | ⟨h1, _⟩
                  · exact h1
                  · exfalso; exact hequ (Fin.ext (by simp [h1]))
                by_cases hgap : lv.val + 1 < lim
                · have hst : splitGapStep (⟨lim, by omega⟩, some (u, lv), none)
                      (mkElem W ax.val bx.val 0 0) =
                      (⟨lim, by omega⟩, some (u, lv), some (lv, u)) := by
                    simp only [splitGapStep, hcond, and_self, hequ, hgap, ↓reduceIte]
                  rw [hst, splitGapStep_foldl_some]
                  refine ⟨fun h => by simp at h, fun iF wF hs => ?_⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hs
                  rcases hs with ⟨rfl, rfl⟩
                  refine ⟨i, w, by omega, hilv, hwu, by omega, hwi.symm, fun hadj => ?_⟩
                  have hmem := hup_cur (mkElem W w.val (i.val + 1) 0 0)
                    ((mem_dirEdgeArray_iff H).mpr ⟨w, ⟨i.val + 1, by omega⟩, hadj.symm, rfl⟩)
                    (Or.inr ⟨by simp [hwu],
                      by simp [finOfNat_val (by omega : i.val + 1 < W)]; omega⟩)
                  rcases List.mem_cons.mp hmem with heq | het
                  · have hf0 := congrArg (fun e : EMElem W => e.f0.val) heq
                    simp only [mkElem_eq_mk,
                      finOfNat_val (by omega : w.val < W),
                      finOfNat_val haxW] at hf0
                    omega
                  · have hpw1 := hpw_x.1 _ het
                    dsimp only [ltE] at hpw1
                    simp only [mkElem_eq_mk,
                      finOfNat_val (by omega : w.val < W),
                      finOfNat_val haxW] at hpw1
                    omega
                · have hst : splitGapStep (⟨lim, by omega⟩, some (u, lv), none)
                      (mkElem W ax.val bx.val 0 0) =
                      (⟨lim, by omega⟩, some ((mkElem W ax.val bx.val 0 0).f0,
                        (mkElem W ax.val bx.val 0 0).f1), none) := by
                    simp only [splitGapStep, hcond, and_self, hequ, hgap, ↓reduceIte]
                  rw [hst]
                  have ⟨hn, hs⟩ := ih hpw_x.2 hsub_t hclosed_t _ hcur_x
                  refine ⟨fun hnone => ⟨fun u' lv' heq hlt => ?_, fun e he h1 h2 => ?_⟩, hs⟩
                  · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                    rcases heq with ⟨rfl, rfl⟩; omega
                  · rcases List.mem_cons.mp he with rfl | het
                    · obtain ⟨e', he', hf0, hf1⟩ := (hn hnone).1 _ _ rfl h2
                      exact ⟨e', List.mem_cons_of_mem _ he', hf0, hf1⟩
                    · obtain ⟨e', he', hf0, hf1⟩ := (hn hnone).2 e het h1 h2
                      exact ⟨e', List.mem_cons_of_mem _ he', hf0, hf1⟩
        · have hcond : ¬ (lim ≤ (mkElem W ax.val bx.val 0 0).f0.val ∧
              (mkElem W ax.val bx.val 0 0).f1.val < lim) := by
            simp only [mkElem_eq_mk, finOfNat_val haxW,
              finOfNat_val hbxW]; exact hki
          cases cur with
          | none =>
              have hst : splitGapStep (⟨lim, by omega⟩, none, none)
                  (mkElem W ax.val bx.val 0 0) = (⟨lim, by omega⟩, none, none) := by
                simp only [splitGapStep, hcond, ↓reduceIte]
              rw [hst]
              have ⟨hn, hs⟩ := ih hpw_x.2 hsub_t hclosed_t none (fun _ _ h => by simp at h)
              refine ⟨fun hnone => ⟨fun _ _ h => by simp at h, fun e he h1 h2 => ?_⟩, hs⟩
              rcases List.mem_cons.mp he with rfl | het
              · exfalso; exact hcond ⟨h1, by omega⟩
              · obtain ⟨e', he', hf0, hf1⟩ := (hn hnone).2 e het h1 h2
                exact ⟨e', List.mem_cons_of_mem _ he', hf0, hf1⟩
          | some p =>
              rcases p with ⟨u, lv⟩
              obtain ⟨hu_ge, hlv_lt, ⟨w, i, hwu, hilv, hwi⟩, hlt_es, hup_cur⟩ := hcur u lv rfl
              have hord_x : u.val < ax.val ∨ (ax.val = u.val ∧ lv.val < bx.val) := by
                have h := hlt_es _ List.mem_cons_self
                simpa only [mkElem_eq_mk, finOfNat_val haxW,
                  finOfNat_val hbxW] using h
              by_cases hgap : lv.val + 1 < lim
              · have hst : splitGapStep (⟨lim, by omega⟩, some (u, lv), none)
                    (mkElem W ax.val bx.val 0 0) = (⟨lim, by omega⟩, none, some (lv, u)) := by
                  simp only [splitGapStep, hcond, hgap, ↓reduceIte]
                rw [hst, splitGapStep_foldl_some]
                refine ⟨fun h => by simp at h, fun iF wF hs => ?_⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hs
                rcases hs with ⟨rfl, rfl⟩
                refine ⟨i, w, by omega, hilv, hwu, by omega, hwi.symm, fun hadj => ?_⟩
                have hmem := hup_cur (mkElem W w.val (i.val + 1) 0 0)
                  ((mem_dirEdgeArray_iff H).mpr ⟨w, ⟨i.val + 1, by omega⟩, hadj.symm, rfl⟩)
                  (Or.inr ⟨by simp [hwu],
                    by simp [finOfNat_val (by omega : i.val + 1 < W)]; omega⟩)
                rcases List.mem_cons.mp hmem with heq | het
                · have hf0 := congrArg (fun e : EMElem W => e.f0.val) heq
                  have hf1 := congrArg (fun e : EMElem W => e.f1.val) heq
                  simp only [mkElem_eq_mk,
                    finOfNat_val (by omega : w.val < W),
                    finOfNat_val (by omega : i.val + 1 < W), finOfNat_val haxW,
                    finOfNat_val hbxW] at hf0 hf1
                  exact hki ⟨by omega, by omega⟩
                · have hpw1 := hpw_x.1 _ het
                  dsimp only [ltE] at hpw1
                  simp only [mkElem_eq_mk,
                    finOfNat_val (by omega : w.val < W),
                    finOfNat_val (by omega : i.val + 1 < W), finOfNat_val haxW,
                    finOfNat_val hbxW] at hpw1
                  rcases hord_x with h1 | ⟨h1, _⟩
                  · omega
                  · have : lim ≤ bx.val := by
                      by_contra hlt; exact hki ⟨by omega, not_le.mp hlt⟩
                    omega
              · have hst : splitGapStep (⟨lim, by omega⟩, some (u, lv), none)
                    (mkElem W ax.val bx.val 0 0) = (⟨lim, by omega⟩, none, none) := by
                  simp only [splitGapStep, hcond, hgap, ↓reduceIte]
                rw [hst]
                have ⟨hn, hs⟩ := ih hpw_x.2 hsub_t hclosed_t none (fun _ _ h => by simp at h)
                refine ⟨fun hnone => ⟨fun u' lv' heq hlt => ?_, fun e he h1 h2 => ?_⟩, hs⟩
                · simp only [Option.some.injEq, Prod.mk.injEq] at heq
                  rcases heq with ⟨rfl, rfl⟩; omega
                · rcases List.mem_cons.mp he with rfl | het
                  · exfalso; exact hcond ⟨h1, by omega⟩
                  · obtain ⟨e', he', hf0, hf1⟩ := (hn hnone).2 e het h1 h2
                    exact ⟨e', List.mem_cons_of_mem _ he', hf0, hf1⟩
  have ⟨hn, hs⟩ := hgen (dirEdgeArray W H)
    (dirEdgeArray_pairwise_strict (W := W) (by omega) H)
    (fun e he => (mem_dirEdgeArray_iff H).mp he)
    (fun _ _ _ _ h => h) none (fun _ _ h => by simp at h)
  refine ⟨fun hnone u i hu hi hadj => ?_, hs⟩
  have hmem := (mem_dirEdgeArray_iff (W := W) H).mpr ⟨u, i, hadj, rfl⟩
  obtain ⟨e', he', hf0, hf1⟩ := (hn hnone).2 _ hmem
    (by simp only [mkElem_eq_mk,
      finOfNat_val (by omega : u.val < W)]; exact hu)
    (by simp only [mkElem_eq_mk,
      finOfNat_val (by omega : i.val < W)]; exact hi)
  obtain ⟨a, b, hab, rfl⟩ := (mem_dirEdgeArray_iff H).mp he'
  have hau : a = u := Fin.ext (by
    have h := congrArg Fin.val hf0
    simpa only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
      finOfNat_val (by omega : u.val < W)] using h)
  have hbi : b = ⟨i.val + 1, by omega⟩ := Fin.ext (by
    simp only [mkElem_eq_mk, finOfNat_val (by omega : b.val < W),
      finOfNat_val (by omega : i.val < W)] at hf1
    exact hf1)
  rwa [← hau, ← hbi]

/-! ### `O(scan(n + m))` induced-`P_4` extractor for non-threshold split graphs -/

/-- Packed input tuple for the `O(scan(n + m))` induced-`P_4` extractor `emP4FromSplit`. -/
abbrev P4In (W : ℕ) :=
  (Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W)

private abbrev P4Mid (W : ℕ) :=
  (Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W)

private def emP4Pre {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (P4In W) (P4Mid W) :=
  let fld := emScanFold (W := W) (M := M) (B := B) (by omega) (splitGapStep (W := W))
  let ex := emExtractNbrs (W := W) (M := M) (B := B) (by omega)
  let s1 : EMProg W M B (P4In W) (P4Mid W) :=
    (EMProg.pure fun inp =>
        let ((b0, b1, b2, b3), (n, twoM, k), (b4, b5, b6)) := inp
        (((b0, b2, b3, b4), (b5, b6, finOfNat W (n.val - k.val), (⟨0, NeZero.pos W⟩ : Fin W))),
          (b1, finOfNat W (numBlocks B twoM.val),
            (finOfNat W (n.val - k.val), (none : Option (Fin W × Fin W)),
              (none : Option (Fin W × Fin W)))))).comp
      ((fld.first ((Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W))).comp
        (EMProg.pure fun (((b0, b2, b3, b4), (b5, b6, _, _)), st) =>
          let p := (splitGapFinalize st).getD (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
          ((b0, b2, b3, b4), (b5, b6, p.1, p.2), (finOfNat W (p.1.val + 1), ⟨0, NeZero.pos W⟩))))
  let s2 : EMProg W M B (P4Mid W) (P4Mid W) :=
    (EMProg.pure fun st =>
        let ((b0, b2, b3, b4), (b5, b6, i, w), (i1, _)) := st
        (((b0, b2, b3, b4), (b5, b6, i, w), i1), (b2, b3, i1, b4))).comp
      ((ex.first _).comp
        (EMProg.pure fun (((b0, b2, b3, b4), (b5, b6, i, w), i1), dI1) =>
          ((b0, b2, b3, b4), (b5, b6, i, w), (i1, dI1))))
  s1.comp s2

private def emP4Post {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (P4Mid W) (ThresholdCert W) :=
  let ex := emExtractNbrs (W := W) (M := M) (B := B) (by omega)
  let tsDiff := emTwoStream (W := W) (M := M) (B := B) hF (dynFindDiffSkipStep (W := W))
  let dec4 := emDecode4 (W := W) (M := M) (B := B) (by omega)
  let s3 : EMProg W M B (P4Mid W)
      ((Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W) × Fin W) :=
    (EMProg.pure fun ((b0, b2, b3, b4), (b5, b6, i, w), (i1, dI1)) =>
        (((b0, i, w, i1), (b4, b5, b6, dI1)), (b2, b3, i, b5))).comp
      ((ex.first _).comp (EMProg.pure fun ((p1, p2), dI) => (p1, p2, dI)))
  let s4 : EMProg W M B
      ((Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W) × Fin W)
      (Fin W × Fin W × Fin W × Fin W × Fin W) :=
    (EMProg.pure fun ((b0, i, w, i1), (b4, b5, b6, dI1), dI) =>
        ((b0, i, w, i1), (b4, finOfNat W (numBlocks B dI1.val),
          b5, finOfNat W (numBlocks B dI.val), b6,
          ((none : Option (Fin W)), (none : Option (Fin W)))))).comp
      ((tsDiff.first (Fin W × Fin W × Fin W × Fin W)).comp
        (EMProg.pure fun ((b0, i, w, i1), ((_, optY), _)) =>
          (b0, i, w, optY.getD ⟨0, NeZero.pos W⟩, i1)))
  s3.comp (s4.comp (dec4.comp (EMProg.pure fun (a, b, c, d) => ThresholdCert.noP4 a b c d)))

/-- First-order EM program extracting an induced `P_4` in `G` (decoded via `b0 = ordArray`)
from a non-threshold split graph `H = G.comap σ` in `≤ 20 * scanIO B (n + 2m + 1)` I/Os. -/
def emThresholdNoCertP4 {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (P4In W) (ThresholdCert W) :=
  (emP4Pre (W := W) (M := M) (B := B) hF).comp (emP4Post (W := W) (M := M) (B := B) hF)

private theorem emThresholdNoCertP4_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
    (hdeg : IsNonDecreasingDeg G σ) {k : ℕ} (hk : k ≤ n)
    (hK : G.IsClique {v : Fin n | n - k ≤ (σ.symm v).val})
    (hI : G.IsIndepSet {v : Fin n | (σ.symm v).val < n - k})
    (hnotT : ¬ G.IsThresholdGraph)
    (hnmW : 4 * n + 4 * G.edgeFinset.card + 2 < W)
    {b0 b1 b2 b3 b4 b5 b6 : Fin W}
    (hdisj :
      let S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
      ([b0, b1, b2, b3, b4, b5, b6] : List (Fin W)).Pairwise fun a b =>
        a.val + S ≤ b.val ∨ b.val + S ≤ a.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hord : DiskSlice cfg.disk B b0.val
      ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0))
    (hdir : DiskSlice cfg.disk B b1.val (dirEdgeArray W (G.comap σ)))
    (hrep : AdjRowRep W B (G.comap σ) cfg.disk b2.val b3.val) :
    ∃ (cert : ThresholdCert W) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emThresholdNoCertP4 (W := W) (M := M) (B := B) hF).Run
        ((b0, b1, b2, b3), (⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ⟨k, by omega⟩),
          (b4, b5, b6)) cfg cert cfg' io ∧
      io ≤ 20 * scanIO B (n + 2 * G.edgeFinset.card + 1) ∧
      cert.IsValidNoCert G ∧
      (∀ a,
        (∀ x ∈ ([b4, b5] : List (Fin W)),
          a < x.val ∨ x.val + numBlocks B n ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  set S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
  set H := G.comap σ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G σ
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2n : numBlocks B (2 * n) ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hdeg_le : ∀ v : Fin n, H.degree v ≤ n := fun v => by
    have := H.degree_lt_card_verts v; simp only [Fintype.card_fin] at this; omega
  have hnb_deg : ∀ v : Fin n, numBlocks B (H.degree v) ≤ S := fun v =>
    (numBlocks_mono (hdeg_le v)).trans hS_n
  -- Extract pairwise disjointness facts
  have hpw04 : b0.val + S ≤ b4.val ∨ b4.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hdisj).1 b4 (by simp)
  have hpw05 : b0.val + S ≤ b5.val ∨ b5.val + S ≤ b0.val :=
    (List.pairwise_cons.mp hdisj).1 b5 (by simp)
  have hpw24 : b2.val + S ≤ b4.val ∨ b4.val + S ≤ b2.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).1 b4 (by simp)
  have hpw34 : b3.val + S ≤ b4.val ∨ b4.val + S ≤ b3.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).1 b4 (by simp)
  have hpw35 : b3.val + S ≤ b5.val ∨ b5.val + S ≤ b3.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).1 b5 (by simp)
  have hpw45 : b4.val + S ≤ b5.val ∨ b5.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).2).1 b5 (by simp)
  have hpw46 : b4.val + S ≤ b6.val ∨ b6.val + S ≤ b4.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).2).1 b6 (by simp)
  have hpw56 : b5.val + S ≤ b6.val ∨ b6.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hdisj).2).2).2).2).2).1 b6 (by simp)
  -- Step 1: fold splitGapStep on b1
  set lim := n - k
  have hspG := splitGap_spec (W := W) (by omega) H lim (by omega)
  set stGap := (dirEdgeArray W H).foldl (splitGapStep (W := W)) (⟨lim, by omega⟩, none, none)
  -- Show splitGapFinalize stGap ≠ none (otherwise β(r) = σ r is an NNO on I -> G.IsThresholdGraph!)
  have hexGap : ∃ iF wF, splitGapFinalize stGap = some (iF, wF) := by
    cases hf : splitGapFinalize stGap with
    | some p => exact ⟨p.1, p.2, rfl⟩
    | none =>
        exfalso
        apply hnotT
        rw [isThresholdGraph_iff_split_and_nno]
        let Kset : Set (Fin n) := {v : Fin n | n - k ≤ (σ.symm v).val}
        let Iset : Set (Fin n) := {v : Fin n | (σ.symm v).val < n - k}
        have hKI : G.IsSplitPartition Kset Iset :=
          ⟨Set.disjoint_left.mpr fun v hvK hvI => by
              simp only [Kset, Iset, Set.mem_ofPred_eq] at hvK hvI; omega,
            Set.eq_univ_iff_forall.mpr fun v => by
              simp only [Set.mem_union, Kset, Iset, Set.mem_ofPred_eq]; omega,
            hK, hI⟩
        let β : Fin lim ≃ Iset :=
          { toFun := fun r => ⟨σ ⟨r.val, by omega⟩, by simp [Iset, lim]⟩
            invFun := fun v => ⟨(σ.symm v.1).val, v.2⟩
            left_inv := fun r => by ext; simp
            right_inv := fun v => by ext; simp }
        refine ⟨Kset, Iset, hKI, lim, β, fun a b hab x hx => ?_⟩
        refine ⟨?_, hx.2⟩
        have hxK : lim ≤ (σ.symm x).val := by
          have h := hx.2; simp only [Iset, Set.mem_ofPred_eq, not_lt] at h; exact h
        have hstep : ∀ d : ℕ, ∀ (r : Fin lim) (hlt : r.val + d < lim),
            H.Adj (σ.symm x) ⟨r.val, by omega⟩ → H.Adj (σ.symm x) ⟨r.val + d, by omega⟩ := by
          intro d; induction d with
          | zero => intro r _ h; simpa using h
          | succ d' ih =>
              intro r hlt h
              have h1 := ih r (by omega) h
              have h2 := hspG.1 hf (σ.symm x) ⟨r.val + d', by omega⟩ hxK (by omega) h1
              simpa [Nat.add_assoc] using h2
        have h0 : H.Adj (σ.symm x) ⟨a.val, by omega⟩ := by
          simpa [H, SimpleGraph.comap_adj, β, σ.apply_symm_apply] using hx.1.symm
        have h1 := hstep (b.val - a.val) a
          (by have := b.isLt; have : a.val ≤ b.val := hab; omega) h0
        have hab_eq : a.val + (b.val - a.val) = b.val := by have : a.val ≤ b.val := hab; omega
        have h2 : H.Adj (σ.symm x) ⟨b.val, by omega⟩ := by simpa [hab_eq] using h1
        simpa [H, SimpleGraph.comap_adj, β, σ.apply_symm_apply] using h2.symm
  obtain ⟨iF, wF, hgap_eq⟩ := hexGap
  obtain ⟨i, w, hi1_lt, hiF, hwF, hw_ge, hiw, hni1w⟩ := hspG.2 iF wF hgap_eq
  let i1 : Fin n := ⟨i.val + 1, by omega⟩
  have hiF_fin : iF = ⟨i.val, by omega⟩ := Fin.ext hiF.symm
  have hwF_fin : wF = ⟨w.val, by omega⟩ := Fin.ext hwF.symm
  obtain ⟨fr₁, hrun₁⟩ := emScanFold_run hB (by omega) (splitGapStep (W := W))
    (base := b1) (xs := dirEdgeArray W H)
    (by rw [dirEdgeArray_length, hmH]
        have := numBlocks_le_self (B := B) (N := 2 * G.edgeFinset.card) hB; omega)
    (⟨lim, by omega⟩, none, none) cfg hwf hdir
  let cfg₁ : EMConfig W (M / B) := ⟨fr₁, cfg.disk⟩
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  -- Step 2: extract N(i + 1) -> b4
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdsI1₂, hout₂⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by rw [hmH]; omega)
      (ptrBase := b2) (edgeBase := b3) (outBase := b4) i1
      (by rw [hmH]; rcases hpw34 with h | h <;> [right; left] <;> omega)
      hwf₁ hrep
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hrep₂ : AdjRowRep W B H cfg₂.disk b2.val b3.val :=
    ⟨hrep.1.frame_unchanged fun r hr => hout₂ _ (by
        rw [ptrArray_length] at hr; have := hnb_deg i1
        rcases hpw24 with h | h <;> [left; right] <;> omega),
      hrep.2.frame_unchanged fun r hr => hout₂ _ (by
        rw [edgeArray_length, hmH] at hr; have := hnb_deg i1
        rcases hpw34 with h | h <;> [left; right] <;> omega)⟩
  -- Step 3: extract N(i) -> b5
  obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdsI₃, hout₃⟩ :=
    emExtractNbrs_run hB (by omega) H (by omega) (by rw [hmH]; omega)
      (ptrBase := b2) (edgeBase := b3) (outBase := b5) i
      (by rw [hmH]; rcases hpw35 with h | h <;> [right; left] <;> omega)
      hwf₂ hrep₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have hdsI1₃ : DiskSlice cfg₃.disk B b4.val (adjElemList W H i1) :=
    hdsI1₂.frame_unchanged fun r hr => hout₃ _ (by
      rw [adjElemList_length] at hr; have := hnb_deg i1; have := hnb_deg i
      rcases hpw45 with h | h <;> [left; right] <;> omega)
  -- Step 4: find y ∈ N(i + 1) \ N(i) via dynFindDiffSkipStep (b4 \ b5, out := b6, 0 writes)
  have hlenI1 := adjElemList_length W H i1
  have hlenI := adjElemList_length W H i
  have hpwI1 := adjElemList_pairwise (W := W) (by omega) H i1
  have hpwI := adjElemList_pairwise (W := W) (by omega) H i
  have hspecY := runTwoStream_dynFindDiffSkip_spec (none : Option (Fin W))
    (adjElemList W H i1) (adjElemList W H i) hpwI1 hpwI
  obtain ⟨cfg₄, hrun₄, _, hout₄⟩ := emTwoStream_run hB hF (dynFindDiffSkipStep (W := W))
    (baseL := b4) (baseR := b5) (outBase := b6)
    (xs := adjElemList W H i1) (ys := adjElemList W H i)
    (by rw [hlenI1, hlenI]; have := hdeg_le i1; have := hdeg_le i; omega)
    (by rw [hlenI1, hlenI]; have := hdeg_le i1; have := hdeg_le i
        have := (numBlocks_mono (B := B)
          (show H.degree i1 + H.degree i ≤ 2 * n by omega)).trans hS_2n
        have := hnb_deg i1; rcases hpw46 with h | h <;> [right; left] <;> omega)
    (by rw [hlenI1, hlenI]; have := hdeg_le i1; have := hdeg_le i
        have := (numBlocks_mono (B := B)
          (show H.degree i1 + H.degree i ≤ 2 * n by omega)).trans hS_2n
        have := hnb_deg i; rcases hpw56 with h | h <;> [right; left] <;> omega)
    (none, none) cfg₃ hwf₃ hdsI1₃ hdsI₃
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  have hout4_nil : (runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
      (adjElemList W H i1) (adjElemList W H i)).2 = [] := hspecY.1
  have hdisk₄ : cfg₄.disk = cfg₃.disk := by
    funext a; exact hout₄ a (by rw [hout4_nil, List.length_nil, numBlocks_zero]; omega)
  -- Existence of y ∈ N(i1) \ N(i) by degree monotonicity!
  have hdeg_i_le : H.degree i ≤ H.degree i1 := by
    have hdeq : ∀ x : Fin n, H.degree x = G.degree (σ x) := fun x => by
      simp only [H, SimpleGraph.degree, SimpleGraph.neighborFinset]
      refine Finset.card_bij (fun y _ => σ y) (fun y hy => ?_) (fun _ _ _ _ h => σ.injective h)
        (fun z hz => ⟨σ.symm z, ?_, σ.apply_symm_apply z⟩)
      · simpa [SimpleGraph.comap_adj] using hy
      · simpa [SimpleGraph.comap_adj, σ.apply_symm_apply] using hz
    rw [hdeq i, hdeq i1]; exact hdeg (Fin.le_def.mpr (by dsimp only [i1]; omega))
  set optY := (runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
    (adjElemList W H i1) (adjElemList W H i)).1.2
  have hexY : ∃ yF, optY = some yF := by
    cases hy : optY with
    | some yF => exact ⟨yF, rfl⟩
    | none =>
        exfalso
        have hsub : H.neighborFinset i1 ⊆ (H.neighborFinset i).erase w := by
          intro u hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          obtain ⟨e, he, hfe⟩ := hspecY.2.2.2 hy _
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
        have hw_in : w ∈ H.neighborFinset i := (SimpleGraph.mem_neighborFinset H i w).mpr hiw
        have h2 := Finset.card_erase_add_one hw_in
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
        omega
  obtain ⟨yF, hyF_eq⟩ := hexY
  obtain ⟨_, ⟨ey, heyI1, hyFeq⟩, hnot_yI⟩ := hspecY.2.2.1 yF hyF_eq
  obtain ⟨y, hi1y, rfl⟩ := (mem_adjElemList_elem_iff H i1 ey).mp heyI1
  have hy_val : y.val = yF.val := by
    rw [← hyFeq]; simp [finOfNat_val (by omega : y.val < W)]
  have hyF_fin : yF = ⟨y.val, by omega⟩ := Fin.ext hy_val.symm
  have hniy : ¬ H.Adj i y := fun hiy =>
    hnot_yI (mkElem W y.val 0 0 0) ((mem_adjElemList_elem_iff H i _).mpr ⟨y, hiy, rfl⟩) hyFeq
  have hyK : lim ≤ y.val := by
    by_contra hlt
    exact hI (show (σ.symm (σ i1)).val < n - k by simp [i1]; omega)
      (show (σ.symm (σ y)).val < n - k by simp; omega)
      (σ.injective.ne hi1y.ne) hi1y
  have hwy : H.Adj w y := hK (by simpa [lim] using hw_ge) (by simpa [lim] using hyK)
    (fun h => hniy (σ.injective h ▸ hiw))
  have hnii1 : ¬ H.Adj i i1 := fun h =>
    hI (show (σ.symm (σ i)).val < n - k by simp; omega)
      (show (σ.symm (σ i1)).val < n - k by simp [i1]; omega)
      (σ.injective.ne h.ne) h
  -- Step 5: decode (i, w, y, i1) via emDecode4 on b0
  have hord₄ : DiskSlice cfg₄.disk B b0.val
      ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) := by
    rw [hdisk₄]
    refine hord.frame_unchanged fun r hr => ?_
    have hlenO : ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0).length =
        n := by simp
    rw [hlenO] at hr
    rw [hout₃ (b0.val + r)
          (by have := hnb_deg i; rcases hpw05 with h | h <;> [left; right] <;> omega),
      hout₂ (b0.val + r)
          (by have := hnb_deg i1; rcases hpw04 with h | h <;> [left; right] <;> omega)]
  obtain ⟨cfg₅, hrun₅, hdisk₅⟩ := emDecode4_run hB (by omega) G σ (by omega) i w y i1 hwf₄ hord₄
  -- Wire emP4Pre + emP4Post
  have hfn_nb : ∀ len (hle : len ≤ 2 * G.edgeFinset.card + n), finOfNat W (numBlocks B len) =
      ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  have hfn_lim : finOfNat W (n - k) = ⟨lim, by omega⟩ := by ext; exact finOfNat_val (by omega)
  have hfn_i1 : finOfNat W (i.val + 1) = ⟨i1.val, by omega⟩ := by
    ext; exact finOfNat_val (by omega)
  have hrun₁' : (emScanFold (W := W) (M := M) (B := B) (by omega) (splitGapStep (W := W))).Run
      (b1, ⟨numBlocks B (2 * G.edgeFinset.card), by
        have := numBlocks_le_self (B := B) (N := 2 * G.edgeFinset.card) hB; omega⟩,
        ⟨lim, by omega⟩, none, none) cfg stGap cfg₁ (numBlocks B (2 * G.edgeFinset.card)) := by
    simpa only [dirEdgeArray_length, hmH] using hrun₁
  have hrun₄' := hrun₄
  simp only [hlenI1, hlenI, hout4_nil, List.length_nil, numBlocks_zero, Nat.add_zero] at hrun₄'
  let dI1F : Fin W := ⟨H.degree i1, by have := hdeg_le i1; omega⟩
  let dIF : Fin W := ⟨H.degree i, by have := hdeg_le i; omega⟩
  let mid2 : P4Mid W := ((b0, b2, b3, b4), (b5, b6, ⟨i.val, by omega⟩, ⟨w.val, by omega⟩),
    (⟨i1.val, by omega⟩, dI1F))
  have hpre : (emP4Pre (W := W) (M := M) (B := B) hF).Run
      ((b0, b1, b2, b3), (⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, ⟨k, by omega⟩),
        (b4, b5, b6)) cfg mid2 cfg₂ (numBlocks B (2 * G.edgeFinset.card) + io₂) := by
    dsimp only [emP4Pre]
    let mid1 : P4Mid W := ((b0, b2, b3, b4), (b5, b6, ⟨i.val, by omega⟩, ⟨w.val, by omega⟩),
      (⟨i1.val, by omega⟩, ⟨0, NeZero.pos W⟩))
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := mid1) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B (2 * G.edgeFinset.card))]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simp only [hfn_nb (2 * G.edgeFinset.card) (by omega), hfn_lim]
      have hc1 := EMProg.run_comp hwf (EMProg.run_first _ hrun₁') (by
        simpa only [mid1, hgap_eq, Option.getD_some, hiF_fin, hwF_fin, hfn_i1] using
          EMProg.run_pure (W := W) (M := M) (B := B)
            (fun p : ((Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W)) ×
                (Fin W × Option (Fin W × Fin W) × Option (Fin W × Fin W)) =>
              let q := (splitGapFinalize p.2).getD (⟨0, NeZero.pos W⟩, ⟨0, NeZero.pos W⟩)
              (p.1.1, (p.1.2.1, p.1.2.2.1, q.1, q.2),
                (finOfNat W (q.1.val + 1), (⟨0, NeZero.pos W⟩ : Fin W))))
            (((b0, b2, b3, b4), (b5, b6, ⟨lim, by omega⟩, ⟨0, NeZero.pos W⟩)), stGap) cfg₁)
      rwa [Nat.add_zero] at hc1
    · rw [← Nat.zero_add io₂]
      refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
      simpa only [Nat.add_zero, mid2, mid1, dI1F] using
        EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂) (EMProg.run_pure _ _ cfg₂)
  have hpost : (emP4Post (W := W) (M := M) (B := B) hF).Run mid2 cfg₂
      (ThresholdCert.noP4 ⟨(σ i).val, by omega⟩ ⟨(σ w).val, by omega⟩
        ⟨(σ y).val, by omega⟩ ⟨(σ i1).val, by omega⟩) cfg₅
      (io₃ + ((numBlocks B (H.degree i1) + numBlocks B (H.degree i)) + 4)) := by
    dsimp only [emP4Post]
    let mid3 := ((b0, (⟨i.val, by omega⟩ : Fin W), (⟨w.val, by omega⟩ : Fin W),
      (⟨i1.val, by omega⟩ : Fin W)), (b4, b5, b6, dI1F), dIF)
    refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := mid3) ?_ ?_
    · rw [← Nat.zero_add io₃]
      refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
      simpa only [Nat.add_zero, mid2, mid3, dIF] using
        EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃) (EMProg.run_pure _ _ cfg₃)
    · refine EMProg.run_comp hwf₃ (cfg₁ := cfg₄)
          (c := (b0, ⟨i.val, by omega⟩, ⟨w.val, by omega⟩, ⟨y.val, by omega⟩, ⟨i1.val, by omega⟩))
          ?_ ?_
      · rw [← Nat.zero_add (numBlocks B (H.degree i1) + numBlocks B (H.degree i))]
        refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
        simp only [mid3, dI1F, dIF,
          hfn_nb (H.degree i1) (by have := hdeg_le i1; omega),
          hfn_nb (H.degree i) (by have := hdeg_le i; omega)]
        dsimp only [optY] at hyF_eq
        have hc4 := EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄') (by
          simpa only [hyF_eq, Option.getD_some, hyF_fin] using
            EMProg.run_pure (W := W) (M := M) (B := B)
              (fun p : (Fin W × Fin W × Fin W × Fin W) ×
                  ((Option (Fin W) × Option (Fin W)) × Fin W) =>
                (p.1.1, p.1.2.1, p.1.2.2.1, p.2.1.2.getD ⟨0, NeZero.pos W⟩, p.1.2.2.2))
              ((b0, ⟨i.val, by omega⟩, ⟨w.val, by omega⟩, ⟨i1.val, by omega⟩),
                ((runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
                  (adjElemList W H i1) (adjElemList W H i)).1, ⟨0, NeZero.pos W⟩)) cfg₄)
        rwa [Nat.add_zero] at hc4
      · simpa only [Nat.add_zero] using EMProg.run_comp hwf₄ hrun₅ (EMProg.run_pure _ _ cfg₅)
  have hscan1 : 1 ≤ scanIO B (n + 2 * G.edgeFinset.card + 1) := one_le_scanIO B _
  have hio_tot : (numBlocks B (2 * G.edgeFinset.card) + io₂) +
      (io₃ + ((numBlocks B (H.degree i1) + numBlocks B (H.degree i)) + 4)) ≤
      20 * scanIO B (n + 2 * G.edgeFinset.card + 1) := by
    have := (numBlocks_mono (B := B)
      (show 2 * G.edgeFinset.card ≤ n + 2 * G.edgeFinset.card + 1 by omega)).trans
      (numBlocks_le_scanIO B _)
    have := scanIO_mono (B := B) (show H.degree i1 ≤ n + 2 * G.edgeFinset.card + 1 by
      have := hdeg_le i1; omega)
    have := scanIO_mono (B := B) (show H.degree i ≤ n + 2 * G.edgeFinset.card + 1 by
      have := hdeg_le i; omega)
    have := (numBlocks_mono (B := B) (show H.degree i1 ≤ n + 2 * G.edgeFinset.card + 1 by
      have := hdeg_le i1; omega)).trans (numBlocks_le_scanIO B _)
    have := (numBlocks_mono (B := B) (show H.degree i ≤ n + 2 * G.edgeFinset.card + 1 by
      have := hdeg_le i; omega)).trans (numBlocks_le_scanIO B _)
    omega
  refine ⟨_, cfg₅, _, EMProg.run_comp hwf hpre hpost, hio_tot, ?_, fun a ha => ?_⟩
  · refine ⟨(σ i).isLt, (σ w).isLt, (σ y).isLt, (σ i1).isLt, ?_⟩
    simp only [Fin.eta]
    exact ⟨hiw, hwy, hi1y.symm, hniy, hnii1, fun h => hni1w h.symm⟩
  · rw [hdisk₅, hdisk₄,
      hout₃ a (by have hb := ha b5 (by simp); have := numBlocks_mono (B := B) (hdeg_le i)
                  rcases hb with h | h <;> [left; right] <;> omega),
      hout₂ a (by have hb := ha b4 (by simp); have := numBlocks_mono (B := B) (hdeg_le i1)
                  rcases hb with h | h <;> [left; right] <;> omega)]

/-! ### Complete `emCertifyThreshold` program and Lemma 2 (`lem_threshold`) -/

/-- Complete first-order EM program certifying whether a graph `G` given in `AdjRowRep` at
`(ptrBase, edgeBase)` is a threshold graph (`lem:threshold`).
Input: `(ptrBase, edgeBase, n, twoM, certBase, workBase)`. -/
def emCertifyThreshold {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) (ThresholdCert W) :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let sl (inp : In) (idx : ℕ) : Fin W :=
    let (_, _, n, twoM, _, wb) := inp; splitSlot B n twoM wb idx
  let sSplit : EMProg W M B In (In × SplitCert W) :=
    (EMProg.pure fun inp => (inp, inp)).comp
      ((emCertifySplit (W := W) (M := M) (B := B) hF).first In)
  let onSplitYes : EMProg W M B (In × Fin W) (ThresholdCert W) :=
    let sPeel : EMProg W M B (In × Fin W) ((In × Fin W) × Bool) :=
      (EMProg.pure fun (inp, k) =>
          let (_, _, n, twoM, _, _) := inp
          ((inp, k), (sl inp 1, n, twoM, sl inp 4, sl inp 5, sl inp 6, sl inp 7))).comp
        ((emThresholdPeel (W := W) (M := M) (B := B) hF).first (In × Fin W))
    let yesOut : EMProg W M B (In × Fin W) (ThresholdCert W) :=
      (EMProg.pure fun (inp, k) =>
          let (_, _, n, _, cB, _) := inp
          (finOfNat W (n.val - k.val),
            (sl inp 0, (⟨0, NeZero.pos W⟩ : Fin W), finOfNat W (n.val - k.val), cB))).comp
        (((emExtractRange (W := W) (M := M) (B := B) (by omega)).first (Fin W)).comp
          (EMProg.pure fun (len, _) => ThresholdCert.yes len))
    let noP4 : EMProg W M B (In × Fin W) (ThresholdCert W) :=
      (EMProg.pure fun (inp, k) =>
          let (_, _, n, twoM, _, _) := inp
          ((sl inp 0, sl inp 1, sl inp 2, sl inp 3), (n, twoM, k),
            (sl inp 4, sl inp 5, sl inp 6))).comp
        (emThresholdNoCertP4 (W := W) (M := M) (B := B) (by omega))
    sPeel.comp ((EMProg.pure fun (ik, ok) => if ok then Sum.inl ik else Sum.inr ik).comp
      (EMProg.cond yesOut noP4))
  let dispatch : EMProg W M B (In × SplitCert W) (ThresholdCert W) :=
    (EMProg.pure fun (inp, c) =>
        match c with
        | .yes k => Sum.inr (inp, k)
        | .noC4 a b c d => Sum.inl (ThresholdCert.noC4 a b c d)
        | .noC5 a b c d _ => Sum.inl (ThresholdCert.noP4 a b c d)
        | .no2K2 a b c d => Sum.inl (ThresholdCert.no2K2 a b c d)).comp
      (EMProg.cond (EMProg.pure id) onSplitYes)
  sSplit.comp dispatch

/-- **Lemma 2** (`lem:threshold`, Section 3.2 of `arXiv:2210.13057`):
A graph `G` on `Fin n` in `AdjRowRep` is certified as a threshold graph (with NNO `β` on `I`
written to `certBase` in `O(scan(|β|))` I/Os) or non-threshold graph (with an explicit induced
`P_4`, `C_4`, or `2K_2`) in `O(sort(n + m))` I/Os (`≤ 155 * sortIO M B (n + 2m + 1)`). -/
theorem lem_threshold {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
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
    ∃ (cert : ThresholdCert W) (σ : Fin n ≃ Fin n) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emCertifyThreshold (W := W) (M := M) (B := B) hF).Run
        (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩,
          certBase, workBase) cfg cert cfg' io ∧
      io ≤ 155 * sortIO M B (n + 2 * G.edgeFinset.card + 1) ∧
      (match cert with
        | .yes len =>
            G.IsThresholdGraph ∧ len.val = n - G.cliqueNum ∧
            (let I : Set (Fin n) := {v : Fin n | (σ.symm v).val < n - G.cliqueNum}
             let β : Fin (n - G.cliqueNum) ≃ I :=
               { toFun := fun r => ⟨σ ⟨r.val, by have := cliqueNum_le_n G; omega⟩, by simp [I]⟩
                 invFun := fun v => ⟨(σ.symm v.1).val, v.2⟩
                 left_inv := fun r => by ext; simp
                 right_inv := fun v => by ext; simp }
             G.IsSplitPartition {v : Fin n | n - G.cliqueNum ≤ (σ.symm v).val} I ∧
               IsNNO G I β) ∧
            DiskSlice cfg'.disk B certBase.val (nnoCertArray W G σ G.cliqueNum)
        | _ => cert.IsValidNoCert G ∧ ¬ G.IsThresholdGraph) ∧
      (∀ a,
        (a < certBase.val ∨ certBase.val + numBlocks B n ≤ a) →
        (a < workBase.val ∨ workBase.val + 9 * S ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only
  set S := numBlocks B (4 * n + 4 * G.edgeFinset.card + 1)
  change workBase.val + 9 * S < W at hworkW
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let inp0 : In :=
    (ptrBase, edgeBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, certBase, workBase)
  let b : ℕ → Fin W := fun idx => splitSlot B ⟨n, by omega⟩ ⟨2 * G.edgeFinset.card, by omega⟩
    workBase idx
  have hb_val : ∀ idx < 9, (b idx).val = workBase.val + idx * S := fun idx hidx => by
    have h4 : 4 * n + 2 * (2 * G.edgeFinset.card) + 1 = 4 * n + 4 * G.edgeFinset.card + 1 := by
      omega
    have heq : b idx = finOfNat W (workBase.val + idx * S) := by
      simp only [b, splitSlot_eq, h4]; rfl
    rw [heq]
    exact finOfNat_val (by
      have := Nat.mul_le_mul_right S (show idx ≤ 8 by omega)
      omega)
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
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_2n : numBlocks B (2 * n) ≤ S := numBlocks_mono (by omega)
  have hS_nm : numBlocks B (n + 2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  -- Step 1: run emCertifySplit
  obtain ⟨certS, σ, cfg₁, io₁, hrun₁, hio₁, hdeg_σ, hspecS, hout₁⟩ :=
    lem_split hB hF G hnmW hworkW hdisj_wp hdisj_we hdisj_wc hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hpre1 : ∀ {tail : EMProg W M B (In × SplitCert W) (ThresholdCert W)}
      {cert : ThresholdCert W} {cfgEnd : EMConfig W (M / B)} {ioTail : ℕ},
      tail.Run (inp0, certS) cfg₁ cert cfgEnd ioTail →
      (((EMProg.pure fun inp : In => (inp, inp)).comp
        ((emCertifySplit (W := W) (M := M) (B := B) hF).first In)).comp tail).Run
        inp0 cfg cert cfgEnd (io₁ + ioTail) := by
    intro tail cert cfgEnd ioTail htail
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := (inp0, certS)) ?_ htail
    rw [← Nat.zero_add io₁]
    refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
    exact EMProg.run_first _ hrun₁
  -- Dispatch on certS
  cases certS with
  | noC4 a c1 c2 d =>
      obtain ⟨hvalS, _⟩ := hspecS
      have hvalT : (ThresholdCert.noC4 a c1 c2 d).IsValidNoCert G := hvalS
      set ioZero : ℕ := 0
      refine ⟨ThresholdCert.noC4 a c1 c2 d, σ, cfg₁, io₁ + ioZero, ?_, by omega,
        ⟨hvalT, hvalT.not_isThresholdGraph.2⟩, hout₁⟩
      dsimp only [emCertifyThreshold]
      refine hpre1 ?_
      rw [← Nat.zero_add ioZero]
      refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
      exact EMProg.run_cond_inl (EMProg.run_pure id _ cfg₁)
  | no2K2 a c1 c2 d =>
      obtain ⟨hvalS, _⟩ := hspecS
      have hvalT : (ThresholdCert.no2K2 a c1 c2 d).IsValidNoCert G := hvalS
      set ioZero : ℕ := 0
      refine ⟨ThresholdCert.no2K2 a c1 c2 d, σ, cfg₁, io₁ + ioZero, ?_, by omega,
        ⟨hvalT, hvalT.not_isThresholdGraph.2⟩, hout₁⟩
      dsimp only [emCertifyThreshold]
      refine hpre1 ?_
      rw [← Nat.zero_add ioZero]
      refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
      exact EMProg.run_cond_inl (EMProg.run_pure id _ cfg₁)
  | noC5 a c1 c2 d e =>
      obtain ⟨hvalS, _⟩ := hspecS
      obtain ⟨ha, hb, hc, hd, _, h1, h2, h3, _, _, h6, h7, h8, _, _⟩ := hvalS
      have hvalT : (ThresholdCert.noP4 a c1 c2 d).IsValidNoCert G :=
        ⟨ha, hb, hc, hd, h1, h2, h3, h6, h7, h8⟩
      set ioZero : ℕ := 0
      refine ⟨ThresholdCert.noP4 a c1 c2 d, σ, cfg₁, io₁ + ioZero, ?_, by omega,
        ⟨hvalT, hvalT.not_isThresholdGraph.2⟩, hout₁⟩
      dsimp only [emCertifyThreshold]
      refine hpre1 ?_
      rw [← Nat.zero_add ioZero]
      refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
      exact EMProg.run_cond_inl (EMProg.run_pure id _ cfg₁)
  | yes kF =>
      obtain ⟨_, hkF_eq, hK, hI, _, hord₁', hdir₁', hrep₁'⟩ := hspecS
      set k := G.cliqueNum
      have hk_le : k ≤ n := cliqueNum_le_n G
      have hord₁ : DiskSlice cfg₁.disk B (b 0).val
          ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) := by
        rw [hb_val 0 (by omega)]; exact hord₁'
      have hdir₁ : DiskSlice cfg₁.disk B (b 1).val (dirEdgeArray W (G.comap σ)) := by
        rw [hb_val 1 (by omega)]; exact hdir₁'
      have hrep₁ : AdjRowRep W B (G.comap σ) cfg₁.disk (b 2).val (b 3).val := by
        rw [hb_val 2 (by omega), hb_val 3 (by omega)]; exact hrep₁'
      -- Step 2: run emThresholdPeel on (b 1, n, 2m, b 4, b 5, b 6, b 7)
      obtain ⟨ans, cfg₂, io₂, hrun₂, hio₂, hans_iff, hout₂⟩ :=
        prop_universal_isolated hB hF G σ hdeg_σ (by omega)
          (dirBase := b 1) (b1 := b 4) (b2 := b 5) (b3 := b 6) (b4 := b 7)
          (by dsimp only
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have := hslot_lt 1 4 (by omega) (by omega); right; omega
              · have := hslot_lt 1 5 (by omega) (by omega); right; omega
              · have := hslot_lt 4 5 (by omega) (by omega); right; omega
              · have := hslot_lt 4 6 (by omega) (by omega); right; omega
              · have := hslot_lt 4 7 (by omega) (by omega); right; omega
              · have := hslot_lt 5 6 (by omega) (by omega); right; omega
              · have := hslot_lt 5 7 (by omega) (by omega); right; omega
              · have := hslot_lt 6 7 (by omega) (by omega); right; omega)
          hwf₁ hdir₁
      have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
      have hframe2 : ∀ idx < 4, ∀ r, (b idx).val ≤ r ∧ r < (b idx).val + S →
          cfg₂.disk r = cfg₁.disk r := fun idx hi r hr =>
        hout₂ r
          (by have := hslot_lt idx 4 (by omega) (by omega); left; omega)
          (by have := hslot_lt idx 5 (by omega) (by omega); left; omega)
          (by have := hslot_lt idx 6 (by omega) (by omega); left; omega)
          (by have := hslot_lt idx 7 (by omega) (by omega); left; omega)
      have hord₂ : DiskSlice cfg₂.disk B (b 0).val
          ((List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0) :=
        hord₁.frame_unchanged fun r hr =>
          hframe2 0 (by omega) ((b 0).val + r) (by simp at hr; omega)
      have hdir₂ : DiskSlice cfg₂.disk B (b 1).val (dirEdgeArray W (G.comap σ)) :=
        hdir₁.frame_unchanged fun r hr => hframe2 1 (by omega) ((b 1).val + r) (by
          rw [dirEdgeArray_length, edgeFinset_comap_card] at hr; omega)
      have hrep₂ : AdjRowRep W B (G.comap σ) cfg₂.disk (b 2).val (b 3).val :=
        ⟨hrep₁.1.frame_unchanged fun r hr => hframe2 2 (by omega) ((b 2).val + r) (by
            rw [ptrArray_length] at hr; have := numBlocks_mono (B := B)
              (show n + 1 ≤ 4 * n + 4 * G.edgeFinset.card + 1 by omega); omega),
          hrep₁.2.frame_unchanged fun r hr => hframe2 3 (by omega) ((b 3).val + r) (by
            rw [edgeArray_length, edgeFinset_comap_card] at hr; omega)⟩
      have hdisk2_out : ∀ a, a < workBase.val ∨ workBase.val + 9 * S ≤ a →
          cfg₂.disk a = cfg₁.disk a := fun a haw =>
        hout₂ a
          (by have h := hslot_in 4 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega)
          (by have h := hslot_in 5 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega)
          (by have h := hslot_in 6 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega)
          (by have h := hslot_in 7 (by omega) a haw
              rcases h with h | h <;> [left; right] <;> omega)
      -- Dispatch on ans
      cases hans : ans with
      | true =>
          have hT : G.IsThresholdGraph := hans_iff.mp hans
          -- Emit NNO β of length n - k from b 0 to certBase via emExtractRange (O(scan(|β|)) I/Os)
          obtain ⟨cfg₃, io₃, hrun₃, hio₃, hdsCert₃, hout₃⟩ :=
            emExtractRange_run hB (by omega) (inBase := b 0) (lo := ⟨0, NeZero.pos W⟩)
              (len := ⟨n - k, by omega⟩) (outBase := certBase)
              (xs := (List.finRange n).map fun r => mkElem W (G.degree (σ r)) (σ r).val 0 0)
              (by simp; omega) (by simp)
              (by simp only [List.length_map, List.length_finRange]
                  rw [hb_val 0 (by omega)]
                  have h1 : 1 * S ≤ 9 * S := Nat.mul_le_mul_right S (by omega)
                  rcases hdisj_wc with h | h <;> [right; left] <;> omega)
              hwf₂ hord₂
          have hcert_eq : ((((List.finRange n).map fun r =>
              mkElem W (G.degree (σ r)) (σ r).val 0 0).drop 0).take (n - k)) =
              nnoCertArray W G σ k := rfl
          rw [hcert_eq] at hdsCert₃ hout₃
          have hfn_nk : finOfNat W (n - kF.val) = ⟨n - k, by omega⟩ := by
            ext; rw [hkF_eq]; exact finOfNat_val (by omega)
          have hKI : G.IsSplitPartition {v : Fin n | n - k ≤ (σ.symm v).val}
              {v : Fin n | (σ.symm v).val < n - k} :=
            ⟨Set.disjoint_left.mpr fun v hvK hvI => by
                simp only [Set.mem_ofPred_eq] at hvK hvI; omega,
              by ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega,
              hK, hI⟩
          have hNNO := isNNO_prefix_of_isThresholdGraph hdeg_σ hk_le hK hI hT
          refine ⟨ThresholdCert.yes ⟨n - k, by omega⟩, σ, cfg₃, io₁ + (io₂ + io₃),
            ?_, ?_, ⟨hT, rfl, ⟨hKI, hNNO⟩, hdsCert₃⟩, fun a hac haw => ?_⟩
          · dsimp only [emCertifyThreshold]
            refine hpre1 ?_
            rw [← Nat.zero_add (io₂ + io₃)]
            refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
            apply EMProg.run_cond_inr
            refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := ((inp0, kF), ans)) ?_ ?_
            · rw [← Nat.zero_add io₂]
              refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
              exact EMProg.run_first _ hrun₂
            · rw [← Nat.zero_add io₃]
              refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
              simp only [hans, ↓reduceIte]
              apply EMProg.run_cond_inl
              rw [← Nat.zero_add io₃]
              refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
              simp only [inp0, hfn_nk]
              simpa only [Nat.add_zero] using
                EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃) (EMProg.run_pure _ _ cfg₃)
          · have h1 := sortIO_mono (M := M) (B := B)
              (show n ≤ n + 2 * G.edgeFinset.card + 1 by omega)
            have h2 := (scanIO_mono (B := B)
              (show 2 * G.edgeFinset.card ≤ n + 2 * G.edgeFinset.card + 1 by omega)).trans
              (scanIO_le_sortIO M B _)
            have h3 := (scanIO_mono (B := B)
              (show n - k ≤ n + 2 * G.edgeFinset.card + 1 by omega)).trans
              (scanIO_le_sortIO M B _)
            dsimp only at hio₃
            omega
          · rw [hout₃ a (by have hlen : (nnoCertArray W G σ k).length ≤ n := by
                              simp [nnoCertArray]
                            have := numBlocks_mono (B := B) hlen
                            rcases hac with h | h <;> [left; right] <;> omega),
              hdisk2_out a haw, hout₁ a hac haw]
      | false =>
          have hnotT : ¬ G.IsThresholdGraph := fun hT => by
            have := hans_iff.mpr hT; rw [hans] at this; simp at this
          -- Run emThresholdNoCertP4
          have hdisj7 : ([b 0, b 1, b 2, b 3, b 4, b 5, b 6] : List (Fin W)).Pairwise fun x y =>
              x.val + S ≤ y.val ∨ y.val + S ≤ x.val := by
            simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons,
              List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
              forall_const, and_true]
            exact ⟨⟨Or.inl (hslot_lt 0 1 (by omega) (by omega)),
                Or.inl (hslot_lt 0 2 (by omega) (by omega)),
                Or.inl (hslot_lt 0 3 (by omega) (by omega)),
                Or.inl (hslot_lt 0 4 (by omega) (by omega)),
                Or.inl (hslot_lt 0 5 (by omega) (by omega)),
                Or.inl (hslot_lt 0 6 (by omega) (by omega))⟩,
              ⟨Or.inl (hslot_lt 1 2 (by omega) (by omega)),
                Or.inl (hslot_lt 1 3 (by omega) (by omega)),
                Or.inl (hslot_lt 1 4 (by omega) (by omega)),
                Or.inl (hslot_lt 1 5 (by omega) (by omega)),
                Or.inl (hslot_lt 1 6 (by omega) (by omega))⟩,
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
          obtain ⟨certP4, cfg₃, io₃, hrun₃, hio₃, hvalP4, hout₃⟩ :=
            emThresholdNoCertP4_run hB (by omega) G σ hdeg_σ hk_le hK hI hnotT hnmW
              hdisj7 hwf₂ hord₂ hdir₂ hrep₂
          have hrun₃' : (emThresholdNoCertP4 (W := W) (M := M) (B := B) (by omega)).Run
              ((b 0, b 1, b 2, b 3), (⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, kF),
                (b 4, b 5, b 6)) cfg₂ certP4 cfg₃ io₃ := by
            have hk_eq : (⟨k, by omega⟩ : Fin W) = kF := Fin.ext hkF_eq.symm
            rwa [hk_eq] at hrun₃
          refine ⟨certP4, σ, cfg₃, io₁ + (io₂ + io₃), ?_, ?_, ?_, fun a hac haw => ?_⟩
          · dsimp only [emCertifyThreshold]
            refine hpre1 ?_
            rw [← Nat.zero_add (io₂ + io₃)]
            refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
            apply EMProg.run_cond_inr
            refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := ((inp0, kF), ans)) ?_ ?_
            · rw [← Nat.zero_add io₂]
              refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
              exact EMProg.run_first _ hrun₂
            · rw [← Nat.zero_add io₃]
              refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
              simp only [hans, Bool.false_eq_true, ↓reduceIte]
              apply EMProg.run_cond_inr
              rw [← Nat.zero_add io₃]
              exact EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) hrun₃'
          · have h1 := sortIO_mono (M := M) (B := B)
              (show n ≤ n + 2 * G.edgeFinset.card + 1 by omega)
            have h2 := (scanIO_mono (B := B)
              (show 2 * G.edgeFinset.card ≤ n + 2 * G.edgeFinset.card + 1 by omega)).trans
              (scanIO_le_sortIO M B _)
            have h3 := scanIO_le_sortIO M B (n + 2 * G.edgeFinset.card + 1)
            omega
          · cases certP4 with
            | yes _ => exact False.elim hvalP4
            | noP4 _ _ _ _ => exact ⟨hvalP4, hnotT⟩
            | noC4 _ _ _ _ => exact ⟨hvalP4, hnotT⟩
            | no2K2 _ _ _ _ => exact ⟨hvalP4, hnotT⟩
          · rw [hout₃ a (fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · have h := hslot_in 4 (by omega) a haw
                  rcases h with h | h <;> [left; right] <;> omega
                · have h := hslot_in 5 (by omega) a haw
                  rcases h with h | h <;> [left; right] <;> omega),
              hdisk2_out a haw, hout₁ a hac haw]

end Papers.arxiv_2210_13057
