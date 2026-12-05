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

public import Papers.arxiv_2210_13057.ChainBip

/-!
# Section 3.4 (Part 2): `O(scan(n))`-I/O `{C_3, C_5, 2K_2}` Extractor for Non-Bipartite Cases

This module implements `emNonBipChainNoCert`: given a maximum-degree vertex `v` whose neighborhood
`N(v)` is an independent set and an edge `{x, y}` in `N(v)ᶜ`, deterministically extracts an
explicit induced `C_3`, `C_5`, or `2K_2` in `≤ 32 * scanIO B n` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Step C: `O(scan(n))`-I/O `{C_3, C_5, 2K_2}` extractor from an edge in `N(v)ᶜ` -/

/-- Two-stream step finding the first common `f0` value in two `f0`-strictly-sorted lists
(`0` write I/Os). -/
@[expose]
def findCommonStep {W : ℕ} :
    Option (Fin W) → Option (EMElem W) → Option (EMElem W) →
      Option (Fin W) × Bool × Bool × Option (EMElem W)
  | some ans, some _, _ => (some ans, true, false, none)
  | some ans, none, some _ => (some ans, false, true, none)
  | some ans, none, none => (some ans, false, false, none)
  | none, some x, some y =>
      if x.f0.val < y.f0.val then (none, true, false, none)
      else if x.f0.val = y.f0.val then (some x.f0, true, true, none)
      else (none, false, true, none)
  | none, some _, none => (none, true, false, none)
  | none, none, some _ => (none, false, true, none)
  | none, none, none => (none, false, false, none)

private theorem runTwoStream_findCommon_some {W : ℕ} (ans : Fin W) (xs ys : List (EMElem W)) :
    runTwoStream (findCommonStep (W := W)) (some ans) xs ys = (some ans, []) := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons _ yt =>
              rw [runTwoStream_nil_cons]; simp only [findCommonStep]
              exact ih yt.length (by simp at hd; omega) [] yt (by simp)
      | cons _ xt =>
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]; simp only [findCommonStep]
              exact ih xt.length (by simp at hd; omega) xt [] (by simp)
          | cons y yt =>
              rw [runTwoStream_cons_cons]
              simp only [findCommonStep, Bool.true_or, Bool.false_eq_true]
              exact ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega) xt (y :: yt) rfl

theorem runTwoStream_findCommon_spec {W : ℕ} (xs ys : List (EMElem W))
    (hxs : xs.Pairwise fun a b => a.f0.val < b.f0.val)
    (hys : ys.Pairwise fun a b => a.f0.val < b.f0.val) :
    let r := runTwoStream (findCommonStep (W := W)) none xs ys
    r.2 = [] ∧
      (∀ w, r.1 = some w → (∃ x ∈ xs, x.f0 = w) ∧ ∃ y ∈ ys, y.f0 = w) ∧
      (r.1 = none → ∀ x ∈ xs, ∀ y ∈ ys, x.f0 ≠ y.f0) := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      dsimp only
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons _ yt =>
              rw [List.pairwise_cons] at hys
              rw [runTwoStream_nil_cons]; simp only [findCommonStep]
              have ⟨h2, hs, _⟩ := ih yt.length (by simp at hd; omega) [] yt List.Pairwise.nil
                hys.2 (by simp)
              exact ⟨h2, fun w hw => by exfalso; obtain ⟨⟨x, hx, _⟩, _⟩ := hs w hw; simp at hx,
                fun _ x hx => by simp at hx⟩
      | cons x xt =>
          rw [List.pairwise_cons] at hxs
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]; simp only [findCommonStep]
              have ⟨h2, hs, _⟩ := ih xt.length (by simp at hd; omega) xt [] hxs.2
                List.Pairwise.nil (by simp)
              exact ⟨h2, fun w hw => by exfalso; obtain ⟨_, ⟨y, hy, _⟩⟩ := hs w hw; simp at hy,
                fun _ _ _ y hy => by simp at hy⟩
          | cons y yt =>
              rw [List.pairwise_cons] at hys
              rw [runTwoStream_cons_cons]; simp only [findCommonStep]
              by_cases hlt : x.f0.val < y.f0.val
              · simp only [hlt, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                have ⟨h2, hs, hn⟩ := ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega)
                  xt (y :: yt) hxs.2 (List.pairwise_cons.mpr hys) rfl
                refine ⟨h2, fun w hw => ?_, fun hnone a ha b hb => ?_⟩
                · obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩ := hs w hw
                  exact ⟨⟨a, List.mem_cons_of_mem x ha, rfl⟩, ⟨b, hb, hba⟩⟩
                · rcases List.mem_cons.mp ha with rfl | hat
                  · rcases List.mem_cons.mp hb with rfl | hbt
                    · intro h; have := congrArg Fin.val h; omega
                    · have := hys.1 b hbt; intro h; have := congrArg Fin.val h; omega
                  · exact hn hnone a hat b hb
              · by_cases heq : x.f0.val = y.f0.val
                · simp only [heq, lt_irrefl, ↓reduceIte, Bool.true_or]
                  rw [runTwoStream_findCommon_some]
                  refine ⟨rfl, fun w hw => ?_, fun h => by simp at h⟩
                  simp only [Option.some.injEq] at hw; subst hw
                  exact ⟨⟨x, List.mem_cons_self, rfl⟩, ⟨y, List.mem_cons_self, Fin.ext heq.symm⟩⟩
                · simp only [hlt, heq, ↓reduceIte, Bool.or_false, Bool.not_true, Bool.false_eq_true]
                  have ⟨h2, hs, hn⟩ := ih ((x :: xt).length + yt.length) (by simp at hd ⊢; omega)
                    (x :: xt) yt (List.pairwise_cons.mpr hxs) hys.2 rfl
                  refine ⟨h2, fun w hw => ?_, fun hnone a ha b hb => ?_⟩
                  · obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩ := hs w hw
                    exact ⟨⟨a, ha, rfl⟩, ⟨b, List.mem_cons_of_mem y hb, hba⟩⟩
                  · rcases List.mem_cons.mp hb with rfl | hbt
                    · rcases List.mem_cons.mp ha with rfl | hat
                      · intro h; have := congrArg Fin.val h; omega
                      · have := hxs.1 a hat; intro h; have := congrArg Fin.val h; omega
                    · exact hn hnone a ha b hbt

/-- Packed input tuple for extracting a `K_3`, `C_5`, or `2K_2` NO-certificate on non-bipartite
input graphs in `emNonBipNoCert`. -/
abbrev NonBipIn (W : ℕ) :=
  (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W × Fin W)

private def emNonBipPre {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (NonBipIn W) ((NonBipIn W × Fin W × Fin W) × Option (Fin W)) :=
  let ext := emExtractNbrs (W := W) (M := M) (B := B) (by omega)
  let tsI := emTwoStream (W := W) (M := M) (B := B) hF (sortedInterStep (W := W))
  let tsC := emTwoStream (W := W) (M := M) (B := B) hF (findCommonStep (W := W))
  -- Extract N(x) -> b5, N(y) -> b6, intersect -> b7, check common with N(v) at b4 (out b8)
  let s1 : EMProg W M B (NonBipIn W) (NonBipIn W × Fin W) :=
    (EMProg.pure fun inp =>
        let ((pB, eB, _, _, xF, _), (_, b5, _, _, _)) := inp
        (inp, (pB, eB, xF, b5))).comp (ext.first (NonBipIn W))
  let s2 : EMProg W M B (NonBipIn W × Fin W) (NonBipIn W × Fin W × Fin W) :=
    (EMProg.pure fun (inp, dx) =>
        let ((pB, eB, _, _, _, yF), (_, _, b6, _, _)) := inp
        ((inp, dx), (pB, eB, yF, b6))).comp
      ((ext.first (NonBipIn W × Fin W)).comp (EMProg.pure fun ((inp, dx), dy) => (inp, dx, dy)))
  let s3 : EMProg W M B (NonBipIn W × Fin W × Fin W) ((NonBipIn W × Fin W × Fin W) × Fin W) :=
    (EMProg.pure fun st =>
        let ((_, (_, b5, b6, b7, _)), dx, dy) := st
        (st, (b5, finOfNat W (numBlocks B dx.val), b6, finOfNat W (numBlocks B dy.val),
          b7, ()))).comp
      ((tsI.first (NonBipIn W × Fin W × Fin W)).comp (EMProg.pure fun (st, (_, lenI)) => (st,
        lenI)))
  let s4 : EMProg W M B ((NonBipIn W × Fin W × Fin W) × Fin W)
      ((NonBipIn W × Fin W × Fin W) × Option (Fin W)) :=
    (EMProg.pure fun (st, lenI) =>
        let (((_, _, _, dv, _, _), (b4, _, _, b7, b8)), _, _) := st
        (st, (b4, finOfNat W (numBlocks B dv.val), b7, finOfNat W (numBlocks B lenI.val),
          b8, (none : Option (Fin W))))).comp
      ((tsC.first (NonBipIn W × Fin W × Fin W)).comp (EMProg.pure fun (st, (opt, _)) => (st, opt)))
  s1.comp (s2.comp (s3.comp s4))

private def emNonBipPost {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (NonBipIn W × Fin W × Fin W) (ChainCert W) :=
  let tsU := emTwoStream (W := W) (M := M) (B := B) hF (sortedUnionStep (W := W))
  let tsD := emTwoStream (W := W) (M := M) (B := B) hF (dynFindDiffSkipStep (W := W))
  let tsI := emTwoStream (W := W) (M := M) (B := B) hF (sortedInterStep (W := W))
  let z : Fin W := ⟨0, NeZero.pos W⟩
  -- Union N(x) ∪ N(y) -> b7, check N(v) \ (N(x) ∪ N(y)) -> opt2K2
  let s1 : EMProg W M B (NonBipIn W × Fin W × Fin W) ((NonBipIn W × Fin W × Fin W) × Fin W) :=
    (EMProg.pure fun st =>
        let ((_, (_, b5, b6, b7, _)), dx, dy) := st
        (st, (b5, finOfNat W (numBlocks B dx.val), b6, finOfNat W (numBlocks B dy.val),
          b7, ()))).comp
      ((tsU.first (NonBipIn W × Fin W × Fin W)).comp (EMProg.pure fun (st, (_, lenU)) => (st,
        lenU)))
  let s2 : EMProg W M B ((NonBipIn W × Fin W × Fin W) × Fin W)
      ((NonBipIn W × Fin W × Fin W) × Option (Fin W)) :=
    (EMProg.pure fun (st, lenU) =>
        let (((_, _, _, dv, _, _), (b4, _, _, b7, b8)), _, _) := st
        (st, (b4, finOfNat W (numBlocks B dv.val), b7, finOfNat W (numBlocks B lenU.val),
          b8, ((none : Option (Fin W)), (none : Option (Fin W)))))).comp
      ((tsD.first (NonBipIn W × Fin W × Fin W)).comp
        (EMProg.pure fun (st, ((_, opt), _)) => (st, opt)))
  -- C5 branch: w1 ∈ (N(v) ∩ N(x)) \ N(y), w2 ∈ (N(v) ∩ N(y)) \ N(x)
  let c5s1 : EMProg W M B (NonBipIn W × Fin W × Fin W) ((NonBipIn W × Fin W × Fin W) × Fin W) :=
    (EMProg.pure fun st =>
        let (((_, _, _, dv, _, _), (b4, b5, _, b7, _)), dx, _) := st
        (st, (b4, finOfNat W (numBlocks B dv.val), b5, finOfNat W (numBlocks B dx.val),
          b7, ()))).comp
      ((tsI.first (NonBipIn W × Fin W × Fin W)).comp (EMProg.pure fun (st, (_, l1)) => (st, l1)))
  let c5s2 : EMProg W M B ((NonBipIn W × Fin W × Fin W) × Fin W)
      ((NonBipIn W × Fin W × Fin W) × Fin W) :=
    (EMProg.pure fun (st, l1) =>
        let ((_, (_, _, b6, b7, b8)), _, dy) := st
        (st, (b7, finOfNat W (numBlocks B l1.val), b6, finOfNat W (numBlocks B dy.val),
          b8, ((none : Option (Fin W)), (none : Option (Fin W)))))).comp
      ((tsD.first (NonBipIn W × Fin W × Fin W)).comp
        (EMProg.pure fun (st, ((_, opt), _)) => (st, opt.getD z)))
  let c5s3 : EMProg W M B ((NonBipIn W × Fin W × Fin W) × Fin W)
      (((NonBipIn W × Fin W × Fin W) × Fin W) × Fin W) :=
    (EMProg.pure fun (st, w1) =>
        let (((_, _, _, dv, _, _), (b4, _, b6, b7, _)), _, dy) := st
        ((st, w1), (b4, finOfNat W (numBlocks B dv.val), b6, finOfNat W (numBlocks B dy.val),
          b7, ()))).comp
      ((tsI.first ((NonBipIn W × Fin W × Fin W) × Fin W)).comp
        (EMProg.pure fun (p, (_, l2)) => (p, l2)))
  let c5s4 : EMProg W M B (((NonBipIn W × Fin W × Fin W) × Fin W) × Fin W) (ChainCert W) :=
    (EMProg.pure fun ((st, w1), l2) =>
        let (((_, _, vF, _, xF, yF), (_, b5, _, b7, b8)), dx, _) := st
        ((vF, w1, xF, yF), (b7, finOfNat W (numBlocks B l2.val), b5,
          finOfNat W (numBlocks B dx.val), b8,
          ((none : Option (Fin W)), (none : Option (Fin W)))))).comp
      ((tsD.first (Fin W × Fin W × Fin W × Fin W)).comp
        (EMProg.pure fun ((vF, w1, xF, yF), ((_, opt), _)) =>
          ChainCert.noC5 vF w1 xF yF (opt.getD z)))
  let b2K2 : EMProg W M B ((NonBipIn W × Fin W × Fin W) × Fin W) (ChainCert W) :=
    EMProg.pure fun (((( _, _, vF, _, xF, yF), _), _, _), wF) => ChainCert.no2K2 vF wF xF yF
  s1.comp (s2.comp ((EMProg.pure fun (st, opt) =>
      match opt with
      | some wF => Sum.inl (st, wF)
      | none => Sum.inr st).comp (EMProg.cond b2K2 (c5s1.comp (c5s2.comp (c5s3.comp c5s4))))))

/-- Deterministic `O(scan(n))`-I/O EM program turning an edge `{x, y}` in `N(v)ᶜ` (when `v` has
maximum degree and `N(v)` is independent) into an explicit induced `C_3`, `C_5`, or `2K_2`. -/
def emNonBipChainNoCert {W M B : ℕ} [NeZero W] (hF : 4 ≤ M / B) :
    EMProg W M B (NonBipIn W) (ChainCert W) :=
  let bC3 : EMProg W M B ((NonBipIn W × Fin W × Fin W) × Fin W) (ChainCert W) :=
    EMProg.pure fun ((((_, _, _, _, xF, yF), _), _, _), wF) => ChainCert.noC3 wF xF yF
  (emNonBipPre (W := W) (M := M) (B := B) hF).comp
    ((EMProg.pure fun (st, opt) =>
        match opt with
        | some wF => Sum.inl (st, wF)
        | none => Sum.inr st).comp
      (EMProg.cond bC3 (emNonBipPost (W := W) (M := M) (B := B) hF)))

theorem emNonBipChainNoCert_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 4 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnmW : 3 * n + 2 * G.edgeFinset.card + 1 < W)
    (v x y : Fin n) (hvmax : ∀ u : Fin n, G.degree u ≤ G.degree v)
    (hNind : ∀ a b : Fin n, G.Adj v a → G.Adj v b → ¬ G.Adj a b)
    (hnvx : ¬ G.Adj v x) (hnvy : ¬ G.Adj v y) (hxy : G.Adj x y)
    {ptrBase edgeBase b4 b5 b6 b7 b8 : Fin W}
    (hdisj :
      let S := numBlocks B (3 * n + 2 * G.edgeFinset.card + 1)
      (∀ z ∈ ([b4, b5, b6, b7, b8] : List (Fin W)),
        (z.val + S ≤ ptrBase.val ∨ ptrBase.val + numBlocks B (n + 1) ≤ z.val) ∧
        (z.val + S ≤ edgeBase.val ∨ edgeBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ z.val)) ∧
      ([b4, b5, b6, b7, b8] : List (Fin W)).Pairwise fun a b =>
        a.val + S ≤ b.val ∨ b.val + S ≤ a.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hrep : AdjRowRep W B G cfg.disk ptrBase.val edgeBase.val)
    (hdsV : DiskSlice cfg.disk B b4.val (adjElemList W G v)) :
    ∃ (cert : ChainCert W) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emNonBipChainNoCert (W := W) (M := M) (B := B) hF).Run
        ((ptrBase, edgeBase, ⟨v.val, by omega⟩, ⟨G.degree v, by
          have : G.degree v ≤ n := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact (Finset.card_le_univ _).trans (by simp)
          omega⟩, ⟨x.val, by omega⟩, ⟨y.val, by omega⟩),
          (b4, b5, b6, b7, b8)) cfg cert cfg' io ∧
      io ≤ 36 * scanIO B n ∧
      cert.IsValidNoCert G ∧
      (∀ a,
        (∀ z ∈ ([b5, b6, b7] : List (Fin W)),
          a < z.val ∨ z.val + numBlocks B (3 * n + 2 * G.edgeFinset.card + 1) ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  set S := numBlocks B (3 * n + 2 * G.edgeFinset.card + 1)
  rcases hdisj with ⟨hdisj_pe, hpw⟩
  have hpw_45 : b4.val + S ≤ b5.val ∨ b5.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hpw).1 b5 (by simp)
  have hpw_46 : b4.val + S ≤ b6.val ∨ b6.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hpw).1 b6 (by simp)
  have hpw_47 : b4.val + S ≤ b7.val ∨ b7.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hpw).1 b7 (by simp)
  have hpw_48 : b4.val + S ≤ b8.val ∨ b8.val + S ≤ b4.val :=
    (List.pairwise_cons.mp hpw).1 b8 (by simp)
  have hpw_56 : b5.val + S ≤ b6.val ∨ b6.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b6 (by simp)
  have hpw_57 : b5.val + S ≤ b7.val ∨ b7.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b7 (by simp)
  have hpw_58 : b5.val + S ≤ b8.val ∨ b8.val + S ≤ b5.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b8 (by simp)
  have hpw_67 : b6.val + S ≤ b7.val ∨ b7.val + S ≤ b6.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 b7 (by simp)
  have hpw_68 : b6.val + S ≤ b8.val ∨ b8.val + S ≤ b6.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1 b8 (by simp)
  have hpw_78 : b7.val + S ≤ b8.val ∨ b8.val + S ≤ b7.val :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).2).1 b8 (by simp)
  have hdeg_le : ∀ u : Fin n, G.degree u ≤ n := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by simp)
  have hS_n : numBlocks B n ≤ S := numBlocks_mono (by omega)
  have hS_2n : numBlocks B (2 * n) ≤ S := numBlocks_mono (by omega)
  have hS_3n : numBlocks B (3 * n) ≤ S := numBlocks_mono (by omega)
  have hS_n1 : numBlocks B (n + 1) ≤ S := numBlocks_mono (by omega)
  have hS_2m : numBlocks B (2 * G.edgeFinset.card) ≤ S := numBlocks_mono (by omega)
  have hnb_deg : ∀ u : Fin n, numBlocks B (G.degree u) ≤ numBlocks B n :=
    fun u => numBlocks_mono (hdeg_le u)
  have hscan_deg : ∀ u : Fin n, scanIO B (G.degree u) ≤ scanIO B n :=
    fun u => scanIO_mono (hdeg_le u)
  have hnb_le_s : ∀ len ≤ 2 * n, numBlocks B len ≤ 2 * scanIO B n := fun len hlen => by
    have h1 := numBlocks_le_scanIO B len
    have h2 := scanIO_mono (B := B) hlen
    have h3 := scanIO_mul_le (B := B) (c := 2) (N := n) hB (by omega)
    omega
  have hfn_nb : ∀ len (hle : len ≤ 3 * n), finOfNat W (numBlocks B len) =
      ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  -- Pre-phase Step 1: extract N(x) -> b5
  obtain ⟨cfg₁, io₁, hrun₁, hio₁, hdsX₁, hout₁⟩ :=
    emExtractNbrs_run hB (by omega) G (by omega) (by omega)
      (ptrBase := ptrBase) (edgeBase := edgeBase) (outBase := b5) x
      (by have he := (hdisj_pe b5 (by simp)).2; rcases he with h | h <;> [left; right] <;> omega)
      hwf hrep
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hrep₁ : AdjRowRep W B G cfg₁.disk ptrBase.val edgeBase.val := by
    have ⟨hp, he⟩ := hdisj_pe b5 (by simp)
    have := (hnb_deg x).trans hS_n
    exact ⟨hrep.1.frame_unchanged fun r hr => hout₁ _ (by
        rw [ptrArray_length] at hr; rcases hp with h | h <;> [right; left] <;> omega),
      hrep.2.frame_unchanged fun r hr => hout₁ _ (by
        rw [edgeArray_length] at hr; rcases he with h | h <;> [right; left] <;> omega)⟩
  have hdsV₁ : DiskSlice cfg₁.disk B b4.val (adjElemList W G v) :=
    hdsV.frame_unchanged fun r hr => hout₁ _ (by
      rw [adjElemList_length] at hr; have := (hnb_deg v).trans hS_n; have := (hnb_deg x).trans hS_n
      rcases hpw_45 with h | h <;> [left; right] <;> omega)
  -- Pre-phase Step 2: extract N(y) -> b6
  obtain ⟨cfg₂, io₂, hrun₂, hio₂, hdsY₂, hout₂⟩ :=
    emExtractNbrs_run hB (by omega) G (by omega) (by omega)
      (ptrBase := ptrBase) (edgeBase := edgeBase) (outBase := b6) y
      (by have he := (hdisj_pe b6 (by simp)).2; rcases he with h | h <;> [left; right] <;> omega)
      hwf₁ hrep₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hdsV₂ : DiskSlice cfg₂.disk B b4.val (adjElemList W G v) :=
    hdsV₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [adjElemList_length] at hr; have := (hnb_deg v).trans hS_n; have := (hnb_deg y).trans hS_n
      rcases hpw_46 with h | h <;> [left; right] <;> omega)
  have hdsX₂ : DiskSlice cfg₂.disk B b5.val (adjElemList W G x) :=
    hdsX₁.frame_unchanged fun r hr => hout₂ _ (by
      rw [adjElemList_length] at hr; have := (hnb_deg x).trans hS_n; have := (hnb_deg y).trans hS_n
      rcases hpw_56 with h | h <;> [left; right] <;> omega)
  -- Pre-phase Step 3: sortedInterStep (N(x), N(y) -> b7)
  have hadj_pw : ∀ u : Fin n, (adjElemList W G u).Pairwise fun a b => a.f0.val < b.f0.val := by
    intro u; rw [adjElemList_eq_map]; rw [List.pairwise_map]
    exact (adjList_pairwise_lt G u).imp fun {a b} hab => by
      simp only [mkElem_eq_mk, finOfNat_val (by omega : a.val < W),
        finOfNat_val (by omega : b.val < W)]
      exact hab
  have hpwV := hadj_pw v
  have hpwX := hadj_pw x
  have hpwY := hadj_pw y
  have hspecI := runTwoStream_sortedInter_spec (adjElemList W G x) (adjElemList W G y) hpwX hpwY
  set listI := (runTwoStream (sortedInterStep (W := W)) ()
    (adjElemList W G x) (adjElemList W G y)).2
  have hlenI_le : listI.length ≤ n := by
    have hnd : listI.Nodup := hspecI.1.imp fun h => by intro heq; rw [heq] at h; exact lt_irrefl _ h
    have hsub : listI ⊆ adjElemList W G x := fun e he => (hspecI.2 e).mp he |>.1
    have := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
    rw [adjElemList_length] at this; exact this.trans (hdeg_le x)
  have hnbI : numBlocks B listI.length ≤ S := (numBlocks_mono hlenI_le).trans hS_n
  obtain ⟨cfg₃, hrun₃, hdsI₃, hout₃⟩ := emTwoStream_run hB hF (sortedInterStep (W := W))
    (baseL := b5) (baseR := b6) (outBase := b7)
    (xs := adjElemList W G x) (ys := adjElemList W G y)
    (by rw [adjElemList_length, adjElemList_length]; have := hdeg_le x; have := hdeg_le y; omega)
    (by rw [adjElemList_length, adjElemList_length]
        have := numBlocks_mono (B := B) (show G.degree x + G.degree y ≤ 2 * n by
          have := hdeg_le x; have := hdeg_le y; omega)
        have := (hnb_deg x).trans hS_n; rcases hpw_57 with h | h <;> [right; left] <;> omega)
    (by rw [adjElemList_length, adjElemList_length]
        have := numBlocks_mono (B := B) (show G.degree x + G.degree y ≤ 2 * n by
          have := hdeg_le x; have := hdeg_le y; omega)
        have := (hnb_deg y).trans hS_n; rcases hpw_67 with h | h <;> [right; left] <;> omega)
    () cfg₂ hwf₂ hdsX₂ hdsY₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  change ∀ a, a < b7.val ∨ b7.val + numBlocks B listI.length ≤ a →
    cfg₃.disk a = cfg₂.disk a at hout₃
  have hdsV₃ : DiskSlice cfg₃.disk B b4.val (adjElemList W G v) :=
    hdsV₂.frame_unchanged fun r hr => hout₃ _ (by
      rw [adjElemList_length] at hr; have := (hnb_deg v).trans hS_n
      rcases hpw_47 with h | h <;> [left; right] <;> omega)
  have hdsX₃ : DiskSlice cfg₃.disk B b5.val (adjElemList W G x) :=
    hdsX₂.frame_unchanged fun r hr => hout₃ _ (by
      rw [adjElemList_length] at hr; have := (hnb_deg x).trans hS_n
      rcases hpw_57 with h | h <;> [left; right] <;> omega)
  have hdsY₃ : DiskSlice cfg₃.disk B b6.val (adjElemList W G y) :=
    hdsY₂.frame_unchanged fun r hr => hout₃ _ (by
      rw [adjElemList_length] at hr; have := (hnb_deg y).trans hS_n
      rcases hpw_67 with h | h <;> [left; right] <;> omega)
  -- Pre-phase Step 4: findCommonStep (b4, b7 -> out b8, 0 writes)
  have hspecC := runTwoStream_findCommon_spec (adjElemList W G v) listI hpwV hspecI.1
  set optC := (runTwoStream (findCommonStep (W := W)) none (adjElemList W G v) listI).1
  obtain ⟨cfg₄, hrun₄, _, hout₄⟩ := emTwoStream_run hB hF (findCommonStep (W := W))
    (baseL := b4) (baseR := b7) (outBase := b8)
    (xs := adjElemList W G v) (ys := listI)
    (by rw [adjElemList_length]; have := hdeg_le v; omega)
    (by rw [adjElemList_length]
        have := numBlocks_mono (B := B) (show G.degree v + listI.length ≤ 2 * n by
          have := hdeg_le v; omega)
        have := (hnb_deg v).trans hS_n; rcases hpw_48 with h | h <;> [right; left] <;> omega)
    (by rw [adjElemList_length]
        have := numBlocks_mono (B := B) (show G.degree v + listI.length ≤ 2 * n by
          have := hdeg_le v; omega)
        rcases hpw_78 with h | h <;> [right; left] <;> omega)
    none cfg₃ hwf₃ hdsV₃ hdsI₃
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  have hdisk₄ : cfg₄.disk = cfg₃.disk := by
    funext a; exact hout₄ a (by rw [hspecC.1, List.length_nil, numBlocks_zero]; omega)
  -- Wire emNonBipPre
  let inp : NonBipIn W :=
    ((ptrBase, edgeBase, ⟨v.val, by omega⟩, ⟨G.degree v, by have := hdeg_le v; omega⟩,
      ⟨x.val, by omega⟩, ⟨y.val, by omega⟩), (b4, b5, b6, b7, b8))
  let stPre := (inp, (⟨G.degree x, by have := hdeg_le x; omega⟩ : Fin W),
    (⟨G.degree y, by have := hdeg_le y; omega⟩ : Fin W))
  have hrunPre : (emNonBipPre (W := W) (M := M) (B := B) hF).Run inp cfg (stPre, optC) cfg₄
      (io₁ + (io₂ + ((numBlocks B (G.degree x) + numBlocks B (G.degree y) +
        numBlocks B listI.length) + (numBlocks B (G.degree v) + numBlocks B listI.length)))) := by
    have hrun₃' := hrun₃; simp only [adjElemList_length] at hrun₃'
    have hrun₄' := hrun₄
    simp only [adjElemList_length, hspecC.1, List.length_nil, numBlocks_zero,
      Nat.add_zero] at hrun₄'
    dsimp only [emNonBipPre]
    refine EMProg.run_comp hwf (cfg₁ := cfg₁)
      (c := (inp, ⟨G.degree x, by have := hdeg_le x; omega⟩)) ?_ ?_
    · rw [← Nat.zero_add io₁]
      exact EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) (EMProg.run_first _ hrun₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := stPre) ?_ ?_
      · rw [← Nat.zero_add io₂]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂) (EMProg.run_pure _ _ cfg₂)
      · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := (stPre, ⟨listI.length, by omega⟩)) ?_ ?_
        · rw [← Nat.zero_add (numBlocks B (G.degree x) + numBlocks B (G.degree y) +
            numBlocks B listI.length)]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          simp only [stPre, inp, hfn_nb (G.degree x) (by have := hdeg_le x; omega),
            hfn_nb (G.degree y) (by have := hdeg_le y; omega)]
          simpa only [Nat.add_zero] using
            EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃') (EMProg.run_pure _ _ cfg₃)
        · rw [← Nat.zero_add (numBlocks B (G.degree v) + numBlocks B listI.length)]
          refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          simp only [stPre, inp, hfn_nb (G.degree v) (by have := hdeg_le v; omega),
            hfn_nb listI.length (by omega)]
          simpa only [Nat.add_zero] using
            EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄') (EMProg.run_pure _ _ cfg₄)
  have hdisk_pre : ∀ a, (∀ z ∈ ([b5, b6, b7] : List (Fin W)), a < z.val ∨ z.val + S ≤ a) →
      cfg₄.disk a = cfg.disk a := fun a ha => by
    have h5 := ha b5 (by simp); have h6 := ha b6 (by simp); have h7 := ha b7 (by simp)
    rw [hdisk₄,
      hout₃ a (by rcases h7 with h | h <;> [left; right] <;> omega),
      hout₂ a (by have := (hnb_deg y).trans hS_n; rcases h6 with h | h <;> [left; right] <;> omega),
      hout₁ a (by have := (hnb_deg x).trans hS_n; rcases h5 with h | h <;> [left; right] <;> omega)]
  have hio_pre : io₁ + (io₂ + ((numBlocks B (G.degree x) + numBlocks B (G.degree y) +
      numBlocks B listI.length) + (numBlocks B (G.degree v) + numBlocks B listI.length))) ≤
      16 * scanIO B n := by
    have hsc1 : 1 ≤ scanIO B n := le_max_left _ _
    have := hscan_deg x; have := hscan_deg y
    have := (numBlocks_le_scanIO B (G.degree x)).trans (hscan_deg x)
    have := (numBlocks_le_scanIO B (G.degree y)).trans (hscan_deg y)
    have := (numBlocks_le_scanIO B (G.degree v)).trans (hscan_deg v)
    have := (numBlocks_le_scanIO B listI.length).trans (scanIO_mono hlenI_le)
    omega
  -- Dispatch on optC
  cases hoptC : optC with
  | some wF =>
      obtain ⟨⟨ev, hev, hvf0⟩, ⟨ei, hei, hif0⟩⟩ := hspecC.2.1 wF hoptC
      obtain ⟨w, hvw, rfl⟩ := (mem_adjElemList_elem_iff G v ev).mp hev
      have hwW : w.val < W := by have := w.isLt; omega
      have hwF_eq : wF = ⟨w.val, hwW⟩ := by
        apply Fin.ext
        have hval : wF.val = (mkElem W w.val 0 0 0).f0.val := (congrArg Fin.val hvf0).symm
        rw [hval]; exact finOfNat_val hwW
      have ⟨heX, ey, heyY, heyeq⟩ := (hspecI.2 ei).mp hei
      obtain ⟨wx, hxw, rfl⟩ := (mem_adjElemList_elem_iff G x ei).mp heX
      obtain ⟨wy, hyw, rfl⟩ := (mem_adjElemList_elem_iff G y ey).mp heyY
      have hwx : wx = w := Fin.ext (by
        have h1 := congrArg Fin.val (hif0.trans hvf0.symm)
        simp only [mkElem_eq_mk, finOfNat_val (by omega : wx.val < W),
          finOfNat_val (by omega : w.val < W)] at h1; exact h1)
      have hwy : wy = w := Fin.ext (by
        have h1 := congrArg Fin.val (heyeq.trans (hif0.trans hvf0.symm))
        simp only [mkElem_eq_mk, finOfNat_val (by omega : wy.val < W),
          finOfNat_val (by omega : w.val < W)] at h1; exact h1)
      subst wx; subst wy
      set ioZero : ℕ := 0
      refine ⟨ChainCert.noC3 wF ⟨x.val, by omega⟩ ⟨y.val, by omega⟩, cfg₄,
        (io₁ + (io₂ + ((numBlocks B (G.degree x) + numBlocks B (G.degree y) +
          numBlocks B listI.length) + (numBlocks B (G.degree v) + numBlocks B listI.length)))) +
        ioZero, ?_, by omega, ?_, hdisk_pre⟩
      · dsimp only [emNonBipChainNoCert]
        refine EMProg.run_comp hwf hrunPre ?_
        rw [← Nat.zero_add ioZero]
        refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
        simp only [hoptC]
        exact EMProg.run_cond_inl (EMProg.run_pure _ _ cfg₄)
      · refine ⟨by rw [hwF_eq]; exact w.isLt, x.isLt, y.isLt, ?_⟩
        have hw_fin : (⟨wF.val, by rw [hwF_eq]; exact w.isLt⟩ : Fin n) = w :=
          Fin.ext (congrArg (fun z : Fin W => z.val) hwF_eq)
        rw [hw_fin]; exact ⟨hxw.symm, hxy, hyw⟩
  | none =>
      -- No common neighbor in N(v) ∩ N(x) ∩ N(y)!
      have hnoC3 : ∀ w : Fin n, G.Adj v w → ¬ (G.Adj w x ∧ G.Adj w y) := by
        intro w hvw ⟨hwx, hwy⟩
        have hmemV : mkElem W w.val 0 0 0 ∈ adjElemList W G v :=
          (mem_adjElemList_elem_iff G v _).mpr ⟨w, hvw, rfl⟩
        have hmemI : mkElem W w.val 0 0 0 ∈ listI := (hspecI.2 _).mpr
          ⟨(mem_adjElemList_elem_iff G x _).mpr ⟨w, hwx.symm, rfl⟩,
            mkElem W w.val 0 0 0, (mem_adjElemList_elem_iff G y _).mpr ⟨w, hwy.symm, rfl⟩, rfl⟩
        exact hspecC.2.2 hoptC _ hmemV _ hmemI rfl
      -- Post-phase Step 1: sortedUnionStep (N(x), N(y) -> b7)
      have hspecU := runTwoStream_sortedUnion_spec (adjElemList W G x) (adjElemList W G y) hpwX hpwY
      set listU := (runTwoStream (sortedUnionStep (W := W)) ()
        (adjElemList W G x) (adjElemList W G y)).2
      have hlenU_le : listU.length ≤ 2 * n := by
        have h := runTwoStream_length_le (sortedUnionStep (W := W)) ()
          (adjElemList W G x) (adjElemList W G y)
        change listU.length ≤ _ at h
        rw [adjElemList_length, adjElemList_length] at h
        have := hdeg_le x; have := hdeg_le y; omega
      have hnbU : numBlocks B listU.length ≤ S := (numBlocks_mono hlenU_le).trans hS_2n
      obtain ⟨cfg₅, hrun₅, hdsU₅, hout₅⟩ := emTwoStream_run hB hF (sortedUnionStep (W := W))
        (baseL := b5) (baseR := b6) (outBase := b7)
        (xs := adjElemList W G x) (ys := adjElemList W G y)
        (by rw [adjElemList_length, adjElemList_length]; have := hdeg_le x; have :=
          hdeg_le y; omega)
        (by rw [adjElemList_length, adjElemList_length]
            have := numBlocks_mono (B := B) (show G.degree x + G.degree y ≤ 2 * n by
              have := hdeg_le x; have := hdeg_le y; omega)
            have := (hnb_deg x).trans hS_n; rcases hpw_57 with h | h <;> [right; left] <;> omega)
        (by rw [adjElemList_length, adjElemList_length]
            have := numBlocks_mono (B := B) (show G.degree x + G.degree y ≤ 2 * n by
              have := hdeg_le x; have := hdeg_le y; omega)
            have := (hnb_deg y).trans hS_n; rcases hpw_67 with h | h <;> [right; left] <;> omega)
        () cfg₄ hwf₄ (by rw [hdisk₄]; exact hdsX₃) (by rw [hdisk₄]; exact hdsY₃)
      have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
      change ∀ a, a < b7.val ∨ b7.val + numBlocks B listU.length ≤ a →
        cfg₅.disk a = cfg₄.disk a at hout₅
      have hdsV₅ : DiskSlice cfg₅.disk B b4.val (adjElemList W G v) :=
        (by rw [hdisk₄]; exact hdsV₃ : DiskSlice cfg₄.disk B b4.val _).frame_unchanged fun r hr =>
          hout₅ _ (by rw [adjElemList_length] at hr; have := (hnb_deg v).trans hS_n
                      rcases hpw_47 with h | h <;> [left; right] <;> omega)
      have hdsX₅ : DiskSlice cfg₅.disk B b5.val (adjElemList W G x) :=
        (by rw [hdisk₄]; exact hdsX₃ : DiskSlice cfg₄.disk B b5.val _).frame_unchanged fun r hr =>
          hout₅ _ (by rw [adjElemList_length] at hr; have := (hnb_deg x).trans hS_n
                      rcases hpw_57 with h | h <;> [left; right] <;> omega)
      have hdsY₅ : DiskSlice cfg₅.disk B b6.val (adjElemList W G y) :=
        (by rw [hdisk₄]; exact hdsY₃ : DiskSlice cfg₄.disk B b6.val _).frame_unchanged fun r hr =>
          hout₅ _ (by rw [adjElemList_length] at hr; have := (hnb_deg y).trans hS_n
                      rcases hpw_67 with h | h <;> [left; right] <;> omega)
      -- Post-phase Step 2: dynFindDiffSkipStep (b4, b7 -> out b8)
      have hspecD := runTwoStream_dynFindDiffSkip_spec (none : Option (Fin W))
        (adjElemList W G v) listU hpwV hspecU.1
      set optD := (runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
        (adjElemList W G v) listU).1.2
      obtain ⟨cfg₆, hrun₆, _, hout₆⟩ := emTwoStream_run hB hF (dynFindDiffSkipStep (W := W))
        (baseL := b4) (baseR := b7) (outBase := b8) (xs := adjElemList W G v) (ys := listU)
        (by rw [adjElemList_length]; have := hdeg_le v; omega)
        (by rw [adjElemList_length]
            have := numBlocks_mono (B := B) (show G.degree v + listU.length ≤ 3 * n by
              have := hdeg_le v; omega)
            have := (hnb_deg v).trans hS_n; rcases hpw_48 with h | h <;> [right; left] <;> omega)
        (by rw [adjElemList_length]
            have := numBlocks_mono (B := B) (show G.degree v + listU.length ≤ 3 * n by
              have := hdeg_le v; omega)
            rcases hpw_78 with h | h <;> [right; left] <;> omega)
        (none, none) cfg₅ hwf₅ hdsV₅ hdsU₅
      have hwf₆ : cfg₆.WellFormed B := hrun₆.wellFormed hwf₅
      have hdisk₆ : cfg₆.disk = cfg₅.disk := by
        funext a; exact hout₆ a (by rw [hspecD.1, List.length_nil, numBlocks_zero]; omega)
      have hrun₅' := hrun₅; simp only [adjElemList_length] at hrun₅'
      have hrun₆' := hrun₆
      simp only [adjElemList_length, hspecD.1, List.length_nil, numBlocks_zero, Nat.add_zero]
        at hrun₆'
      -- Dispatch on optD (2K2 vs C5)
      cases hoptD : optD with
      | some wF =>
          obtain ⟨_, ⟨ev, hev, hvf0⟩, hnotU⟩ := hspecD.2.2.1 wF hoptD
          obtain ⟨w, hvw, rfl⟩ := (mem_adjElemList_elem_iff G v ev).mp hev
          have hwW : w.val < W := by have := w.isLt; omega
          have hwF_eq : wF = ⟨w.val, hwW⟩ := by
            apply Fin.ext
            have hval : wF.val = (mkElem W w.val 0 0 0).f0.val := (congrArg Fin.val hvf0).symm
            rw [hval]; exact finOfNat_val hwW
          have hnwx : ¬ G.Adj w x := fun hwx => by
            obtain ⟨eu, heu, heuf0⟩ := (hspecU.2 wF).mpr
              (Or.inl ⟨mkElem W w.val 0 0 0, (mem_adjElemList_elem_iff G x _).mpr ⟨w, hwx.symm,
                rfl⟩,
                hvf0⟩)
            exact hnotU eu heu heuf0
          have hnwy : ¬ G.Adj w y := fun hwy => by
            obtain ⟨eu, heu, heuf0⟩ := (hspecU.2 wF).mpr
              (Or.inr ⟨mkElem W w.val 0 0 0, (mem_adjElemList_elem_iff G y _).mpr ⟨w, hwy.symm,
                rfl⟩,
                hvf0⟩)
            exact hnotU eu heu heuf0
          set ioZero : ℕ := 0
          refine ⟨ChainCert.no2K2 ⟨v.val, by omega⟩ wF ⟨x.val, by omega⟩ ⟨y.val, by omega⟩,
            cfg₆,
            (io₁ + (io₂ + ((numBlocks B (G.degree x) + numBlocks B (G.degree y) +
              numBlocks B listI.length) + (numBlocks B (G.degree v) + numBlocks B listI.length)))) +
            ((numBlocks B (G.degree x) + numBlocks B (G.degree y) + numBlocks B listU.length) +
              ((numBlocks B (G.degree v) + numBlocks B listU.length) + ioZero)),
            ?_, ?_, ?_, fun a ha => ?_⟩
          · dsimp only [emNonBipChainNoCert]
            refine EMProg.run_comp hwf hrunPre ?_
            rw [← Nat.zero_add ((numBlocks B (G.degree x) + numBlocks B (G.degree y) +
              numBlocks B listU.length) + ((numBlocks B (G.degree v) +
              numBlocks B listU.length) + ioZero))]
            refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
            simp only [hoptC]
            apply EMProg.run_cond_inr
            dsimp only [emNonBipPost]
            refine EMProg.run_comp hwf₄ (cfg₁ := cfg₅) (c := (stPre, ⟨listU.length, by omega⟩))
              ?_ ?_
            · rw [← Nat.zero_add (numBlocks B (G.degree x) + numBlocks B (G.degree y) +
                numBlocks B listU.length)]
              refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
              simp only [stPre, inp, hfn_nb (G.degree x) (by have := hdeg_le x; omega),
                hfn_nb (G.degree y) (by have := hdeg_le y; omega)]
              simpa only [Nat.add_zero] using
                EMProg.run_comp hwf₄ (EMProg.run_first _ hrun₅') (EMProg.run_pure _ _ cfg₅)
            · refine EMProg.run_comp hwf₅ (cfg₁ := cfg₆) (c := (stPre, optD)) ?_ ?_
              · rw [← Nat.zero_add (numBlocks B (G.degree v) + numBlocks B listU.length)]
                refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
                simp only [stPre, inp, hfn_nb (G.degree v) (by have := hdeg_le v; omega),
                  hfn_nb listU.length (by omega)]
                simpa only [Nat.add_zero] using
                  EMProg.run_comp hwf₅ (EMProg.run_first _ hrun₆') (EMProg.run_pure _ _ cfg₆)
              · rw [← Nat.zero_add ioZero]
                refine EMProg.run_comp hwf₆ (EMProg.run_pure _ _ cfg₆) ?_
                simp only [hoptD]
                exact EMProg.run_cond_inl (EMProg.run_pure _ _ cfg₆)
          · have := hnb_le_s listU.length hlenU_le
            have := (numBlocks_le_scanIO B (G.degree x)).trans (hscan_deg x)
            have := (numBlocks_le_scanIO B (G.degree y)).trans (hscan_deg y)
            have := (numBlocks_le_scanIO B (G.degree v)).trans (hscan_deg v)
            omega
          · refine ⟨v.isLt, by rw [hwF_eq]; exact w.isLt, x.isLt, y.isLt, ?_⟩
            have hw_fin : (⟨wF.val, by rw [hwF_eq]; exact w.isLt⟩ : Fin n) = w :=
              Fin.ext (congrArg (fun z : Fin W => z.val) hwF_eq)
            rw [hw_fin]
            exact ⟨hvw, hxy, hnvx, hnvy, hnwx, hnwy⟩
          · rw [hdisk₆, hout₅ a (by have h7 := ha b7 (by simp)
                                    rcases h7 with h | h <;> [left; right] <;> omega),
              hdisk_pre a ha]
      | none =>
          -- Every w ∈ N(v) is adjacent to EXACTLY ONE of {x, y}; degree bound gives w1 and w2!
          have hevery : ∀ w : Fin n, G.Adj v w → G.Adj w x ∨ G.Adj w y := by
            intro w hvw
            obtain ⟨eu, heu, heuf0⟩ := hspecD.2.2.2 hoptD (mkElem W w.val 0 0 0)
              ((mem_adjElemList_elem_iff G v _).mpr ⟨w, hvw, rfl⟩) (by simp)
            rcases (hspecU.2 _).mp ⟨eu, heu, heuf0⟩ with ⟨ea, hea, heaf0⟩ | ⟨eb, heb, hebf0⟩
            · obtain ⟨u, hxu, rfl⟩ := (mem_adjElemList_elem_iff G x ea).mp hea
              have h1 := congrArg Fin.val heaf0
              simp only [mkElem_eq_mk,
                finOfNat_val (by omega : u.val < W),
                finOfNat_val (by omega : w.val < W)] at h1
              exact Or.inl ((Fin.ext h1 : u = w) ▸ hxu).symm
            · obtain ⟨u, hyu, rfl⟩ := (mem_adjElemList_elem_iff G y eb).mp heb
              have h1 := congrArg Fin.val hebf0
              simp only [mkElem_eq_mk,
                finOfNat_val (by omega : u.val < W),
                finOfNat_val (by omega : w.val < W)] at h1
              exact Or.inr ((Fin.ext h1 : u = w) ▸ hyu).symm
          -- C5 Steps 1..2: w1 ∈ (N(v) ∩ N(x)) \ N(y)
          have hspecI1 := runTwoStream_sortedInter_spec (adjElemList W G v) (adjElemList W G x)
            hpwV hpwX
          set listI1 := (runTwoStream (sortedInterStep (W := W)) ()
            (adjElemList W G v) (adjElemList W G x)).2
          have hlenI1 : listI1.length ≤ n := by
            have hnd : listI1.Nodup := hspecI1.1.imp fun h => by
              intro heq; rw [heq] at h; exact lt_irrefl _ h
            have := List.Subperm.length_le (List.subperm_of_subset hnd
              (fun e he => (hspecI1.2 e).mp he |>.1))
            rw [adjElemList_length] at this; exact this.trans (hdeg_le v)
          have hnbI1 : numBlocks B listI1.length ≤ S := (numBlocks_mono hlenI1).trans hS_n
          obtain ⟨cfg₇, hrun₇, hdsI1₇, hout₇⟩ := emTwoStream_run hB hF (sortedInterStep (W := W))
            (baseL := b4) (baseR := b5) (outBase := b7)
            (xs := adjElemList W G v) (ys := adjElemList W G x)
            (by rw [adjElemList_length, adjElemList_length]; have := hdeg_le v; have := hdeg_le x
                omega)
            (by rw [adjElemList_length, adjElemList_length]
                have := numBlocks_mono (B := B) (show G.degree v + G.degree x ≤ 2 * n by
                  have := hdeg_le v; have := hdeg_le x; omega)
                have := (hnb_deg v).trans hS_n
                rcases hpw_47 with h | h <;> [right; left] <;> omega)
            (by rw [adjElemList_length, adjElemList_length]
                have := numBlocks_mono (B := B) (show G.degree v + G.degree x ≤ 2 * n by
                  have := hdeg_le v; have := hdeg_le x; omega)
                have := (hnb_deg x).trans hS_n
                rcases hpw_57 with h | h <;> [right; left] <;> omega)
            () cfg₆ hwf₆ (by rw [hdisk₆]; exact hdsV₅) (by rw [hdisk₆]; exact hdsX₅)
          have hwf₇ : cfg₇.WellFormed B := hrun₇.wellFormed hwf₆
          change ∀ a, a < b7.val ∨ b7.val + numBlocks B listI1.length ≤ a →
            cfg₇.disk a = cfg₆.disk a at hout₇
          have hdsV₇ : DiskSlice cfg₇.disk B b4.val (adjElemList W G v) :=
            (by rw [hdisk₆]; exact hdsV₅ : DiskSlice cfg₆.disk _ _ _).frame_unchanged fun r hr =>
              hout₇ _ (by rw [adjElemList_length] at hr; have := (hnb_deg v).trans hS_n
                          rcases hpw_47 with h | h <;> [left; right] <;> omega)
          have hdsX₇ : DiskSlice cfg₇.disk B b5.val (adjElemList W G x) :=
            (by rw [hdisk₆]; exact hdsX₅ : DiskSlice cfg₆.disk _ _ _).frame_unchanged fun r hr =>
              hout₇ _ (by rw [adjElemList_length] at hr; have := (hnb_deg x).trans hS_n
                          rcases hpw_57 with h | h <;> [left; right] <;> omega)
          have hdsY₇ : DiskSlice cfg₇.disk B b6.val (adjElemList W G y) :=
            (by rw [hdisk₆]; exact hdsY₅ : DiskSlice cfg₆.disk _ _ _).frame_unchanged fun r hr =>
              hout₇ _ (by rw [adjElemList_length] at hr; have := (hnb_deg y).trans hS_n
                          rcases hpw_67 with h | h <;> [left; right] <;> omega)
          have hspecD1 := runTwoStream_dynFindDiffSkip_spec (none : Option (Fin W))
            listI1 (adjElemList W G y) hspecI1.1 hpwY
          set optW1 := (runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
            listI1 (adjElemList W G y)).1.2
          obtain ⟨cfg₈, hrun₈, _, hout₈⟩ := emTwoStream_run hB hF (dynFindDiffSkipStep (W := W))
            (baseL := b7) (baseR := b6) (outBase := b8) (xs := listI1) (ys := adjElemList W G y)
            (by rw [adjElemList_length]; have := hdeg_le y; omega)
            (by rw [adjElemList_length]
                have := numBlocks_mono (B := B) (show listI1.length + G.degree y ≤ 2 * n by
                  have := hdeg_le y; omega)
                rcases hpw_78 with h | h <;> [right; left] <;> omega)
            (by rw [adjElemList_length]
                have := numBlocks_mono (B := B) (show listI1.length + G.degree y ≤ 2 * n by
                  have := hdeg_le y; omega)
                have := (hnb_deg y).trans hS_n
                rcases hpw_68 with h | h <;> [right; left] <;> omega)
            (none, none) cfg₇ hwf₇ hdsI1₇ hdsY₇
          have hwf₈ : cfg₈.WellFormed B := hrun₈.wellFormed hwf₇
          have hdisk₈ : cfg₈.disk = cfg₇.disk := by
            funext a; exact hout₈ a (by rw [hspecD1.1, List.length_nil, numBlocks_zero]; omega)
          -- Existence of w1 by degree bound deg(y) ≤ deg(v)
          have hex1 : ∃ w : Fin n, G.Adj v w ∧ G.Adj w x ∧ ¬ G.Adj w y := by
            by_contra! hall
            have hsub : insert x (G.neighborFinset v) ⊆ G.neighborFinset y := by
              intro u hu
              rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hu
              rcases hu with rfl | hvu
              · exact hxy.symm
              · rcases hevery u hvu with hux | huy
                · exact (hall u hvu hux).symm
                · exact huy.symm
            have hx_not : x ∉ G.neighborFinset v := by simpa [SimpleGraph.mem_neighborFinset]
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hx_not, SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree] at hcard
            have := hvmax y; omega
          have hoptW1_ne : optW1 ≠ none := by
            intro hnone
            obtain ⟨w0, hvw0, hw0x, hnw0y⟩ := hex1
            have hm1 : mkElem W w0.val 0 0 0 ∈ listI1 := (hspecI1.2 _).mpr
              ⟨(mem_adjElemList_elem_iff G v _).mpr ⟨w0, hvw0, rfl⟩,
                mkElem W w0.val 0 0 0, (mem_adjElemList_elem_iff G x _).mpr ⟨w0, hw0x.symm, rfl⟩,
                rfl⟩
            obtain ⟨ey, heyY, heyf0⟩ := hspecD1.2.2.2 hnone _ hm1 (by simp)
            obtain ⟨u, hyu, rfl⟩ := (mem_adjElemList_elem_iff G y ey).mp heyY
            have h1 := congrArg Fin.val heyf0
            simp only [mkElem_eq_mk,
              finOfNat_val (by omega : u.val < W),
              finOfNat_val (by omega : w0.val < W)] at h1
            exact hnw0y ((Fin.ext h1 : u = w0) ▸ hyu).symm
          cases hoptW1 : optW1 with
          | none => exact absurd hoptW1 hoptW1_ne
          | some w1F =>
              obtain ⟨_, ⟨e1, he1, he1f0⟩, hnotY1⟩ := hspecD1.2.2.1 w1F hoptW1
              have ⟨he1V, ex1, hex1X, hex1f0⟩ := (hspecI1.2 e1).mp he1
              obtain ⟨w1, hvw1, rfl⟩ := (mem_adjElemList_elem_iff G v e1).mp he1V
              obtain ⟨w1', hxw1', rfl⟩ := (mem_adjElemList_elem_iff G x ex1).mp hex1X
              have hw1_eq : w1' = w1 := Fin.ext (by
                have h1 := congrArg Fin.val hex1f0
                simp only [mkElem_eq_mk,
                  finOfNat_val (by omega : w1'.val < W),
                  finOfNat_val (by omega : w1.val < W)] at h1; exact h1)
              subst w1'
              have hw1W : w1.val < W := by have := w1.isLt; omega
              have hw1F : w1F = ⟨w1.val, hw1W⟩ := by
                apply Fin.ext
                have hval : w1F.val = (mkElem W w1.val 0 0 0).f0.val :=
                  (congrArg Fin.val he1f0).symm
                rw [hval]; exact finOfNat_val hw1W
              have hnw1y : ¬ G.Adj w1 y := fun h =>
                hnotY1 _ ((mem_adjElemList_elem_iff G y _).mpr ⟨w1, h.symm, rfl⟩) he1f0
              -- C5 Steps 3..4: w2 ∈ (N(v) ∩ N(y)) \ N(x)
              have hspecI2 := runTwoStream_sortedInter_spec (adjElemList W G v) (adjElemList W G y)
                hpwV hpwY
              set listI2 := (runTwoStream (sortedInterStep (W := W)) ()
                (adjElemList W G v) (adjElemList W G y)).2
              have hlenI2 : listI2.length ≤ n := by
                have hnd : listI2.Nodup := hspecI2.1.imp fun h => by
                  intro heq; rw [heq] at h; exact lt_irrefl _ h
                have := List.Subperm.length_le (List.subperm_of_subset hnd
                  (fun e he => (hspecI2.2 e).mp he |>.1))
                rw [adjElemList_length] at this; exact this.trans (hdeg_le v)
              have hnbI2 : numBlocks B listI2.length ≤ S := (numBlocks_mono hlenI2).trans hS_n
              obtain ⟨cfg₉, hrun₉, hdsI2₉, hout₉⟩ := emTwoStream_run hB hF
                (sortedInterStep (W := W)) (baseL := b4) (baseR := b6) (outBase := b7)
                (xs := adjElemList W G v) (ys := adjElemList W G y)
                (by rw [adjElemList_length, adjElemList_length]; have := hdeg_le v
                    have := hdeg_le y; omega)
                (by rw [adjElemList_length, adjElemList_length]
                    have := numBlocks_mono (B := B) (show G.degree v + G.degree y ≤ 2 * n by
                      have := hdeg_le v; have := hdeg_le y; omega)
                    have := (hnb_deg v).trans hS_n
                    rcases hpw_47 with h | h <;> [right; left] <;> omega)
                (by rw [adjElemList_length, adjElemList_length]
                    have := numBlocks_mono (B := B) (show G.degree v + G.degree y ≤ 2 * n by
                      have := hdeg_le v; have := hdeg_le y; omega)
                    have := (hnb_deg y).trans hS_n
                    rcases hpw_67 with h | h <;> [right; left] <;> omega)
                () cfg₈ hwf₈ (by rw [hdisk₈]; exact hdsV₇) (by rw [hdisk₈]; exact hdsY₇)
              have hwf₉ : cfg₉.WellFormed B := hrun₉.wellFormed hwf₈
              change ∀ a, a < b7.val ∨ b7.val + numBlocks B listI2.length ≤ a →
                cfg₉.disk a = cfg₈.disk a at hout₉
              have hdsX₉ : DiskSlice cfg₉.disk B b5.val (adjElemList W G x) :=
                (by rw [hdisk₈]; exact hdsX₇ : DiskSlice cfg₈.disk _ _ _).frame_unchanged
                  fun r hr => hout₉ _ (by rw [adjElemList_length] at hr
                                          have := (hnb_deg x).trans hS_n
                                          rcases hpw_57 with h | h <;> [left; right] <;> omega)
              have hspecD2 := runTwoStream_dynFindDiffSkip_spec (none : Option (Fin W))
                listI2 (adjElemList W G x) hspecI2.1 hpwX
              set optW2 := (runTwoStream (dynFindDiffSkipStep (W := W)) (none, none)
                listI2 (adjElemList W G x)).1.2
              obtain ⟨cfg₁₀, hrun₁₀, _, hout₁₀⟩ := emTwoStream_run hB hF
                (dynFindDiffSkipStep (W := W)) (baseL := b7) (baseR := b5) (outBase := b8)
                (xs := listI2) (ys := adjElemList W G x)
                (by rw [adjElemList_length]; have := hdeg_le x; omega)
                (by rw [adjElemList_length]
                    have := numBlocks_mono (B := B) (show listI2.length + G.degree x ≤ 2 * n by
                      have := hdeg_le x; omega)
                    rcases hpw_78 with h | h <;> [right; left] <;> omega)
                (by rw [adjElemList_length]
                    have := numBlocks_mono (B := B) (show listI2.length + G.degree x ≤ 2 * n by
                      have := hdeg_le x; omega)
                    have := (hnb_deg x).trans hS_n
                    rcases hpw_58 with h | h <;> [right; left] <;> omega)
                (none, none) cfg₉ hwf₉ hdsI2₉ hdsX₉
              have hdisk₁₀ : cfg₁₀.disk = cfg₉.disk := by
                funext a; exact hout₁₀ a (by rw [hspecD2.1, List.length_nil, numBlocks_zero]; omega)
              -- Existence of w2 by degree bound deg(x) ≤ deg(v)
              have hex2 : ∃ w : Fin n, G.Adj v w ∧ G.Adj w y ∧ ¬ G.Adj w x := by
                by_contra! hall
                have hsub : insert y (G.neighborFinset v) ⊆ G.neighborFinset x := by
                  intro u hu
                  rw [SimpleGraph.mem_neighborFinset]
                  simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hu
                  rcases hu with rfl | hvu
                  · exact hxy
                  · rcases hevery u hvu with hux | huy
                    · exact hux.symm
                    · exact (hall u hvu huy).symm
                have hy_not : y ∉ G.neighborFinset v := by simpa [SimpleGraph.mem_neighborFinset]
                have hcard := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem hy_not, SimpleGraph.card_neighborFinset_eq_degree,
                  SimpleGraph.card_neighborFinset_eq_degree] at hcard
                have := hvmax x; omega
              have hoptW2_ne : optW2 ≠ none := by
                intro hnone
                obtain ⟨w0, hvw0, hw0y, hnw0x⟩ := hex2
                have hm2 : mkElem W w0.val 0 0 0 ∈ listI2 := (hspecI2.2 _).mpr
                  ⟨(mem_adjElemList_elem_iff G v _).mpr ⟨w0, hvw0, rfl⟩,
                    mkElem W w0.val 0 0 0, (mem_adjElemList_elem_iff G y _).mpr ⟨w0, hw0y.symm,
                      rfl⟩,
                    rfl⟩
                obtain ⟨ex, hexX, hexf0⟩ := hspecD2.2.2.2 hnone _ hm2 (by simp)
                obtain ⟨u, hxu, rfl⟩ := (mem_adjElemList_elem_iff G x ex).mp hexX
                have h1 := congrArg Fin.val hexf0
                simp only [mkElem_eq_mk,
                  finOfNat_val (by omega : u.val < W),
                  finOfNat_val (by omega : w0.val < W)] at h1
                exact hnw0x ((Fin.ext h1 : u = w0) ▸ hxu).symm
              cases hoptW2 : optW2 with
              | none => exact absurd hoptW2 hoptW2_ne
              | some w2F =>
                  obtain ⟨_, ⟨e2, he2, he2f0⟩, hnotX2⟩ := hspecD2.2.2.1 w2F hoptW2
                  have ⟨he2V, ey2, hey2Y, hey2f0⟩ := (hspecI2.2 e2).mp he2
                  obtain ⟨w2, hvw2, rfl⟩ := (mem_adjElemList_elem_iff G v e2).mp he2V
                  obtain ⟨w2', hyw2', rfl⟩ := (mem_adjElemList_elem_iff G y ey2).mp hey2Y
                  have hw2_eq : w2' = w2 := Fin.ext (by
                    have h1 := congrArg Fin.val hey2f0
                    simp only [mkElem_eq_mk,
                      finOfNat_val (by omega : w2'.val < W),
                      finOfNat_val (by omega : w2.val < W)] at h1; exact h1)
                  subst w2'
                  have hw2W : w2.val < W := by have := w2.isLt; omega
                  have hw2F : w2F = ⟨w2.val, hw2W⟩ := by
                    apply Fin.ext
                    have hval : w2F.val = (mkElem W w2.val 0 0 0).f0.val :=
                      (congrArg Fin.val he2f0).symm
                    rw [hval]; exact finOfNat_val hw2W
                  have hnw2x : ¬ G.Adj w2 x := fun h =>
                    hnotX2 _ ((mem_adjElemList_elem_iff G x _).mpr ⟨w2, h.symm, rfl⟩) he2f0
                  have hnw1w2 : ¬ G.Adj w1 w2 := hNind w1 w2 hvw1 hvw2
                  have hrun₇' := hrun₇; simp only [adjElemList_length] at hrun₇'
                  have hrun₈' := hrun₈
                  simp only [adjElemList_length, hspecD1.1, List.length_nil, numBlocks_zero,
                    Nat.add_zero] at hrun₈'
                  have hrun₉' := hrun₉; simp only [adjElemList_length] at hrun₉'
                  have hrun₁₀' := hrun₁₀
                  simp only [adjElemList_length, hspecD2.1, List.length_nil, numBlocks_zero,
                    Nat.add_zero] at hrun₁₀'
                  refine ⟨ChainCert.noC5 ⟨v.val, by omega⟩ w1F ⟨x.val, by omega⟩
                      ⟨y.val, by omega⟩ w2F, cfg₁₀,
                      (io₁ + (io₂ + ((numBlocks B (G.degree x) + numBlocks B (G.degree y) +
                        numBlocks B listI.length) +
                        (numBlocks B (G.degree v) + numBlocks B listI.length)))) +
                      ((numBlocks B (G.degree x) + numBlocks B (G.degree y) +
                        numBlocks B listU.length) + ((numBlocks B (G.degree v) +
                        numBlocks B listU.length) +
                        ((numBlocks B (G.degree v) + numBlocks B (G.degree x) +
                          numBlocks B listI1.length) + ((numBlocks B listI1.length +
                          numBlocks B (G.degree y)) + ((numBlocks B (G.degree v) +
                          numBlocks B (G.degree y) + numBlocks B listI2.length) +
                          (numBlocks B listI2.length + numBlocks B (G.degree x))))))),
                      ?_, ?_, ?_, fun a ha => ?_⟩
                  · dsimp only [emNonBipChainNoCert]
                    refine EMProg.run_comp hwf hrunPre ?_
                    rw [← Nat.zero_add ((numBlocks B (G.degree x) + numBlocks B (G.degree y) +
                      numBlocks B listU.length) + ((numBlocks B (G.degree v) +
                      numBlocks B listU.length) +
                      ((numBlocks B (G.degree v) + numBlocks B (G.degree x) +
                        numBlocks B listI1.length) + ((numBlocks B listI1.length +
                        numBlocks B (G.degree y)) + ((numBlocks B (G.degree v) +
                        numBlocks B (G.degree y) + numBlocks B listI2.length) +
                        (numBlocks B listI2.length + numBlocks B (G.degree x)))))))]
                    refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
                    simp only [hoptC]
                    apply EMProg.run_cond_inr
                    dsimp only [emNonBipPost]
                    refine EMProg.run_comp hwf₄ (cfg₁ := cfg₅) (c :=
                      (stPre, ⟨listU.length, by omega⟩))
                      ?_ ?_
                    · rw [← Nat.zero_add (numBlocks B (G.degree x) + numBlocks B (G.degree y) +
                        numBlocks B listU.length)]
                      refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
                      simp only [stPre, inp, hfn_nb (G.degree x) (by have := hdeg_le x; omega),
                        hfn_nb (G.degree y) (by have := hdeg_le y; omega)]
                      simpa only [Nat.add_zero] using
                        EMProg.run_comp hwf₄ (EMProg.run_first _ hrun₅') (EMProg.run_pure _ _ cfg₅)
                    · refine EMProg.run_comp hwf₅ (cfg₁ := cfg₆) (c := (stPre, optD)) ?_ ?_
                      · rw [← Nat.zero_add (numBlocks B (G.degree v) + numBlocks B listU.length)]
                        refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
                        simp only [stPre, inp, hfn_nb (G.degree v) (by have := hdeg_le v; omega),
                          hfn_nb listU.length (by omega)]
                        simpa only [Nat.add_zero] using
                          EMProg.run_comp hwf₅ (EMProg.run_first _ hrun₆')
                            (EMProg.run_pure _ _ cfg₆)
                      · rw [← Nat.zero_add ((numBlocks B (G.degree v) + numBlocks B (G.degree x) +
                          numBlocks B listI1.length) + ((numBlocks B listI1.length +
                          numBlocks B (G.degree y)) + ((numBlocks B (G.degree v) +
                          numBlocks B (G.degree y) + numBlocks B listI2.length) +
                          (numBlocks B listI2.length + numBlocks B (G.degree x)))))]
                        refine EMProg.run_comp hwf₆ (EMProg.run_pure _ _ cfg₆) ?_
                        simp only [hoptD]
                        apply EMProg.run_cond_inr
                        refine EMProg.run_comp hwf₆ (cfg₁ := cfg₇)
                          (c := (stPre, ⟨listI1.length, by omega⟩)) ?_ ?_
                        · rw [← Nat.zero_add (numBlocks B (G.degree v) + numBlocks B (G.degree x) +
                            numBlocks B listI1.length)]
                          refine EMProg.run_comp hwf₆ (EMProg.run_pure _ _ cfg₆) ?_
                          simp only [stPre, inp, hfn_nb (G.degree v) (by have := hdeg_le v; omega),
                            hfn_nb (G.degree x) (by have := hdeg_le x; omega)]
                          simpa only [Nat.add_zero] using
                            EMProg.run_comp hwf₆ (EMProg.run_first _ hrun₇')
                              (EMProg.run_pure _ _ cfg₇)
                        · refine EMProg.run_comp hwf₇ (cfg₁ := cfg₈) (c := (stPre, w1F)) ?_ ?_
                          · rw [← Nat.zero_add (numBlocks B listI1.length +
                            numBlocks B (G.degree y))]
                            refine EMProg.run_comp hwf₇ (EMProg.run_pure _ _ cfg₇) ?_
                            simp only [stPre, inp, hfn_nb listI1.length (by omega),
                              hfn_nb (G.degree y) (by have := hdeg_le y; omega)]
                            have hw1_get : ((runTwoStream (dynFindDiffSkipStep (W := W))
                                (none, none) listI1 (adjElemList W G y)).1.2).getD
                                ⟨0, NeZero.pos W⟩ = w1F := by
                              change optW1.getD ⟨0, NeZero.pos W⟩ = w1F; rw [hoptW1]; rfl
                            have hpure8 := EMProg.run_pure (W := W) (M := M) (B := B)
                              (fun p : (NonBipIn W × Fin W × Fin W) ×
                                  ((Option (Fin W) × Option (Fin W)) × Fin W) =>
                                (p.1, p.2.1.2.getD ⟨0, NeZero.pos W⟩))
                              (stPre, ((runTwoStream (dynFindDiffSkipStep (W := W))
                                (none, none) listI1 (adjElemList W G y)).1, ⟨0, NeZero.pos W⟩))
                              cfg₈
                            rw [hw1_get] at hpure8
                            have hc8 := EMProg.run_comp hwf₇ (EMProg.run_first _ hrun₈') hpure8
                            rwa [Nat.add_zero] at hc8
                          · refine EMProg.run_comp hwf₈ (cfg₁ := cfg₉)
                              (c := ((stPre, w1F), ⟨listI2.length, by omega⟩)) ?_ ?_
                            · rw [← Nat.zero_add (numBlocks B (G.degree v) +
                                numBlocks B (G.degree y) + numBlocks B listI2.length)]
                              refine EMProg.run_comp hwf₈ (EMProg.run_pure _ _ cfg₈) ?_
                              simp only [stPre, inp,
                                hfn_nb (G.degree v) (by have := hdeg_le v; omega),
                                hfn_nb (G.degree y) (by have := hdeg_le y; omega)]
                              simpa only [Nat.add_zero] using
                                EMProg.run_comp hwf₈ (EMProg.run_first _ hrun₉')
                                  (EMProg.run_pure _ _ cfg₉)
                            · rw [← Nat.zero_add (numBlocks B listI2.length +
                                numBlocks B (G.degree x))]
                              refine EMProg.run_comp hwf₉ (EMProg.run_pure _ _ cfg₉) ?_
                              simp only [stPre, inp, hfn_nb listI2.length (by omega),
                                hfn_nb (G.degree x) (by have := hdeg_le x; omega)]
                              have hw2_get : ((runTwoStream (dynFindDiffSkipStep (W := W))
                                  (none, none) listI2 (adjElemList W G x)).1.2).getD
                                  ⟨0, NeZero.pos W⟩ = w2F := by
                                change optW2.getD ⟨0, NeZero.pos W⟩ = w2F; rw [hoptW2]; rfl
                              change EMProg.Run _ _ _ _ _
                                ((numBlocks B listI2.length + numBlocks B (G.degree x)) + 0)
                              have hpure10 := EMProg.run_pure (W := W) (M := M) (B := B)
                                (fun p : (Fin W × Fin W × Fin W × Fin W) ×
                                    ((Option (Fin W) × Option (Fin W)) × Fin W) =>
                                  ChainCert.noC5 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
                                    (p.2.1.2.getD ⟨0, NeZero.pos W⟩))
                                ((⟨v.val, by omega⟩, w1F, ⟨x.val, by omega⟩,
                                  ⟨y.val, by omega⟩),
                                  ((runTwoStream (dynFindDiffSkipStep (W := W))
                                    (none, none) listI2 (adjElemList W G x)).1,
                                    ⟨0, NeZero.pos W⟩))
                                cfg₁₀
                              rw [hw2_get] at hpure10
                              exact EMProg.run_comp hwf₉ (EMProg.run_first _ hrun₁₀') hpure10
                  · have := hnb_le_s listU.length hlenU_le
                    have := (numBlocks_le_scanIO B (G.degree x)).trans (hscan_deg x)
                    have := (numBlocks_le_scanIO B (G.degree y)).trans (hscan_deg y)
                    have := (numBlocks_le_scanIO B (G.degree v)).trans (hscan_deg v)
                    have := (numBlocks_le_scanIO B listI1.length).trans (scanIO_mono hlenI1)
                    have := (numBlocks_le_scanIO B listI2.length).trans (scanIO_mono hlenI2)
                    omega
                  · refine ⟨v.isLt, by rw [hw1F]; exact w1.isLt, x.isLt, y.isLt,
                      by rw [hw2F]; exact w2.isLt, ?_⟩
                    have hw1_fin : (⟨w1F.val, by rw [hw1F]; exact w1.isLt⟩ : Fin n) = w1 :=
                      Fin.ext (congrArg (fun z : Fin W => z.val) hw1F)
                    have hw2_fin : (⟨w2F.val, by rw [hw2F]; exact w2.isLt⟩ : Fin n) = w2 :=
                      Fin.ext (congrArg (fun z : Fin W => z.val) hw2F)
                    rw [hw1_fin, hw2_fin]
                    exact ⟨hvw1, hxw1'.symm, hxy, hyw2', hvw2.symm,
                      hnvx, hnvy, hnw1y, hnw1w2, fun h => hnw2x h.symm⟩
                  · have h7 := ha b7 (by simp)
                    rw [hdisk₁₀, hout₉ a (by rcases h7 with h | h <;> [left; right] <;> omega),
                      hdisk₈, hout₇ a (by rcases h7 with h | h <;> [left; right] <;> omega),
                      hdisk₆, hout₅ a (by rcases h7 with h | h <;> [left; right] <;> omega),
                      hdisk_pre a ha]

end Papers.arxiv_2210_13057
