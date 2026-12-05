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
public import Papers.arxiv_2210_13057.ChainBip
public import Papers.arxiv_2210_13057.TriviallyPerfectUCO

import Mathlib.Tactic.Ring

/-!
# Shared External-Memory Certificate-Authentication Primitives (`AuthCore`)

This module provides reusable `O(sort(n + m))`-I/O primitives underlying all four Appendix
YES-certificate authentication propositions of Meyer–Tran–Tsakalidis (`arXiv:2210.13057`,
`main.tex:592-626`):

- `emAuthCertToRank` (`emAuthCertToRank_run`): converts any `n`-element vertex-ordering array
  `[(σ r, ...)]` (such as `ucoCertArray`, `chainCertArray`, or a threshold ordering) into
  `rankArray W σ` in `≤ 8 * sortIO M B n` I/Os.
- `authSubsetStep` (`runTwoStream_authSubset`): two-stream sorted subset checker on strictly
  `(f0, f1)`-increasing streams emitting `[]` in `O(scan)` I/Os.
- `authShiftNNOStep` (`stepBlock_authShiftNNO`): generates the strictly `(f0, f1)`-increasing
  shifted edge stream `{(u + 1, v) | (u + 1 < s ∨ (s ≤ u ∧ u + 1 < lim2)) ∧ H.Adj u v}` verifying
  single or dual nested neighborhood orderings in one `authSubsetStep` pass.
- Split-partition and bipartition counting/checking folds (`authCountKStep`, `authSplitEdgeStep`,
  `authRelabSplitStep`, `authRelabBipStep`) and `card_clique_dirEdges_iff`.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Converting an ordering certificate array into `rankArray W σ` -/

/-- Scan-map step attaching rank `r = 0..n-1` to `(σ r, ...)` producing `(σ r, r, 0, 0)`. -/
@[expose]
def authIndexStep {W : ℕ} [NeZero W] : Fin W → EMElem W → Fin W × Option (EMElem W)
  | idx, e => (finOfNat W (idx.val + 1), some (mkElem W e.f0.val idx.val 0 0))

theorem stepBlock_authIndex {W n : ℕ} [NeZero W] (hnW : n < W) (σ : Fin n ≃ Fin n)
    (g1 g2 g3 : Fin n → ℕ) :
    (stepBlock (authIndexStep (W := W)) ⟨0, NeZero.pos W⟩
      ((List.finRange n).map fun r => mkElem W (σ r).val (g1 r) (g2 r) (g3 r))).2 =
      (List.finRange n).map fun r => mkElem W (σ r).val r.val 0 0 := by
  have hgen : ∀ (xs : List (Fin n)) (r0 : ℕ) (hr : r0 + xs.length ≤ n)
      (hxs : ∀ j (hj : j < xs.length), (xs[j]'hj).val = r0 + j),
      (stepBlock (authIndexStep (W := W)) ⟨r0, by omega⟩
        (xs.map fun r => mkElem W (σ r).val (g1 r) (g2 r) (g3 r))).2 =
        xs.map fun r => mkElem W (σ r).val r.val 0 0 := by
    intro xs
    induction xs with
    | nil => intro _ _ _; simp [stepBlock_nil]
    | cons a tl ih =>
        intro r0 hr hxs
        simp only [List.length_cons] at hr
        have ha : a.val = r0 := by have h0 := hxs 0 (by simp); simpa using h0
        have hf0 : (mkElem W (σ a).val (g1 a) (g2 a) (g3 a)).f0.val = (σ a).val :=
          finOfNat_val (by omega)
        have hfn : finOfNat W (r0 + 1) = ⟨r0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
        rw [List.map_cons, stepBlock_cons]
        simp only [authIndexStep, hf0, hfn]
        rw [ih (r0 + 1) (by omega) (fun j hj => by
          have := hxs (j + 1) (by simp; omega); simp at this; omega), ← ha]
        rfl
  exact hgen (List.finRange n) 0 (by simp) (fun j hj => by simp)

/-- Sorting `[(σ r, r, 0, 0)]` by `leF0` yields the canonical `rankArray W σ`. -/
theorem sort_leF0_to_rankArray {W n : ℕ} [NeZero W] (hnW : n < W) (σ : Fin n ≃ Fin n)
    {ys : List (EMElem W)}
    (hperm : ys.Perm ((List.finRange n).map fun r => mkElem W (σ r).val r.val 0 0))
    (hpw : ys.Pairwise fun a b => leF0 a b = true) :
    ys = rankArray W σ := by
  have h := sort_leF0_finRange_eq σ (fun r => mkElem W (σ r).val r.val 0 0)
    (fun r => finOfNat_val (by omega)) hperm hpw
  simpa only [rankArray_eq_map, Equiv.apply_symm_apply] using h

/-- EM subroutine turning `(certBase, nF, buf1, bufScr, outRankBase)` into `rankArray W σ`. -/
def emAuthCertToRank {W M B : ℕ} [NeZero W] (hF6 : 6 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W) Unit :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W
  let p1 : EMProg W M B In In :=
    EMProg.pure (fun inp : In =>
      (inp, (inp.1, finOfNat W (numBlocks B inp.2.1.val), inp.2.2.1, (⟨0, NeZero.pos W⟩ : Fin W))))
    |>.comp ((emScanMap (by omega : 3 ≤ M / B) (authIndexStep (W := W))).first In)
    |>.comp (EMProg.pure Prod.fst)
  let p2 : EMProg W M B In Unit :=
    EMProg.pure (fun inp : In =>
      (inp.2.2.1, finOfNat W (numBlocks B inp.2.1.val), inp.2.2.2.1, inp.2.2.2.2))
    |>.comp (emSort (leF0 (W := W)))
  p1.comp p2

theorem emAuthCertToRank_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF6 : 6 ≤ M / B)
    {n : ℕ} (hnW : n < W) (σ : Fin n ≃ Fin n) (g1 g2 g3 : Fin n → ℕ)
    {certBase buf1 bufScr outBase : Fin W}
    (hd1C : buf1.val + numBlocks B n ≤ certBase.val ∨ certBase.val + numBlocks B n ≤ buf1.val)
    (hdO1 : outBase.val + numBlocks B n ≤ buf1.val ∨ buf1.val + numBlocks B n ≤ outBase.val)
    (hdS1 : bufScr.val + numBlocks B n ≤ buf1.val ∨ buf1.val + numBlocks B n ≤ bufScr.val)
    (hdOS : outBase.val + numBlocks B n ≤ bufScr.val ∨ bufScr.val + numBlocks B n ≤ outBase.val)
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hcert : DiskSlice cfg.disk B certBase.val
      ((List.finRange n).map fun r => mkElem W (σ r).val (g1 r) (g2 r) (g3 r))) :
    ∃ cfg' io,
      (emAuthCertToRank (W := W) (M := M) (B := B) hF6).Run
        (certBase, ⟨n, hnW⟩, buf1, bufScr, outBase) cfg () cfg' io ∧
      io ≤ 8 * sortIO M B n ∧
      DiskSlice cfg'.disk B outBase.val (rankArray W σ) ∧
      (∀ a,
        (a < buf1.val ∨ buf1.val + numBlocks B n ≤ a) →
        (a < bufScr.val ∨ bufScr.val + numBlocks B n ≤ a) →
        (a < outBase.val ∨ outBase.val + numBlocks B n ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  let inp : Fin W × Fin W × Fin W × Fin W × Fin W := (certBase, ⟨n, hnW⟩, buf1, bufScr, outBase)
  let qN := numBlocks B n
  have hfn_qN : finOfNat W qN = ⟨qN, by have := numBlocks_le_self (B := B) (N := n) hB; omega⟩ :=
    Fin.ext (finOfNat_val (by have := numBlocks_le_self (B := B) (N := n) hB; omega))
  let xs0 := (List.finRange n).map fun r => mkElem W (σ r).val (g1 r) (g2 r) (g3 r)
  have hlen0 : xs0.length = n := by simp [xs0]
  obtain ⟨cfg₁, hrun₁, hds₁, hpres₁⟩ :=
    emScanMap_run hB (by omega : 3 ≤ M / B) (authIndexStep (W := W))
      (inBase := certBase) (outBase := buf1) (xs := xs0)
      (by rw [hlen0]; exact hnW) (by rw [hlen0]; exact hd1C) ⟨0, NeZero.pos W⟩ cfg hwf hcert
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hidx_eq := stepBlock_authIndex (W := W) hnW σ g1 g2 g3
  rw [hidx_eq] at hds₁
  let xs1 := (List.finRange n).map fun r => mkElem W (σ r).val r.val 0 0
  have hlen1 : xs1.length = n := by simp [xs1]
  obtain ⟨ys, cfg₂, io₂, hrun₂, hio₂, hperm₂, hpw₂, hds₂, hpres₂⟩ :=
    emSort_run hB hF6 (leF0 (W := W)) leF0_trans leF0_total
      (inBase := buf1) (scratchBase := bufScr) (outBase := outBase) (xs := xs1)
      (by rw [hlen1]; exact hnW) (by rw [hlen1]; exact hdO1)
      (by rw [hlen1]; exact hdS1) (by rw [hlen1]; exact hdOS) hwf₁ hds₁
  have hys_eq : ys = rankArray W σ := sort_leF0_to_rankArray hnW σ hperm₂ hpw₂
  rw [hys_eq] at hds₂
  have hqN_le : qN ≤ sortIO M B n :=
    (numBlocks_le_scanIO B n).trans
      (by exact scanIO_le_sortIO _ _ _)
  rw [hlen1] at hio₂
  have hp1 : (EMProg.pure (fun inp : Fin W × Fin W × Fin W × Fin W × Fin W =>
      (inp, (inp.1, finOfNat W (numBlocks B inp.2.1.val), inp.2.2.1, (⟨0, NeZero.pos W⟩ : Fin W))))
      |>.comp ((emScanMap (by omega : 3 ≤ M / B) (authIndexStep (W := W))).first _)
      |>.comp (EMProg.pure Prod.fst)).Run inp cfg inp cfg₁ (qN + qN) := by
    have hlen_o : (stepBlock (authIndexStep (W := W)) ⟨0, NeZero.pos W⟩ xs0).2.length = n := by
      dsimp only [xs0]; rw [hidx_eq]; simp
    exact run_pure_first_fst hwf (by
      dsimp only [inp]; rw [hfn_qN]
      simpa only [hlen0, hlen_o] using hrun₁)
  have hp2 : (EMProg.pure (fun inp : Fin W × Fin W × Fin W × Fin W × Fin W =>
      (inp.2.2.1, finOfNat W (numBlocks B inp.2.1.val), inp.2.2.2.1, inp.2.2.2.2))
      |>.comp (emSort (leF0 (W := W)))).Run inp cfg₁ () cfg₂ io₂ := by
    simpa only [Nat.zero_add] using
      EMProg.run_comp (io₁ := 0) (io₂ := io₂) hwf₁ (EMProg.run_pure _ _ cfg₁) (by
        dsimp only [inp]; rw [hfn_qN]; simpa only [hlen1] using hrun₂)
  refine ⟨cfg₂, (qN + qN) + io₂, EMProg.run_comp hwf hp1 hp2, by omega, hds₂,
    fun a ha1 haS haO => ?_⟩
  rw [hpres₂ a (by rw [hlen1]; exact haO) (by rw [hlen1]; exact haS),
      hpres₁ a (by rw [hidx_eq, List.length_map, List.length_finRange]; exact ha1)]

/-! ### Sorted `(f0, f1)`-pair subset check (`authSubsetStep`) -/

/-- Strict lexicographic order on `(f0, f1)` of `EMElem W`. -/
@[expose]
def ltF0F1 {W : ℕ} (a b : EMElem W) : Prop :=
  a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val < b.f1.val)

/-- Two-stream subset check on strictly `ltF0F1`-sorted streams: emits nothing (`[]`), returning
`true` iff every `(a.f0, a.f1)` in the left stream appears in the right stream. -/
@[expose]
def authSubsetStep {W : ℕ} :
    Bool → Option (EMElem W) → Option (EMElem W) → Bool × Bool × Bool × Option (EMElem W)
  | ok, some a, some b =>
      if a.f0.val < b.f0.val ∨ (a.f0.val = b.f0.val ∧ a.f1.val < b.f1.val) then
        (false, true, false, none)
      else if a.f0.val = b.f0.val ∧ a.f1.val = b.f1.val then
        (ok, true, true, none)
      else
        (ok, false, true, none)
  | _, some _, none => (false, true, false, none)
  | ok, none, some _ => (ok, false, true, none)
  | ok, none, none => (ok, false, false, none)

theorem runTwoStream_authSubset_out_nil {W : ℕ} (ok : Bool) (xs ys : List (EMElem W)) :
    (runTwoStream (authSubsetStep (W := W)) ok xs ys).2 = [] := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing ok xs ys with
  | ind d ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => simp [runTwoStream_nil_nil]
          | cons y yt =>
              rw [runTwoStream_nil_cons]
              simp only [authSubsetStep]
              exact ih (0 + yt.length) (by simp at hd; omega) ok [] yt rfl
      | cons x xt =>
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]
              simp only [authSubsetStep]
              exact ih (xt.length + 0) (by simp at hd; omega) false xt [] rfl
          | cons y yt =>
              rw [runTwoStream_cons_cons]
              simp only [authSubsetStep]
              by_cases hlt : x.f0.val < y.f0.val ∨ (x.f0.val = y.f0.val ∧ x.f1.val < y.f1.val)
              · simp only [ite_eq_left_of_eq_true _ _ (eq_true hlt), Bool.true_or, ↓reduceIte,
                  Bool.false_eq_true]
                exact ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega)
                  false xt (y :: yt) rfl
              · by_cases heq : x.f0.val = y.f0.val ∧ x.f1.val = y.f1.val
                · simp only [ite_eq_right_of_eq_false _ _ (eq_false hlt),
                    ite_eq_left_of_eq_true _ _ (eq_true heq), Bool.true_or, ↓reduceIte]
                  exact ih (xt.length + yt.length) (by simp at hd ⊢; omega) ok xt yt rfl
                · simp only [ite_eq_right_of_eq_false _ _ (eq_false hlt),
                    ite_eq_right_of_eq_false _ _ (eq_false heq), Bool.false_or, Bool.not_true,
                    Bool.false_eq_true, ↓reduceIte]
                  exact ih ((x :: xt).length + yt.length) (by simp at hd ⊢; omega)
                    ok (x :: xt) yt rfl

private theorem runTwoStream_authSubset_false {W : ℕ} (xs ys : List (EMElem W)) :
    (runTwoStream (authSubsetStep (W := W)) false xs ys).1 = false := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => rw [runTwoStream_nil_nil]
          | cons y yt =>
              rw [runTwoStream_nil_cons]
              simp only [authSubsetStep]
              exact ih (0 + yt.length) (by simp at hd; omega) [] yt rfl
      | cons x xt =>
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]
              simp only [authSubsetStep]
              exact ih (xt.length + 0) (by simp at hd; omega) xt [] rfl
          | cons y yt =>
              rw [runTwoStream_cons_cons]
              simp only [authSubsetStep]
              by_cases hlt : x.f0.val < y.f0.val ∨ (x.f0.val = y.f0.val ∧ x.f1.val < y.f1.val)
              · simp only [ite_eq_left_of_eq_true _ _ (eq_true hlt), Bool.true_or, ↓reduceIte,
                  Bool.false_eq_true]
                exact ih (xt.length + (y :: yt).length) (by simp at hd ⊢; omega) xt (y :: yt) rfl
              · by_cases heq : x.f0.val = y.f0.val ∧ x.f1.val = y.f1.val
                · simp only [ite_eq_right_of_eq_false _ _ (eq_false hlt),
                    ite_eq_left_of_eq_true _ _ (eq_true heq), Bool.true_or, ↓reduceIte]
                  exact ih (xt.length + yt.length) (by simp at hd ⊢; omega) xt yt rfl
                · simp only [ite_eq_right_of_eq_false _ _ (eq_false hlt),
                    ite_eq_right_of_eq_false _ _ (eq_false heq), Bool.false_or, Bool.not_true,
                    Bool.false_eq_true, ↓reduceIte]
                  exact ih ((x :: xt).length + yt.length) (by simp at hd ⊢; omega) (x :: xt) yt rfl

theorem runTwoStream_authSubset {W : ℕ} {xs ys : List (EMElem W)}
    (hxs : xs.Pairwise ltF0F1) (hys : ys.Pairwise ltF0F1) :
    (runTwoStream (authSubsetStep (W := W)) true xs ys).1 = true ↔
      ∀ x ∈ xs, ∃ y ∈ ys, x.f0 = y.f0 ∧ x.f1 = y.f1 := by
  generalize hd : xs.length + ys.length = d
  induction d using Nat.strongRecOn generalizing xs ys with
  | ind d ih =>
      cases xs with
      | nil =>
          have hnil : ∀ (zs : List (EMElem W)),
              (runTwoStream (authSubsetStep (W := W)) true [] zs).1 = true := by
            intro zs; induction zs with
            | nil => rw [runTwoStream_nil_nil]
            | cons z zt ihz =>
                rw [runTwoStream_nil_cons]
                simp only [authSubsetStep]; exact ihz
          simp [hnil]
      | cons x xt =>
          cases ys with
          | nil =>
              rw [runTwoStream_cons_nil]
              simp only [authSubsetStep, runTwoStream_authSubset_false, Bool.false_eq_true,
                false_iff]
              intro h; obtain ⟨_, hy, _⟩ := h x List.mem_cons_self; simp at hy
          | cons y yt =>
              rw [List.pairwise_cons] at hxs hys
              rw [runTwoStream_cons_cons]
              simp only [authSubsetStep]
              by_cases hlt : x.f0.val < y.f0.val ∨ (x.f0.val = y.f0.val ∧ x.f1.val < y.f1.val)
              · simp only [hlt, ↓reduceIte, Bool.true_or, Bool.false_eq_true,
                  runTwoStream_authSubset_false, false_iff]
                intro hall
                obtain ⟨z, hz, h0, h1⟩ := hall x List.mem_cons_self
                simp only [List.mem_cons] at hz
                rcases hz with rfl | hmem
                · have h0v := congrArg Fin.val h0; have h1v := congrArg Fin.val h1; omega
                · have hlt_yz := hys.1 z hmem
                  dsimp only [ltF0F1] at hlt_yz
                  have h0v := congrArg Fin.val h0; have h1v := congrArg Fin.val h1; omega
              · by_cases heq : x.f0.val = y.f0.val ∧ x.f1.val = y.f1.val
                · simp only [ite_eq_right_of_eq_false _ _ (eq_false hlt),
                    ite_eq_left_of_eq_true _ _ (eq_true heq), Bool.true_or, ↓reduceIte]
                  rw [ih (xt.length + yt.length) (by simp at hd; omega) hxs.2 hys.2 rfl]
                  constructor
                  · intro htail a ha
                    simp only [List.mem_cons] at ha
                    rcases ha with rfl | hmem
                    · exact ⟨y, List.mem_cons_self, Fin.ext heq.1, Fin.ext heq.2⟩
                    · obtain ⟨z, hz, h0, h1⟩ := htail a hmem
                      exact ⟨z, List.mem_cons_of_mem y hz, h0, h1⟩
                  · intro hall a ha
                    obtain ⟨z, hz, h0, h1⟩ := hall a (List.mem_cons_of_mem x ha)
                    simp only [List.mem_cons] at hz
                    rcases hz with rfl | hmem
                    · have hlt_xa := hxs.1 a ha; dsimp only [ltF0F1] at hlt_xa
                      have h0v := congrArg Fin.val h0; have h1v := congrArg Fin.val h1; omega
                    · exact ⟨z, hmem, h0, h1⟩
                · simp only [ite_eq_right_of_eq_false _ _ (eq_false hlt),
                    ite_eq_right_of_eq_false _ _ (eq_false heq), Bool.false_or, Bool.not_true,
                    Bool.false_eq_true, ↓reduceIte]
                  rw [ih ((x :: xt).length + yt.length) (by simp at hd ⊢; omega)
                    (List.pairwise_cons.mpr hxs) hys.2 rfl]
                  constructor
                  · intro htail a ha
                    obtain ⟨z, hz, h0, h1⟩ := htail a ha
                    exact ⟨z, List.mem_cons_of_mem y hz, h0, h1⟩
                  · intro hall a ha
                    obtain ⟨z, hz, h0, h1⟩ := hall a ha
                    simp only [List.mem_cons] at hz
                    rcases hz with rfl | hmem
                    · simp only [List.mem_cons] at ha
                      have h0v := congrArg Fin.val h0; have h1v := congrArg Fin.val h1
                      rcases ha with rfl | hma
                      · omega
                      · have hlt_xa := hxs.1 a hma; dsimp only [ltF0F1] at hlt_xa; omega
                    · exact ⟨z, hmem, h0, h1⟩

/-! ### Shifted NNO edge-stream generator (`authShiftNNOStep`) -/

theorem dirEdgeArray_pairwise_ltF0F1 {W n : ℕ} [NeZero W] (hnW : n < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (dirEdgeArray W H).Pairwise ltF0F1 := by
  rw [dirEdgeArray_eq_finRange, List.pairwise_map]
  refine (List.pairwise_lt_finRange _).imp ?_
  intro i j hij
  have hlex := dirEdgeEquiv_lex_lt H hij
  have hi0 : (mkElem W (dirEdgeEquiv H i).val.1.val (dirEdgeEquiv H i).val.2.val 0 0).f0.val =
      (dirEdgeEquiv H i).val.1.val := finOfNat_val (by omega)
  have hi1 : (mkElem W (dirEdgeEquiv H i).val.1.val (dirEdgeEquiv H i).val.2.val 0 0).f1.val =
      (dirEdgeEquiv H i).val.2.val := finOfNat_val (by omega)
  have hj0 : (mkElem W (dirEdgeEquiv H j).val.1.val (dirEdgeEquiv H j).val.2.val 0 0).f0.val =
      (dirEdgeEquiv H j).val.1.val := finOfNat_val (by omega)
  have hj1 : (mkElem W (dirEdgeEquiv H j).val.1.val (dirEdgeEquiv H j).val.2.val 0 0).f1.val =
      (dirEdgeEquiv H j).val.2.val := finOfNat_val (by omega)
  dsimp only [ltF0F1]; rw [hi0, hi1, hj0, hj1]; exact hlex

/-- Scan-map step shifting `(u, v)` to `(u + 1, v)` when `u + 1 < s ∨ (s ≤ u ∧ u + 1 < lim2)`. -/
@[expose]
def authShiftNNOStep {W : ℕ} [NeZero W] :
    (Fin W × Fin W) → EMElem W → (Fin W × Fin W) × Option (EMElem W)
  | st@(sF, lim2F), e =>
      if e.f0.val + 1 < sF.val ∨ (sF.val ≤ e.f0.val ∧ e.f0.val + 1 < lim2F.val) then
        (st, some (mkElem W (e.f0.val + 1) e.f1.val 0 0))
      else (st, none)

theorem stepBlock_authShiftNNO {W n : ℕ} [NeZero W] (hnW : n + 1 < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {s lim2 : ℕ} (hs : s ≤ n) (hlim2 : lim2 ≤ n) :
    let out := (stepBlock (authShiftNNOStep (W := W)) (⟨s, by omega⟩, ⟨lim2, by omega⟩)
      (dirEdgeArray W H)).2
    out.Pairwise ltF0F1 ∧
    (∀ x, x ∈ out ↔ ∃ u v : Fin n, H.Adj u v ∧
      (u.val + 1 < s ∨ (s ≤ u.val ∧ u.val + 1 < lim2)) ∧
      x = mkElem W (u.val + 1) v.val 0 0) := by
  have hfm : ∀ xs : List (EMElem W),
      (stepBlock (authShiftNNOStep (W := W)) (⟨s, by omega⟩, ⟨lim2, by omega⟩) xs).2 =
        xs.filterMap fun e =>
          if e.f0.val + 1 < s ∨ (s ≤ e.f0.val ∧ e.f0.val + 1 < lim2) then
            some (mkElem W (e.f0.val + 1) e.f1.val 0 0)
          else none := by
    intro xs; induction xs with
    | nil => simp [stepBlock_nil]
    | cons a tl ih =>
        rw [stepBlock_cons]; dsimp only [authShiftNNOStep]
        split_ifs with h <;> simp [ih, h]
  dsimp only; rw [hfm]
  have hmem_iff : ∀ x, x ∈ (dirEdgeArray W H).filterMap (fun e =>
      if e.f0.val + 1 < s ∨ (s ≤ e.f0.val ∧ e.f0.val + 1 < lim2) then
        some (mkElem W (e.f0.val + 1) e.f1.val 0 0)
      else none) ↔
      ∃ u v : Fin n, H.Adj u v ∧
        (u.val + 1 < s ∨ (s ≤ u.val ∧ u.val + 1 < lim2)) ∧
        x = mkElem W (u.val + 1) v.val 0 0 := by
    intro x
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨e, he, hsome⟩
      rw [mem_dirEdgeArray_iff] at he
      obtain ⟨u, v, huv, rfl⟩ := he
      have hf0 : (mkElem W u.val v.val 0 0).f0.val = u.val := finOfNat_val (by omega)
      have hf1 : (mkElem W u.val v.val 0 0).f1.val = v.val := finOfNat_val (by omega)
      simp only [hf0, hf1] at hsome
      split_ifs at hsome with hc
      · injection hsome with hxq; exact ⟨u, v, huv, hc, hxq.symm⟩
    · rintro ⟨u, v, huv, hc, rfl⟩
      refine ⟨mkElem W u.val v.val 0 0, (mem_dirEdgeArray_iff H).mpr ⟨u, v, huv, rfl⟩, ?_⟩
      have hf0 : (mkElem W u.val v.val 0 0).f0.val = u.val := finOfNat_val (by omega)
      have hf1 : (mkElem W u.val v.val 0 0).f1.val = v.val := finOfNat_val (by omega)
      simp only [hf0, hf1, hc, ↓reduceIte]
  refine ⟨?_, hmem_iff⟩
  have hpw_fm : ∀ xs : List (EMElem W), xs.Pairwise ltF0F1 →
      (∀ e ∈ xs, e.f0.val < n ∧ e.f1.val < n) →
      (xs.filterMap fun e =>
        if e.f0.val + 1 < s ∨ (s ≤ e.f0.val ∧ e.f0.val + 1 < lim2) then
          some (mkElem W (e.f0.val + 1) e.f1.val 0 0)
        else none).Pairwise ltF0F1 := by
    intro xs hpw hlt
    induction xs with
    | nil => simp
    | cons a tl ih =>
        rw [List.pairwise_cons] at hpw
        simp only [List.filterMap_cons]
        have ha := hlt a List.mem_cons_self
        have htl_lt : ∀ e ∈ tl, e.f0.val < n ∧ e.f1.val < n :=
          fun e he => hlt e (List.mem_cons_of_mem a he)
        split_ifs with hca
        · rw [List.pairwise_cons]
          refine ⟨fun b hb => ?_, ih hpw.2 htl_lt⟩
          rw [List.mem_filterMap] at hb
          obtain ⟨e, he, hsome⟩ := hb
          split_ifs at hsome with hce
          injection hsome with hbe; subst hbe
          have hlt_ae := hpw.1 e he
          have he_lt := htl_lt e he
          dsimp only [ltF0F1] at hlt_ae ⊢
          simp only [mkElem_eq_mk,
            finOfNat_val (by omega : a.f0.val + 1 < W),
            finOfNat_val (by omega : a.f1.val < W),
            finOfNat_val (by omega : e.f0.val + 1 < W),
            finOfNat_val (by omega : e.f1.val < W)]
          omega
        · exact ih hpw.2 htl_lt
  exact hpw_fm (dirEdgeArray W H) (dirEdgeArray_pairwise_ltF0F1 (by omega) H) (fun e he => by
    rw [mem_dirEdgeArray_iff] at he; obtain ⟨u, v, _, rfl⟩ := he
    exact ⟨by simp only [mkElem_eq_mk,
      finOfNat_val (by omega : u.val < W)]; exact u.isLt,
      by simp only [mkElem_eq_mk,
        finOfNat_val (by omega : v.val < W)]; exact v.isLt⟩)

/-! ### Split-partition and bipartition fold steps & clique-edge cardinality lemma -/

/-- Fold step counting vertices with `f1 = 1` (size `|K|` of the clique side). -/
@[expose]
def authCountKStep {W : ℕ} [NeZero W] : Fin W → EMElem W → Fin W
  | cnt, e => if e.f1.val = 1 then finOfNat W (cnt.val + 1) else cnt

theorem foldl_authCountK {W n : ℕ} [NeZero W] (hnW : n < W) (hW2 : 2 ≤ W)
    (isK : Fin n → Bool) :
    (((List.finRange n).map fun v => mkElem W v.val (if isK v then 1 else 0) 0 0).foldl
      (authCountKStep (W := W)) ⟨0, NeZero.pos W⟩).val =
      (Finset.univ.filter fun v : Fin n => isK v = true).card := by
  have hgen : ∀ (xs : List (Fin n)) (c0 : ℕ) (hc : c0 + xs.length ≤ n),
      ((xs.map fun v => mkElem W v.val (if isK v then 1 else 0) 0 0).foldl
        (authCountKStep (W := W)) ⟨c0, by omega⟩).val =
        c0 + (xs.filter isK).length := by
    intro xs
    induction xs with
    | nil => intro c0 _; simp
    | cons a tl ih =>
        intro c0 hc
        simp only [List.length_cons] at hc
        simp only [List.map_cons, List.foldl_cons, authCountKStep, List.filter_cons]
        have hf1 : (mkElem W a.val (if isK a then 1 else 0) 0 0).f1.val =
            if isK a then 1 else 0 := finOfNat_val (by split_ifs <;> omega)
        rw [hf1]
        cases h : isK a
        · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega]
          exact ih c0 (by omega)
        · have hfn : finOfNat W (c0 + 1) = ⟨c0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
          simp only [↓reduceIte, hfn, List.length_cons]
          rw [ih (c0 + 1) (by omega)]; omega
  have h : (((List.finRange n).map fun v => mkElem W v.val (if isK v then 1 else 0) 0 0).foldl
      (authCountKStep (W := W)) ⟨0, NeZero.pos W⟩).val =
      ((List.finRange n).filter isK).length := by
    simpa only [Nat.zero_add] using hgen (List.finRange n) 0 (by simp)
  rw [h]
  have hcard : (Finset.univ.filter fun v : Fin n => isK v = true) =
      ((List.finRange n).filter isK).toFinset := by
    ext v; simp
  rw [hcard, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

/-- Fold step counting `(badII, cntKK)` over annotated directed edges `[(u, v, isK u, isK v)]`. -/
@[expose]
def authSplitEdgeStep {W : ℕ} [NeZero W] :
    (Fin W × Fin W) → EMElem W → (Fin W × Fin W)
  | (badII, cntKK), e =>
      (if e.f2.val = 0 ∧ e.f3.val = 0 then finOfNat W (badII.val + 1) else badII,
       if e.f2.val = 1 ∧ e.f3.val = 1 then finOfNat W (cntKK.val + 1) else cntKK)

theorem foldl_authSplitEdge {W : ℕ} [NeZero W] (xs : List (EMElem W)) (hxsW : xs.length < W) :
    let z : Fin W := ⟨0, NeZero.pos W⟩
    let res := xs.foldl (authSplitEdgeStep (W := W)) (z, z)
    res.1.val = (xs.filter fun e => decide (e.f2.val = 0 ∧ e.f3.val = 0)).length ∧
    res.2.val = (xs.filter fun e => decide (e.f2.val = 1 ∧ e.f3.val = 1)).length := by
  have hgen : ∀ (ys : List (EMElem W)) (b0 c0 : ℕ) (hb : b0 + ys.length < W)
      (hc : c0 + ys.length < W),
      let res := ys.foldl (authSplitEdgeStep (W := W)) (⟨b0, by omega⟩, ⟨c0, by omega⟩)
      res.1.val = b0 + (ys.filter fun e => decide (e.f2.val = 0 ∧ e.f3.val = 0)).length ∧
      res.2.val = c0 + (ys.filter fun e => decide (e.f2.val = 1 ∧ e.f3.val = 1)).length := by
    intro ys
    induction ys with
    | nil => intro b0 c0 _ _; simp
    | cons e tl ih =>
        intro b0 c0 hb hc
        simp only [List.length_cons] at hb hc
        dsimp only
        simp only [List.foldl_cons, authSplitEdgeStep, List.filter_cons]
        by_cases h0 : e.f2.val = 0 ∧ e.f3.val = 0
        · have hnot1 : ¬ (e.f2.val = 1 ∧ e.f3.val = 1) := by omega
          have hfn : finOfNat W (b0 + 1) = ⟨b0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
          simp only [ite_eq_left_of_eq_true _ _ (eq_true h0),
            ite_eq_right_of_eq_false _ _ (eq_false hnot1),
            decide_eq_true h0, decide_eq_false hnot1, ite_true, hfn, List.length_cons]
          obtain ⟨h1, h2⟩ := ih (b0 + 1) c0 (by omega) (by omega)
          exact ⟨by omega, h2⟩
        · by_cases h1 : e.f2.val = 1 ∧ e.f3.val = 1
          · have hfn : finOfNat W (c0 + 1) = ⟨c0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
            simp only [ite_eq_right_of_eq_false _ _ (eq_false h0),
              ite_eq_left_of_eq_true _ _ (eq_true h1),
              decide_eq_false h0, decide_eq_true h1, ite_true, hfn, List.length_cons]
            obtain ⟨ha, hb'⟩ := ih b0 (c0 + 1) (by omega) (by omega)
            exact ⟨ha, by omega⟩
          · simp only [ite_eq_right_of_eq_false _ _ (eq_false h0),
              ite_eq_right_of_eq_false _ _ (eq_false h1),
              decide_eq_false h0, decide_eq_false h1]
            exact ih b0 c0 (by omega) (by omega)
  simpa using hgen xs 0 0 (by omega) (by omega)

/-- Fold step counting `(badII, cntKK)` directly on `dirEdgeArray W H` with `I = {u < k}`,
`K = {k ≤ u}` (`kF` stored in accumulator). -/
@[expose]
def authRelabSplitStep {W : ℕ} [NeZero W] :
    (Fin W × Fin W × Fin W) → EMElem W → (Fin W × Fin W × Fin W)
  | (kF, badII, cntKK), e =>
      (kF,
       if e.f0.val < kF.val ∧ e.f1.val < kF.val then finOfNat W (badII.val + 1) else badII,
       if kF.val ≤ e.f0.val ∧ kF.val ≤ e.f1.val then finOfNat W (cntKK.val + 1) else cntKK)

theorem foldl_authRelabSplit {W : ℕ} [NeZero W] (kF : Fin W) (xs : List (EMElem W))
    (hxsW : xs.length < W) :
    let z : Fin W := ⟨0, NeZero.pos W⟩
    let res := xs.foldl (authRelabSplitStep (W := W)) (kF, z, z)
    res.2.1.val = (xs.filter fun e => decide (e.f0.val < kF.val ∧ e.f1.val < kF.val)).length ∧
    res.2.2.val = (xs.filter fun e => decide (kF.val ≤ e.f0.val ∧ kF.val ≤ e.f1.val)).length := by
  have hgen : ∀ (ys : List (EMElem W)) (b0 c0 : ℕ) (hb : b0 + ys.length < W)
      (hc : c0 + ys.length < W),
      let res := ys.foldl (authRelabSplitStep (W := W)) (kF, ⟨b0, by omega⟩, ⟨c0, by omega⟩)
      res.2.1.val = b0 +
        (ys.filter fun e => decide (e.f0.val < kF.val ∧ e.f1.val < kF.val)).length ∧
      res.2.2.val = c0 +
        (ys.filter fun e => decide (kF.val ≤ e.f0.val ∧ kF.val ≤ e.f1.val)).length := by
    intro ys
    induction ys with
    | nil => intro b0 c0 _ _; simp
    | cons e tl ih =>
        intro b0 c0 hb hc
        simp only [List.length_cons] at hb hc
        dsimp only
        simp only [List.foldl_cons, authRelabSplitStep, List.filter_cons]
        by_cases h0 : e.f0.val < kF.val ∧ e.f1.val < kF.val
        · have hnot1 : ¬ (kF.val ≤ e.f0.val ∧ kF.val ≤ e.f1.val) := by omega
          have hfn : finOfNat W (b0 + 1) = ⟨b0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
          simp only [ite_eq_left_of_eq_true _ _ (eq_true h0),
            ite_eq_right_of_eq_false _ _ (eq_false hnot1),
            decide_eq_true h0, decide_eq_false hnot1, ite_true, hfn, List.length_cons]
          obtain ⟨h1, h2⟩ := ih (b0 + 1) c0 (by omega) (by omega)
          exact ⟨by omega, h2⟩
        · by_cases h1 : kF.val ≤ e.f0.val ∧ kF.val ≤ e.f1.val
          · have hfn : finOfNat W (c0 + 1) = ⟨c0 + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
            simp only [ite_eq_right_of_eq_false _ _ (eq_false h0),
              ite_eq_left_of_eq_true _ _ (eq_true h1),
              decide_eq_false h0, decide_eq_true h1, ite_true, hfn, List.length_cons]
            obtain ⟨ha, hb'⟩ := ih b0 (c0 + 1) (by omega) (by omega)
            exact ⟨ha, by omega⟩
          · simp only [ite_eq_right_of_eq_false _ _ (eq_false h0),
              ite_eq_right_of_eq_false _ _ (eq_false h1),
              decide_eq_false h0, decide_eq_false h1]
            exact ih b0 c0 (by omega) (by omega)
  simpa using hgen xs 0 0 (by omega) (by omega)

/-- Fold step checking bipartition `(W = {u < s}, U = {s ≤ u})` directly on `dirEdgeArray W H`. -/
@[expose]
def authRelabBipStep {W : ℕ} : (Fin W × Bool) → EMElem W → (Fin W × Bool)
  | (sF, ok), e =>
      (sF, ok && decide ((e.f0.val < sF.val ∧ sF.val ≤ e.f1.val) ∨
        (sF.val ≤ e.f0.val ∧ e.f1.val < sF.val)))

theorem foldl_authRelabBip {W : ℕ} (sF : Fin W) (xs : List (EMElem W)) :
    (xs.foldl (authRelabBipStep (W := W)) (sF, true)).2 = true ↔
      ∀ e ∈ xs, (e.f0.val < sF.val ∧ sF.val ≤ e.f1.val) ∨
        (sF.val ≤ e.f0.val ∧ e.f1.val < sF.val) := by
  have hgen : ∀ (ys : List (EMElem W)) (ok : Bool),
      (ys.foldl (authRelabBipStep (W := W)) (sF, ok)).2 = true ↔
        ok = true ∧ ∀ e ∈ ys, (e.f0.val < sF.val ∧ sF.val ≤ e.f1.val) ∨
          (sF.val ≤ e.f0.val ∧ e.f1.val < sF.val) := by
    intro ys
    induction ys with
    | nil => intro ok; simp
    | cons e tl ih =>
        intro ok
        simp only [List.foldl_cons, authRelabBipStep, ih, Bool.and_eq_true, decide_eq_true_eq,
          List.mem_cons, forall_eq_or_imp]
        tauto
  simpa using hgen xs true

/-- Clique characterization via directed-edge count: the number of directed edges of `G` with both
endpoints in `K` equals `|K| * (|K| - 1)` iff `K` is a clique in `G`. -/
theorem card_clique_dirEdges_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (isK : Fin n → Bool) :
    let Kf : Finset (Fin n) := Finset.univ.filter fun v => isK v = true
    ((List.finRange (2 * G.edgeFinset.card)).filter fun i =>
      isK (dirEdgeEquiv G i).val.1 && isK (dirEdgeEquiv G i).val.2).length =
      Kf.card * (Kf.card - 1) ↔
    G.IsClique {v : Fin n | isK v = true} := by
  let Kf : Finset (Fin n) := Finset.univ.filter fun v => isK v = true
  let E_KK : Finset (Fin n × Fin n) := Kf.offDiag.filter fun p => G.Adj p.1 p.2
  have hlen_eq : ((List.finRange (2 * G.edgeFinset.card)).filter fun i =>
      isK (dirEdgeEquiv G i).val.1 && isK (dirEdgeEquiv G i).val.2).length = E_KK.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    refine Finset.card_bij (fun i _ => (dirEdgeEquiv G i).val) ?_ ?_ ?_
    · intro i hi
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true] at hi
      simp only [E_KK, Finset.mem_filter, Finset.mem_offDiag, Kf, Finset.mem_univ, true_and]
      exact ⟨⟨hi.1, hi.2, G.ne_of_adj (dirEdgeEquiv G i).2⟩, (dirEdgeEquiv G i).2⟩
    · intro i _ j _ h; exact (dirEdgeEquiv G).injective (Subtype.ext h)
    · intro p hp
      simp only [E_KK, Finset.mem_filter, Finset.mem_offDiag, Kf, Finset.mem_univ, true_and] at hp
      refine ⟨(dirEdgeEquiv G).symm ⟨p, hp.2⟩, ?_, by simp⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        Equiv.apply_symm_apply]
      exact ⟨hp.1.1, hp.1.2.1⟩
  have hoff_card : Kf.offDiag.card = Kf.card * (Kf.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : Kf.card with
    | zero => simp
    | succ m => simp [Nat.mul_succ, Nat.succ_mul]
  dsimp only
  rw [hlen_eq, ← hoff_card]
  constructor
  · intro heq u hu v hv hne
    have hsub : E_KK ⊆ Kf.offDiag := Finset.filter_subset _ _
    have heq_set : E_KK = Kf.offDiag := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
    have hmem : (u, v) ∈ E_KK := by
      rw [heq_set]
      simp only [Finset.mem_offDiag, Kf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu, hv, hne⟩
    exact (Finset.mem_filter.mp hmem).2
  · intro hcl
    have heq_set : E_KK = Kf.offDiag := by
      ext ⟨u, v⟩
      simp only [E_KK, Finset.mem_filter, Finset.mem_offDiag, Kf, Finset.mem_univ, true_and,
        and_iff_left_iff_imp]
      rintro ⟨hu, hv, hne⟩; exact hcl hu hv hne
    rw [heq_set]

end Papers.arxiv_2210_13057
