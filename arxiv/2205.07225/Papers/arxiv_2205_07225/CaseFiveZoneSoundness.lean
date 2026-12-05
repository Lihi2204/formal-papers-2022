module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Wang, "On an existence problem of
   periodic points in intervals whose images cover themselves", arXiv:2205.07225v1,
   https://arxiv.org/abs/2205.07225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07225.CaseFiveBfsSoundness
public import Papers.arxiv_2205_07225.CaseFiveSearchSoundness

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# Permutation Leaf, Backtracking DFS, and Zone-Layout Soundness

This module proves soundness of the outer combinatorial verification layers of `CaseFiveChecker` for
minimal ordered interval covering families (`arXiv:2205.07225v1`, Section 1, Theorem 1.3 &
Section 2, Remark 2.9), formalized under standard Lean axioms:

1. **Single-permutation leaf soundness**: `checkOneLeaf_sound` combines BFS minimality pruning,
   whole-interval overlap wins, whole-interval cycles, initial `VfItem` generation, and
   `solveNode_sound`.
2. **Permutation backtracking soundness**: `dfsPerms_sound` proves soundness across all
   permutations of `Fin k`, justifying direct period-1 pruning in `tryPermQs`.
3. **Zone-layout soundness**: `checkZoneLayout_sound` proves that whenever `checkZoneLayout`
   returns `true` on a boundary-zone sequence `zones` admitting a strictly monotone coordinate
   realization `ptReal`, the minimal ordered covering admits a periodic point of period at most $k$.

## Main declarations

- `Papers.arxiv_2205_07225.checkOneLeaf_sound`: single-permutation leaf soundness.
- `Papers.arxiv_2205_07225.dfsPerms_sound`: backtracking permutation search soundness.
- `Papers.arxiv_2205_07225.checkZoneLayout_sound`: zone-layout soundness theorem.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  - Section 1, Theorem 1.3 & Section 2, Remark 2.5, Remark 2.9: soundness of direct period-1
    pruning, leaf verification, and zone-layout verification.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07225

/-! ### 1. Local equation lemmas -/

private lemma gridStride_eq : gridStride = 4 := rfl

private lemma aRaw_succ (zones : List ℕ) (m : ℕ) :
    aRaw zones (m + 1) = aRaw zones m + 2 + countEq (2 * m) zones :=
  rfl

private lemma bRaw_eq (zones : List ℕ) (m : ℕ) :
    bRaw zones m = aRaw zones m + 1 + countEq (2 * m) zones :=
  rfl

private lemma mapGrid_nil (f : ℕ → ℕ) : mapGrid f [] = [] := rfl

private lemma mapGrid_cons (f : ℕ → ℕ) (m : ℕ) (ms : List ℕ) :
    mapGrid f (m :: ms) = (gridStride * f m) :: mapGrid f ms :=
  rfl

private lemma mapNatFn_cons (f : ℕ → ℕ) (x : ℕ) (xs : List ℕ) :
    mapNatFn f (x :: xs) = f x :: mapNatFn f xs :=
  rfl

private lemma addSplitPtsDesc_zero (base cm dm : ℕ) (rest : List VfItem) :
    addSplitPtsDesc base cm dm rest 0 = rest :=
  rfl

private lemma addSplitPtsDesc_succ (base cm dm : ℕ) (rest : List VfItem) (t : ℕ) :
    addSplitPtsDesc base cm dm rest (t + 1) =
      ⟨gridStride * (base + 1 + t), cm, dm, false⟩ :: addSplitPtsDesc base cm dm rest t :=
  rfl

private lemma addSplitPtsAsc_zero (base cm dm total : ℕ) (rest : List VfItem) :
    addSplitPtsAsc base cm dm total rest 0 = rest :=
  rfl

private lemma addSplitPtsAsc_succ (base cm dm total : ℕ) (rest : List VfItem) (t : ℕ) :
    addSplitPtsAsc base cm dm total rest (t + 1) =
      ⟨gridStride * (base + total - t), cm, dm, false⟩ ::
        addSplitPtsAsc base cm dm total rest t :=
  rfl

private lemma buildInitVfDesc_zero (aRaws splitCnts cIdx dIdx pi : List ℕ) :
    buildInitVfDesc aRaws splitCnts cIdx dIdx pi 0 = [] :=
  rfl

private lemma buildInitVfDesc_succ (aRaws splitCnts cIdx dIdx pi : List ℕ) (m : ℕ) :
    buildInitVfDesc aRaws splitCnts cIdx dIdx pi (m + 1) =
      let rest := buildInitVfDesc aRaws splitCnts cIdx dIdx pi m
      let cnt := nthZero splitCnts m
      let pim := nthZero pi m
      addSplitPtsDesc (nthZero aRaws m) (nthZero cIdx pim) (nthZero dIdx pim) rest cnt :=
  rfl

private lemma buildInitVfAscLoop_zero (aRaws splitCnts cIdx dIdx pi : List ℕ) (k : ℕ) :
    buildInitVfAscLoop aRaws splitCnts cIdx dIdx pi k 0 = [] :=
  rfl

private lemma buildInitVfAscLoop_succ (aRaws splitCnts cIdx dIdx pi : List ℕ) (k r : ℕ) :
    buildInitVfAscLoop aRaws splitCnts cIdx dIdx pi k (r + 1) =
      let m := k - 1 - r
      let rest := buildInitVfAscLoop aRaws splitCnts cIdx dIdx pi k r
      let cnt := nthZero splitCnts m
      let pim := nthZero pi m
      addSplitPtsAsc (nthZero aRaws m) (nthZero cIdx pim) (nthZero dIdx pim) cnt rest cnt :=
  rfl

private lemma buildWholeRulesFast_nil_left (cIdx dIdx bs qs : List ℕ) :
    buildWholeRulesFast cIdx dIdx [] bs qs = [] := by
  cases bs <;> cases qs <;> rfl

private lemma buildWholeRulesFast_cons (cIdx dIdx : List ℕ) (a : ℕ) (as_ : List ℕ)
    (b : ℕ) (bs : List ℕ) (q : ℕ) (qs : List ℕ) :
    buildWholeRulesFast cIdx dIdx (a :: as_) (b :: bs) (q :: qs) =
      ⟨a, b, nthZero cIdx q, nthZero dIdx q⟩ :: buildWholeRulesFast cIdx dIdx as_ bs qs :=
  rfl

private lemma checkOneLeaf_eq (k kSub1 kSub2 : ℕ) (usePair2 revVf : Bool)
    (ks aRaws splitCnts aIdx bIdx cIdx dIdx : List ℕ)
    (qOverlaps : List (List ℕ)) (baseActive splitOri unsplitOri pi : List ℕ) :
    checkOneLeaf k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts aIdx bIdx cIdx dIdx
        qOverlaps baseActive splitOri unsplitOri pi =
      (let invPi := buildInvPi pi ks
      let adj := mapOverlaps invPi qOverlaps
      match hasProperClosedStart k adj k with
      | true => true
      | false =>
        let wholes := buildWholeRulesFast cIdx dIdx aIdx bIdx pi
        match hasWholeOverlapWin wholes wholes with
        | true => true
        | false =>
          match checkWholeLoop kSub2 usePair2 wholes [] [] wholes [] with
          | true => true
          | false =>
            let initVf :=
              match revVf with
              | true => buildInitVfAscLoop aRaws splitCnts cIdx dIdx pi k k
              | false => buildInitVfDesc aRaws splitCnts cIdx dIdx pi k
            let initProps := minimalProperSubs [] initVf aIdx bIdx
            solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholes 20 splitOri unsplitOri
              [] initVf baseActive initProps) :=
  rfl

private lemma appendRevAcc_nil (acc : List ℕ) : appendRevAcc [] acc = acc := rfl

private lemma appendRevAcc_cons (x : ℕ) (xs acc : List ℕ) :
    appendRevAcc (x :: xs) acc = appendRevAcc xs (x :: acc) :=
  rfl

private lemma eraseOneNat_nil (x : ℕ) : eraseOneNat x [] = [] := rfl

private lemma eraseOneNat_cons (x y : ℕ) (ys : List ℕ) :
    eraseOneNat x (y :: ys) =
      (match Nat.beq x y with | true => ys | false => y :: eraseOneNat x ys) :=
  rfl

private lemma tryPermQs_cons (cIdx dIdx : List ℕ) (nextStep : List ℕ → List ℕ → Bool)
    (revPi remQ : List ℕ) (am bm q : ℕ) (qs : List ℕ) :
    tryPermQs cIdx dIdx nextStep revPi remQ am bm (q :: qs) =
      (let cq := nthZero cIdx q
      let dq := nthZero dIdx q
      match (Nat.ble cq am && Nat.ble bm dq) || (Nat.ble am cq && Nat.ble dq bm) with
      | true => tryPermQs cIdx dIdx nextStep revPi remQ am bm qs
      | false =>
        match nextStep (q :: revPi) (eraseOneNat q remQ) with
        | true => tryPermQs cIdx dIdx nextStep revPi remQ am bm qs
        | false => false) :=
  rfl

private lemma dfsPerms_nil_left (k kSub1 kSub2 : ℕ) (usePair2 revVf : Bool)
    (ks aRaws splitCnts aIdx bIdx cIdx dIdx : List ℕ)
    (qOverlaps : List (List ℕ)) (baseActive splitOri unsplitOri revPi remQ bs : List ℕ) :
    dfsPerms k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts aIdx bIdx cIdx dIdx
        qOverlaps baseActive splitOri unsplitOri revPi remQ [] bs =
      checkOneLeaf k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts aIdx bIdx cIdx dIdx
        qOverlaps baseActive splitOri unsplitOri (appendRevAcc revPi []) :=
  rfl

private lemma dfsPerms_cons (k kSub1 kSub2 : ℕ) (usePair2 revVf : Bool)
    (ks aRaws splitCnts aIdx bIdx cIdx dIdx : List ℕ)
    (qOverlaps : List (List ℕ)) (baseActive splitOri unsplitOri revPi remQ : List ℕ)
    (am : ℕ) (as_ : List ℕ) (bm : ℕ) (bs : List ℕ) :
    dfsPerms k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts aIdx bIdx cIdx dIdx
        qOverlaps baseActive splitOri unsplitOri revPi remQ (am :: as_) (bm :: bs) =
      tryPermQs cIdx dIdx
        (fun rP rQ ↦ dfsPerms k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts aIdx bIdx cIdx dIdx
          qOverlaps baseActive splitOri unsplitOri rP rQ as_ bs)
        revPi remQ am bm remQ :=
  rfl

private lemma checkZoneLayout_eq (k : ℕ) (usePair2 : Bool) (zones : List ℕ) :
    checkZoneLayout k usePair2 zones =
      withNat (k - 1) fun kSub1 ↦
        withNat (k - 2) fun kSub2 ↦
          let revVf := Nat.ble 16 (sumNatList zones)
          withNatList (rangeFrom 0 k) fun ks ↦
            withNatList (mapNatFn (aRaw zones) ks) fun aRaws ↦
              withNatList (mapNatFn (bRaw zones) ks) fun bRaws ↦
                withNatList (mapNatFn (cRawOf zones) ks) fun cRaws ↦
                  withNatList (mapNatFn (dRawOf k zones) ks) fun dRaws ↦
                    withNatList (mapNatFn (fun j ↦ countEq (2 * j) zones) ks) fun splitCnts ↦
                      withNatList (mapGrid id aRaws) fun aIdx ↦
                        withNatList (mapGrid id bRaws) fun bIdx ↦
                          withNatList (mapGrid id cRaws) fun cIdx ↦
                            withNatList (mapGrid id dRaws) fun dIdx ↦
                              withNatList (mapGrid id (rangeFrom 0 (aRaw zones k)))
                                  fun baseActive ↦
                                let qOverlaps := buildQOverlaps cRaws dRaws aRaws bRaws
                                match splitOriLists splitCnts k with
                                | (splitOri, unsplitOri) =>
                                  dfsPerms k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts
                                    aIdx bIdx cIdx dIdx qOverlaps baseActive splitOri unsplitOri
                                    [] ks aIdx bIdx :=
  rfl

private lemma natBeq_false_iff {x y : ℕ} : Nat.beq x y = false ↔ x ≠ y := by
  constructor
  · exact Nat.ne_of_beq_eq_false
  · intro h; by_contra htrue
    exact h (Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false htrue))

/-! ### 2. Single-leaf soundness -/

private lemma exists_fixedPt_of_image_subset_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : Continuous f) (hsub : f '' Set.Icc a b ⊆ Set.Icc a b) :
    ∃ x₀ ∈ Set.Icc a b, f x₀ = x₀ := by
  have hfa : a ≤ f a := (hsub (Set.mem_image_of_mem f (Set.left_mem_Icc.mpr hab))).1
  have hfb : f b ≤ b := (hsub (Set.mem_image_of_mem f (Set.right_mem_Icc.mpr hab))).2
  exact exists_mem_Icc_isFixedPt hf.continuousOn hab hfa hfb

private lemma buildWholeRulesFast_spec {k : ℕ} {a b c d : Fin k → ℝ}
    {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hmin : IsMinimalOrderedCovering a b c d π ori f)
    {aIdx bIdx cIdx dIdx pi : List ℕ} {coord : ℕ → ℝ} {active : List ℕ}
    (hmono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y)
    (ha_len : aIdx.length = k) (hb_len : bIdx.length = k) (hpi_len : pi.length = k)
    (ha_mem : ∀ m : Fin k, nthZero aIdx m.1 ∈ active)
    (hb_mem : ∀ m : Fin k, nthZero bIdx m.1 ∈ active)
    (hc_mem : ∀ q : Fin k, nthZero cIdx q.1 ∈ active)
    (hd_mem : ∀ q : Fin k, nthZero dIdx q.1 ∈ active)
    (ha_c : ∀ m : Fin k, coord (nthZero aIdx m.1) = a m)
    (hb_c : ∀ m : Fin k, coord (nthZero bIdx m.1) = b m)
    (hc_c : ∀ q : Fin k, coord (nthZero cIdx q.1) = c q)
    (hd_c : ∀ q : Fin k, coord (nthZero dIdx q.1) = d q)
    (hpi_val : ∀ m : Fin k, nthZero pi m.1 = (π m).1) :
    (∀ r ∈ buildWholeRulesFast cIdx dIdx aIdx bIdx pi,
      r.a ∈ active ∧ r.b ∈ active ∧ r.c ∈ active ∧ r.d ∈ active ∧
        r.a < r.b ∧ r.c < r.d ∧
        (∃ m : Fin k, a m ≤ coord r.a ∧ coord r.b ≤ b m) ∧
        f '' Set.Icc (coord r.a) (coord r.b) = Set.Icc (coord r.c) (coord r.d)) ∧
    (∀ r ∈ buildWholeRulesFast cIdx dIdx aIdx bIdx pi,
      (f (coord r.a) = coord r.c ∧ f (coord r.b) = coord r.d) ∨
        (f (coord r.a) = coord r.d ∧ f (coord r.b) = coord r.c)) := by
  have hfields := isMinimalOrderedCovering_iff.mp hmin
  have hgen : ∀ (offset : ℕ) (as_ bs qs : List ℕ),
      offset + as_.length = k → as_.length = bs.length → as_.length = qs.length →
      (∀ j (_hj : j < as_.length),
        nthZero as_ j = nthZero aIdx (offset + j) ∧
        nthZero bs j = nthZero bIdx (offset + j) ∧
        nthZero qs j = nthZero pi (offset + j)) →
      ∀ r ∈ buildWholeRulesFast cIdx dIdx as_ bs qs,
        ∃ m : Fin k, r = ⟨nthZero aIdx m.1, nthZero bIdx m.1,
          nthZero cIdx (nthZero pi m.1), nthZero dIdx (nthZero pi m.1)⟩ := fun offset as_ ↦ by
    induction as_ generalizing offset with
    | nil =>
      intro bs qs _ hbs hqs _ r hr
      rw [buildWholeRulesFast_nil_left] at hr; exact False.elim (List.not_mem_nil hr)
    | cons a0 as' ih =>
      intro bs qs hlen hbs hqs hj r hr
      cases bs with
      | nil => simp at hbs
      | cons b0 bs' =>
        cases qs with
        | nil => simp at hqs
        | cons q0 qs' =>
          rw [buildWholeRulesFast_cons] at hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · obtain ⟨hja, hjb, hjq⟩ := hj 0 (Nat.zero_lt_succ as'.length)
            rw [nthZero_cons_zero, Nat.add_zero] at hja hjb hjq
            refine ⟨⟨offset, by simp only [List.length_cons] at hlen; omega⟩, ?_⟩
            rw [hja, hjb, hjq]
          · refine ih (offset + 1) bs' qs' (by simp only [List.length_cons] at hlen; omega)
              (by simpa using hbs) (by simpa using hqs) (fun j hjl ↦ ?_) r hr'
            have hjj := hj (j + 1) (Nat.succ_lt_succ hjl)
            simpa only [nthZero_cons_succ, add_assoc, add_comm 1 j] using hjj
  have hmem := hgen 0 aIdx bIdx pi (by omega) (ha_len.trans hb_len.symm)
    (ha_len.trans hpi_len.symm) (fun j _ ↦ by simp)
  constructor
  · intro r hr
    obtain ⟨m, rfl⟩ := hmem r hr
    have hpim : nthZero pi m.1 = (π m).1 := hpi_val m
    have hc_m : nthZero cIdx (nthZero pi m.1) ∈ active := hpim ▸ hc_mem (π m)
    have hd_m : nthZero dIdx (nthZero pi m.1) ∈ active := hpim ▸ hd_mem (π m)
    have hc_cm : coord (nthZero cIdx (nthZero pi m.1)) = c (π m) := hpim ▸ hc_c (π m)
    have hd_dm : coord (nthZero dIdx (nthZero pi m.1)) = d (π m) := hpim ▸ hd_c (π m)
    have hab_idx : nthZero aIdx m.1 < nthZero bIdx m.1 := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hca := congrArg coord heq
        rw [hb_c m, ha_c m] at hca; exact (hfields.2.1 m).ne' hca
      · have hlt' := hmono _ (hb_mem m) _ (ha_mem m) hlt
        rw [hb_c m, ha_c m] at hlt'; exact (hfields.2.1 m).not_gt hlt'
    have hcd_idx : nthZero cIdx (nthZero pi m.1) < nthZero dIdx (nthZero pi m.1) := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hca := congrArg coord heq
        rw [hd_dm, hc_cm] at hca; exact (hfields.2.2.2.2.1 (π m)).ne' hca
      · have hlt' := hmono _ hd_m _ hc_m hlt
        rw [hd_dm, hc_cm] at hlt'; exact (hfields.2.2.2.2.1 (π m)).not_gt hlt'
    refine ⟨ha_mem m, hb_mem m, hc_m, hd_m, hab_idx, hcd_idx, ⟨m, ?_, ?_⟩, ?_⟩
    · rw [ha_c m]
    · rw [hb_c m]
    · rw [ha_c m, hb_c m, hc_cm, hd_dm]; exact (hfields.2.2.2.2.2.2.2.2 m).1
  · intro r hr
    obtain ⟨m, rfl⟩ := hmem r hr
    have hpim : nthZero pi m.1 = (π m).1 := hpi_val m
    have hc_cm : coord (nthZero cIdx (nthZero pi m.1)) = c (π m) := hpim ▸ hc_c (π m)
    have hd_dm : coord (nthZero dIdx (nthZero pi m.1)) = d (π m) := hpim ▸ hd_c (π m)
    rw [ha_c m, hb_c m, hc_cm, hd_dm]
    have hend := (hfields.2.2.2.2.2.2.2.2 m).2
    cases hori : ori m
    · simp only [hori, Bool.false_eq_true, ↓reduceIte] at hend; exact Or.inr hend
    · simp only [hori, ↓reduceIte] at hend; exact Or.inl hend

private lemma initVf_item_sound {k : ℕ} {a b c d : Fin k → ℝ}
    {π : Equiv.Perm (Fin k)} {f : ℝ → ℝ}
    {aRaws splitCnts aIdx bIdx cIdx dIdx pi : List ℕ} {coord : ℕ → ℝ} {active : List ℕ}
    (hmono : ∀ x ∈ active, ∀ y ∈ active, x < y → coord x < coord y)
    (ha_mem : ∀ m : Fin k, nthZero aIdx m.1 ∈ active)
    (hb_mem : ∀ m : Fin k, nthZero bIdx m.1 ∈ active)
    (hc_mem : ∀ q : Fin k, nthZero cIdx q.1 ∈ active)
    (hd_mem : ∀ q : Fin k, nthZero dIdx q.1 ∈ active)
    (ha_c : ∀ m : Fin k, coord (nthZero aIdx m.1) = a m)
    (hb_c : ∀ m : Fin k, coord (nthZero bIdx m.1) = b m)
    (hc_c : ∀ q : Fin k, coord (nthZero cIdx q.1) = c q)
    (hd_c : ∀ q : Fin k, coord (nthZero dIdx q.1) = d q)
    (hpi_val : ∀ m : Fin k, nthZero pi m.1 = (π m).1)
    (hc_lt : ∀ q : Fin k, c q < d q)
    (hreal_im : ∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c (π m)) (d (π m)))
    (ha_raw : ∀ m : Fin k, nthZero aIdx m.1 = gridStride * nthZero aRaws m.1)
    (hb_raw : ∀ m : Fin k,
      nthZero bIdx m.1 = gridStride * (nthZero aRaws m.1 + 1 + nthZero splitCnts m.1))
    (hsplit_act : ∀ idx,
      (∃ m : Fin k, nthZero aRaws m.1 < idx ∧ idx < nthZero aRaws m.1 + 1 + nthZero splitCnts m.1) →
      gridStride * idx ∈ active)
    {idx : ℕ} {m : Fin k}
    (hidx_lo : nthZero aRaws m.1 < idx)
    (hidx_hi : idx < nthZero aRaws m.1 + 1 + nthZero splitCnts m.1) :
    let it : VfItem := ⟨gridStride * idx,
      nthZero cIdx (nthZero pi m.1), nthZero dIdx (nthZero pi m.1), false⟩
    it.p ∈ active ∧ it.lo ∈ active ∧ it.hi ∈ active ∧ it.lo ≤ it.hi ∧
      coord it.lo ≤ f (coord it.p) ∧ f (coord it.p) ≤ coord it.hi := by
  have hp_act : gridStride * idx ∈ active := hsplit_act idx ⟨m, hidx_lo, hidx_hi⟩
  have hpim : nthZero pi m.1 = (π m).1 := hpi_val m
  have hlo_act : nthZero cIdx (nthZero pi m.1) ∈ active := hpim ▸ hc_mem (π m)
  have hhi_act : nthZero dIdx (nthZero pi m.1) ∈ active := hpim ▸ hd_mem (π m)
  have hlo_c : coord (nthZero cIdx (nthZero pi m.1)) = c (π m) := hpim ▸ hc_c (π m)
  have hhi_c : coord (nthZero dIdx (nthZero pi m.1)) = d (π m) := hpim ▸ hd_c (π m)
  have hlo_hi : nthZero cIdx (nthZero pi m.1) ≤ nthZero dIdx (nthZero pi m.1) := by
    by_contra! hlt
    have hgt := hmono _ hhi_act _ hlo_act hlt
    rw [hhi_c, hlo_c] at hgt
    exact (hc_lt (π m)).not_gt hgt
  have ha_lt_p : nthZero aIdx m.1 < gridStride * idx := by rw [ha_raw m, gridStride_eq]; omega
  have hp_lt_b : gridStride * idx < nthZero bIdx m.1 := by rw [hb_raw m, gridStride_eq]; omega
  have hp_Icc : coord (gridStride * idx) ∈ Set.Icc (a m) (b m) :=
    ⟨(ha_c m ▸ hmono _ (ha_mem m) _ hp_act ha_lt_p).le,
      (hb_c m ▸ hmono _ hp_act _ (hb_mem m) hp_lt_b).le⟩
  have hfp : f (coord (gridStride * idx)) ∈ Set.Icc (c (π m)) (d (π m)) :=
    hreal_im m ▸ Set.mem_image_of_mem f hp_Icc
  exact ⟨hp_act, hlo_act, hhi_act, hlo_hi, hlo_c.symm ▸ hfp.1, hhi_c.symm ▸ hfp.2⟩

private lemma addSplitPtsDesc_mem (base cm dm : ℕ) (rest : List VfItem) (cnt : ℕ) (it : VfItem) :
    it ∈ addSplitPtsDesc base cm dm rest cnt →
      (∃ t < cnt, it = ⟨gridStride * (base + 1 + t), cm, dm, false⟩) ∨ it ∈ rest := by
  induction cnt with
  | zero => rw [addSplitPtsDesc_zero]; exact Or.inr
  | succ t ih =>
    rw [addSplitPtsDesc_succ]; intro h
    rcases List.mem_cons.mp h with rfl | h'
    · exact Or.inl ⟨t, Nat.lt_succ_self t, rfl⟩
    · rcases ih h' with ⟨s, hs, rfl⟩ | hrest
      · exact Or.inl ⟨s, Nat.lt_succ_of_lt hs, rfl⟩
      · exact Or.inr hrest

private lemma addSplitPtsAsc_mem (base cm dm total : ℕ) (rest : List VfItem) (t : ℕ)
    (ht : t ≤ total) (it : VfItem) :
    it ∈ addSplitPtsAsc base cm dm total rest t →
      (∃ s < t, it = ⟨gridStride * (base + total - s), cm, dm, false⟩) ∨ it ∈ rest := by
  induction t with
  | zero => rw [addSplitPtsAsc_zero]; exact Or.inr
  | succ s ih =>
    rw [addSplitPtsAsc_succ]; intro h
    rcases List.mem_cons.mp h with rfl | h'
    · exact Or.inl ⟨s, Nat.lt_succ_self s, rfl⟩
    · rcases ih (Nat.le_of_succ_le ht) h' with ⟨u, hu, rfl⟩ | hrest
      · exact Or.inl ⟨u, Nat.lt_succ_of_lt hu, rfl⟩
      · exact Or.inr hrest

private lemma initVf_mem_spec (revVf : Bool) (k : ℕ)
    (aRaws splitCnts cIdx dIdx pi : List ℕ) (it : VfItem) :
    it ∈ (match revVf with
      | true => buildInitVfAscLoop aRaws splitCnts cIdx dIdx pi k k
      | false => buildInitVfDesc aRaws splitCnts cIdx dIdx pi k) →
      ∃ m : ℕ, m < k ∧ ∃ idx, nthZero aRaws m < idx ∧
        idx < nthZero aRaws m + 1 + nthZero splitCnts m ∧
        it = ⟨gridStride * idx, nthZero cIdx (nthZero pi m),
          nthZero dIdx (nthZero pi m), false⟩ := by
  cases revVf
  · dsimp only
    have hdesc : ∀ n, it ∈ buildInitVfDesc aRaws splitCnts cIdx dIdx pi n →
        ∃ m < n, ∃ idx, nthZero aRaws m < idx ∧
          idx < nthZero aRaws m + 1 + nthZero splitCnts m ∧
          it = ⟨gridStride * idx, nthZero cIdx (nthZero pi m),
            nthZero dIdx (nthZero pi m), false⟩ := fun n ↦ by
      induction n with
      | zero => rw [buildInitVfDesc_zero]; intro h; exact False.elim (List.not_mem_nil h)
      | succ m ih =>
        rw [buildInitVfDesc_succ]; intro h
        rcases addSplitPtsDesc_mem _ _ _ _ _ it h with ⟨t, ht, rfl⟩ | hrest
        · exact ⟨m, Nat.lt_succ_self m, nthZero aRaws m + 1 + t, by omega, by omega, rfl⟩
        · rcases ih hrest with ⟨r, hr, idx, h1, h2, rfl⟩
          exact ⟨r, Nat.lt_succ_of_lt hr, idx, h1, h2, rfl⟩
    exact hdesc k
  · dsimp only
    have hasc : ∀ r, r ≤ k → it ∈ buildInitVfAscLoop aRaws splitCnts cIdx dIdx pi k r →
        ∃ m < k, ∃ idx, nthZero aRaws m < idx ∧
          idx < nthZero aRaws m + 1 + nthZero splitCnts m ∧
          it = ⟨gridStride * idx, nthZero cIdx (nthZero pi m),
            nthZero dIdx (nthZero pi m), false⟩ := fun r hr ↦ by
      induction r with
      | zero => rw [buildInitVfAscLoop_zero]; intro h; exact False.elim (List.not_mem_nil h)
      | succ s ih =>
        rw [buildInitVfAscLoop_succ]; intro h
        dsimp only at h
        let m := k - 1 - s
        let cnt := nthZero splitCnts m
        rcases addSplitPtsAsc_mem _ _ _ _ _ cnt le_rfl it h with ⟨u, hu, rfl⟩ | hrest
        · refine ⟨m, by omega, nthZero aRaws m + cnt - u, by omega, by omega, rfl⟩
        · exact ih (Nat.le_of_succ_le hr) hrest
    exact hasc k le_rfl

/-- Soundness of `checkOneLeaf`: if a single permutation leaf passes under a valid minimal ordered
covering realization, a periodic point of period at most `k` exists. -/
theorem checkOneLeaf_sound {k kSub1 kSub2 : ℕ} (hk : 2 ≤ k)
    (hkSub1 : kSub1 = k - 1) (hkSub2 : kSub2 = k - 2)
    (usePair2 : Bool) (hpair2 : usePair2 = true → 4 ≤ k) (revVf : Bool)
    {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hmin : IsMinimalOrderedCovering a b c d π ori f)
    {ks aRaws splitCnts aIdx bIdx cIdx dIdx pi : List ℕ}
    {qOverlaps : List (List ℕ)} {baseActive splitOri unsplitOri : List ℕ}
    {coord : ℕ → ℝ}
    (hmono : ∀ x ∈ baseActive, ∀ y ∈ baseActive, x < y → coord x < coord y)
    (hks_len : ks.length = k) (hks_val : ∀ q : Fin k, nthZero ks q.1 = q.1)
    (ha_len : aIdx.length = k) (hb_len : bIdx.length = k)
    (hc_len : cIdx.length = k) (hd_len : dIdx.length = k)
    (ha_mem : ∀ m : Fin k, nthZero aIdx m.1 ∈ baseActive)
    (hb_mem : ∀ m : Fin k, nthZero bIdx m.1 ∈ baseActive)
    (hc_mem : ∀ q : Fin k, nthZero cIdx q.1 ∈ baseActive)
    (hd_mem : ∀ q : Fin k, nthZero dIdx q.1 ∈ baseActive)
    (ha_c : ∀ m : Fin k, coord (nthZero aIdx m.1) = a m)
    (hb_c : ∀ m : Fin k, coord (nthZero bIdx m.1) = b m)
    (hc_c : ∀ q : Fin k, coord (nthZero cIdx q.1) = c q)
    (hd_c : ∀ q : Fin k, coord (nthZero dIdx q.1) = d q)
    (ha_raw : ∀ m : Fin k, nthZero aIdx m.1 = gridStride * nthZero aRaws m.1)
    (hb_raw : ∀ m : Fin k,
      nthZero bIdx m.1 = gridStride * (nthZero aRaws m.1 + 1 + nthZero splitCnts m.1))
    (hsplit_act : ∀ idx,
      (∃ m : Fin k, nthZero aRaws m.1 < idx ∧ idx < nthZero aRaws m.1 + 1 + nthZero splitCnts m.1) →
      gridStride * idx ∈ baseActive)
    (hqOver_lt : ∀ j r, r ∈ nthList qOverlaps j → r < k)
    (hqOver_cov : ∀ j q : Fin k, c q < b j → a j < d q → q.1 ∈ nthList qOverlaps j.1)
    (hpi_len : pi.length = k) (hpi_val : ∀ m : Fin k, nthZero pi m.1 = (π m).1)
    (hleaf : checkOneLeaf k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts aIdx bIdx cIdx dIdx
      qOverlaps baseActive splitOri unsplitOri pi = true) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  have hfields := isMinimalOrderedCovering_iff.mp hmin
  have hf := hfields.1
  have hc_lt := hfields.2.2.2.2.1
  have hreal := hfields.2.2.2.2.2.2.2.2
  rw [checkOneLeaf_eq] at hleaf
  dsimp only at hleaf
  cases hbfs : hasProperClosedStart k (mapOverlaps (buildInvPi pi ks) qOverlaps) k
  · rw [hbfs] at hleaf; dsimp only at hleaf
    obtain ⟨hwh_sound, hend⟩ := buildWholeRulesFast_spec hmin hmono ha_len hb_len hpi_len
      ha_mem hb_mem hc_mem hd_mem ha_c hb_c hc_c hd_c hpi_val
    let wholes := buildWholeRulesFast cIdx dIdx aIdx bIdx pi
    have hpre : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord baseActive [] [] [] :=
      ⟨hmono, ha_len, hb_len, hc_len, hd_len, ha_mem, hb_mem, hc_mem, hd_mem,
        ha_c, hb_c, hc_c, hd_c, hwh_sound, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ h ↦ False.elim (List.not_mem_nil h), fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    cases hwo : hasWholeOverlapWin wholes wholes
    · rw [hwo] at hleaf; dsimp only at hleaf
      cases hcw : checkWholeLoop kSub2 usePair2 wholes [] [] wholes []
      · rw [hcw] at hleaf; dsimp only at hleaf
        let initVf := match revVf with
          | true => buildInitVfAscLoop aRaws splitCnts cIdx dIdx pi k k
          | false => buildInitVfDesc aRaws splitCnts cIdx dIdx pi k
        have hvf_sound : ∀ it ∈ initVf, it.p ∈ baseActive ∧ it.lo ∈ baseActive ∧
            it.hi ∈ baseActive ∧ it.lo ≤ it.hi ∧
            coord it.lo ≤ f (coord it.p) ∧ f (coord it.p) ≤ coord it.hi := by
          intro it hit
          obtain ⟨m, hm, idx, h1, h2, rfl⟩ :=
            initVf_mem_spec revVf k aRaws splitCnts cIdx dIdx pi it hit
          exact initVf_item_sound hmono ha_mem hb_mem hc_mem hd_mem ha_c hb_c hc_c hd_c hpi_val
            hc_lt (fun r ↦ (hreal r).1) ha_raw hb_raw hsplit_act (m := ⟨m, hm⟩) h1 h2
        have hinv_vf : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord baseActive [] initVf [] :=
          ⟨hmono, ha_len, hb_len, hc_len, hd_len, ha_mem, hb_mem, hc_mem, hd_mem,
            ha_c, hb_c, hc_c, hd_c, hwh_sound, fun _ h ↦ False.elim (List.not_mem_nil h),
            hvf_sound, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
        have hprop := minimalProperSubs_sound hinv_vf (ha_len.trans hb_len.symm)
          fun j hj ↦ ⟨⟨j, ha_len ▸ hj⟩, rfl, rfl⟩
        have hinv0 : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord baseActive [] initVf
            (minimalProperSubs [] initVf aIdx bIdx) :=
          ⟨hmono, ha_len, hb_len, hc_len, hd_len, ha_mem, hb_mem, hc_mem, hd_mem,
            ha_c, hb_c, hc_c, hd_c, hwh_sound, fun _ h ↦ False.elim (List.not_mem_nil h),
            hvf_sound, hprop⟩
        exact solveNode_sound hk hkSub1 hkSub2 usePair2 hpair2 hf hc_lt hreal hpi_val hinv0 hleaf
      · exact checkWholeLoop_sound hk hkSub2 usePair2 hpair2 hf hpre (fun _ h ↦ h)
          (fun _ h ↦ False.elim (List.not_mem_nil h)) hcw
    · exact hasWholeOverlapWin_sound hk hf hpre hend (fun _ h ↦ h) hwo
  · exact absurd hbfs fun h ↦
      hasProperClosedStart_false_of_minimal hmin hpi_len hpi_val hks_len hks_val
        hqOver_lt hqOver_cov h

/-! ### 3. Permutation backtracking soundness -/

private lemma appendRevAcc_eq (xs acc : List ℕ) : appendRevAcc xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rw [appendRevAcc_nil, List.reverse_nil, List.nil_append]
  | cons x xs ih =>
    rw [appendRevAcc_cons, ih (x :: acc), List.reverse_cons, List.append_assoc]; rfl

private lemma mem_of_mem_eraseOneNat {x y : ℕ} : ∀ {xs : List ℕ},
    y ∈ eraseOneNat x xs → y ∈ xs
  | [], hy => by rw [eraseOneNat_nil] at hy; exact False.elim (List.not_mem_nil hy)
  | z :: zs, hy => by
    rw [eraseOneNat_cons] at hy
    cases hbeq : Nat.beq x z
    · rw [hbeq] at hy; dsimp only at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem z (mem_of_mem_eraseOneNat hy')
    · rw [hbeq] at hy; exact List.mem_cons_of_mem z hy

private lemma nodup_eraseOneNat {x : ℕ} {xs : List ℕ} (hnd : xs.Nodup) :
    (eraseOneNat x xs).Nodup := by
  induction xs with
  | nil => rw [eraseOneNat_nil]; exact List.nodup_nil
  | cons y ys ih =>
    rw [eraseOneNat_cons]
    have hcons := List.nodup_cons.mp hnd
    cases hbeq : Nat.beq x y
    · exact List.nodup_cons.mpr ⟨fun hy ↦ hcons.1 (mem_of_mem_eraseOneNat hy), ih hcons.2⟩
    · exact hcons.2

private lemma mem_eraseOneNat_iff {x y : ℕ} {xs : List ℕ} (hnd : xs.Nodup) :
    y ∈ eraseOneNat x xs ↔ y ∈ xs ∧ y ≠ x := by
  induction xs with
  | nil => rw [eraseOneNat_nil]; simp
  | cons z zs ih =>
    rw [eraseOneNat_cons]
    have hcons := List.nodup_cons.mp hnd
    cases hbeq : Nat.beq x z
    · simp only [natBeq_false_iff] at hbeq
      rw [List.mem_cons, List.mem_cons, ih hcons.2]
      constructor
      · rintro (rfl | ⟨h1, h2⟩); exacts [⟨Or.inl rfl, Ne.symm hbeq⟩, ⟨Or.inr h1, h2⟩]
      · rintro ⟨rfl | h1, h2⟩; exacts [Or.inl rfl, Or.inr ⟨h1, h2⟩]
    · simp only [Nat.beq_eq] at hbeq
      subst hbeq; constructor
      · intro hy; exact ⟨List.mem_cons_of_mem x hy, fun heq ↦ hcons.1 (heq ▸ hy)⟩
      · rintro ⟨h1, h2⟩; exact (List.mem_cons.mp h1).resolve_left h2

private lemma tryPermQs_step {cIdx dIdx : List ℕ}
    {nextStep : List ℕ → List ℕ → Bool} {revPi remQ : List ℕ} {am bm q₀ : ℕ} {qs : List ℕ}
    (hq₀ : q₀ ∈ qs) (htry : tryPermQs cIdx dIdx nextStep revPi remQ am bm qs = true) :
    ((Nat.ble (nthZero cIdx q₀) am && Nat.ble bm (nthZero dIdx q₀)) ||
      (Nat.ble am (nthZero cIdx q₀) && Nat.ble (nthZero dIdx q₀) bm)) = true ∨
      nextStep (q₀ :: revPi) (eraseOneNat q₀ remQ) = true := by
  induction qs with
  | nil => exact False.elim (List.not_mem_nil hq₀)
  | cons q qs ih =>
    rw [tryPermQs_cons] at htry; dsimp only at htry
    rcases List.mem_cons.mp hq₀ with rfl | hq₀'
    · cases hmatch : ((Nat.ble (nthZero cIdx q₀) am && Nat.ble bm (nthZero dIdx q₀)) ||
          (Nat.ble am (nthZero cIdx q₀) && Nat.ble (nthZero dIdx q₀) bm))
      · rw [hmatch] at htry; dsimp only at htry
        cases hnext : nextStep (q₀ :: revPi) (eraseOneNat q₀ remQ)
        · rw [hnext] at htry; simp at htry
        · exact Or.inr rfl
      · exact Or.inl rfl
    · cases hmatch : ((Nat.ble (nthZero cIdx q) am && Nat.ble bm (nthZero dIdx q)) ||
          (Nat.ble am (nthZero cIdx q) && Nat.ble (nthZero dIdx q) bm))
      · rw [hmatch] at htry; dsimp only at htry
        cases hnext : nextStep (q :: revPi) (eraseOneNat q remQ)
        · rw [hnext] at htry; simp at htry
        · rw [hnext] at htry; exact ih hq₀' htry
      · rw [hmatch] at htry; exact ih hq₀' htry

/-- Soundness of `dfsPerms`: if backtracking permutation search returns `true` for a valid
realization of a minimal ordered covering, a periodic point of period at most `k` exists. -/
theorem dfsPerms_sound {k kSub1 kSub2 : ℕ} (hk : 2 ≤ k)
    (hkSub1 : kSub1 = k - 1) (hkSub2 : kSub2 = k - 2)
    (usePair2 : Bool) (hpair2 : usePair2 = true → 4 ≤ k) (revVf : Bool)
    {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hmin : IsMinimalOrderedCovering a b c d π ori f)
    {ks aRaws splitCnts aIdx bIdx cIdx dIdx : List ℕ}
    {qOverlaps : List (List ℕ)} {baseActive splitOri unsplitOri : List ℕ}
    {coord : ℕ → ℝ}
    (hmono : ∀ x ∈ baseActive, ∀ y ∈ baseActive, x < y → coord x < coord y)
    (hks_len : ks.length = k) (hks_val : ∀ q : Fin k, nthZero ks q.1 = q.1)
    (ha_len : aIdx.length = k) (hb_len : bIdx.length = k)
    (hc_len : cIdx.length = k) (hd_len : dIdx.length = k)
    (ha_mem : ∀ m : Fin k, nthZero aIdx m.1 ∈ baseActive)
    (hb_mem : ∀ m : Fin k, nthZero bIdx m.1 ∈ baseActive)
    (hc_mem : ∀ q : Fin k, nthZero cIdx q.1 ∈ baseActive)
    (hd_mem : ∀ q : Fin k, nthZero dIdx q.1 ∈ baseActive)
    (ha_c : ∀ m : Fin k, coord (nthZero aIdx m.1) = a m)
    (hb_c : ∀ m : Fin k, coord (nthZero bIdx m.1) = b m)
    (hc_c : ∀ q : Fin k, coord (nthZero cIdx q.1) = c q)
    (hd_c : ∀ q : Fin k, coord (nthZero dIdx q.1) = d q)
    (ha_raw : ∀ m : Fin k, nthZero aIdx m.1 = gridStride * nthZero aRaws m.1)
    (hb_raw : ∀ m : Fin k,
      nthZero bIdx m.1 = gridStride * (nthZero aRaws m.1 + 1 + nthZero splitCnts m.1))
    (hsplit_act : ∀ idx,
      (∃ m : Fin k, nthZero aRaws m.1 < idx ∧ idx < nthZero aRaws m.1 + 1 + nthZero splitCnts m.1) →
      gridStride * idx ∈ baseActive)
    (hqOver_lt : ∀ j r, r ∈ nthList qOverlaps j → r < k)
    (hqOver_cov : ∀ j q : Fin k, c q < b j → a j < d q → q.1 ∈ nthList qOverlaps j.1)
    {m₀ : ℕ} {revPi remQ as_ bs : List ℕ}
    (hm₀_len : m₀ + as_.length = k) (has_bs : as_.length = bs.length)
    (has_val : ∀ j (_hj : j < as_.length) (_hm : m₀ + j < k),
      nthZero as_ j = nthZero aIdx (m₀ + j) ∧ nthZero bs j = nthZero bIdx (m₀ + j))
    (hrev_len : revPi.length = m₀)
    (hrev_val : ∀ i (_hi : i < m₀) (hik : i < k),
      nthZero revPi.reverse i = (π ⟨i, hik⟩).1)
    (hrem_nd : remQ.Nodup)
    (hrem_mem : ∀ q, q ∈ remQ ↔ ∃ j : Fin k, m₀ ≤ j.1 ∧ q = (π j).1)
    (hdfs : dfsPerms k kSub1 kSub2 usePair2 revVf ks aRaws splitCnts aIdx bIdx cIdx dIdx
      qOverlaps baseActive splitOri unsplitOri revPi remQ as_ bs = true) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  have hfields := isMinimalOrderedCovering_iff.mp hmin
  have hf := hfields.1
  induction as_ generalizing m₀ revPi remQ bs with
  | nil =>
    rw [dfsPerms_nil_left, appendRevAcc_eq, List.append_nil] at hdfs
    have hm₀_eq : m₀ = k := by simpa using hm₀_len
    subst hm₀_eq
    exact checkOneLeaf_sound hk hkSub1 hkSub2 usePair2 hpair2 revVf hmin
      hmono hks_len hks_val ha_len hb_len hc_len hd_len
      ha_mem hb_mem hc_mem hd_mem ha_c hb_c hc_c hd_c
      ha_raw hb_raw hsplit_act hqOver_lt hqOver_cov
      (by simpa [List.length_reverse] using hrev_len) (fun m ↦ hrev_val m.1 m.isLt m.isLt) hdfs
  | cons am restA ih =>
    cases bs with
    | nil => simp at has_bs
    | cons bm restB =>
      rw [dfsPerms_cons] at hdfs
      have hm₀_lt : m₀ < k := by simp only [List.length_cons] at hm₀_len; omega
      let mf : Fin k := ⟨m₀, hm₀_lt⟩
      let q₀ := (π mf).1
      have hq₀_rem : q₀ ∈ remQ := (hrem_mem q₀).mpr ⟨mf, le_rfl, rfl⟩
      obtain ⟨hja, hjb⟩ := has_val 0 (Nat.zero_lt_succ restA.length) hm₀_lt
      rw [nthZero_cons_zero, Nat.add_zero] at hja hjb
      have ham_eq : am = nthZero aIdx m₀ := hja
      have hbm_eq : bm = nthZero bIdx m₀ := hjb
      rcases tryPermQs_step hq₀_rem hdfs with hprune | hnext
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hprune
        have ham_mem : am ∈ baseActive := ham_eq ▸ ha_mem mf
        have hbm_mem : bm ∈ baseActive := hbm_eq ▸ hb_mem mf
        have hcq_mem : nthZero cIdx q₀ ∈ baseActive := hc_mem (π mf)
        have hdq_mem : nthZero dIdx q₀ ∈ baseActive := hd_mem (π mf)
        have coord_le_active : ∀ x ∈ baseActive, ∀ y ∈ baseActive, x ≤ y → coord x ≤ coord y :=
          fun x hx y hy hxy ↦ by
            rcases eq_or_lt_of_le hxy with rfl | hlt; exacts [le_rfl, (hmono x hx y hy hlt).le]
        have him : f '' Set.Icc (a mf) (b mf) = Set.Icc (c (π mf)) (d (π mf)) :=
          (hfields.2.2.2.2.2.2.2.2 mf).1
        rcases hprune with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hca := coord_le_active _ hcq_mem _ ham_mem h1
          have hbd := coord_le_active _ hbm_mem _ hdq_mem h2
          rw [hc_c (π mf), ham_eq, ha_c mf] at hca
          rw [hbm_eq, hb_c mf, hd_c (π mf)] at hbd
          obtain ⟨x₀, hx₀, hfix⟩ := exists_fixedPt_of_Icc_subset_image (hfields.2.1 mf).le
            hf.continuousOn (him ▸ Set.Icc_subset_Icc hca hbd)
          exact ⟨x₀, Set.mem_iUnion.mpr ⟨mf, hx₀⟩, 1, le_rfl, by omega, by simpa using hfix⟩
        · have hac := coord_le_active _ ham_mem _ hcq_mem h1
          have hdb := coord_le_active _ hdq_mem _ hbm_mem h2
          rw [ham_eq, ha_c mf, hc_c (π mf)] at hac
          rw [hd_c (π mf), hbm_eq, hb_c mf] at hdb
          obtain ⟨x₀, hx₀, hfix⟩ := exists_fixedPt_of_image_subset_Icc (hfields.2.1 mf).le
            hf (him ▸ Set.Icc_subset_Icc hac hdb)
          exact ⟨x₀, Set.mem_iUnion.mpr ⟨mf, hx₀⟩, 1, le_rfl, by omega, by simpa using hfix⟩
      · refine ih (m₀ := m₀ + 1) (revPi := q₀ :: revPi) (remQ := eraseOneNat q₀ remQ)
          (bs := restB) (by simp only [List.length_cons] at hm₀_len; omega)
          (by simpa using has_bs) (fun j hj hmj ↦ ?_) (by rw [List.length_cons, hrev_len])
          (fun i hi hik ↦ ?_) (nodup_eraseOneNat hrem_nd) (fun q ↦ ?_) hnext
        · have hjj := has_val (j + 1) (Nat.succ_lt_succ hj) (by omega)
          simpa only [nthZero_cons_succ, add_assoc, add_comm 1 j] using hjj
        · rw [List.reverse_cons]
          have hlen_rev : revPi.reverse.length = m₀ := by rw [List.length_reverse, hrev_len]
          have hnth_app : ∀ (l₁ l₂ : List ℕ) (n : ℕ),
              nthZero (l₁ ++ l₂) n =
                if n < l₁.length then nthZero l₁ n else nthZero l₂ (n - l₁.length) := by
            intro l₁; induction l₁ with
            | nil =>
              intro l₂ n; rw [List.nil_append, List.length_nil, Nat.sub_zero]
              split_ifs with hn0
              · omega
              · rfl
            | cons y ys ihl =>
              intro l₂ n; cases n with
              | zero => simp [nthZero_cons_zero]
              | succ n => simp [nthZero_cons_succ, ihl l₂ n]
          rw [hnth_app, hlen_rev]
          split_ifs with hlt
          · exact hrev_val i hlt hik
          · have heq : i = m₀ := by omega
            subst heq; rw [Nat.sub_self, nthZero_cons_zero]
        · rw [mem_eraseOneNat_iff hrem_nd, hrem_mem q]
          constructor
          · rintro ⟨⟨j, hj, rfl⟩, hne⟩
            refine ⟨j, ?_, rfl⟩
            rcases eq_or_lt_of_le hj with hj_eq | hj_lt
            · exact absurd (congrArg (fun x : Fin k ↦ (π x).1) (Fin.ext hj_eq.symm)) hne
            · exact hj_lt
          · rintro ⟨j, hj, rfl⟩
            refine ⟨⟨j, Nat.le_of_succ_le hj, rfl⟩, fun heq ↦ ?_⟩
            have hj_eq : j.1 = m₀ := congrArg Fin.val (π.injective (Fin.ext heq))
            omega

/-! ### 4. Zone-layout soundness -/

private lemma bRaw_lt_aRaw_succ (zones : List ℕ) (m : ℕ) :
    bRaw zones m < aRaw zones (m + 1) := by
  rw [bRaw_eq, aRaw_succ]; omega

private lemma aRaw_mono (zones : List ℕ) {m n : ℕ} (hmn : m ≤ n) :
    aRaw zones m ≤ aRaw zones n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [aRaw_succ]; omega)

private lemma bRaw_lt_aRaw_of_lt (zones : List ℕ) {m k : ℕ} (hmk : m < k) :
    bRaw zones m < aRaw zones k :=
  (bRaw_lt_aRaw_succ zones m).trans_le (aRaw_mono zones (Nat.succ_le_of_lt hmk))

/-- Soundness of `checkZoneLayout`: if a zone sequence `zones` passes `checkZoneLayout k usePair2`
and admits a strictly monotone coordinate function `ptReal` matching `a, b, c, d` on
`aRaw, bRaw, cRawOf, dRawOf`, then the minimal ordered covering admits a periodic point of period
at most `k`. -/
theorem checkZoneLayout_sound {k : ℕ} (hk : 2 ≤ k) (usePair2 : Bool)
    (hpair2 : usePair2 = true → 4 ≤ k)
    {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hmin : IsMinimalOrderedCovering a b c d π ori f)
    {zones : List ℕ} (ptReal : ℕ → ℝ)
    (hpt_mono : ∀ i j, i < j → j < aRaw zones k → ptReal i < ptReal j)
    (hpt_a : ∀ m : Fin k, ptReal (aRaw zones m.1) = a m)
    (hpt_b : ∀ m : Fin k, ptReal (bRaw zones m.1) = b m)
    (hpt_c : ∀ q : Fin k, ptReal (cRawOf zones q.1) = c q)
    (hpt_d : ∀ q : Fin k, ptReal (dRawOf k zones q.1) = d q)
    (hc_bound : ∀ q : Fin k, cRawOf zones q.1 < aRaw zones k)
    (hd_bound : ∀ q : Fin k, dRawOf k zones q.1 < aRaw zones k)
    (hcheck : checkZoneLayout k usePair2 zones = true) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  rw [checkZoneLayout_eq] at hcheck
  simp only [withNat_eq, withNatList_eq] at hcheck
  let ks := rangeFrom 0 k
  let aRaws := mapNatFn (aRaw zones) ks
  let bRaws := mapNatFn (bRaw zones) ks
  let cRaws := mapNatFn (cRawOf zones) ks
  let dRaws := mapNatFn (dRawOf k zones) ks
  let splitCnts := mapNatFn (fun j ↦ countEq (2 * j) zones) ks
  let aIdx := mapGrid id aRaws
  let bIdx := mapGrid id bRaws
  let cIdx := mapGrid id cRaws
  let dIdx := mapGrid id dRaws
  let baseActive := mapGrid id (rangeFrom 0 (aRaw zones k))
  let qOverlaps := buildQOverlaps cRaws dRaws aRaws bRaws
  let coord : ℕ → ℝ := fun n ↦ ptReal (n / gridStride)
  have hks_len : ks.length = k := length_rangeFrom 0 k
  have hks_val : ∀ q : Fin k, nthZero ks q.1 = q.1 := fun q ↦ by
    rw [nthZero_rangeFrom 0 k q.1 q.isLt, Nat.zero_add]
  have hmap_len : ∀ (g : ℕ → ℕ) (xs : List ℕ), (mapNatFn g xs).length = xs.length := fun g xs ↦ by
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [mapNatFn_cons, List.length_cons, ih, List.length_cons]
  have hgrid_len : ∀ (g : ℕ → ℕ) (xs : List ℕ), (mapGrid g xs).length = xs.length := fun g xs ↦ by
    induction xs with
    | nil => rfl
    | cons _ _ ih => rw [mapGrid_cons, List.length_cons, ih, List.length_cons]
  have hmono : ∀ x ∈ baseActive, ∀ y ∈ baseActive, x < y → coord x < coord y := by
    intro x hx y hy hxy
    have hmem_grid : ∀ {z}, z ∈ baseActive → ∃ i < aRaw zones k, z = gridStride * i := by
      intro z hz
      have : ∀ (l : List ℕ), z ∈ mapGrid id l → ∃ i ∈ l, z = gridStride * i := fun l ↦ by
        induction l with
        | nil => rw [mapGrid_nil]; intro h; exact False.elim (List.not_mem_nil h)
        | cons u us ih =>
          rw [mapGrid_cons]; intro h
          rcases List.mem_cons.mp h with rfl | h'
          · exact ⟨u, List.mem_cons_self, rfl⟩
          · rcases ih h' with ⟨v, hv, rfl⟩; exact ⟨v, List.mem_cons_of_mem u hv, rfl⟩
      rcases this (rangeFrom 0 (aRaw zones k)) hz with ⟨i, hi, rfl⟩
      rw [mem_rangeFrom_iff] at hi; exact ⟨i, by omega, rfl⟩
    obtain ⟨ix, _, rfl⟩ := hmem_grid hx
    obtain ⟨iy, hiy, rfl⟩ := hmem_grid hy
    have hstr : 0 < gridStride := by rw [gridStride_eq]; decide
    have hix_iy : ix < iy := by rw [gridStride_eq] at hxy; omega
    change ptReal ((gridStride * ix) / gridStride) < ptReal ((gridStride * iy) / gridStride)
    rw [Nat.mul_div_cancel_left ix hstr, Nat.mul_div_cancel_left iy hstr]
    exact hpt_mono ix iy hix_iy hiy
  have hmem_baseActive : ∀ {i}, i < aRaw zones k → gridStride * i ∈ baseActive := fun {i} hi ↦ by
    have hlen_act : baseActive.length = aRaw zones k :=
      (hgrid_len id (rangeFrom 0 (aRaw zones k))).trans (length_rangeFrom 0 (aRaw zones k))
    have hnth := nthZero_mapGrid id (rangeFrom 0 (aRaw zones k))
      (by rw [length_rangeFrom]; exact hi)
    rw [nthZero_rangeFrom 0 (aRaw zones k) i hi, Nat.zero_add] at hnth
    exact hnth ▸ nthZero_mem_of_nonempty (hlen_act ▸ hi)
  have ha_raw : ∀ m : Fin k, nthZero aIdx m.1 = gridStride * nthZero aRaws m.1 := fun m ↦
    nthZero_mapGrid id aRaws (by rw [hmap_len, hks_len]; exact m.isLt)
  have hb_raw : ∀ m : Fin k, nthZero bIdx m.1 = gridStride * nthZero bRaws m.1 := fun m ↦
    nthZero_mapGrid id bRaws (by rw [hmap_len, hks_len]; exact m.isLt)
  have hc_raw : ∀ q : Fin k, nthZero cIdx q.1 = gridStride * nthZero cRaws q.1 := fun q ↦
    nthZero_mapGrid id cRaws (by rw [hmap_len, hks_len]; exact q.isLt)
  have hd_raw : ∀ q : Fin k, nthZero dIdx q.1 = gridStride * nthZero dRaws q.1 := fun q ↦
    nthZero_mapGrid id dRaws (by rw [hmap_len, hks_len]; exact q.isLt)
  have ha_val : ∀ m : Fin k, nthZero aRaws m.1 = aRaw zones m.1 := fun m ↦
    (nthZero_mapNatFn (aRaw zones) ks (by rw [hks_len]; exact m.isLt)).trans
      (congrArg (aRaw zones) (hks_val m))
  have hb_val : ∀ m : Fin k, nthZero bRaws m.1 = bRaw zones m.1 := fun m ↦
    (nthZero_mapNatFn (bRaw zones) ks (by rw [hks_len]; exact m.isLt)).trans
      (congrArg (bRaw zones) (hks_val m))
  have hc_val : ∀ q : Fin k, nthZero cRaws q.1 = cRawOf zones q.1 := fun q ↦
    (nthZero_mapNatFn (cRawOf zones) ks (by rw [hks_len]; exact q.isLt)).trans
      (congrArg (cRawOf zones) (hks_val q))
  have hd_val : ∀ q : Fin k, nthZero dRaws q.1 = dRawOf k zones q.1 := fun q ↦
    (nthZero_mapNatFn (dRawOf k zones) ks (by rw [hks_len]; exact q.isLt)).trans
      (congrArg (dRawOf k zones) (hks_val q))
  have hsp_val : ∀ m : Fin k, nthZero splitCnts m.1 = countEq (2 * m.1) zones := fun m ↦
    (nthZero_mapNatFn (fun j ↦ countEq (2 * j) zones) ks (by rw [hks_len]; exact m.isLt)).trans
      (congrArg (fun j ↦ countEq (2 * j) zones) (hks_val m))
  have hstr : 0 < gridStride := by rw [gridStride_eq]; decide
  have ha_mem : ∀ m : Fin k, nthZero aIdx m.1 ∈ baseActive := fun m ↦ by
    rw [ha_raw m, ha_val m]
    exact hmem_baseActive ((by rw [bRaw_eq]; omega : aRaw zones m.1 < bRaw zones m.1).trans
      (bRaw_lt_aRaw_of_lt zones m.isLt))
  have hb_mem : ∀ m : Fin k, nthZero bIdx m.1 ∈ baseActive := fun m ↦ by
    rw [hb_raw m, hb_val m]; exact hmem_baseActive (bRaw_lt_aRaw_of_lt zones m.isLt)
  have hc_mem : ∀ q : Fin k, nthZero cIdx q.1 ∈ baseActive := fun q ↦ by
    rw [hc_raw q, hc_val q]; exact hmem_baseActive (hc_bound q)
  have hd_mem : ∀ q : Fin k, nthZero dIdx q.1 ∈ baseActive := fun q ↦ by
    rw [hd_raw q, hd_val q]; exact hmem_baseActive (hd_bound q)
  have ha_c : ∀ m : Fin k, coord (nthZero aIdx m.1) = a m := fun m ↦ by
    dsimp only [coord]; rw [ha_raw m, Nat.mul_div_cancel_left _ hstr, ha_val m]; exact hpt_a m
  have hb_c : ∀ m : Fin k, coord (nthZero bIdx m.1) = b m := fun m ↦ by
    dsimp only [coord]; rw [hb_raw m, Nat.mul_div_cancel_left _ hstr, hb_val m]; exact hpt_b m
  have hc_c : ∀ q : Fin k, coord (nthZero cIdx q.1) = c q := fun q ↦ by
    dsimp only [coord]; rw [hc_raw q, Nat.mul_div_cancel_left _ hstr, hc_val q]; exact hpt_c q
  have hd_c : ∀ q : Fin k, coord (nthZero dIdx q.1) = d q := fun q ↦ by
    dsimp only [coord]; rw [hd_raw q, Nat.mul_div_cancel_left _ hstr, hd_val q]; exact hpt_d q
  have hb_raw' : ∀ m : Fin k,
      nthZero bIdx m.1 = gridStride * (nthZero aRaws m.1 + 1 + nthZero splitCnts m.1) := fun m ↦ by
    rw [hb_raw m, hb_val m, ha_val m, hsp_val m, bRaw_eq]
  have hsplit_act : ∀ idx, (∃ m : Fin k, nthZero aRaws m.1 < idx ∧
      idx < nthZero aRaws m.1 + 1 + nthZero splitCnts m.1) → gridStride * idx ∈ baseActive := by
    rintro idx ⟨m, _, h2⟩
    rw [ha_val m, hsp_val m, ← bRaw_eq] at h2
    exact hmem_baseActive (h2.trans (bRaw_lt_aRaw_of_lt zones m.isLt))
  obtain ⟨hq_lt, hq_cov⟩ := buildQOverlaps_spec cRaws dRaws
    ((hmap_len _ _).trans hks_len) ((hmap_len _ _).trans hks_len) aRaws bRaws
    (((hmap_len _ _).trans hks_len).trans ((hmap_len _ _).trans hks_len).symm)
  have hqOver_cov : ∀ j q : Fin k, c q < b j → a j < d q → q.1 ∈ nthList qOverlaps j.1 := by
    intro j q hcb had
    have hcb' : nthZero cRaws q.1 < nthZero bRaws j.1 := by
      by_contra! hle
      have hidx : nthZero bIdx j.1 ≤ nthZero cIdx q.1 := by
        rw [hb_raw j, hc_raw q, gridStride_eq]; omega
      have hle_r : b j ≤ c q := by
        rw [← hb_c j, ← hc_c q]
        rcases eq_or_lt_of_le hidx with heq | hlt
        · rw [heq]
        · exact (hmono _ (hb_mem j) _ (hc_mem q) hlt).le
      exact hcb.not_ge hle_r
    have had' : nthZero aRaws j.1 < nthZero dRaws q.1 := by
      by_contra! hle
      have hidx : nthZero dIdx q.1 ≤ nthZero aIdx j.1 := by
        rw [hd_raw q, ha_raw j, gridStride_eq]; omega
      have hle_r : d q ≤ a j := by
        rw [← hd_c q, ← ha_c j]
        rcases eq_or_lt_of_le hidx with heq | hlt
        · rw [heq]
        · exact (hmono _ (hd_mem q) _ (ha_mem j) hlt).le
      exact had.not_ge hle_r
    exact hq_cov j.1 (by rw [hmap_len, hks_len]; exact j.isLt) q hcb' had'
  have hks_nodup : ks.Nodup := by
    suffices ∀ s m, (rangeFrom s m).Nodup from this 0 k
    intro s m; induction m generalizing s with
    | zero => rw [rangeFrom_zero]; exact List.nodup_nil
    | succ m ih =>
      rw [rangeFrom_succ]; refine List.nodup_cons.mpr ⟨fun h ↦ ?_, ih (s + 1)⟩
      rw [mem_rangeFrom_iff] at h; omega
  exact dfsPerms_sound hk rfl rfl usePair2 hpair2 _ hmin hmono hks_len hks_val
    ((hgrid_len _ _).trans ((hmap_len _ _).trans hks_len))
    ((hgrid_len _ _).trans ((hmap_len _ _).trans hks_len))
    ((hgrid_len _ _).trans ((hmap_len _ _).trans hks_len))
    ((hgrid_len _ _).trans ((hmap_len _ _).trans hks_len))
    ha_mem hb_mem hc_mem hd_mem ha_c hb_c hc_c hd_c
    ha_raw hb_raw' hsplit_act hq_lt hqOver_cov
    (m₀ := 0) (revPi := []) (remQ := ks)
    (by rw [hgrid_len, hmap_len, hks_len, Nat.zero_add])
    ((hgrid_len _ _).trans ((hmap_len _ _).trans ((hgrid_len _ _).trans (hmap_len _ _)).symm))
    (fun j _ _ ↦ ⟨by rw [Nat.zero_add], by rw [Nat.zero_add]⟩)
    rfl (fun _ hi ↦ by cases hi) hks_nodup
    (fun q ↦ by
      rw [mem_rangeFrom_iff, Nat.zero_add]
      constructor
      · intro hq; exact ⟨π.symm ⟨q, hq.2⟩, Nat.zero_le _, by simp⟩
      · rintro ⟨j, _, rfl⟩; exact ⟨Nat.zero_le _, (π j).isLt⟩)
    hcheck

end Papers.arxiv_2205_07225
