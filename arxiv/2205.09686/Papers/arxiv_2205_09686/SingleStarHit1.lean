module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Kassie Archer', 'Christina Gravies'], "A
   new statistic on Dyck paths for counting 3-dimensional Catalan words", arXiv:2205.09686 (v1),
   https://arxiv.org/abs/2205.09686, DOI:
   https://doi.org/https://doi.org/10.1016/j.disc.2022.113247. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2205_09686.DyckStats
public import Papers.arxiv_2205_09686.MotzkinBallot
public import Papers.arxiv_2205_09686.MotzkinWords
public import Papers.arxiv_2205_09686.SingleStarHit2
public import Papers.arxiv_2205_09686.SingleStarObs
public import Papers.arxiv_2205_09686.StarBijection
public import Papers.arxiv_2205_09686.WordOps


/-!
# One-Return Single-Star Dyck Paths

Constructs the bijection and enumeration formula for one-return Dyck paths in
$\mathcal{D}_n^{r,s}$.

## Main declarations

- `buildRSHit1Sides`: left and right step lists around `.star` in the inverse construction.
- `rSHit1Equiv`, `rSHit1Equiv_symm_starList`: bijection between one-return paths in
  $\mathcal{D}_n^{r,s}$ and tuples $(i, j, M, P)$.
- `rSHit1`, `rSHit1_lt`, `rSHit1_range`: cardinality formulas for one-return paths in
  $\mathcal{D}_n^{r,s}$.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:484–508` (`Lemma \ref{RSHit1}`): `rSHit1Equiv`, `rSHit1`, `rSHit1_lt`,
  `rSHit1_range`.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### List reversal and Motzkin-step splitting helpers -/

private lemma reverseMotzkinList_append (a b : List Combinatorics.MotzkinStep) :
    reverseMotzkinList (a ++ b) = reverseMotzkinList b ++ reverseMotzkinList a := by
  simp [reverseMotzkinList_def, List.reverse_append, List.map_append]

private lemma reverseMotzkinList_singleton_up : reverseMotzkinList [.up] = [.down] := by
  simp [reverseMotzkinList_def, Combinatorics.MotzkinStep.reverse_up]

private lemma reverseMotzkinList_singleton_down : reverseMotzkinList [.down] = [.up] := by
  simp [reverseMotzkinList_def, Combinatorics.MotzkinStep.reverse_down]

private lemma count_reverseMotzkinList_up (w : List Combinatorics.MotzkinStep) :
    (reverseMotzkinList w).count .up = w.count .down := by
  rw [reverseMotzkinList_def, List.count_eq_countP, List.countP_map, List.countP_reverse,
    List.count_eq_countP]; congr 1; funext c; cases c <;> rfl

private lemma count_reverseMotzkinList_down (w : List Combinatorics.MotzkinStep) :
    (reverseMotzkinList w).count .down = w.count .up := by
  rw [reverseMotzkinList_def, List.count_eq_countP, List.countP_map, List.countP_reverse,
    List.count_eq_countP]; congr 1; funext c; cases c <;> rfl

private lemma nthIndex_motzkin_append_cons {a b : List Combinatorics.MotzkinStep}
    {s : Combinatorics.MotzkinStep} :
    nthIndex (· == s) (a ++ [s] ++ b) (a.count s) = some a.length := by
  rw [List.count_eq_countP]; exact nthIndex_append_cons a b (p := (· == s)) (by simp)

private lemma starMotzkinOfDyck_dyckOfStarMotzkin {n : ℕ} (hn : 1 ≤ n)
    (M : StarMotzkinWord (n - 1)) : starMotzkinOfDyck hn (dyckOfStarMotzkin hn M) = M := by
  rw [← starMotzkinEquivDyck_apply n hn M, ← starMotzkinEquivDyck_symm_apply n hn]
  exact (starMotzkinEquivDyck n hn).symm_apply_apply M

/-! ### Forward decomposition of a one-return path in $\mathcal{D}_n^{r,s}$ -/

private structure RSHit1Pieces (n r s : ℕ) where
  (m1 m2 m3 m4 pr ps : List Combinatorics.MotzkinStep)

private def extractRSHit1Pieces {n : ℕ} (hn1 : 1 ≤ n) (D : DyckPathN n) : RSHit1Pieces n 0 0 :=
  let w := (starMotzkinOfDyck hn1 D).1; let k := (starIndices w).headD 0
  let L := eraseStars (w.take k); let R := eraseStars (w.drop (k + 1))
  let x := L.count .up; let y := L.count .down
  let uIdx := (nthIndex (· == .up) L y).getD 0
  let dIdx := (nthIndex (· == .down) R (x - 1 - y)).getD 0
  let Lpre := L.take uIdx; let m2 := L.drop (uIdx + 1)
  let m3 := R.take dIdx; let Rpost := R.drop (dIdx + 1)
  let rLpre := reverseMotzkinList Lpre; let prLen := maxMotzkinPrefixLen rLpre
  let psLen := maxMotzkinPrefixLen Rpost
  ⟨reverseMotzkinList (rLpre.drop prLen), m2, m3, Rpost.drop psLen,
    rLpre.take prLen, Rpost.take psLen⟩

private lemma maxMotzkinPrefix_tail_down_or_nil {w : List Combinatorics.MotzkinStep}
    (h_or : IsMotzkinStepList w ∨ w.count .up < w.count .down) :
    let len := maxMotzkinPrefixLen w
    IsMotzkinStepList (w.take len) ∧
      (w.drop len = [] ∨ (w.drop len).head? = some .down) ∧
      (w.count .up < w.count .down → (w.drop len).head? = some .down) := by
  intro len
  have hneg : w.count .up < w.count .down → (w.drop len).head? = some .down := fun hlt ↦ by
    obtain ⟨rest, hsp⟩ := split_at_maxMotzkinPrefixLen_of_exists_neg
      ⟨w.length, le_rfl, by simpa using hlt⟩
    have hlen : (w.take len).length = len := List.length_take_of_le (maxMotzkinPrefixLen_le w)
    have hd : w.drop len = .down :: rest := by
      conv_lhs => rw [hsp, List.append_assoc, ← hlen, List.drop_left]
      rfl
    simp [hd]
  refine ⟨isMotzkinStepList_take_maxMotzkinPrefixLen w, ?_, hneg⟩
  rcases h_or with hm | hlt
  · exact Or.inl (List.drop_eq_nil_iff.mpr (maxMotzkinPrefixLen_of_isMotzkinStepList hm ▸ le_rfl))
  · exact Or.inr (hneg hlt)

private lemma isMotzkinStepList_prefix_of_balanced {w a b : List Combinatorics.MotzkinStep}
    (hw : IsMotzkinStepList w) (heq : w = a ++ b) (hbal : a.count .up = a.count .down) :
    IsMotzkinStepList a := by
  rw [isMotzkinStepList_iff] at hw ⊢
  refine ⟨fun j hj ↦ ?_, hbal⟩
  have h1 := hw.1 j (by rw [heq]; simp; omega)
  rwa [heq, List.take_append_of_le_length hj] at h1

private lemma isMotzkinStepList_suffix_of_balanced {w a b : List Combinatorics.MotzkinStep}
    (hw : IsMotzkinStepList w) (heq : w = a ++ b) (hbal : a.count .up = a.count .down) :
    IsMotzkinStepList b := by
  have ha := isMotzkinStepList_prefix_of_balanced hw heq hbal
  rw [heq] at hw
  simpa using isMotzkinStepList_remove_sublist (a := []) (p := a) (b := b) (by simpa using hw) ha

private lemma rSHit1_fwd_props {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (D : dyckSingleStar n r s) (hret : returnsCount D.1 = 1) :
    let hn1 := D.2.one_le_n
    let P := extractRSHit1Pieces hn1 D.1
    let Mlist := P.m1 ++ P.m2 ++ P.m3 ++ P.m4
    let i := Mlist.length
    let l := P.pr.length
    r + s + 2 ≤ n ∧
    i ≤ n - 2 - s - r ∧
    P.m1.length + P.m2.length ≤ i ∧
    IsMotzkinStepList Mlist ∧
    IsMotzkinStepList P.pr ∧ IsMotzkinBallotList l r P.pr ∧
    P.ps.length = n - 4 - i - l ∧
    IsMotzkinStepList P.ps ∧ IsMotzkinBallotList (n - 4 - i - l) s P.ps ∧
    (r - 1 ≤ l ∧ l ≤ (n - 4 - i) - s + 1) ∧
    (starMotzkinOfDyck hn1 D.1).1 =
      (P.m1 ++ reverseMotzkinList P.pr ++ [Combinatorics.MotzkinStep.up] ++ P.m2).map
          motzkinStepToStar ++ [.star] ++
        (P.m3 ++ [Combinatorics.MotzkinStep.down] ++ P.ps ++ P.m4).map motzkinStepToStar ∧
    (reverseMotzkinList P.m1 = [] ∨ (reverseMotzkinList P.m1).head? = some .down) ∧
    (P.m2.count .down > 0 → (reverseMotzkinList P.m1).head? = some .down) ∧
    (P.m4 = [] ∨ P.m4.head? = some .down) ∧
    P.m1.count .up = (P.m1 ++ P.m2).count .down ∧
    P.m3.count .down = (P.m1 ++ P.m2).count .up - (P.m1 ++ P.m2).count .down := by
  have hn1 := D.2.one_le_n
  have hn_bound : r + s + 2 ≤ n := (obsRS_bounds_of_singleStar D).2 hret
  have hss := (isDyckSingleStar_iff n r s D.1).mp D.2
  set w := (starMotzkinOfDyck hn1 D.1).1
  have hstar : w.count .star = 1 := hss.2.1
  obtain ⟨k, hklt, hk_eq, _, hcs1, hcs2, hw_sp⟩ :=
    starIndices_eq_singleton_of_count_star_one hstar
  have hk_head : (starIndices w).headD 0 = k := by
    rw [List.headD_eq_head?, hk_eq]; rfl
  obtain ⟨hmL_map, hL_len_eq⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hcs1
  obtain ⟨hmR_map, hR_len_eq⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hcs2
  set L := eraseStars (w.take k)
  set R := eraseStars (w.drop (k + 1))
  have hklt' : k < n - 1 := by rwa [(starMotzkinOfDyck hn1 D.1).2.1] at hklt
  have hL_len : L.length = k := by
    rw [hL_len_eq, List.length_take_of_le hklt.le]
  have hR_len : R.length = n - 2 - k := by
    rw [hR_len_eq, List.length_drop, (starMotzkinOfDyck hn1 D.1).2.1]; omega
  have hw_motz : IsMotzkinStepList (L ++ R) := by
    have hm := (isStarMotzkinList_iff w).mp (starMotzkinOfDyck hn1 D.1).2.2
    have her : eraseStars w = L ++ R := by
      conv_lhs => rw [hw_sp]
      rw [eraseStars_append, eraseStars_append, show eraseStars [.star] = [] by
        simp [eraseStars_def], List.append_nil]
    rwa [her] at hm
  have h0 : (starIndices w)[0]? = some k := by simp [hk_eq]
  have hx_stat : xStat hn1 D.1 = L.count .up := by
    rw [xStat_def, countBeforeStar_of_getElem? h0, ← hmL_map,
      ← motzkinStepToStar_up, count_map_motzkinStepToStar]
  have hy_stat : yStat hn1 D.1 = L.count .down := by
    rw [yStat_def, countBeforeStar_of_getElem? h0, ← hmL_map,
      ← motzkinStepToStar_down, count_map_motzkinStepToStar]
  have hyltx : L.count .down < L.count .up := by
    have hlt := (returnsCount_eq_one_iff_yStat_lt_xStat hn1 D.1 hss.2.1).mp hret
    rwa [hx_stat, hy_stat] at hlt
  set x := L.count .up
  set y := L.count .down
  have hu_some : ∃ uIdx, nthIndex (· == .up) L y = some uIdx := by
    cases h : nthIndex (· == .up) L y with
    | some uIdx => exact ⟨uIdx, rfl⟩
    | none =>
      have := (nthIndex_eq_none_iff (· == .up) L y).mp h
      rw [← List.count_eq_countP] at this; omega
  obtain ⟨uIdx, huIdx⟩ := hu_some
  have hu_lt := nthIndex_lt_length huIdx
  have hu_el : L[uIdx]'hu_lt = .up := by simpa using getElem_of_nthIndex huIdx
  have hu_cnt : (L.take uIdx).count .up = y := by
    simpa [List.count_eq_countP] using countP_take_of_nthIndex huIdx
  have hL_sp : L = L.take uIdx ++ [.up] ++ L.drop (uIdx + 1) := by
    simpa [hu_el] using eq_take_getElem_drop_of_nthIndex huIdx
  have hLR_bal : L.count .up + R.count .up = L.count .down + R.count .down := by
    simpa [List.count_append] using ((isMotzkinStepList_iff _).mp hw_motz).2
  have hd_some : ∃ dIdx, nthIndex (· == .down) R (x - 1 - y) = some dIdx := by
    cases h : nthIndex (· == .down) R (x - 1 - y) with
    | some dIdx => exact ⟨dIdx, rfl⟩
    | none =>
      have := (nthIndex_eq_none_iff (· == .down) R (x - 1 - y)).mp h
      rw [← List.count_eq_countP] at this; omega
  obtain ⟨dIdx, hdIdx⟩ := hd_some
  have hd_lt := nthIndex_lt_length hdIdx
  have hd_el : R[dIdx]'hd_lt = .down := by simpa using getElem_of_nthIndex hdIdx
  have hd_cnt : (R.take dIdx).count .down = x - 1 - y := by
    simpa [List.count_eq_countP] using countP_take_of_nthIndex hdIdx
  have hR_sp : R = R.take dIdx ++ [.down] ++ R.drop (dIdx + 1) := by
    simpa [hd_el] using eq_take_getElem_drop_of_nthIndex hdIdx
  set Lpre := L.take uIdx
  set m2 := L.drop (uIdx + 1)
  set m3 := R.take dIdx
  set Rpost := R.drop (dIdx + 1)
  have hL_cnt_d : Lpre.count .down + m2.count .down = y := by
    have hc := congrArg (List.count .down) hL_sp
    have hup0 : ([Combinatorics.MotzkinStep.up]).count .down = 0 := by decide
    simp only [List.count_append, hup0, add_zero] at hc; exact hc.symm
  have hL_cnt_u : y + 1 + m2.count .up = x := by
    have hc := congrArg (List.count .up) hL_sp
    have hup1 : ([Combinatorics.MotzkinStep.up]).count .up = 1 := by decide
    simp only [List.count_append, hup1, hu_cnt] at hc; exact hc.symm
  have hR_cnt_d : (x - 1 - y) + 1 + Rpost.count .down = R.count .down := by
    have hc := congrArg (List.count .down) hR_sp
    have hdn1 : ([Combinatorics.MotzkinStep.down]).count .down = 1 := by decide
    simp only [List.count_append, hdn1, hd_cnt] at hc; exact hc.symm
  have hR_cnt_u : m3.count .up + Rpost.count .up = R.count .up := by
    have hc := congrArg (List.count .up) hR_sp
    have hdn0 : ([Combinatorics.MotzkinStep.down]).count .up = 0 := by decide
    simp only [List.count_append, hdn0, add_zero] at hc; exact hc.symm
  have hRpost_or : IsMotzkinStepList Rpost ∨ Rpost.count .up < Rpost.count .down := by
    rcases Nat.eq_zero_or_pos (m3.count .up) with h0u | hposu
    · left
      have hbal_pre : (L ++ m3 ++ [Combinatorics.MotzkinStep.down]).count .up =
          (L ++ m3 ++ [Combinatorics.MotzkinStep.down]).count .down := by
        have h1 : ([Combinatorics.MotzkinStep.down]).count .up = 0 := rfl
        have h2 : ([Combinatorics.MotzkinStep.down]).count .down = 1 := rfl
        have hx_eq : L.count .up = x := rfl
        have hy_eq : L.count .down = y := rfl
        rw [List.count_append, List.count_append, List.count_append, List.count_append,
          h1, h2, hd_cnt, hx_eq, hy_eq, h0u]
        clear * - hyltx; omega
      refine isMotzkinStepList_suffix_of_balanced hw_motz ?_ hbal_pre
      rw [hR_sp]; simp [List.append_assoc]
    · right; clear * - hyltx hposu hLR_bal hR_cnt_d hR_cnt_u; omega
  have hrLpre_or : IsMotzkinStepList (reverseMotzkinList Lpre) ∨
      (reverseMotzkinList Lpre).count .up < (reverseMotzkinList Lpre).count .down := by
    rw [count_reverseMotzkinList_up, count_reverseMotzkinList_down]
    rcases Nat.eq_zero_or_pos (m2.count .down) with h0d | hposd
    · left
      apply isMotzkinStepList_reverseMotzkinList
      refine isMotzkinStepList_prefix_of_balanced hw_motz (b := [.up] ++ m2 ++ R) ?_ ?_
      · rw [hL_sp]; simp [List.append_assoc]
      · omega
    · right; omega
  set rLpre := reverseMotzkinList Lpre
  have hpr_max := maxMotzkinPrefix_tail_down_or_nil hrLpre_or
  have hps_max := maxMotzkinPrefix_tail_down_or_nil hRpost_or
  set pr := rLpre.take (maxMotzkinPrefixLen rLpre)
  set m1 := reverseMotzkinList (rLpre.drop (maxMotzkinPrefixLen rLpre))
  set ps := Rpost.take (maxMotzkinPrefixLen Rpost)
  set m4 := Rpost.drop (maxMotzkinPrefixLen Rpost)
  have hLpre_eq : Lpre = m1 ++ reverseMotzkinList pr := by
    have hsp : rLpre = pr ++ rLpre.drop (maxMotzkinPrefixLen rLpre) :=
      (List.take_append_drop _ _).symm
    have hrev := congrArg reverseMotzkinList hsp
    rw [reverseMotzkinList_reverseMotzkinList, reverseMotzkinList_append] at hrev
    exact hrev
  have hRpost_eq : Rpost = ps ++ m4 := (List.take_append_drop _ _).symm
  have hm1_rev : reverseMotzkinList m1 = rLpre.drop (maxMotzkinPrefixLen rLpre) :=
    reverseMotzkinList_reverseMotzkinList _
  have hpr_bal : pr.count .up = pr.count .down := ((isMotzkinStepList_iff _).mp hpr_max.1).2
  have hps_bal : ps.count .up = ps.count .down := ((isMotzkinStepList_iff _).mp hps_max.1).2
  have hm1_u : m1.count .up = (m1 ++ m2).count .down := by
    have hc1 := congrArg (List.count .up) hLpre_eq
    have hc2 := congrArg (List.count .down) hLpre_eq
    simp only [List.count_append, count_reverseMotzkinList_up, count_reverseMotzkinList_down,
      hpr_bal] at hc1 hc2
    rw [List.count_append]; omega
  have hm3_d : m3.count .down = (m1 ++ m2).count .up - (m1 ++ m2).count .down := by
    have hm1_u' := hm1_u
    rw [List.count_append] at hm1_u'
    have hc1 := congrArg (List.count .up) hLpre_eq
    simp only [List.count_append, count_reverseMotzkinList_up] at hc1
    rw [List.count_append, List.count_append]; omega
  have hLR_full : L ++ R =
      m1 ++ reverseMotzkinList pr ++ [.up] ++ m2 ++ m3 ++ [.down] ++ ps ++ m4 := by
    conv_lhs => rw [hL_sp, hR_sp, hLpre_eq, hRpost_eq]
    simp only [List.append_assoc]
  have hM_motz : IsMotzkinStepList (m1 ++ m2 ++ m3 ++ m4) := by
    have h1 : IsMotzkinStepList
        ((m1 ++ reverseMotzkinList pr ++ [.up] ++ m2 ++ m3 ++ [.down]) ++ ps ++ m4) := by
      have hw' := hw_motz; rw [hLR_full] at hw'
      simpa only [List.append_assoc] using hw'
    have h2 := isMotzkinStepList_remove_sublist h1 hps_max.1
    have h3 : IsMotzkinStepList
        (m1 ++ reverseMotzkinList pr ++ ([.up] ++ m2 ++ m3 ++ [.down] ++ m4)) := by
      simpa only [List.append_assoc] using h2
    have h4 := isMotzkinStepList_remove_sublist h3 (isMotzkinStepList_reverseMotzkinList hpr_max.1)
    have h5 : IsMotzkinStepList (m1 ++ [.up] ++ (m2 ++ m3) ++ [.down] ++ m4) := by
      simpa only [List.append_assoc] using h4
    have h6 := isMotzkinStepList_remove_up_down h5 fun t ht ↦ by
      by_cases htm : t ≤ m2.length
      · rw [List.take_append_of_le_length htm]
        have hsub : (m2.take t).count .down ≤ m2.count .down := by
          have := congrArg (List.count .down) (List.take_append_drop t m2)
          rw [List.count_append] at this; omega
        rw [List.count_append] at hm1_u; omega
      · rw [List.take_append, List.take_of_length_le (show m2.length ≤ t by omega),
          List.count_append, List.count_append]
        have hsub : ((m3.take (t - m2.length)).count .down) ≤ m3.count .down := by
          have := congrArg (List.count .down) (List.take_append_drop (t - m2.length) m3)
          rw [List.count_append] at this; omega
        rw [List.count_append, List.count_append] at hm3_d
        rw [List.count_append] at hm1_u; omega
    simpa only [List.append_assoc] using h6
  -- Now prove `IsMotzkinBallotList` for `pr` and `ps` via `obsRS_repaired`!
  obtain ⟨⟨p₁, p₂, hp1, hp2, hy0⟩, ⟨q₁, hq1, hq2, hxeq⟩⟩ := obsRS_repaired D
  change oneIndexedPos? (fun c ↦ c == .up || c == .star) w (yStat hn1 D.1 + 1) = some p₁ at hp1
  change 0 < yStat hn1 D.1 → oneIndexedPos? (· == .up) w (yStat hn1 D.1) = some p₂ ∧
    p₁ = p₂ + r at hp2
  change yStat hn1 D.1 = 0 → p₁ = r at hy0
  change oneIndexedPos? (fun c ↦ c == .down || c == .star) w (xStat hn1 D.1 + 1) = some q₁ at hq1
  change xStat hn1 D.1 < w.count .down → ∃ q₂,
    oneIndexedPos? (fun c ↦ c == .down || c == .star) w (xStat hn1 D.1 + 2) = some q₂ ∧
      q₂ = q₁ + s at hq2
  change xStat hn1 D.1 = w.count .down → q₁ + s = n at hxeq
  simp only [hx_stat, hy_stat] at hp1 hp2 hy0 hq1 hq2 hxeq
  have hrev_nil : reverseMotzkinList [] = [] := by simp [reverseMotzkinList_def]
  have hw_eq : w =
      (m1 ++ reverseMotzkinList pr ++ [Combinatorics.MotzkinStep.up] ++ m2).map
          motzkinStepToStar ++ [.star] ++
        (m3 ++ [Combinatorics.MotzkinStep.down] ++ ps ++ m4).map motzkinStepToStar := by
    have hLw : w.take k =
        (m1 ++ reverseMotzkinList pr ++ [Combinatorics.MotzkinStep.up] ++ m2).map
          motzkinStepToStar := by
      rw [← hmL_map, hL_sp, hLpre_eq]
    have hRw : w.drop (k + 1) =
        (m3 ++ [Combinatorics.MotzkinStep.down] ++ ps ++ m4).map motzkinStepToStar := by
      rw [← hmR_map, hR_sp, hRpost_eq]
      simp only [List.append_assoc]
    conv_lhs => rw [hw_sp, hLw, hRw]
  have hp1_val : p₁ = uIdx + 1 := by
    have hnth : nthIndex (fun c ↦ c == .up || c == .star) w y = some uIdx := by
      have hsub : nthIndex (fun c ↦ c == .up || c == .star) (L.map motzkinStepToStar) y =
          some uIdx := by
        rw [nthIndex_eq_some_iff]
        refine ⟨by simp [hu_lt], by simp [hu_el], ?_⟩
        rw [← List.map_take, countP_pu_map_motzkinStepToStar, hu_cnt]
      have hwL : w = L.map motzkinStepToStar ++ ([.star] ++ R.map motzkinStepToStar) := by
        rw [hw_sp, ← hmL_map, ← hmR_map, List.append_assoc]
      rw [hwL]; exact nthIndex_append_left hsub
    rw [oneIndexedPos?_succ, hnth] at hp1; exact Option.some.inj hp1.symm
  have hq1_val : q₁ = k + 1 + dIdx + 1 := by
    have hsub : nthIndex (fun c ↦ c == .down || c == .star) (R.map motzkinStepToStar)
        (x - 1 - y) = some dIdx := by
      rw [nthIndex_eq_some_iff]
      refine ⟨by simp [hd_lt], by simp [hd_el], ?_⟩
      rw [← List.map_take, countP_pd_map_motzkinStepToStar, hd_cnt]
    have hcnt_pre : (L.map motzkinStepToStar ++ [StarMotzkinStep.star]).countP
        (fun c ↦ c == .down || c == .star) = y + 1 := by
      have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).countP
          (fun c ↦ c == .down || c == .star) = 1 := by decide
      rw [List.countP_append, countP_pd_map_motzkinStepToStar, hst]
    have hnth := nthIndex_append_right (L.map motzkinStepToStar ++ [.star])
      (R.map motzkinStepToStar) hsub
    have hwLR : (L.map motzkinStepToStar ++ [.star]) ++ R.map motzkinStepToStar = w := by
      conv_rhs => rw [hw_sp, ← hmL_map, ← hmR_map]
    rw [hwLR, hcnt_pre, show y + 1 + (x - 1 - y) = x by clear * - hyltx; omega] at hnth
    rw [oneIndexedPos?_succ, hnth] at hq1
    have hlen_pre : (L.map motzkinStepToStar ++ [StarMotzkinStep.star]).length = k + 1 := by
      simp [hL_len]
    rw [hlen_pre, Option.map_some, Option.some.injEq] at hq1
    clear * - hq1; omega
  have huIdx_len : uIdx = m1.length + pr.length := by
    have := congrArg List.length hLpre_eq
    simpa [Lpre, List.length_take_of_le hu_lt.le] using this
  have hpr_ballot : IsMotzkinBallotList pr.length r pr := by
    rw [← isReverseMotzkinBallotList_reverseMotzkinList_iff rfl]
    refine isReverseMotzkinBallotList_of_nthIndex hr (by simp)
      (isMotzkinStepList_reverseMotzkinList hpr_max.1) (fun h0u ↦ ?_) (fun hposu ↦ ?_)
    · rw [count_reverseMotzkinList_up, ← hpr_bal] at h0u
      by_cases hyz : y = 0
      · have hp1r := hy0 hyz
        have hm1_0 : m1 = [] := by
          have hm1d : (reverseMotzkinList m1).head? ≠ some .down := by
            intro hh
            cases hrm : reverseMotzkinList m1 with
            | nil => simp [hrm] at hh
            | cons c cs =>
              simp only [hrm, List.head?_cons, Option.some.injEq] at hh; subst hh
              have hmem : .up ∈ m1 := by
                have := congrArg (List.count .up) (reverseMotzkinList_reverseMotzkinList m1)
                rw [hrm, count_reverseMotzkinList_up] at this
                exact List.count_pos_iff.mp (by simp at this; omega)
              have hc_pos := List.count_pos_iff.mpr hmem
              have hc_m1 := hm1_u; rw [List.count_append] at hc_m1
              have hc_Lpre := congrArg (List.count .down) hLpre_eq
              rw [List.count_append] at hc_Lpre
              clear * - hyz hL_cnt_d hc_pos hc_m1 hc_Lpre; omega
          rcases hpr_max.2.1 with he | hh
          · rw [← hm1_rev] at he
            have := congrArg reverseMotzkinList he
            rwa [reverseMotzkinList_reverseMotzkinList, hrev_nil] at this
          · exact absurd (hm1_rev ▸ hh) hm1d
        simp only [hm1_0, List.length_nil, zero_add] at huIdx_len
        clear * - hp1_val hp1r huIdx_len hr; omega
      · obtain ⟨hp2_eq, hp12⟩ := hp2 (Nat.pos_of_ne_zero hyz)
        have hm1_pos : 0 < m1.count .up := by
          have hc := congrArg (List.count .up) hLpre_eq
          simp only [List.count_append, count_reverseMotzkinList_up, ← hpr_bal, h0u,
            add_zero] at hc
          clear * - hyz hu_cnt hc; omega
        have hm1_head : (reverseMotzkinList m1).head? = some .down := by
          rcases hpr_max.2.1 with he | hh
          · have hnil : m1 = [] := by
              rw [← hm1_rev] at he
              have := congrArg reverseMotzkinList he
              rwa [reverseMotzkinList_reverseMotzkinList, hrev_nil] at this
            simp [hnil] at hm1_pos
          · rwa [hm1_rev]
        have hm1_last : ∃ m1', m1 = m1' ++ [.up] := by
          cases hrm : reverseMotzkinList m1 with
          | nil => simp [hrm] at hm1_head
          | cons c cs =>
            simp only [hrm, List.head?_cons, Option.some.injEq] at hm1_head; subst hm1_head
            refine ⟨reverseMotzkinList cs, ?_⟩
            have := congrArg reverseMotzkinList hrm
            rw [reverseMotzkinList_reverseMotzkinList,
              show Combinatorics.MotzkinStep.down :: cs = [.down] ++ cs from rfl,
              reverseMotzkinList_append, reverseMotzkinList_singleton_down] at this
            exact this
        obtain ⟨m1', hm1'⟩ := hm1_last
        have hm1'_cnt : m1'.count .up = y - 1 := by
          have hc := congrArg (List.count .up) hLpre_eq
          rw [hm1', List.count_append, List.count_append, count_reverseMotzkinList_up,
            ← hpr_bal, h0u] at hc
          have h1 : ([Combinatorics.MotzkinStep.up]).count .up = 1 := by decide
          rw [h1] at hc
          clear * - hyz hu_cnt hc; omega
        have hnth_p2 : nthIndex (· == .up) w (y - 1) = some m1'.length := by
          have hsub : nthIndex (· == .up) (L.map motzkinStepToStar) (y - 1) = some m1'.length := by
            have hL_m1 : L = m1' ++ [.up] ++ (reverseMotzkinList pr ++ [.up] ++ m2) := by
              rw [hL_sp, hLpre_eq, hm1']; simp only [List.append_assoc]
            rw [hL_m1, nthIndex_eq_some_iff]
            have hlt_m : m1'.length <
                ((m1' ++ [Combinatorics.MotzkinStep.up] ++
                  (reverseMotzkinList pr ++ [Combinatorics.MotzkinStep.up] ++ m2)).map
                  motzkinStepToStar).length := by simp
            refine ⟨hlt_m, ?_, ?_⟩
            · simp [List.append_assoc]
            · rw [← List.map_take, List.append_assoc, List.take_left' rfl,
                ← List.count_eq_countP, ← motzkinStepToStar_up, count_map_motzkinStepToStar,
                hm1'_cnt]
          have hwL : w = L.map motzkinStepToStar ++ ([.star] ++ R.map motzkinStepToStar) := by
            rw [hw_sp, ← hmL_map, ← hmR_map, List.append_assoc]
          rw [hwL]; exact nthIndex_append_left hsub
        rw [show y = (y - 1) + 1 by clear * - hyz; omega, oneIndexedPos?_succ, hnth_p2] at hp2_eq
        have hp2_val : p₂ = m1'.length + 1 := Option.some.inj hp2_eq.symm
        have hm1_len : m1.length = m1'.length + 1 := by simp [hm1']
        clear * - hp1_val hp2_val hp12 huIdx_len hm1_len; omega
    · obtain ⟨hp2_eq, hp12⟩ := hp2 (by
        have hc := congrArg (List.count .up) hLpre_eq
        rw [List.count_append] at hc
        clear * - hu_cnt hposu hc; omega)
      have hidx_some : ∃ idx, nthIndex (· == .up)
          ((reverseMotzkinList pr).map motzkinStepToStar)
          ((reverseMotzkinList pr).count .up - 1) = some idx := by
        cases h : nthIndex (· == .up) ((reverseMotzkinList pr).map motzkinStepToStar)
            ((reverseMotzkinList pr).count .up - 1) with
        | some idx => exact ⟨idx, rfl⟩
        | none =>
          have := (nthIndex_eq_none_iff _ _ _).mp h
          rw [← List.count_eq_countP, ← motzkinStepToStar_up,
            count_map_motzkinStepToStar] at this
          clear * - hposu this; omega
      obtain ⟨idx, hidx⟩ := hidx_some
      refine ⟨idx, hidx, ?_⟩
      have hc_pre : (m1.map motzkinStepToStar).countP (· == .up) +
          ((reverseMotzkinList pr).count .up - 1) = y - 1 := by
        rw [← List.count_eq_countP, ← motzkinStepToStar_up, count_map_motzkinStepToStar]
        have hc := congrArg (List.count .up) hLpre_eq
        rw [List.count_append] at hc
        clear * - hu_cnt hposu hc; omega
      have hnth_w : nthIndex (· == .up) w (y - 1) = some (m1.length + idx) := by
        have h1 := nthIndex_append_right (m1.map motzkinStepToStar)
          ((reverseMotzkinList pr).map motzkinStepToStar) hidx
        rw [hc_pre, List.length_map] at h1
        have hw_sp' : w = (m1.map motzkinStepToStar ++
            (reverseMotzkinList pr).map motzkinStepToStar) ++
            (([Combinatorics.MotzkinStep.up] ++ m2).map motzkinStepToStar ++
              [.star] ++ R.map motzkinStepToStar) := by
          rw [hw_sp, ← hmL_map, ← hmR_map, hL_sp, hLpre_eq]
          simp only [List.map_append, List.append_assoc]
        rw [hw_sp']; exact nthIndex_append_left h1
      have hypos : 0 < y := by
        have hc := congrArg (List.count .up) hLpre_eq; rw [List.count_append] at hc
        clear * - hu_cnt hposu hc; omega
      rw [show y = (y - 1) + 1 by clear * - hypos; omega, oneIndexedPos?_succ, hnth_w] at hp2_eq
      have hp2_val : p₂ = m1.length + idx + 1 := Option.some.inj hp2_eq.symm
      clear * - hp1_val hp2_val hp12 huIdx_len; omega
  have hps_ballot : IsMotzkinBallotList ps.length s ps := by
    refine isMotzkinBallotList_of_nthIndex hs rfl hps_max.1 (fun h0d ↦ ?_) (fun hposd ↦ ?_)
    · have hw_d : w.count .down = y + (x - 1 - y) + 1 + ps.count .down + m4.count .down := by
        have hc := congrArg (List.count .down) hw_sp
        have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).count .down = 0 := by decide
        rw [List.count_append, List.count_append, hst, add_zero, ← hmL_map, ← hmR_map,
          ← motzkinStepToStar_down, count_map_motzkinStepToStar, count_map_motzkinStepToStar,
          motzkinStepToStar_down, ← hR_cnt_d, hRpost_eq, List.count_append] at hc
        have hy_eq : L.count .down = y := rfl
        rw [hy_eq] at hc; clear * - hc; omega
      by_cases hm4_nil : m4 = []
      · have hm4_d : m4.count .down = 0 := by simp [hm4_nil]
        have hxd : x = w.count .down := by clear * - hw_d h0d hm4_d hyltx; omega
        have hqn := hxeq hxd
        have hlen_tot : k + 1 + (dIdx + 1 + ps.length + m4.length) = n - 1 := by
          have h1 : R.length = dIdx + 1 + ps.length + m4.length := by
            conv_lhs => rw [hR_sp, hRpost_eq]
            simp only [m3, List.length_append, List.length_singleton,
              List.length_take_of_le hd_lt.le]
            omega
          clear * - h1 hR_len hklt'; omega
        simp only [hm4_nil, List.length_nil, add_zero] at hlen_tot
        clear * - hqn hq1_val hlen_tot hs; omega
      · have hm4_hd : m4.head? = some .down := by
          rcases hps_max.2.1 with he | hh
          · exact absurd he hm4_nil
          · exact hh
        cases hm4_c : m4 with
        | nil => exact absurd hm4_c hm4_nil
        | cons c cs =>
          simp only [hm4_c, List.head?_cons, Option.some.injEq] at hm4_hd; subst hm4_hd
          have hm4_pos : 0 < (Combinatorics.MotzkinStep.down :: cs).count .down := by simp
          have hxlt : x < w.count .down := by
            rw [hm4_c] at hw_d; clear * - hw_d hm4_pos hyltx; omega
          obtain ⟨q₂, hq2_eq, hq21⟩ := hq2 hxlt
          have hps_pd0 : (ps.map motzkinStepToStar).countP
              (fun c ↦ c == .down || c == .star) = 0 := by
            rw [countP_pd_map_motzkinStepToStar, h0d]
          have hpre_pd : ((L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
              (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar) ++
              ps.map motzkinStepToStar).countP
              (fun c : StarMotzkinStep ↦ c == .down || c == .star) = x + 1 := by
            have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).countP
                (fun c ↦ c == .down || c == .star) = 1 := by decide
            rw [List.countP_append, hps_pd0, add_zero, List.countP_append, List.countP_append,
              countP_pd_map_motzkinStepToStar, hst, countP_pd_map_motzkinStepToStar,
              List.count_append]
            have hdn1 : ([Combinatorics.MotzkinStep.down]).count .down = 1 := by decide
            have hy_eq : L.count .down = y := rfl
            rw [hdn1, hd_cnt, hy_eq]; clear * - hyltx; omega
          have hnth_q2 : nthIndex (fun c ↦ c == .down || c == .star) w (x + 1) =
              some (k + 1 + dIdx + 1 + ps.length) := by
            have hw_m4 : w = ((L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
                (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar) ++
                ps.map motzkinStepToStar) ++
                [.down] ++ (cs.map motzkinStepToStar) := by
              rw [hw_sp, ← hmL_map, ← hmR_map, hR_sp, hRpost_eq, hm4_c,
                show Combinatorics.MotzkinStep.down :: cs = [.down] ++ cs from rfl]
              simp only [List.map_append, List.map_cons, List.map_nil,
                motzkinStepToStar_down, List.append_assoc]
            have h1 := nthIndex_append_cons (c := StarMotzkinStep.down)
              ((L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
                (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar) ++
                ps.map motzkinStepToStar)
              (cs.map motzkinStepToStar)
              (p := fun c : StarMotzkinStep ↦ c == .down || c == .star) (by decide)
            rw [← hw_m4, hpre_pd] at h1
            have hlen_p : ((L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
                (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar) ++
                ps.map motzkinStepToStar).length =
                k + 1 + dIdx + 1 + ps.length := by
              simp only [List.length_append, List.length_map, List.length_singleton,
                hL_len, m3, List.length_take_of_le hd_lt.le]
              omega
            rwa [hlen_p] at h1
          rw [show x + 2 = (x + 1) + 1 by omega, oneIndexedPos?_succ, hnth_q2] at hq2_eq
          have hq2_val : q₂ = k + 1 + dIdx + 1 + ps.length + 1 := Option.some.inj hq2_eq.symm
          clear * - hq1_val hq2_val hq21; omega
    · have hw_d : x < w.count .down := by
        have hc := congrArg (List.count .down) hw_sp
        have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).count .down = 0 := by decide
        rw [List.count_append, List.count_append, hst, add_zero, ← hmL_map, ← hmR_map,
          ← motzkinStepToStar_down, count_map_motzkinStepToStar, count_map_motzkinStepToStar,
          motzkinStepToStar_down, ← hR_cnt_d, hRpost_eq, List.count_append] at hc
        have hy_eq : L.count .down = y := rfl
        rw [hy_eq] at hc; clear * - hc hposd hyltx; omega
      obtain ⟨q₂, hq2_eq, hq21⟩ := hq2 hw_d
      have hidx_some : ∃ idx, nthIndex (· == .down) (ps.map motzkinStepToStar) 0 = some idx := by
        cases h : nthIndex (· == .down) (ps.map motzkinStepToStar) 0 with
        | some idx => exact ⟨idx, rfl⟩
        | none =>
          have := (nthIndex_eq_none_iff _ _ _).mp h
          rw [← List.count_eq_countP, ← motzkinStepToStar_down,
            count_map_motzkinStepToStar] at this
          clear * - hposd this; omega
      obtain ⟨idx, hidx⟩ := hidx_some
      have hidx_lt := nthIndex_lt_length hidx
      rw [List.length_map] at hidx_lt
      have hidx_pd : nthIndex (fun c ↦ c == .down || c == .star)
          (ps.map motzkinStepToStar) 0 = some idx := by
        obtain ⟨_, hpel, hpcnt⟩ := (nthIndex_eq_some_iff _ _ _ _).mp hidx
        rw [nthIndex_eq_some_iff]
        refine ⟨by simp [hidx_lt], ?_, ?_⟩
        · simp only [beq_iff_eq] at hpel; simp [hpel]
        · rw [← List.map_take, countP_pd_map_motzkinStepToStar]
          rw [← List.map_take, ← List.count_eq_countP, ← motzkinStepToStar_down,
            count_map_motzkinStepToStar] at hpcnt
          exact hpcnt
      have hpre_pd : (L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
          (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar).countP
          (fun c : StarMotzkinStep ↦ c == .down || c == .star) = x + 1 := by
        have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).countP
            (fun c ↦ c == .down || c == .star) = 1 := by decide
        rw [List.countP_append, List.countP_append, countP_pd_map_motzkinStepToStar, hst,
          countP_pd_map_motzkinStepToStar, List.count_append]
        have hdn1 : ([Combinatorics.MotzkinStep.down]).count .down = 1 := by decide
        have hy_eq : L.count .down = y := rfl
        rw [hdn1, hd_cnt, hy_eq]; clear * - hyltx; omega
      have hnth_q2 : nthIndex (fun c ↦ c == .down || c == .star) w (x + 1) =
          some (k + 1 + dIdx + 1 + idx) := by
        have h1 := nthIndex_append_right
          (L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
            (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar)
          (ps.map motzkinStepToStar) hidx_pd
        rw [hpre_pd, add_zero] at h1
        have hw_ps : w = ((L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
            (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar) ++
            ps.map motzkinStepToStar) ++
            m4.map motzkinStepToStar := by
          rw [hw_sp, ← hmL_map, ← hmR_map, hR_sp, hRpost_eq]
          simp only [List.map_append, List.append_assoc]
        have hlen_p : (L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
            (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar).length =
            k + 1 + dIdx + 1 := by
          simp only [List.length_append, List.length_map, List.length_singleton,
            hL_len, m3, List.length_take_of_le hd_lt.le]
          omega
        rw [hlen_p] at h1; rw [hw_ps]; exact nthIndex_append_left h1
      rw [show x + 2 = (x + 1) + 1 by omega, oneIndexedPos?_succ, hnth_q2] at hq2_eq
      have hq2_val : q₂ = k + 1 + dIdx + 1 + idx + 1 := Option.some.inj hq2_eq.symm
      have heq_idx : idx = s - 1 := by clear * - hq1_val hq2_val hq21 hs; omega
      subst heq_idx; exact ⟨hidx, hidx_lt⟩
  -- Length relations:
  have hlen_sum : (m1 ++ m2 ++ m3 ++ m4).length + pr.length + ps.length + 4 = n := by
    have hLR_len := congrArg List.length hLR_full
    simp only [List.length_append, length_reverseMotzkinList, List.length_singleton] at hLR_len
    simp only [List.length_append]
    clear * - hLR_len hL_len hR_len hklt'; omega
  have hpr_ge : r - 1 ≤ pr.length :=
    ballot_len_ge_pred (ofBallotList pr rfl hpr_max.1 hpr_ballot)
  have hps_ge : s - 1 ≤ ps.length :=
    ballot_len_ge_pred (ofBallotList ps rfl hps_max.1 hps_ballot)
  have hi_le : (m1 ++ m2 ++ m3 ++ m4).length ≤ n - 2 - s - r := by
    by_cases hrs2 : r = 1 ∧ s = 1
    · rcases hrs2 with ⟨rfl, rfl⟩
      have hpr0 : pr.length = 0 :=
        ballot_one_len_zero (ofBallotList pr rfl hpr_max.1 hpr_ballot)
      have hps0 : ps.length = 0 :=
        ballot_one_len_zero (ofBallotList ps rfl hps_max.1 hps_ballot)
      clear * - hlen_sum hpr0 hps0; omega
    · clear * - hlen_sum hpr_ge hps_ge hr hs hrs2; omega
  have hps_len_eq : ps.length = n - 4 - (m1 ++ m2 ++ m3 ++ m4).length - pr.length := by
    clear * - hlen_sum; omega
  have hl_bounds : r - 1 ≤ pr.length ∧
      pr.length ≤ (n - 4 - (m1 ++ m2 ++ m3 ++ m4).length) - s + 1 := by
    refine ⟨hpr_ge, ?_⟩
    by_cases hs1 : s = 1
    · subst hs1
      have hps0 : ps.length = 0 :=
        ballot_one_len_zero (ofBallotList ps rfl hps_max.1 hps_ballot)
      clear * - hlen_sum hps0; omega
    · clear * - hlen_sum hps_ge hs hs1; omega
  have hex_eq : extractRSHit1Pieces hn1 D.1 = ⟨m1, m2, m3, m4, pr, ps⟩ := by
    unfold extractRSHit1Pieces
    simp only [show (starMotzkinOfDyck hn1 D.1).1 = w from rfl, hk_head,
      show eraseStars (w.take k) = L from rfl, show eraseStars (w.drop (k + 1)) = R from rfl,
      show L.count .up = x from rfl, show L.count .down = y from rfl,
      huIdx, hdIdx, Option.getD_some]
    rfl
  dsimp only; rw [hex_eq]; dsimp only
  refine ⟨hn_bound, hi_le, by simp only [List.length_append]; omega, hM_motz, hpr_max.1,
    hpr_ballot, hps_len_eq, hps_max.1, hps_len_eq ▸ hps_ballot, hl_bounds, hw_eq,
    hm1_rev ▸ hpr_max.2.1, fun hposd ↦ ?_, hps_max.2.1, hm1_u, hm3_d⟩
  rw [hm1_rev]
  apply hpr_max.2.2
  rw [count_reverseMotzkinList_up, count_reverseMotzkinList_down]; omega

/-! ### Inverse construction of a one-return path from $(i, j, M, P)$ -/

private def rSHit1P0 (Mleft : List Combinatorics.MotzkinStep) : ℕ :=
  match Mleft.count .down with
  | 0 => 0
  | k + 1 => match nthIndex (· == .up) Mleft k with | some idx => idx + 1 | none => Mleft.length

private def rSHit1QRel (Mleft Mright : List Combinatorics.MotzkinStep) : ℕ :=
  match nthIndex (· == .down) Mright (Mleft.count .up - Mleft.count .down) with
  | some idx => idx | none => Mright.length

/-- Left and right step lists around `.star` constructed in the inverse one-return bijection. -/
def buildRSHit1Sides (j0 : ℕ) (M pr ps : List Combinatorics.MotzkinStep) :
    List Combinatorics.MotzkinStep × List Combinatorics.MotzkinStep :=
  let Mleft := M.take j0; let Mright := M.drop j0
  let p0 := rSHit1P0 Mleft; let qRel := rSHit1QRel Mleft Mright
  (Mleft.take p0 ++ reverseMotzkinList pr ++ [.up] ++ Mleft.drop p0,
    Mright.take qRel ++ [.down] ++ ps ++ Mright.drop qRel)

theorem buildRSHit1Sides_def (j0 : ℕ) (M pr ps : List Combinatorics.MotzkinStep) :
    buildRSHit1Sides j0 M pr ps =
      let Mleft := M.take j0; let Mright := M.drop j0
      let p0 := match Mleft.count .down with
        | 0 => 0
        | k + 1 =>
          match nthIndex (· == .up) Mleft k with | some idx => idx + 1 | none => Mleft.length
      let qRel := match nthIndex (· == .down) Mright (Mleft.count .up - Mleft.count .down) with
        | some idx => idx | none => Mright.length
      (Mleft.take p0 ++ reverseMotzkinList pr ++ [.up] ++ Mleft.drop p0,
        Mright.take qRel ++ [.down] ++ ps ++ Mright.drop qRel) := by
  unfold buildRSHit1Sides rSHit1P0 rSHit1QRel; rfl

private lemma buildRSHit1Sides_spec {n r s i l j0 : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s + 2 ≤ n) (hi : i ≤ n - 2 - s - r)
    (hj0 : j0 ≤ i) {M pr ps : List Combinatorics.MotzkinStep}
    (hM_len : M.length = i) (hM_m : IsMotzkinStepList M)
    (hpr_len : pr.length = l) (hpr_m : IsMotzkinStepList pr) (hpr_b : IsMotzkinBallotList l r pr)
    (hps_len : ps.length = n - 4 - i - l) (hps_m : IsMotzkinStepList ps)
    (hps_b : IsMotzkinBallotList (n - 4 - i - l) s ps) (hl_le : l + (s - 1) ≤ n - 4 - i) :
    let sides := buildRSHit1Sides j0 M pr ps
    let w := sides.1.map motzkinStepToStar ++ [.star] ++ sides.2.map motzkinStepToStar
    (w.length = n - 1 ∧ IsStarMotzkinList w) ∧
      ∀ (hlen : w.length = n - 1) (hsm : IsStarMotzkinList w),
        let D := dyckOfStarMotzkin (by omega : 1 ≤ n) ⟨w, hlen, hsm⟩
        IsDyckSingleStar n r s D ∧ returnsCount D = 1 ∧
          let recP := extractRSHit1Pieces (by omega) D
          recP.pr = pr ∧ recP.ps = ps ∧
            recP.m1 ++ recP.m2 ++ recP.m3 ++ recP.m4 = M ∧
            recP.m1.length + recP.m2.length = j0 := by
  set Mleft := M.take j0
  set Mright := M.drop j0
  have hMleft_len : Mleft.length = j0 := List.length_take_of_le (by omega)
  have hMright_len : Mright.length = i - j0 := by simp [Mright, hM_len]
  have hM_sp : M = Mleft ++ Mright := (List.take_append_drop j0 M).symm
  set xb := Mleft.count .up
  set yb := Mleft.count .down
  have hyb_le_xb : yb ≤ xb := ((isMotzkinStepList_iff M).mp hM_m).1 j0 (by omega)
  have hM_bal : Mleft.count .up + Mright.count .up = Mleft.count .down + Mright.count .down := by
    have := ((isMotzkinStepList_iff M).mp hM_m).2
    rwa [hM_sp, List.count_append, List.count_append] at this
  set p0 := rSHit1P0 Mleft
  set qRel := rSHit1QRel Mleft Mright
  set m1 := Mleft.take p0
  set m2 := Mleft.drop p0
  set m3 := Mright.take qRel
  set m4 := Mright.drop qRel
  have hp0_props : p0 ≤ Mleft.length ∧ m1.count .up = yb ∧
      (reverseMotzkinList m1 = [] ∨ (reverseMotzkinList m1).head? = some .down) := by
    rcases Nat.eq_zero_or_pos yb with hyb | hyb_pos
    · have hp0_z : p0 = 0 := by unfold p0 rSHit1P0; rw [show Mleft.count .down = 0 from hyb]
      simp [m1, hp0_z, hyb, reverseMotzkinList_def]
    · obtain ⟨k, hyb⟩ := Nat.exists_eq_succ_of_ne_zero hyb_pos.ne'
      have hk_lt_xb : k < Mleft.count .up := by omega
      cases hnth : nthIndex (· == .up) Mleft k with
      | none =>
        have := (nthIndex_eq_none_iff _ _ _).mp hnth; rw [← List.count_eq_countP] at this; omega
      | some idx =>
        have hp0_eq : p0 = idx + 1 := by
          unfold p0 rSHit1P0; rw [show Mleft.count .down = k + 1 from hyb]; dsimp only; rw [hnth]
        have hlt := nthIndex_lt_length hnth
        have hel : Mleft[idx]'hlt = .up := by simpa using getElem_of_nthIndex hnth
        have hcnt : (Mleft.take idx).count .up = k := by
          simpa [List.count_eq_countP] using countP_take_of_nthIndex hnth
        have hm1_sp : m1 = Mleft.take idx ++ [.up] := by
          dsimp only [m1]; rw [hp0_eq, List.take_add_one, List.getElem?_eq_getElem hlt,
            Option.toList_some, hel]
        refine ⟨by omega, ?_, Or.inr ?_⟩
        · have hup1 : ([Combinatorics.MotzkinStep.up]).count .up = 1 := rfl
          rw [hm1_sp, List.count_append, hcnt, hup1, hyb]
        · rw [hm1_sp, reverseMotzkinList_append, reverseMotzkinList_singleton_up]; rfl
  have hqRel_props : qRel ≤ Mright.length ∧ m3.count .down = xb - yb ∧
      (m4 = [] ∨ m4.head? = some .down) ∧
      (m4 = [] → xb - yb = Mright.count .down) := by
    have hdiff_le : xb - yb ≤ Mright.count .down := by omega
    cases hnth : nthIndex (· == .down) Mright (xb - yb) with
    | none =>
      have hge := (nthIndex_eq_none_iff _ _ _).mp hnth; rw [← List.count_eq_countP] at hge
      have hq_eq : qRel = Mright.length := by unfold qRel rSHit1QRel; simp [xb, yb, hnth]
      refine ⟨by omega, ?_, Or.inl (by simp [m4, hq_eq]), fun _ ↦ by omega⟩
      dsimp only [m3]; rw [hq_eq, List.take_length]; omega
    | some idx =>
      have hq_eq : qRel = idx := by unfold qRel rSHit1QRel; simp [xb, yb, hnth]
      have hlt := nthIndex_lt_length hnth
      have hel : Mright[idx]'hlt = .down := by simpa using getElem_of_nthIndex hnth
      have hcnt : (Mright.take idx).count .down = xb - yb := by
        simpa [List.count_eq_countP] using countP_take_of_nthIndex hnth
      have hm4_eq : m4 = .down :: Mright.drop (idx + 1) := by
        dsimp only [m4]; rw [hq_eq, List.drop_eq_getElem_cons hlt, hel]
      exact ⟨by omega, by dsimp only [m3]; rwa [hq_eq], Or.inr (by simp [hm4_eq]),
        fun hnil ↦ by simp [hm4_eq] at hnil⟩
  have hm12_eq : m1 ++ m2 = Mleft := List.take_append_drop p0 Mleft
  have hm34_eq : m3 ++ m4 = Mright := List.take_append_drop qRel Mright
  have hM1234 : m1 ++ m2 ++ m3 ++ m4 = M := by rw [hm12_eq, List.append_assoc, hm34_eq, ← hM_sp]
  set L := m1 ++ reverseMotzkinList pr ++ [.up] ++ m2
  set R := m3 ++ [.down] ++ ps ++ m4
  set w := L.map motzkinStepToStar ++ [.star] ++ R.map motzkinStepToStar
  have hL_len : L.length = j0 + l + 1 := by
    have := congrArg List.length hm12_eq
    simp only [L, List.length_append, length_reverseMotzkinList, List.length_singleton,
      hpr_len, hMleft_len] at this ⊢; omega
  have hR_len : R.length = (i - j0) + (n - 4 - i - l) + 1 := by
    have := congrArg List.length hm34_eq
    simp only [R, List.length_append, List.length_singleton, hps_len, hMright_len] at this ⊢; omega
  have hw_len : w.length = n - 1 := by
    simp only [w, List.length_append, List.length_map, List.length_singleton, hL_len, hR_len]; omega
  have hLR_motz : IsMotzkinStepList (L ++ R) := by
    have hM' := hM_m; rw [← hM1234] at hM'
    have h1 : IsMotzkinStepList (m1 ++ [.up] ++ (m2 ++ m3) ++ [.down] ++ m4) :=
      isMotzkinStepList_insert_up_down (by simpa only [List.append_assoc] using hM')
    have h2 : IsMotzkinStepList
        (m1 ++ reverseMotzkinList pr ++ ([.up] ++ (m2 ++ m3) ++ [.down] ++ m4)) :=
      (isMotzkinStepList_append_insert m1 (reverseMotzkinList pr) _
        (isMotzkinStepList_reverseMotzkinList hpr_m)).mpr
        (by simpa only [List.append_assoc] using h1)
    have h3 : IsMotzkinStepList
        ((m1 ++ reverseMotzkinList pr ++ [.up] ++ m2 ++ m3 ++ [.down]) ++ ps ++ m4) :=
      (isMotzkinStepList_append_insert _ ps m4 hps_m).mpr
        (by simpa only [List.append_assoc] using h2)
    simpa only [L, R, List.append_assoc] using h3
  have hw_sm : IsStarMotzkinList w := by
    rw [isStarMotzkinList_iff]
    have her : eraseStars w = L ++ R := by
      simp only [w, eraseStars_append, eraseStars_map_motzkinStepToStar]
      have hst : eraseStars [.star] = [] := by simp [eraseStars_def]
      rw [hst, List.append_nil]
    rwa [her]
  change (w.length = n - 1 ∧ IsStarMotzkinList w) ∧ _
  refine ⟨⟨hw_len, hw_sm⟩, fun _ _ ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  set Mword : StarMotzkinWord (n - 1) := ⟨w, hw_len, hw_sm⟩
  set D := dyckOfStarMotzkin hn1 Mword
  have hsym : starMotzkinOfDyck hn1 D = Mword := starMotzkinOfDyck_dyckOfStarMotzkin hn1 Mword
  have hsi : starIndices w = [L.length] := by
    simpa only [List.length_map] using starIndices_append_singleton_star
      (count_star_map_motzkinStepToStar L) (count_star_map_motzkinStepToStar R)
  have hstar1 : w.count .star = 1 := by
    rw [← starIndices_length, hsi]; rfl
  have htake_L : w.take L.length = L.map motzkinStepToStar := by
    rw [show w = L.map motzkinStepToStar ++ ([.star] ++ R.map motzkinStepToStar) from
      List.append_assoc _ _ _, List.take_left' (by simp)]
  have hdrop_R : w.drop (L.length + 1) = R.map motzkinStepToStar := by
    rw [show w = (L.map motzkinStepToStar ++ [.star]) ++ R.map motzkinStepToStar from rfl,
      List.drop_left' (by simp)]
  have hpr_bal : pr.count .up = pr.count .down := ((isMotzkinStepList_iff _).mp hpr_m).2
  have hps_bal : ps.count .up = ps.count .down := ((isMotzkinStepList_iff _).mp hps_m).2
  have hL_u : L.count .up = xb + pr.count .down + 1 := by
    have hm12_u := congrArg (List.count .up) hm12_eq
    have hup1 : ([Combinatorics.MotzkinStep.up]).count .up = 1 := by decide
    simp only [L, List.count_append, count_reverseMotzkinList_up, hup1] at hm12_u ⊢; omega
  have hL_d : L.count .down = yb + pr.count .down := by
    have hm12_d := congrArg (List.count .down) hm12_eq
    have hup0 : ([Combinatorics.MotzkinStep.up]).count .down = 0 := by decide
    simp only [L, List.count_append, count_reverseMotzkinList_down, hpr_bal, hup0] at hm12_d ⊢
    omega
  have hx_w : (w.take L.length).count .up = L.count .up := by
    rw [htake_L, ← motzkinStepToStar_up, count_map_motzkinStepToStar]
  have hy_w : (w.take L.length).count .down = L.count .down := by
    rw [htake_L, ← motzkinStepToStar_down, count_map_motzkinStepToStar]
  have hret1 : returnsCount D = 1 := by
    rw [returnsCount_eq_one_iff_yStat_lt_xStat hn1 D (by rw [hsym]; exact hstar1),
      xStat_def, yStat_def, hsym]
    have h0 : (starIndices w)[0]? = some L.length := by simp [hsi]
    rw [countBeforeStar_of_getElem? h0, countBeforeStar_of_getElem? h0, hx_w, hy_w]; omega
  -- Key recovery equations for `extractRSHit1Pieces`:
  have hu_nth_L : nthIndex (· == .up) L (L.count .down) =
      some (m1 ++ reverseMotzkinList pr).length := by
    have hc : (m1 ++ reverseMotzkinList pr).count .up = L.count .down := by
      rw [List.count_append, count_reverseMotzkinList_up, hp0_props.2.1, hL_d]
    rw [← hc]
    exact nthIndex_motzkin_append_cons (a := m1 ++ reverseMotzkinList pr) (b := m2) (s := .up)
  have hd_nth_R : nthIndex (· == .down) R (L.count .up - 1 - L.count .down) = some m3.length := by
    have hc : m3.count .down = L.count .up - 1 - L.count .down := by
      rw [hqRel_props.2.1, hL_u, hL_d]; omega
    rw [← hc]
    simpa [R, List.append_assoc] using
      nthIndex_motzkin_append_cons (a := m3) (b := ps ++ m4) (s := .down)
  have hex_rec : let recP := extractRSHit1Pieces hn1 D
      recP.pr = pr ∧ recP.ps = ps ∧
        recP.m1 ++ recP.m2 ++ recP.m3 ++ recP.m4 = M ∧
        recP.m1.length + recP.m2.length = j0 := by
    unfold extractRSHit1Pieces
    have hk_hd : (starIndices (starMotzkinOfDyck hn1 D).1).headD 0 = L.length := by
      rw [hsym, List.headD_eq_head?]; change (starIndices w).head?.getD 0 = L.length
      rw [hsi]; rfl
    have herL : eraseStars ((starMotzkinOfDyck hn1 D).1.take L.length) = L := by
      rw [hsym]; change eraseStars (w.take L.length) = L
      rw [htake_L, eraseStars_map_motzkinStepToStar]
    have herR : eraseStars ((starMotzkinOfDyck hn1 D).1.drop (L.length + 1)) = R := by
      rw [hsym]; change eraseStars (w.drop (L.length + 1)) = R
      rw [hdrop_R, eraseStars_map_motzkinStepToStar]
    dsimp only
    rw [hk_hd, herL, herR, hu_nth_L, hd_nth_R]
    simp only [Option.getD_some]
    have hL_take : L.take (m1 ++ reverseMotzkinList pr).length = m1 ++ reverseMotzkinList pr := by
      dsimp only [L]; rw [List.append_assoc, List.take_left]
    have hL_drop : L.drop ((m1 ++ reverseMotzkinList pr).length + 1) = m2 := by
      have : L = ((m1 ++ reverseMotzkinList pr) ++ [.up]) ++ m2 := rfl
      rw [this, show (m1 ++ reverseMotzkinList pr).length + 1 =
        ((m1 ++ reverseMotzkinList pr) ++ [Combinatorics.MotzkinStep.up]).length by
          simp [List.length_append]; omega,
        List.drop_left]
    have hR_take : R.take m3.length = m3 := by
      dsimp only [R]; rw [List.append_assoc, List.append_assoc, List.take_left]
    have hR_drop : R.drop (m3.length + 1) = ps ++ m4 := by
      have : R = (m3 ++ [.down]) ++ (ps ++ m4) := by simp [R, List.append_assoc]
      rw [this, show m3.length + 1 = (m3 ++ [Combinatorics.MotzkinStep.down]).length by simp,
        List.drop_left]
    rw [hL_take, hL_drop, hR_take, hR_drop]
    have hrev_Lpre : reverseMotzkinList (m1 ++ reverseMotzkinList pr) =
        pr ++ reverseMotzkinList m1 := by
      rw [reverseMotzkinList_append, reverseMotzkinList_reverseMotzkinList]
    have hmax_pr : maxMotzkinPrefixLen (pr ++ reverseMotzkinList m1) = pr.length :=
      maxMotzkinPrefixLen_append_of_head_down_or_nil hpr_m hp0_props.2.2
    have hmax_ps : maxMotzkinPrefixLen (ps ++ m4) = ps.length :=
      maxMotzkinPrefixLen_append_of_head_down_or_nil hps_m hqRel_props.2.2.1
    rw [hrev_Lpre, hmax_pr, hmax_ps, List.take_left, List.drop_left,
      reverseMotzkinList_reverseMotzkinList, List.take_left, List.drop_left]
    exact ⟨rfl, rfl, hM1234, by simpa [hMleft_len] using congrArg List.length hm12_eq⟩
  have hss_D : IsDyckSingleStar n r s D := by
    refine (isDyckSingleStar_iff_starMotzkin (r := r) (s := s) hn1 Mword hstar1 hsi).mpr ?_
    change (∃ p₁, oneIndexedPos? (fun c ↦ c == .up || c == .star) w
          ((w.take L.length).count .down + 1) = some p₁ ∧ _) ∧
        (∃ q₁, oneIndexedPos? (fun c ↦ c == .down || c == .star) w
          ((w.take L.length).count .up + 1) = some q₁ ∧ _)
    rw [hx_w, hy_w]
    have hp1_nth : nthIndex (fun c ↦ c == .up || c == .star) w (L.count .down) =
        some (m1.length + l) := by
      have hsub : nthIndex (fun c ↦ c == .up || c == .star) (L.map motzkinStepToStar)
          (L.count .down) = some (m1.length + l) := by
        have hlen_mp : (m1 ++ reverseMotzkinList pr).length = m1.length + l := by simp [hpr_len]
        have hu' := hu_nth_L; rw [hlen_mp] at hu'
        obtain ⟨hlt_u, hel_u, hcnt_u⟩ := (nthIndex_eq_some_iff _ _ _ _).mp hu'
        rw [nthIndex_eq_some_iff]
        refine ⟨by simp [hlt_u], ?_, ?_⟩
        · simp only [beq_iff_eq] at hel_u; simp [hel_u]
        · rw [← List.map_take, countP_pu_map_motzkinStepToStar, List.count_eq_countP]
          exact hcnt_u
      have hwL : w = L.map motzkinStepToStar ++ ([.star] ++ R.map motzkinStepToStar) :=
        List.append_assoc _ _ _
      rw [hwL]; exact nthIndex_append_left hsub
    have hq1_nth : nthIndex (fun c ↦ c == .down || c == .star) w (L.count .up) =
        some (L.length + 1 + m3.length) := by
      obtain ⟨hlt_d, hel_d, hcnt_d⟩ := (nthIndex_eq_some_iff _ _ _ _).mp hd_nth_R
      have hsub : nthIndex (fun c ↦ c == .down || c == .star) (R.map motzkinStepToStar)
          (L.count .up - 1 - L.count .down) = some m3.length := by
        rw [nthIndex_eq_some_iff]
        refine ⟨by simp [hlt_d], ?_, ?_⟩
        · simp only [beq_iff_eq] at hel_d; simp [hel_d]
        · rw [← List.map_take, countP_pd_map_motzkinStepToStar, List.count_eq_countP]
          exact hcnt_d
      have hpre_pd : (L.map motzkinStepToStar ++ [StarMotzkinStep.star]).countP
          (fun c ↦ c == .down || c == .star) = L.count .down + 1 := by
        have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).countP
            (fun c ↦ c == .down || c == .star) = 1 := by decide
        rw [List.countP_append, countP_pd_map_motzkinStepToStar, hst]
      have h1 := nthIndex_append_right (L.map motzkinStepToStar ++ [.star])
        (R.map motzkinStepToStar) hsub
      rw [hpre_pd, show L.count .down + 1 + (L.count .up - 1 - L.count .down) = L.count .up by
        omega, show (L.map motzkinStepToStar ++ [StarMotzkinStep.star]).length = L.length + 1 by
        simp] at h1
      exact h1
    refine ⟨⟨m1.length + l + 1, by rw [oneIndexedPos?_succ, hp1_nth]; simp, fun hy0 ↦ ?_,
      fun hypos ↦ ?_⟩, ⟨L.length + 1 + m3.length + 1,
      by rw [oneIndexedPos?_succ, hq1_nth]; simp, fun hxlt ↦ ?_, fun hxeq ↦ ?_⟩⟩
    · have hyb0 : yb = 0 := by omega
      have hprd0 : pr.count .down = 0 := by omega
      have hp0_z : m1.length = 0 := by
        have : p0 = 0 := by unfold p0 rSHit1P0; rw [show Mleft.count .down = 0 from hyb0]
        simp [m1, this]
      rw [isMotzkinBallotList_iff] at hpr_b
      rcases hpr_b.2 with ⟨hl_eq, _⟩ | ⟨hle_r, _, hdown_pr⟩
      · omega
      · exact absurd (List.count_pos_iff.mpr (List.mem_of_getElem? hdown_pr)) (by omega)
    · rw [isMotzkinBallotList_iff] at hpr_b
      rcases hpr_b.2 with ⟨hl_eq, hall_lvl⟩ | ⟨hle_r, hno_d, hdown_pr⟩
      · have hprd0 : pr.count .down = 0 :=
          List.count_eq_zero.mpr fun hm ↦ by cases hall_lvl .down hm
        have hyb_pos : 0 < yb := by omega
        obtain ⟨k, hk_yb⟩ := Nat.exists_eq_add_of_le' hyb_pos
        have hk_lt_xb : k < Mleft.count .up := by omega
        cases hnth_u : nthIndex (· == .up) Mleft k with
        | none =>
          have := (nthIndex_eq_none_iff _ _ _).mp hnth_u
          rw [← List.count_eq_countP] at this; omega
        | some idx =>
          have hp0_eq : p0 = idx + 1 := by
            unfold p0 rSHit1P0; rw [show Mleft.count .down = k + 1 from hk_yb]; dsimp only
            rw [hnth_u]
          have hlt_i := nthIndex_lt_length hnth_u
          have hel_i : Mleft[idx]'hlt_i = .up := by simpa using getElem_of_nthIndex hnth_u
          have hcnt_i : (Mleft.take idx).count .up = k := by
            simpa [List.count_eq_countP] using countP_take_of_nthIndex hnth_u
          have hm1_len : m1.length = idx + 1 := by
            dsimp only [m1]; rw [hp0_eq, List.length_take_of_le (by omega)]
          have hnth_p2 : nthIndex (· == .up) w (L.count .down - 1) = some idx := by
            have hsub : nthIndex (· == .up) (m1.map motzkinStepToStar) k = some idx := by
              rw [nthIndex_eq_some_iff]
              refine ⟨by simp [hm1_len], ?_, ?_⟩
              · have hm1g : m1[idx]'(by omega) = Mleft[idx]'hlt_i := List.getElem_take
                simp [hm1g, hel_i]
              · have hmt : m1.take idx = Mleft.take idx := by
                  dsimp only [m1]; rw [hp0_eq, List.take_take, min_eq_left (by omega)]
                rw [← List.map_take, hmt, ← List.count_eq_countP, ← motzkinStepToStar_up,
                  count_map_motzkinStepToStar, hcnt_i]
            have hly : L.count .down - 1 = k := by omega
            have hw_m1 : w = m1.map motzkinStepToStar ++
                ((reverseMotzkinList pr ++ [Combinatorics.MotzkinStep.up] ++ m2).map
                  motzkinStepToStar ++ [.star] ++ R.map motzkinStepToStar) := by
              simp [w, L, List.map_append, List.append_assoc]
            rw [hly, hw_m1]; exact nthIndex_append_left hsub
          refine ⟨idx + 1, ?_, by omega⟩
          rw [show L.count .down = (L.count .down - 1) + 1 by omega, oneIndexedPos?_succ, hnth_p2]
          simp
      · have hr_lt : l - r < (reverseMotzkinList pr).length := by simp [hpr_len]; omega
        have hrev_b0 := (isReverseMotzkinBallotList_reverseMotzkinList_iff (k := r) hpr_len).mpr
          ((isMotzkinBallotList_iff l r pr).mpr ⟨hr, Or.inr ⟨hle_r, hno_d, hdown_pr⟩⟩)
        rw [isReverseMotzkinBallotList_iff l r _ (by simp [hpr_len])] at hrev_b0
        have hr_up : (reverseMotzkinList pr)[l - r]'hr_lt = .up := by
          rcases hrev_b0.2 with ⟨_, _⟩ | ⟨_, hget, _⟩
          · omega
          · exact Option.some.inj (by rwa [List.getElem?_eq_getElem hr_lt] at hget)
        have hr_cnt : ((reverseMotzkinList pr).take (l - r)).count .up = pr.count .down - 1 := by
          rcases hrev_b0.2 with ⟨_, _⟩ | ⟨_, _, hno_u⟩
          · omega
          · have hdrop0 : ((reverseMotzkinList pr).drop (l - r + 1)).count .up = 0 :=
              List.count_eq_zero.mpr fun hm ↦ by
                obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp hm
                have ht' : l - r + 1 + t < (reverseMotzkinList pr).length := by
                  simp [hpr_len] at ht ⊢; omega
                exact hno_u (l - r + 1 + t) (by omega)
                  (by rw [List.getElem?_eq_getElem ht']; simpa using heq)
            have hsp := congrArg (List.count .up)
              (List.take_append_drop (l - r + 1) (reverseMotzkinList pr))
            rw [List.count_append, List.take_add_one, List.getElem?_eq_getElem hr_lt,
              Option.toList_some, List.count_append, List.count_singleton, hr_up, hdrop0,
              count_reverseMotzkinList_up] at hsp
            simp only [beq_self_eq_true, ↓reduceIte] at hsp; omega
        have hsub : nthIndex (· == .up) ((reverseMotzkinList pr).map motzkinStepToStar)
            (pr.count .down - 1) = some (l - r) := by
          rw [nthIndex_eq_some_iff]
          have hr_lt' : l - r < ((reverseMotzkinList pr).map motzkinStepToStar).length := by
            rw [List.length_map]; exact hr_lt
          refine ⟨hr_lt', by simp [hr_up], ?_⟩
          rw [← List.map_take, ← List.count_eq_countP, ← motzkinStepToStar_up,
            count_map_motzkinStepToStar, hr_cnt]
        have h1 := nthIndex_append_right (m1.map motzkinStepToStar)
          ((reverseMotzkinList pr).map motzkinStepToStar) hsub
        have hc_m1 : (m1.map motzkinStepToStar).countP (· == .up) + (pr.count .down - 1) =
            L.count .down - 1 := by
          rw [← List.count_eq_countP, ← motzkinStepToStar_up, count_map_motzkinStepToStar,
            hp0_props.2.1, hL_d]
          have := List.count_pos_iff.mpr (List.mem_of_getElem? hdown_pr); omega
        rw [hc_m1, List.length_map] at h1
        have hw_sp' : w = (m1.map motzkinStepToStar ++
            (reverseMotzkinList pr).map motzkinStepToStar) ++
            (([Combinatorics.MotzkinStep.up] ++ m2).map motzkinStepToStar ++
              [.star] ++ R.map motzkinStepToStar) := by
          simp [w, L, List.map_append, List.append_assoc]
        have hnth_w : nthIndex (· == .up) w (L.count .down - 1) = some (m1.length + (l - r)) := by
          rw [hw_sp']; exact nthIndex_append_left h1
        refine ⟨m1.length + (l - r) + 1, ?_, by omega⟩
        rw [show L.count .down = (L.count .down - 1) + 1 by omega, oneIndexedPos?_succ, hnth_w]
        simp
    · rw [isMotzkinBallotList_iff] at hps_b
      rcases hps_b.2 with ⟨hps_eq, hall_lvl⟩ | ⟨hle_s, hno_d, hdown_ps⟩
      · have hpsd0 : ps.count .down = 0 :=
          List.count_eq_zero.mpr fun hm ↦ by cases hall_lvl .down hm
        have hm4_ne : m4 ≠ [] := fun hnil ↦ by
          have heq_m4 := hqRel_props.2.2.2 hnil
          have hw_d : w.count .down = L.count .down + m3.count .down + 1 + ps.count .down +
              m4.count .down := by
            have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).count .down = 0 := by decide
            have hdn1 : ([Combinatorics.MotzkinStep.down]).count .down = 1 := by decide
            rw [show w = L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
                R.map motzkinStepToStar from rfl,
              List.count_append, List.count_append, hst, add_zero, ← motzkinStepToStar_down,
              count_map_motzkinStepToStar, count_map_motzkinStepToStar]
            simp only [R, List.count_append, hdn1]; omega
          have hm34_d := congrArg (List.count .down) hm34_eq
          rw [hnil, List.append_nil] at hm34_d
          change L.count .up < w.count .down at hxlt
          simp only [hnil, List.count_nil, hpsd0, hL_d, hL_u] at hw_d hxlt
          clear * - heq_m4 hw_d hm34_d hxlt hqRel_props hyb_le_xb; omega
        have hm4_hd : m4.head? = some .down := hqRel_props.2.2.1.resolve_left hm4_ne
        cases hm4_c : m4 with
        | nil => exact absurd hm4_c hm4_ne
        | cons c cs =>
          simp only [hm4_c, List.head?_cons, Option.some.injEq] at hm4_hd; subst hm4_hd
          have hpre_pd : ((L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
              (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar) ++
              ps.map motzkinStepToStar).countP
              (fun c : StarMotzkinStep ↦ c == .down || c == .star) = L.count .up + 1 := by
            have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).countP
                (fun c ↦ c == .down || c == .star) = 1 := by decide
            have hdn1 : ([Combinatorics.MotzkinStep.down]).count .down = 1 := by decide
            rw [List.countP_append, countP_pd_map_motzkinStepToStar, hpsd0, add_zero,
              List.countP_append, List.countP_append, countP_pd_map_motzkinStepToStar, hst,
              countP_pd_map_motzkinStepToStar, hL_d, List.count_append, hdn1, hqRel_props.2.1,
              hL_u]
            omega
          have hw_m4 : w = ((L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
              (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar) ++
              ps.map motzkinStepToStar) ++
              [.down] ++ cs.map motzkinStepToStar := by
            simp only [w, R, hm4_c,
              show Combinatorics.MotzkinStep.down :: cs = [.down] ++ cs from rfl,
              List.map_append, List.map_cons, List.map_nil,
              motzkinStepToStar_down, List.append_assoc]
          have h1 := nthIndex_append_cons (c := StarMotzkinStep.down)
            ((L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
              (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar) ++
              ps.map motzkinStepToStar)
            (cs.map motzkinStepToStar)
            (p := fun c : StarMotzkinStep ↦ c == .down || c == .star) (by decide)
          rw [← hw_m4, hpre_pd] at h1
          have hlen_p : ((L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
              (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar) ++
              ps.map motzkinStepToStar).length =
              L.length + 1 + m3.length + 1 + ps.length := by simp; omega
          rw [hlen_p] at h1
          refine ⟨L.length + 1 + m3.length + 1 + ps.length + 1, ?_, by omega⟩
          rw [show L.count .up + 2 = (L.count .up + 1) + 1 by omega, oneIndexedPos?_succ, h1]
          simp
      · have hs_lt : s - 1 < ps.length := by omega
        have hs_dn : ps[s - 1]'hs_lt = .down :=
          Option.some.inj (by rwa [List.getElem?_eq_getElem hs_lt] at hdown_ps)
        have hs_cnt : (ps.take (s - 1)).count .down = 0 :=
          List.count_eq_zero.mpr fun hm ↦ by
            obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp hm
            have ht' : t < s - 1 := by simp at ht; omega
            exact hno_d t ht' (by rw [List.getElem?_eq_getElem (by omega)]; simpa using heq)
        have hsub : nthIndex (fun c ↦ c == .down || c == .star)
            (ps.map motzkinStepToStar) 0 = some (s - 1) := by
          rw [nthIndex_eq_some_iff]
          refine ⟨by simp [hs_lt], by simp [hs_dn], ?_⟩
          rw [← List.map_take, countP_pd_map_motzkinStepToStar, hs_cnt]
        have hpre_pd : (L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
            (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar).countP
            (fun c : StarMotzkinStep ↦ c == .down || c == .star) = L.count .up + 1 := by
          have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).countP
              (fun c ↦ c == .down || c == .star) = 1 := by decide
          have hdn1 : ([Combinatorics.MotzkinStep.down]).count .down = 1 := by decide
          rw [List.countP_append, List.countP_append, countP_pd_map_motzkinStepToStar, hst,
            countP_pd_map_motzkinStepToStar, hL_d, List.count_append, hdn1, hqRel_props.2.1, hL_u]
          omega
        have h1 := nthIndex_append_right
          (L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
            (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar)
          (ps.map motzkinStepToStar) hsub
        rw [hpre_pd, add_zero, show (L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
          (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar).length =
            L.length + 1 + m3.length + 1 by simp; omega] at h1
        have hw_ps : w = ((L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
            (m3 ++ [Combinatorics.MotzkinStep.down]).map motzkinStepToStar) ++
            ps.map motzkinStepToStar) ++ m4.map motzkinStepToStar := by
          simp [w, R, List.map_append, List.append_assoc]
        have hnth_w : nthIndex (fun c ↦ c == .down || c == .star) w (L.count .up + 1) =
            some (L.length + 1 + m3.length + 1 + (s - 1)) := by
          rw [hw_ps]; exact nthIndex_append_left h1
        refine ⟨L.length + 1 + m3.length + 1 + (s - 1) + 1, ?_, by omega⟩
        rw [show L.count .up + 2 = (L.count .up + 1) + 1 by omega, oneIndexedPos?_succ, hnth_w]
        simp
    · have hw_d : w.count .down = L.count .down + m3.count .down + 1 + ps.count .down +
          m4.count .down := by
        have hst : ([StarMotzkinStep.star] : List StarMotzkinStep).count .down = 0 := by decide
        have hdn1 : ([Combinatorics.MotzkinStep.down]).count .down = 1 := by decide
        rw [show w = L.map motzkinStepToStar ++ [StarMotzkinStep.star] ++
            R.map motzkinStepToStar from rfl,
          List.count_append, List.count_append, hst, add_zero, ← motzkinStepToStar_down,
          count_map_motzkinStepToStar, count_map_motzkinStepToStar]
        simp only [R, List.count_append, hdn1]; omega
      change L.count .up = w.count .down at hxeq
      rw [hqRel_props.2.1, hL_d] at hw_d; rw [hL_u] at hxeq
      have hps_d0 : ps.count .down = 0 := by clear * - hw_d hxeq hyb_le_xb; omega
      have hm4_d0 : m4.count .down = 0 := by clear * - hw_d hxeq hyb_le_xb; omega
      have hm4_nil : m4 = [] := by
        rcases hqRel_props.2.2.1 with he | hh
        · exact he
        · cases hm4_c : m4 with
          | nil => rfl
          | cons c cs =>
            simp only [hm4_c, List.head?_cons, Option.some.injEq] at hh; subst hh
            simp [hm4_c] at hm4_d0
      rw [isMotzkinBallotList_iff] at hps_b
      rcases hps_b.2 with ⟨hps_eq, _⟩ | ⟨_, _, hdown_ps⟩
      · have hm3_len : m3.length = i - j0 := by
          simpa [hm4_nil, hMright_len] using congrArg List.length hm34_eq
        omega
      · have hmem : .down ∈ ps := List.mem_of_getElem? hdown_ps
        exact absurd (List.count_pos_iff.mpr hmem) (by omega)
  exact ⟨hss_D, hret1, hex_rec⟩

/-! ### Bijection and Enumeration for One-Return Paths (`Lemma \ref{RSHit1}`) -/

private def rSHit1Fwd (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s + 2 ≤ n)
    (D : { D : dyckSingleStar n r s // returnsCount D.1 = 1 }) :
    Σ i : { i : ℕ // i ≤ n - 2 - s - r },
      Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinBallotPath (n - 4 - i.1) (r + s - 1) :=
  let hn1 := D.1.2.one_le_n
  let P := extractRSHit1Pieces hn1 D.1.1
  let Mlist := P.m1 ++ P.m2 ++ P.m3 ++ P.m4
  let i := Mlist.length
  let l := P.pr.length
  have hp := rSHit1_fwd_props hr hs D.1 D.2
  have hi_le : i ≤ n - 2 - s - r := hp.2.1
  let Pr : MotzkinBallotPath l r := ofBallotList P.pr rfl hp.2.2.2.2.1 hp.2.2.2.2.2.1
  let Ps : MotzkinBallotPath (n - 4 - i - l) s :=
    ofBallotList P.ps hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
  let Pballot : MotzkinBallotPath (n - 4 - i) (r + s - 1) :=
    (prPsEquiv (n - 4 - i) r s hr hs (by omega)).symm
      ⟨⟨l, hp.2.2.2.2.2.2.2.2.2.1⟩, Pr, Ps⟩
  ⟨⟨i, hi_le⟩, ⟨P.m1.length + P.m2.length, Nat.lt_succ_of_le hp.2.2.1⟩,
    ⟨Mlist, rfl, hp.2.2.2.1⟩, Pballot⟩

private lemma rSHit1_inv_spec_aux (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s + 2 ≤ n)
    (x : Σ i : { i : ℕ // i ≤ n - 2 - s - r },
      Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinBallotPath (n - 4 - i.1) (r + s - 1)) :
    let res := prPsEquiv (n - 4 - x.1.1) r s hr hs (by have := x.1.2; omega) x.2.2.2
    let pr := List.ofFn res.2.1.1.step
    let ps := List.ofFn res.2.2.1.step
    let sides := buildRSHit1Sides x.2.1.1 x.2.2.1.1 pr ps
    let w := sides.1.map motzkinStepToStar ++ [.star] ++ sides.2.map motzkinStepToStar
    (w.length = n - 1 ∧ IsStarMotzkinList w) ∧
      ∀ (hlen : w.length = n - 1) (hsm : IsStarMotzkinList w),
        let D := dyckOfStarMotzkin (by omega : 1 ≤ n) ⟨w, hlen, hsm⟩
        IsDyckSingleStar n r s D ∧ returnsCount D = 1 ∧
          let recP := extractRSHit1Pieces (by omega) D
          recP.pr = pr ∧ recP.ps = ps ∧
            recP.m1 ++ recP.m2 ++ recP.m3 ++ recP.m4 = x.2.2.1.1 ∧
            recP.m1.length + recP.m2.length = x.2.1.1 := by
  let i := x.1.1; let j := x.2.1; let M := x.2.2.1; let P := x.2.2.2
  let res := prPsEquiv (n - 4 - i) r s hr hs (by have := x.1.2; omega) P
  let l := res.1.1; let pr := List.ofFn res.2.1.1.step; let ps := List.ofFn res.2.2.1.step
  have hadd : l + (s - 1) ≤ n - 4 - i :=
    prPs_split_len_le hr hs (by have := x.1.2; omega) res.1.2 res.2.1 res.2.2
  let bpr := ballotPathEquivList l r res.2.1
  let bps := ballotPathEquivList (n - 4 - i - l) s res.2.2
  have hpr_eq : bpr.1.1 = pr := ballotPathEquivList_apply_val res.2.1
  have hps_eq : bps.1.1 = ps := ballotPathEquivList_apply_val res.2.2
  have hpr_len : pr.length = l := hpr_eq ▸ bpr.1.2.1
  have hpr_m : IsMotzkinStepList pr := hpr_eq ▸ bpr.1.2.2
  have hpr_b : IsMotzkinBallotList l r pr := hpr_eq ▸ bpr.2
  have hps_len : ps.length = n - 4 - i - l := hps_eq ▸ bps.1.2.1
  have hps_m : IsMotzkinStepList ps := hps_eq ▸ bps.1.2.2
  have hps_b : IsMotzkinBallotList (n - 4 - i - l) s ps := hps_eq ▸ bps.2
  exact buildRSHit1Sides_spec hr hs hn x.1.2 (Nat.lt_succ_iff.mp j.isLt) M.2.1 M.2.2
    hpr_len hpr_m hpr_b hps_len hps_m hps_b hadd

private def rSHit1Inv (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s + 2 ≤ n)
    (x : Σ i : { i : ℕ // i ≤ n - 2 - s - r },
      Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinBallotPath (n - 4 - i.1) (r + s - 1)) :
    { D : dyckSingleStar n r s // returnsCount D.1 = 1 } :=
  let res := prPsEquiv (n - 4 - x.1.1) r s hr hs (by have := x.1.2; omega) x.2.2.2
  let sides := buildRSHit1Sides x.2.1.1 x.2.2.1.1
    (List.ofFn res.2.1.1.step) (List.ofFn res.2.2.1.step)
  let w := sides.1.map motzkinStepToStar ++ [.star] ++ sides.2.map motzkinStepToStar
  have hspec := rSHit1_inv_spec_aux n r s hr hs hn x
  have hmain := hspec.2 hspec.1.1 hspec.1.2
  ⟨⟨dyckOfStarMotzkin (by omega) ⟨w, hspec.1.1, hspec.1.2⟩, hmain.1⟩, hmain.2.1⟩

private lemma rSHit1Inv_rec (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s + 2 ≤ n)
    (x : Σ i : { i : ℕ // i ≤ n - 2 - s - r },
      Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinBallotPath (n - 4 - i.1) (r + s - 1)) :
    let res := prPsEquiv (n - 4 - x.1.1) r s hr hs (by have := x.1.2; omega) x.2.2.2
    let recP := extractRSHit1Pieces (by omega) (rSHit1Inv n r s hr hs hn x).1.1
    recP.pr = List.ofFn res.2.1.1.step ∧
      recP.ps = List.ofFn res.2.2.1.step ∧
      recP.m1 ++ recP.m2 ++ recP.m3 ++ recP.m4 = x.2.2.1.1 ∧
      recP.m1.length + recP.m2.length = x.2.1.1 := by
  have hspec := rSHit1_inv_spec_aux n r s hr hs hn x
  exact (hspec.2 hspec.1.1 hspec.1.2).2.2

private lemma sigma_rSHit1_eq {n r s : ℕ}
    {x y : Σ i : { i : ℕ // i ≤ n - 2 - s - r },
      Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinBallotPath (n - 4 - i.1) (r + s - 1)}
    (hi : x.1.1 = y.1.1) (hj : x.2.1.1 = y.2.1.1) (hM : x.2.2.1.1 = y.2.2.1.1)
    (hP : List.ofFn x.2.2.2.1.step = List.ofFn y.2.2.2.1.step) : x = y := by
  rcases x with ⟨⟨ix, hix⟩, jx, Mx, Px⟩
  rcases y with ⟨⟨iy, hiy⟩, jy, My, Py⟩
  dsimp only at hi hj hM hP; subst hi
  refine Sigma.ext (Subtype.ext rfl) (heq_of_eq
    (Prod.ext (Fin.ext hj) (Prod.ext (MotzkinListWord.ext hM) ?_)))
  apply Subtype.ext; apply Combinatorics.MotzkinPath.step_injective; funext t
  simpa using congrArg (·[t.1]?) hP

/-- Bijection between one-return Dyck paths in $\mathcal{D}_n^{r,s}$ and tuples
$(i, j, M, P)$ with $0 \le i \le n - 2 - s - r$, $j \in \mathrm{Fin}(i + 1)$,
$M \in \mathcal{M}_i$, and $P \in \mathcal{T}_{n - 4 - i, r + s - 1}$. -/
def rSHit1Equiv (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s + 2 ≤ n) :
    { D : dyckSingleStar n r s // returnsCount D.1 = 1 } ≃
      Σ i : { i : ℕ // i ≤ n - 2 - s - r },
        Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinBallotPath (n - 4 - i.1) (r + s - 1) where
  toFun := rSHit1Fwd n r s hr hs hn
  invFun := rSHit1Inv n r s hr hs hn
  left_inv D := by
    let hn1 := D.1.2.one_le_n
    apply Subtype.ext; apply Subtype.ext
    apply (starMotzkinEquivDyck n hn1).symm.injective
    rw [starMotzkinEquivDyck_symm_apply, starMotzkinEquivDyck_symm_apply]
    apply StarMotzkinWord.ext
    unfold rSHit1Fwd rSHit1Inv; dsimp only
    have hp := rSHit1_fwd_props hr hs D.1 D.2; dsimp only at hp
    set P := extractRSHit1Pieces D.1.2.one_le_n D.1.1
    set Mlist := P.m1 ++ P.m2 ++ P.m3 ++ P.m4
    set i := Mlist.length
    rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by omega) _)]; dsimp only
    rw [(prPsEquiv (n - 4 - i) r s hr hs _).apply_symm_apply]; dsimp only
    rw [list_ofFn_ofBallotList, list_ofFn_ofBallotList]
    have hMleft : Mlist.take (P.m1.length + P.m2.length) = P.m1 ++ P.m2 := by
      have : Mlist = (P.m1 ++ P.m2) ++ (P.m3 ++ P.m4) := by simp [Mlist, List.append_assoc]
      rw [this, show P.m1.length + P.m2.length = (P.m1 ++ P.m2).length by simp, List.take_left]
    have hMright : Mlist.drop (P.m1.length + P.m2.length) = P.m3 ++ P.m4 := by
      have : Mlist = (P.m1 ++ P.m2) ++ (P.m3 ++ P.m4) := by simp [Mlist, List.append_assoc]
      rw [this, show P.m1.length + P.m2.length = (P.m1 ++ P.m2).length by simp, List.drop_left]
    have hp0_eq : rSHit1P0 (P.m1 ++ P.m2) = P.m1.length := by
      unfold rSHit1P0
      have hm1_u : P.m1.count .up = (P.m1 ++ P.m2).count .down :=
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hrm1_or : reverseMotzkinList P.m1 = [] ∨
          (reverseMotzkinList P.m1).head? = some .down := hp.2.2.2.2.2.2.2.2.2.2.2.1
      have hrev_nil : reverseMotzkinList [] = [] := by simp [reverseMotzkinList_def]
      cases hyb : (P.m1 ++ P.m2).count .down with
      | zero =>
        have hm1_u0 : P.m1.count .up = 0 := by omega
        rcases hrm1_or with hnil | hhd
        · have hm1_nil : P.m1 = [] := by
            have := congrArg reverseMotzkinList hnil
            rwa [reverseMotzkinList_reverseMotzkinList, hrev_nil] at this
          simp [hm1_nil]
        · cases hrm : reverseMotzkinList P.m1 with
          | nil => simp [hrm] at hhd
          | cons c cs =>
            simp only [hrm, List.head?_cons, Option.some.injEq] at hhd; subst hhd
            have := congrArg (List.count .down) hrm
            rw [count_reverseMotzkinList_down] at this; simp [hm1_u0] at this
      | succ k =>
        have hm1_pos : 0 < P.m1.count .up := by omega
        have hhd : (reverseMotzkinList P.m1).head? = some .down := by
          rcases hrm1_or with hnil | hhd
          · have hm1_nil : P.m1 = [] := by
              have := congrArg reverseMotzkinList hnil
              rwa [reverseMotzkinList_reverseMotzkinList, hrev_nil] at this
            simp [hm1_nil] at hm1_pos
          · exact hhd
        cases hrm : reverseMotzkinList P.m1 with
        | nil => simp [hrm] at hhd
        | cons c cs =>
          simp only [hrm, List.head?_cons, Option.some.injEq] at hhd; subst hhd
          have hm1_sp : P.m1 = reverseMotzkinList cs ++ [.up] := by
            have := congrArg reverseMotzkinList hrm
            rw [reverseMotzkinList_reverseMotzkinList,
              show Combinatorics.MotzkinStep.down :: cs = [.down] ++ cs from rfl,
              reverseMotzkinList_append, reverseMotzkinList_singleton_down] at this
            exact this
          have hcs_u : (reverseMotzkinList cs).count .up = k := by
            have h1 : ([Combinatorics.MotzkinStep.up]).count .up = 1 := by decide
            rw [hyb, hm1_sp, List.count_append, h1] at hm1_u; omega
          have hnth : nthIndex (· == .up) (P.m1 ++ P.m2) k =
              some (reverseMotzkinList cs).length := by
            rw [hm1_sp, List.append_assoc, ← hcs_u]
            simpa [List.append_assoc] using
              nthIndex_motzkin_append_cons (a := reverseMotzkinList cs) (b := P.m2) (s := .up)
          dsimp only; rw [hnth, hm1_sp]; simp
    have hqRel_eq : rSHit1QRel (P.m1 ++ P.m2) (P.m3 ++ P.m4) = P.m3.length := by
      unfold rSHit1QRel
      have hm3_d : P.m3.count .down = (P.m1 ++ P.m2).count .up - (P.m1 ++ P.m2).count .down :=
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hm4_or : P.m4 = [] ∨ P.m4.head? = some .down :=
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rcases hm4_or with hm4_nil | hm4_hd
      · rw [hm4_nil, List.append_nil, ← hm3_d]
        have hnone : nthIndex (· == .down) P.m3 (P.m3.count .down) = none :=
          (nthIndex_eq_none_iff _ _ _).mpr (by rw [← List.count_eq_countP])
        rw [hnone]
      · cases hm4_c : P.m4 with
        | nil => simp [hm4_c] at hm4_hd
        | cons c cs =>
          simp only [hm4_c, List.head?_cons, Option.some.injEq] at hm4_hd; subst hm4_hd
          rw [← hm3_d]
          have hnth : nthIndex (· == .down) (P.m3 ++ [.down] ++ cs) (P.m3.count .down) =
              some P.m3.length :=
            nthIndex_motzkin_append_cons (a := P.m3) (b := cs) (s := .down)
          rw [show P.m3 ++ (.down :: cs) = P.m3 ++ [.down] ++ cs by simp, hnth]
    have hsides : buildRSHit1Sides (P.m1.length + P.m2.length) Mlist P.pr P.ps =
        (P.m1 ++ reverseMotzkinList P.pr ++ [.up] ++ P.m2,
          P.m3 ++ [.down] ++ P.ps ++ P.m4) := by
      unfold buildRSHit1Sides
      simp only [hMleft, hMright, hp0_eq, hqRel_eq, List.take_left, List.drop_left]
    rw [hsides]
    exact hp.2.2.2.2.2.2.2.2.2.2.1.symm
  right_inv x := by
    rcases x with ⟨⟨i, hi⟩, j, M, P⟩
    obtain ⟨hpr_rec, hps_rec, hM_rec, hj_rec⟩ := rSHit1Inv_rec n r s hr hs hn ⟨⟨i, hi⟩, j, M, P⟩
    set Dinv := rSHit1Inv n r s hr hs hn ⟨⟨i, hi⟩, j, M, P⟩
    set res := prPsEquiv (n - 4 - i) r s hr hs (by omega) P
    refine sigma_rSHit1_eq ?_ ?_ ?_ ?_
    · unfold rSHit1Fwd; dsimp only; rw [hM_rec, M.2.1]
    · unfold rSHit1Fwd; dsimp only; exact hj_rec
    · unfold rSHit1Fwd; dsimp only; exact hM_rec
    · unfold rSHit1Fwd; dsimp only
      conv_rhs => rw [← (prPsEquiv (n - 4 - i) r s hr hs (by omega)).symm_apply_apply P]
      rw [prPsEquiv_symm_apply_steps, prPsEquiv_symm_apply_steps]; dsimp only
      rw [list_ofFn_ofBallotList, list_ofFn_ofBallotList, hpr_rec, hps_rec]

/-- Underlying modified Motzkin word produced by `(rSHit1Equiv n r s hr hs hn).symm`. -/
theorem rSHit1Equiv_symm_starList {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s + 2 ≤ n)
    (x : Σ i : { i : ℕ // i ≤ n - 2 - s - r },
      Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinBallotPath (n - 4 - i.1) (r + s - 1)) :
    let res := prPsEquiv (n - 4 - x.1.1) r s hr hs (by have := x.1.2; omega) x.2.2.2
    let sides := buildRSHit1Sides x.2.1.1 x.2.2.1.1
      (List.ofFn res.2.1.1.step) (List.ofFn res.2.2.1.step)
    (starMotzkinOfDyck (by omega) ((rSHit1Equiv n r s hr hs hn).symm x).1.1).1 =
      sides.1.map motzkinStepToStar ++ [.star] ++ sides.2.map motzkinStepToStar := by
  unfold rSHit1Equiv; simp only [Equiv.coe_fn_symm_mk]
  unfold rSHit1Inv; dsimp only
  exact congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by omega) _)

/-- For $r, s \ge 1$ and $n \ge r + s + 2$, the number of one-return Dyck paths in
$\mathcal{D}_n^{r,s}$ equals $\sum_{i=0}^{n-2-s-r} (i + 1) M_i T_{n-4-i, r+s-1}$. -/
theorem rSHit1 {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s + 2 ≤ n) :
    Fintype.card { D : dyckSingleStar n r s // returnsCount D.1 = 1 } =
      ∑ i ∈ Finset.Icc 0 (n - 2 - s - r),
        (i + 1) * Nat.motzkin i * motzkinBallot (n - 4 - i) (r + s - 1) := by
  let _inst : Fintype { i : ℕ // i ≤ n - 2 - s - r } :=
    Fintype.ofEquiv (Fin (n - 2 - s - r + 1))
      ⟨fun k ↦ ⟨k.1, Nat.lt_succ_iff.mp k.2⟩,
       fun k ↦ ⟨k.1, Nat.lt_succ_of_le k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr (rSHit1Equiv n r s hr hs hn), Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_fin, card_motzkinListWord, ← motzkinBallot_def,
    mul_assoc]
  refine Finset.sum_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, i.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_Icc.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- When $n < r + s + 2$, there are no one-return Dyck paths in $\mathcal{D}_n^{r,s}$. -/
theorem rSHit1_lt {n r s : ℕ} (_hr : 1 ≤ r) (_hs : 1 ≤ s) (hn : n < r + s + 2) :
    Fintype.card { D : dyckSingleStar n r s // returnsCount D.1 = 1 } = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun D ↦ by have := (obsRS_bounds_of_singleStar D.1).2 D.2; omega⟩

/-- Range-indexed form of `rSHit1` valid for all $n$ when $r, s \ge 1$. -/
theorem rSHit1_range {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Fintype.card { D : dyckSingleStar n r s // returnsCount D.1 = 1 } =
      ∑ i ∈ Finset.range (n - 1 - r - s),
        (i + 1) * Nat.motzkin i * motzkinBallot (n - 4 - i) (r + s - 1) := by
  by_cases hn : r + s + 2 ≤ n
  · rw [rSHit1 hr hs hn]
    have hset : Finset.Icc 0 (n - 2 - s - r) = Finset.range (n - 1 - r - s) := by
      ext i; simp only [Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_range]; omega
    rw [hset]
  · rw [rSHit1_lt hr hs (by omega), show n - 1 - r - s = 0 by omega, Finset.range_zero,
      Finset.sum_empty]

end Papers.arxiv_2205_09686
