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

public import Papers.arxiv_2205_09686.DyckStats
public import Papers.arxiv_2205_09686.MotzkinWords
public import Papers.arxiv_2205_09686.StarBijection
public import Papers.arxiv_2205_09686.WordOps

/-!
# Dyck Paths with $L(D) = 1$ and Single-Star Position Characterization

Enumeration of Dyck paths of semilength $n$ with $L(D) = 1$ by the Motzkin numbers $M_{n-1}$,
complete verification of the nine semilength-$5$ paths, 1-indexed occurrence queries on modified
Motzkin words, counterexamples to the literal edge-case statements of the single-star position
observation, the sharp repaired observation and `↔` characterization for $\mathcal{D}_n^{r,s}$,
and the semilength-$11$ worked example.

## Main declarations

- `lStat_eq_one_iff_count_star_zero`, `dyckWithLOneEquivMotzkin`, `theoremL1`,
  `card_dyckWithL_zero_one`: bijection $\mathcal{D}_n^1 \simeq \mathcal{M}_{n-1}$ and cardinality
  $|\mathcal{D}_n^1| = M_{n-1}$ (with boundary $|\mathcal{D}_0^1| = 1$).
- `figure_L1`: complete verification of the $9 = M_4$ paths in $\mathcal{D}_5^1$.
- `positionsWhere_eq_map_add`, `oneIndexedPos?`, `oneIndexedPos?_eq_positionsWhere`,
  `oneIndexedPos?_eq_some_iff`: 1-indexed occurrence positions in modified Motzkin words.
- `ascentSeq_dyckOfStarMotzkin_eq`, `descentSeq_dyckOfStarMotzkin_eq`: list identities relating
  $\mathrm{Asc}(D_{M^*})$ and $\mathrm{Des}(D_{M^*})$ to `positionsWhere`.
- `isDyckSingleStar_iff_starMotzkin`, `obsRS_repaired`: exact repaired position-difference
  characterization of $\mathcal{D}_n^{r,s}$.
- `obsRS_bullet1_counterexample`, `obsRS_bullet1_counterexample_no_up`,
  `obsRS_bullet2_counterexample`: real-carrier counterexamples to the literal boundary clauses.
- `example_obsRS_n11`: verification of the semilength-$11$ worked example.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:268–379` (`Theorem \ref{TheoremL1}`, `Figure \ref{L1Figure}`): `theoremL1`,
  `figure_L1`.
- `main.tex:391–410` (`Observation \ref{obsRS}`, Example 3.3): `obsRS_repaired`,
  `isDyckSingleStar_iff_starMotzkin`, `example_obsRS_n11`.

## Formalization Notes

In `Observation \ref{obsRS}` (`main.tex:391–396`), the boundary clause for $y = 0$ names the
first occurrence of $u$ rather than the first occurrence of $u$ or $*$ (see
`obsRS_bullet1_counterexample` and `obsRS_bullet1_counterexample_no_up`), and the boundary
clause for $x = \#d$ names the last occurrence of $d$ rather than the last occurrence of $d$ or
$*$ (see `obsRS_bullet2_counterexample`). Repaired in `obsRS_repaired`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

private lemma pairwise_lt_eq_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by simpa using (h y).mpr (by simp)
  | x :: _, [], _, _, h => by simpa using (h x).mp (by simp)
  | x :: xs, y :: ys, h1, h2, h => by
    obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp h1
    obtain ⟨hy_lt, hys⟩ := List.pairwise_cons.mp h2
    have hxy : x = y := by
      rcases List.mem_cons.mp ((h x).mp (by simp)) with rfl | hmem
      · rfl
      · rcases List.mem_cons.mp ((h y).mpr (by simp)) with rfl | hmem'
        · rfl
        · have := hy_lt x hmem; have := hx_lt y hmem'; omega
    subst hxy; congr 1
    refine pairwise_lt_eq_of_mem_iff hxs hys fun z ↦ ?_
    have hz := h z; simp only [List.mem_cons] at hz
    exact ⟨fun hzx ↦ (hz.mp (Or.inr hzx)).resolve_left (ne_of_gt (hx_lt z hzx)),
      fun hzy ↦ (hz.mpr (Or.inr hzy)).resolve_left (ne_of_gt (hy_lt z hzy))⟩

private lemma count_star_map_motzkinStepToStar :
    ∀ w : List Combinatorics.MotzkinStep, (w.map motzkinStepToStar).count .star = 0
  | [] => by simp
  | s :: ws => by
    have hne : motzkinStepToStar s ≠ .star := by cases s <;> simp
    simpa [hne] using count_star_map_motzkinStepToStar ws

/-! ### Dyck paths with `L(D) = 1` -/

/-- For `1 ≤ n`, `lStat D.1 = 1` holds iff `starMotzkinOfDyck hn D` contains no `.star`. -/
theorem lStat_eq_one_iff_count_star_zero {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    lStat D.1 = 1 ↔ (starMotzkinOfDyck hn D).1.count .star = 0 := by
  rw [lStat_eq_one_iff, D.2, starCount_starMotzkinOfDyck hn D, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  constructor
  · intro h i hi; rw [Finset.mem_Icc] at hi
    rcases h i hi.1 (by omega) with hr | hs <;> omega
  · intro h i hi1 hilt
    have hnot := h (Finset.mem_Icc.mpr ⟨hi1, by omega⟩); omega

/-- Bijection between Dyck paths of semilength `n` with `L(D) = 1` and Motzkin words of length
`n - 1`. -/
def dyckWithLOneEquivMotzkin (n : ℕ) (hn : 1 ≤ n) : dyckWithL n 1 ≃ MotzkinListWord (n - 1) where
  toFun D :=
    let M := starMotzkinOfDyck hn D.1
    have h0 : M.1.count .star = 0 := (lStat_eq_one_iff_count_star_zero hn D.1).mp D.2
    ⟨eraseStars M.1,
      by rw [(map_motzkinStepToStar_eraseStars_of_count_star_zero h0).2, M.2.1],
      (isStarMotzkinList_iff M.1).mp M.2.2⟩
  invFun M :=
    let Ms : StarMotzkinWord (n - 1) :=
      ⟨M.1.map motzkinStepToStar, by simp [M.2.1],
        (isStarMotzkinList_map_motzkinStepToStar M.1).mpr M.2.2⟩
    ⟨dyckOfStarMotzkin hn Ms, by
      rw [lStat_eq_one_iff_count_star_zero hn]
      have hsym : starMotzkinOfDyck hn (dyckOfStarMotzkin hn Ms) = Ms := by
        simpa using (starMotzkinEquivDyck n hn).symm_apply_apply Ms
      rw [hsym]; exact count_star_map_motzkinStepToStar M.1⟩
  left_inv D := by
    apply Subtype.ext
    have h0 : (starMotzkinOfDyck hn D.1).1.count .star = 0 :=
      (lStat_eq_one_iff_count_star_zero hn D.1).mp D.2
    have hmap := (map_motzkinStepToStar_eraseStars_of_count_star_zero h0).1
    have hM : (⟨(eraseStars (starMotzkinOfDyck hn D.1).1).map motzkinStepToStar,
        by simp [(map_motzkinStepToStar_eraseStars_of_count_star_zero h0).2,
          (starMotzkinOfDyck hn D.1).2.1],
        (isStarMotzkinList_map_motzkinStepToStar _).mpr
          ((isStarMotzkinList_iff _).mp (starMotzkinOfDyck hn D.1).2.2)⟩ :
          StarMotzkinWord (n - 1)) = starMotzkinOfDyck hn D.1 :=
      StarMotzkinWord.ext hmap
    change dyckOfStarMotzkin hn _ = D.1
    rw [hM]
    simpa using (starMotzkinEquivDyck n hn).apply_symm_apply D.1
  right_inv M := by
    apply MotzkinListWord.ext
    let Ms : StarMotzkinWord (n - 1) :=
      ⟨M.1.map motzkinStepToStar, by simp [M.2.1],
        (isStarMotzkinList_map_motzkinStepToStar M.1).mpr M.2.2⟩
    have hsym : starMotzkinOfDyck hn (dyckOfStarMotzkin hn Ms) = Ms := by
      simpa using (starMotzkinEquivDyck n hn).symm_apply_apply Ms
    change eraseStars (starMotzkinOfDyck hn (dyckOfStarMotzkin hn Ms)).1 = M.1
    rw [hsym]; exact eraseStars_map_motzkinStepToStar M.1

@[simp] theorem dyckWithLOneEquivMotzkin_apply (n : ℕ) (hn : 1 ≤ n) (D : dyckWithL n 1) :
    (dyckWithLOneEquivMotzkin n hn D).1 = eraseStars (starMotzkinOfDyck hn D.1).1 := by
  unfold dyckWithLOneEquivMotzkin; rfl

@[simp] theorem dyckWithLOneEquivMotzkin_symm_apply (n : ℕ) (hn : 1 ≤ n)
    (M : MotzkinListWord (n - 1)) :
    ((dyckWithLOneEquivMotzkin n hn).symm M).1 =
      dyckOfStarMotzkin hn ⟨M.1.map motzkinStepToStar, by simp [M.2.1],
        (isStarMotzkinList_map_motzkinStepToStar M.1).mpr M.2.2⟩ := by
  unfold dyckWithLOneEquivMotzkin; rfl

/-- For `n ≥ 1`, the number of semilength-`n` Dyck paths with `L(D) = 1` equals
`Nat.motzkin (n - 1)`. -/
theorem theoremL1 {n : ℕ} (hn : 1 ≤ n) : Fintype.card (dyckWithL n 1) = Nat.motzkin (n - 1) := by
  rw [Fintype.card_congr (dyckWithLOneEquivMotzkin n hn), card_motzkinListWord]

/-- Boundary case `n = 0`: the unique empty Dyck path satisfies `L(D) = 1`. -/
theorem card_dyckWithL_zero_one : Fintype.card (dyckWithL 0 1) = 1 := by
  have heq : dyckWithL 0 1 ≃ DyckPathN 0 :=
    { toFun := Subtype.val
      invFun := fun D ↦ ⟨D, by rw [lStat_def, D.2]; simp⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, card_dyckPathN, catalan_zero]

/-! ### 1-indexed occurrence positions and sequence equalities -/

/-- Shifting the starting offset of `positionsWhere` shifts every entry by `j`. -/
theorem positionsWhere_eq_map_add (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep)
    (j : ℕ) : positionsWhere p w j = (positionsWhere p w 0).map (· + j) := by
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_positionsWhere p w j).1
    ((pairwise_lt_positionsWhere p w 0).1.map _ (fun _ _ h ↦ by omega)) fun x ↦ ?_
  rw [mem_positionsWhere_iff, List.mem_map]
  constructor
  · intro ⟨hjx, hany⟩
    refine ⟨x - j, (mem_positionsWhere_iff p w 0 (x - j)).mpr ⟨Nat.zero_le _, ?_⟩, by omega⟩
    simpa using hany
  · rintro ⟨y, hy, rfl⟩
    have hy' := (mem_positionsWhere_iff p w 0 y).mp hy
    exact ⟨Nat.le_add_left j y, by simpa using hy'.2⟩

/-- 1-indexed position of the `m`-th (1-indexed) occurrence of `p` in `w`, or `none` if `m = 0`
or fewer than `m` occurrences exist. -/
def oneIndexedPos? (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep) : ℕ → Option ℕ
  | 0 => none
  | m + 1 => (nthIndex p w m).map (· + 1)

theorem oneIndexedPos?_def (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep) (m : ℕ) :
    oneIndexedPos? p w m = match m with
      | 0 => none
      | k + 1 => (nthIndex p w k).map (· + 1) := by
  cases m <;> unfold oneIndexedPos? <;> rfl

@[simp] theorem oneIndexedPos?_zero (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep) :
    oneIndexedPos? p w 0 = none := by unfold oneIndexedPos?; rfl

@[simp] theorem oneIndexedPos?_succ (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep)
    (m : ℕ) : oneIndexedPos? p w (m + 1) = (nthIndex p w m).map (· + 1) := by
  unfold oneIndexedPos?; rfl

/-- For `1 ≤ m`, `oneIndexedPos? p w m` equals `(positionsWhere p w 1)[m - 1]?`. -/
theorem oneIndexedPos?_eq_positionsWhere (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep)
    {m : ℕ} (hm : 1 ≤ m) :
    oneIndexedPos? p w m = (positionsWhere p w 1)[m - 1]? := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [oneIndexedPos?_succ, Nat.add_sub_cancel, positionsWhere_eq_map_add p w 1,
    List.getElem?_map, nthIndex_eq_positionsWhere]

/-- Exact characterization of `oneIndexedPos? p w m = some pos`. -/
theorem oneIndexedPos?_eq_some_iff (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep)
    (m pos : ℕ) :
    oneIndexedPos? p w m = some pos ↔
      1 ≤ m ∧ 1 ≤ pos ∧ ∃ h : pos - 1 < w.length,
        p (w[pos - 1]'h) = true ∧ (w.take (pos - 1)).countP p = m - 1 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [oneIndexedPos?_succ, Option.map_eq_some_iff]
    constructor
    · rintro ⟨idx, hidx, rfl⟩
      obtain ⟨hlt, hp, hcnt⟩ := (nthIndex_eq_some_iff p w k idx).mp hidx
      exact ⟨Nat.succ_pos _, Nat.succ_pos _, by simpa using hlt, by simpa using hp,
        by simpa using hcnt⟩
    · rintro ⟨_, hpos, hlt, hp, hcnt⟩
      refine ⟨pos - 1, (nthIndex_eq_some_iff p w k (pos - 1)).mpr ⟨hlt, hp, by simpa using hcnt⟩,
        by omega⟩

/-- Exact list identity for `ascentSeq (dyckOfStarMotzkin hn M).1`. -/
theorem ascentSeq_dyckOfStarMotzkin_eq {n : ℕ} (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1)) :
    ascentSeq (dyckOfStarMotzkin hn M).1 =
      positionsWhere (fun c ↦ c == .down || c == .star) M.1 1 ++ [n] := by
  let pd : StarMotzkinStep → Bool := fun c ↦ c == .down || c == .star
  have hpw : (positionsWhere pd M.1 1 ++ [n]).Pairwise (· < ·) := by
    have h := pairwise_lt_positionsWhere pd M.1 1
    refine List.pairwise_append.mpr ⟨h.1, by simp, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton.mp hy]; have := (h.2 x hx).2; rw [M.2.1] at this; omega
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_ascentSeq _) hpw fun k ↦ ?_
  rw [ascentSeq_dyckOfStarMotzkin, List.mem_append, List.mem_singleton, mem_positionsWhere_iff]
  constructor
  · rintro (⟨h1, _, h | h⟩ | rfl) <;> [left; left; right] <;> simp_all [pd]
  · rintro (⟨h1, hany⟩ | rfl)
    · cases hc : M.1[k - 1]? with
      | none => simp [hc] at hany
      | some c =>
        have hlt : k - 1 < M.1.length := (List.getElem?_eq_some_iff.mp hc).1
        rw [M.2.1] at hlt
        simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
        exact Or.inl ⟨h1, by omega, by simpa [hc] using hany⟩
    · exact Or.inr rfl

/-- Exact list identity for `descentSeq (dyckOfStarMotzkin hn M).1`. -/
theorem descentSeq_dyckOfStarMotzkin_eq {n : ℕ} (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1)) :
    descentSeq (dyckOfStarMotzkin hn M).1 =
      positionsWhere (fun c ↦ c == .up || c == .star) M.1 1 ++ [n] := by
  let pu : StarMotzkinStep → Bool := fun c ↦ c == .up || c == .star
  have hpw : (positionsWhere pu M.1 1 ++ [n]).Pairwise (· < ·) := by
    have h := pairwise_lt_positionsWhere pu M.1 1
    refine List.pairwise_append.mpr ⟨h.1, by simp, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton.mp hy]; have := (h.2 x hx).2; rw [M.2.1] at this; omega
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_descentSeq _) hpw fun k ↦ ?_
  rw [descentSeq_dyckOfStarMotzkin, List.mem_append, List.mem_singleton, mem_positionsWhere_iff]
  constructor
  · rintro (⟨h1, _, h | h⟩ | rfl) <;> [left; left; right] <;> simp_all [pu]
  · rintro (⟨h1, hany⟩ | rfl)
    · cases hc : M.1[k - 1]? with
      | none => simp [hc] at hany
      | some c =>
        have hlt : k - 1 < M.1.length := (List.getElem?_eq_some_iff.mp hc).1
        rw [M.2.1] at hlt
        simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
        exact Or.inl ⟨h1, by omega, by simpa [hc] using hany⟩
    · exact Or.inr rfl

/-! ### Single-star `r`-`s` position characterization and repaired observation -/

private lemma rStep_eq_if_sub {D : DyckWord} {i : ℕ} (hi : i + 1 < (ascentSeq D).length) :
    rStep D ((ascentSeq D)[i]'(Nat.lt_of_succ_lt hi)) =
      (descentSeq D)[i]'(by
          rw [← length_ascentSeq_eq_length_descentSeq]; exact Nat.lt_of_succ_lt hi) -
        if i = 0 then 0
        else (descentSeq D)[i - 1]'(by
          rw [← length_ascentSeq_eq_length_descentSeq]; omega) := by
  rw [rStep_eq_sub_of_mem_ascentSeq hi]
  cases i with
  | zero => simp
  | succ j => simp

private lemma count_up_eq_count_down_of_starMotzkin {m : ℕ} (M : StarMotzkinWord m) :
    M.1.count .up = M.1.count .down := by
  have h := ((isMotzkinStepList_iff _).mp ((isStarMotzkinList_iff _).mp M.2.2)).2
  rwa [count_eraseStars_up, count_eraseStars_down] at h

private lemma count_star_take_eq_zero_of_starIndices_singleton {w : List StarMotzkinStep} {k : ℕ}
    (hk : starIndices w = [k]) : (w.take k).count .star = 0 := by
  have h := length_positionsWhere (· == .star) (w.take k) 0
  rw [positionsWhere_take_eq_filter, zero_add, ← starIndices_eq_positionsWhere, hk,
    ← List.count_eq_countP] at h
  simpa using h.symm

private lemma nthIndex_up_or_star_eq_up_of_lt_x {w : List StarMotzkinStep} {k j : ℕ}
    (hk : starIndices w = [k]) (hj : j < (w.take k).count .up) :
    nthIndex (fun c ↦ c == .up || c == .star) w j = nthIndex (· == .up) w j := by
  have hcnt_u : j < w.countP (· == .up) := by
    rw [← List.count_eq_countP]
    have hsp := congrArg (List.count .up) (List.take_append_drop k w)
    rw [List.count_append] at hsp; omega
  cases h : nthIndex (· == .up) w j with
  | none => exact absurd ((nthIndex_eq_none_iff _ _ _).mp h) (by omega)
  | some idx =>
    obtain ⟨hlt, hup, hcnt⟩ := (nthIndex_eq_some_iff _ _ _ _).mp h
    rw [nthIndex_eq_some_iff]
    have hidx_lt_k : idx < k := by
      by_contra hge
      have htk : (w.take k).count .up ≤ (w.take idx).count .up := by
        have hsp := congrArg (List.count .up) (List.take_append_drop k (w.take idx))
        rw [List.take_take, min_eq_left (Nat.le_of_not_lt hge), List.count_append] at hsp; omega
      rw [← List.count_eq_countP] at hcnt; omega
    have hstar0 : (w.take idx).count .star = 0 := by
      have hs0 := count_star_take_eq_zero_of_starIndices_singleton hk
      have hsp := congrArg (List.count .star) (List.take_append_drop idx (w.take k))
      rw [List.take_take, min_eq_left hidx_lt_k.le, List.count_append] at hsp; omega
    refine ⟨hlt, by simp [hup], ?_⟩
    rw [← count_add_star .up (by decide), hstar0, add_zero, List.count_eq_countP, hcnt]

private lemma singleStar_r_s_values {n : ℕ} (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1))
    (hstar : M.1.count .star = 1) {k : ℕ} (hk : starIndices M.1 = [k]) :
    let D := dyckOfStarMotzkin hn M
    let x := (M.1.take k).count .up
    let y := (M.1.take k).count .down
    let pu : StarMotzkinStep → Bool := fun c ↦ c == .up || c == .star
    let pd : StarMotzkinStep → Bool := fun c ↦ c == .down || c == .star
    k < n - 1 ∧
    0 < rStep D.1 (k + 1) ∧ 0 < sStep D.1 (k + 1) ∧
    y ≤ x ∧ x ≤ M.1.count .down ∧
    (∃ hy : y < (positionsWhere pu M.1 1).length,
      rStep D.1 (k + 1) = (positionsWhere pu M.1 1)[y]'hy -
        if y = 0 then 0 else (positionsWhere pu M.1 1)[y - 1]'(by omega)) ∧
    (∃ hx : x < (positionsWhere pd M.1 1).length,
      (x < M.1.count .down →
        ∃ hx' : x + 1 < (positionsWhere pd M.1 1).length,
          sStep D.1 (k + 1) = (positionsWhere pd M.1 1)[x + 1]'hx' -
            (positionsWhere pd M.1 1)[x]'hx) ∧
      (x = M.1.count .down →
        sStep D.1 (k + 1) = n - (positionsWhere pd M.1 1)[x]'hx)) := by
  set D := dyckOfStarMotzkin hn M
  set x := (M.1.take k).count .up
  set y := (M.1.take k).count .down
  let pu : StarMotzkinStep → Bool := fun c ↦ c == .up || c == .star
  let pd : StarMotzkinStep → Bool := fun c ↦ c == .down || c == .star
  have hmem : M.1[k]? = some .star := (mem_starIndices_iff M.1 k).mp (by simp [hk])
  have hklt : k < n - 1 := by rw [← M.2.1]; exact (List.getElem?_eq_some_iff.mp hmem).1
  have hk_len : k < M.1.length := by rw [M.2.1]; exact hklt
  have hget : M.1[k]'hk_len = .star := (List.getElem?_eq_some_iff.mp hmem).2
  have hsym : starMotzkinOfDyck hn D = M := by
    simpa [D] using (starMotzkinEquivDyck n hn).symm_apply_apply M
  have hrs_pos : 0 < rStep D.1 (k + 1) ∧ 0 < sStep D.1 (k + 1) := by
    have hq := starMotzkinOfDyck_getElem? hn D k hklt
    rw [hsym, hmem, Option.some.injEq] at hq
    by_cases hr : 0 < rStep D.1 (k + 1) <;> by_cases hs : 0 < sStep D.1 (k + 1) <;>
      simp [hr, hs] at hq ⊢
  have hyx : y ≤ x := starMotzkin_take_down_le_up M.2.2 k
  have hbal : M.1.count .up = M.1.count .down := count_up_eq_count_down_of_starMotzkin M
  have hxd : x ≤ M.1.count .down := by
    rw [← hbal]
    have hsp := congrArg (List.count .up) (List.take_append_drop k M.1)
    rw [List.count_append] at hsp; omega
  have hstar0 : (M.1.take k).count .star = 0 :=
    count_star_take_eq_zero_of_starIndices_singleton hk
  have hlen_pu : (positionsWhere pu M.1 1).length = M.1.count .down + 1 := by
    rw [length_positionsWhere]; dsimp only [pu]
    rw [← count_add_star .up (by decide), hbal, hstar]
  have hlen_pd : (positionsWhere pd M.1 1).length = M.1.count .down + 1 := by
    rw [length_positionsWhere]; dsimp only [pd]
    rw [← count_add_star .down (by decide), hstar]
  have hy_lt : y < (positionsWhere pu M.1 1).length := by omega
  have hx_lt : x < (positionsWhere pd M.1 1).length := by omega
  have hasc : ascentSeq D.1 = positionsWhere pd M.1 1 ++ [n] := ascentSeq_dyckOfStarMotzkin_eq hn M
  have hdes : descentSeq D.1 = positionsWhere pu M.1 1 ++ [n] :=
    descentSeq_dyckOfStarMotzkin_eq hn M
  have hnth_pd : nthIndex pd M.1 y = some k := by
    rw [nthIndex_eq_some_iff]
    exact ⟨hk_len, by simp [pd, hget], by
      dsimp only [pd]; rw [← count_add_star .down (by decide), hstar0, add_zero]⟩
  have hnth_pu : nthIndex pu M.1 x = some k := by
    rw [nthIndex_eq_some_iff]
    exact ⟨hk_len, by simp [pu, hget], by
      dsimp only [pu]; rw [← count_add_star .up (by decide), hstar0, add_zero]⟩
  have hasc_y : (ascentSeq D.1)[y]'(by rw [hasc]; simp; omega) = k + 1 := by
    have h1 := oneIndexedPos?_eq_positionsWhere pd M.1 (m := y + 1) (Nat.succ_pos y)
    rw [oneIndexedPos?_succ, hnth_pd, Option.map_some, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), Option.some.injEq] at h1
    simp only [hasc, List.getElem_append_left (by omega : y < (positionsWhere pd M.1 1).length)]
    exact h1.symm
  have hdes_x : (descentSeq D.1)[x]'(by rw [hdes]; simp; omega) = k + 1 := by
    have h1 := oneIndexedPos?_eq_positionsWhere pu M.1 (m := x + 1) (Nat.succ_pos x)
    rw [oneIndexedPos?_succ, hnth_pu, Option.map_some, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), Option.some.injEq] at h1
    simp only [hdes, List.getElem_append_left (by omega : x < (positionsWhere pu M.1 1).length)]
    exact h1.symm
  have hr_eq : rStep D.1 (k + 1) = (positionsWhere pu M.1 1)[y]'hy_lt -
      if y = 0 then 0 else (positionsWhere pu M.1 1)[y - 1]'(by omega) := by
    have hr := rStep_eq_if_sub (D := D.1) (i := y) (by rw [hasc]; simp; omega)
    rw [hasc_y] at hr; rw [hr]
    simp only [hdes, List.getElem_append_left hy_lt]
    split_ifs with hy0
    · rfl
    · simp only [List.getElem_append_left (by omega : y - 1 < (positionsWhere pu M.1 1).length)]
  have hs_lt : x < M.1.count .down → ∃ hx' : x + 1 < (positionsWhere pd M.1 1).length,
      sStep D.1 (k + 1) = (positionsWhere pd M.1 1)[x + 1]'hx' -
        (positionsWhere pd M.1 1)[x]'hx_lt := fun hlt ↦ by
    have hx' : x + 1 < (positionsWhere pd M.1 1).length := by omega
    refine ⟨hx', ?_⟩
    have hs := sStep_eq_sub_of_mem_descentSeq (D := D.1) (i := x) (by rw [hdes]; simp; omega)
    rw [hdes_x] at hs; rw [hs]
    simp [hasc, List.getElem_append_left hx', List.getElem_append_left hx_lt]
  have hs_eq : x = M.1.count .down →
      sStep D.1 (k + 1) = n - (positionsWhere pd M.1 1)[x]'hx_lt := fun heq ↦ by
    have hs := sStep_eq_sub_of_mem_descentSeq (D := D.1) (i := x) (by rw [hdes]; simp; omega)
    rw [hdes_x] at hs; rw [hs]
    have hidx : x + 1 = (positionsWhere pd M.1 1).length := by omega
    simp [hasc, List.getElem_append_left hx_lt, hidx]
  exact ⟨hklt, hrs_pos.1, hrs_pos.2, hyx, hxd, ⟨hy_lt, hr_eq⟩, ⟨hx_lt, hs_lt, hs_eq⟩⟩

/-- Exact `↔` characterization of `IsDyckSingleStar n r s (dyckOfStarMotzkin hn M)` in terms of
1-indexed occurrence positions in `M.1`. -/
theorem isDyckSingleStar_iff_starMotzkin {n r s : ℕ} (hn : 1 ≤ n)
    (M : StarMotzkinWord (n - 1)) (hstar : M.1.count .star = 1) {k : ℕ}
    (hk : starIndices M.1 = [k]) :
    let x := (M.1.take k).count .up
    let y := (M.1.take k).count .down
    let pu : StarMotzkinStep → Bool := fun c ↦ c == .up || c == .star
    let pd : StarMotzkinStep → Bool := fun c ↦ c == .down || c == .star
    IsDyckSingleStar n r s (dyckOfStarMotzkin hn M) ↔
      (∃ p₁, oneIndexedPos? pu M.1 (y + 1) = some p₁ ∧
        (y = 0 → p₁ = r) ∧
        (0 < y → ∃ p₂, oneIndexedPos? (· == .up) M.1 y = some p₂ ∧ p₁ = p₂ + r)) ∧
      (∃ q₁, oneIndexedPos? pd M.1 (x + 1) = some q₁ ∧
        (x < M.1.count .down → ∃ q₂, oneIndexedPos? pd M.1 (x + 2) = some q₂ ∧ q₂ = q₁ + s) ∧
        (x = M.1.count .down → q₁ + s = n)) := by
  dsimp only
  set D := dyckOfStarMotzkin hn M
  set x := (M.1.take k).count .up
  set y := (M.1.take k).count .down
  let pu : StarMotzkinStep → Bool := fun c ↦ c == .up || c == .star
  let pd : StarMotzkinStep → Bool := fun c ↦ c == .down || c == .star
  obtain ⟨hklt, hrpos, hspos, hyx, hxd, ⟨hy_lt, hr_eq⟩, ⟨hx_lt, hs_lt, hs_eq⟩⟩ :=
    singleStar_r_s_values hn M hstar hk
  change y < (positionsWhere pu M.1 1).length at hy_lt
  change rStep D.1 (k + 1) = (positionsWhere pu M.1 1)[y]'hy_lt -
      if y = 0 then 0 else (positionsWhere pu M.1 1)[y - 1]'(by omega) at hr_eq
  change x < (positionsWhere pd M.1 1).length at hx_lt
  change x < M.1.count .down → ∃ hx' : x + 1 < (positionsWhere pd M.1 1).length,
      sStep D.1 (k + 1) = (positionsWhere pd M.1 1)[x + 1]'hx' -
        (positionsWhere pd M.1 1)[x]'hx_lt at hs_lt
  change x = M.1.count .down →
      sStep D.1 (k + 1) = n - (positionsWhere pd M.1 1)[x]'hx_lt at hs_eq
  have hsym : starMotzkinOfDyck hn D = M := by
    simpa [D] using (starMotzkinEquivDyck n hn).symm_apply_apply M
  have hsingle : IsDyckSingleStar n r s D ↔ rStep D.1 (k + 1) = r ∧ sStep D.1 (k + 1) = s := by
    rw [isDyckSingleStar_iff]
    constructor
    · rintro ⟨_, _, k', hk', hr', hs', rfl, rfl⟩
      rw [Finset.mem_Icc] at hk'
      have hmem : k' - 1 ∈ starIndices M.1 := by
        rw [mem_starIndices_iff, ← hsym, starMotzkinOfDyck_getElem? hn D (k' - 1) (by omega),
          show k' - 1 + 1 = k' by omega]
        simp [hr', hs']
      rw [hk, List.mem_singleton] at hmem
      have : k' = k + 1 := by omega
      subst this; exact ⟨rfl, rfl⟩
    · rintro ⟨hr, hs⟩
      exact ⟨hn, by rw [hsym]; exact hstar, k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        hrpos, hspos, hr, hs⟩
  rw [hsingle]
  have hp1_eq : oneIndexedPos? pu M.1 (y + 1) = some ((positionsWhere pu M.1 1)[y]'hy_lt) := by
    rw [oneIndexedPos?_eq_positionsWhere pu M.1 (Nat.succ_pos y),
      show y + 1 - 1 = y by omega, List.getElem?_eq_getElem hy_lt]
  have hq1_eq : oneIndexedPos? pd M.1 (x + 1) = some ((positionsWhere pd M.1 1)[x]'hx_lt) := by
    rw [oneIndexedPos?_eq_positionsWhere pd M.1 (Nat.succ_pos x),
      show x + 1 - 1 = x by omega, List.getElem?_eq_getElem hx_lt]
  have hy_pred_lt : y - 1 < (positionsWhere pu M.1 1).length := by omega
  have hp2_eq : ∀ hy0 : 0 < y,
      oneIndexedPos? (· == .up) M.1 y =
        some ((positionsWhere pu M.1 1)[y - 1]'hy_pred_lt) ∧
      (positionsWhere pu M.1 1)[y - 1]'hy_pred_lt < (positionsWhere pu M.1 1)[y]'hy_lt :=
    fun hy0 ↦ by
      have h1 : oneIndexedPos? (· == .up) M.1 y = oneIndexedPos? pu M.1 y := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hy0
        rw [hj, oneIndexedPos?_succ, oneIndexedPos?_succ,
          nthIndex_up_or_star_eq_up_of_lt_x hk (by omega)]
      rw [h1, oneIndexedPos?_eq_positionsWhere pu M.1 hy0, List.getElem?_eq_getElem hy_pred_lt]
      exact ⟨rfl, List.pairwise_iff_getElem.mp (pairwise_lt_positionsWhere pu M.1 1).1 _ _
        hy_pred_lt hy_lt (by omega)⟩
  have hq1_lt_n : (positionsWhere pd M.1 1)[x]'hx_lt < n := by
    have hb := (pairwise_lt_positionsWhere pd M.1 1).2 _ (List.getElem_mem hx_lt)
    rw [M.2.1] at hb; exact Nat.lt_of_lt_of_le hb.2 (by rw [Nat.add_sub_of_le hn])
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨⟨(positionsWhere pu M.1 1)[y]'hy_lt, hp1_eq, ?_, ?_⟩,
      ⟨(positionsWhere pd M.1 1)[x]'hx_lt, hq1_eq, ?_, ?_⟩⟩
    · intro hy0
      simp only [hy0, ↓reduceIte, Nat.sub_zero, hr] at hr_eq ⊢
      exact hr_eq.symm
    · intro hy0
      obtain ⟨hpos2, hlt2⟩ := hp2_eq hy0
      refine ⟨(positionsWhere pu M.1 1)[y - 1]'hy_pred_lt, hpos2, ?_⟩
      have hne : y ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hr_eq; omega
    · intro hlt
      obtain ⟨hx', hseq⟩ := hs_lt hlt
      have hq2_eq : oneIndexedPos? pd M.1 (x + 2) =
          some ((positionsWhere pd M.1 1)[x + 1]'hx') := by
        rw [oneIndexedPos?_eq_positionsWhere pd M.1 (by omega), show x + 2 - 1 = x + 1 by omega,
          List.getElem?_eq_getElem hx']
      have hq_lt : (positionsWhere pd M.1 1)[x]'hx_lt < (positionsWhere pd M.1 1)[x + 1]'hx' :=
        List.pairwise_iff_getElem.mp (pairwise_lt_positionsWhere pd M.1 1).1 _ _
          hx_lt hx' (by omega)
      exact ⟨(positionsWhere pd M.1 1)[x + 1]'hx', hq2_eq, by omega⟩
    · intro heq; have hseq := hs_eq heq; omega
  · rintro ⟨⟨p₁, hp1, hy0, hypos⟩, ⟨q₁, hq1, hxlt, hxeq⟩⟩
    rw [hp1_eq, Option.some.injEq] at hp1; subst hp1
    rw [hq1_eq, Option.some.injEq] at hq1; subst hq1
    constructor
    · by_cases hyz : y = 0
      · have hp1r := hy0 hyz
        simp only [hyz, ↓reduceIte, Nat.sub_zero] at hr_eq hp1r
        exact hr_eq.trans hp1r
      · have hypos' : 0 < y := Nat.pos_of_ne_zero hyz
        obtain ⟨p₂, hp2, hsum⟩ := hypos hypos'
        obtain ⟨hp2', hlt2⟩ := hp2_eq hypos'
        rw [hp2', Option.some.injEq] at hp2; subst hp2
        simp only [hyz, ↓reduceIte] at hr_eq; omega
    · rcases lt_or_eq_of_le hxd with hlt | heq
      · obtain ⟨hx', hseq⟩ := hs_lt hlt
        obtain ⟨q₂, hq2, hsum⟩ := hxlt hlt
        have hq2' : oneIndexedPos? pd M.1 (x + 2) =
            some ((positionsWhere pd M.1 1)[x + 1]'hx') := by
          rw [oneIndexedPos?_eq_positionsWhere pd M.1 (by omega), show x + 2 - 1 = x + 1 by omega,
            List.getElem?_eq_getElem hx']
        rw [hq2', Option.some.injEq] at hq2; subst hq2; omega
      · have hseq := hs_eq heq; have hsum := hxeq heq; omega

/-- Repaired single-star observation: for `D ∈ D_n^{r,s}` with `w = M^*_D`, `x = x(D)`, `y = y(D)`,
`r` is the gap between the `(y + 1)`-st occurrence of `u` or `*` and the `y`-th occurrence of `u`
(or the position of the first `u` or `*` when `y = 0`), and `s` is the gap between the `(x + 2)`-nd
and `(x + 1)`-st occurrences of `d` or `*` (or `n` minus the position of the last `d` or `*` when
`x = #d`). -/
theorem obsRS_repaired {n r s : ℕ} (D : dyckSingleStar n r s) :
    let hn := D.2.one_le_n
    let w := (starMotzkinOfDyck hn D.1).1
    let x := xStat hn D.1
    let y := yStat hn D.1
    (∃ p₁ p₂, oneIndexedPos? (fun c ↦ c == .up || c == .star) w (y + 1) = some p₁ ∧
      (0 < y → oneIndexedPos? (· == .up) w y = some p₂ ∧ p₁ = p₂ + r) ∧
      (y = 0 → p₁ = r)) ∧
    (∃ q₁, oneIndexedPos? (fun c ↦ c == .down || c == .star) w (x + 1) = some q₁ ∧
      (x < w.count .down →
        ∃ q₂, oneIndexedPos? (fun c ↦ c == .down || c == .star) w (x + 2) = some q₂ ∧
          q₂ = q₁ + s) ∧
      (x = w.count .down → q₁ + s = n)) := by
  dsimp only
  set hn := D.2.one_le_n
  set M := starMotzkinOfDyck hn D.1
  obtain ⟨_, hstar, _⟩ := (isDyckSingleStar_iff n r s D.1).mp D.2
  obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp (by rw [starIndices_length, hstar])
  have h0 : (starIndices M.1)[0]? = some k := by rw [hk]; rfl
  have hx : xStat hn D.1 = (M.1.take k).count .up := by
    rw [xStat_def, countBeforeStar_of_getElem? h0]
  have hy : yStat hn D.1 = (M.1.take k).count .down := by
    rw [yStat_def, countBeforeStar_of_getElem? h0]
  have hD : dyckOfStarMotzkin hn M = D.1 := by
    simpa [M] using (starMotzkinEquivDyck n hn).apply_symm_apply D.1
  obtain ⟨⟨p₁, hp1, hy0, hypos⟩, hq⟩ :=
    (isDyckSingleStar_iff_starMotzkin hn M hstar hk).mp (by rw [hD]; exact D.2)
  rw [hx, hy]
  refine ⟨?_, hq⟩
  by_cases h : 0 < (M.1.take k).count .down
  · obtain ⟨p₂, hp2, hsum⟩ := hypos h
    exact ⟨p₁, p₂, hp1, fun _ ↦ ⟨hp2, hsum⟩, hy0⟩
  · exact ⟨p₁, 0, hp1, fun h' ↦ absurd h' h, hy0⟩

/-! ### Concrete computation helpers, counterexamples, Figure `L1`, and worked example -/

private def expandBlocks : List (ℕ × ℕ) → List DyckStep
  | [] => []
  | (du, dd) :: bs => List.replicate du .U ++ List.replicate dd .D ++ expandBlocks bs

private lemma expandBlocks_eq_ofBlocks : ∀ bs : List (ℕ × ℕ), expandBlocks bs = ofBlocks bs
  | [] => by simp [expandBlocks]
  | (du, dd) :: bs => by simp [expandBlocks, ofBlocks_cons, expandBlocks_eq_ofBlocks bs]

private def rStepVal (asc des : List ℕ) (k : ℕ) : ℕ :=
  let idx := asc.idxOf k
  if idx + 1 < asc.length then
    des.getD idx 0 - match idx with | 0 => 0 | m + 1 => des.getD m 0
  else 0

private def sStepVal (asc des : List ℕ) (k : ℕ) : ℕ :=
  let idx := des.idxOf k
  if idx + 1 < des.length then asc.getD (idx + 1) 0 - asc.getD idx 0 else 0

private lemma rStep_eq_rStepVal (D : DyckWord) (k : ℕ) :
    rStep D k = rStepVal (ascentSeq D) (descentSeq D) k := by
  dsimp only [rStepVal]
  set idx := (ascentSeq D).idxOf k
  split_ifs with hlt
  · have hidx : idx < (ascentSeq D).length := Nat.lt_of_succ_lt hlt
    have hk_eq : (ascentSeq D)[idx]'hidx = k := by
      change (ascentSeq D)[(ascentSeq D).idxOf k]'hidx = k
      exact List.getElem_idxOf hidx
    have hr := rStep_eq_if_sub hlt
    rw [hk_eq] at hr; rw [hr]
    have hdes_len : idx < (descentSeq D).length := by
      rw [← length_ascentSeq_eq_length_descentSeq]; exact hidx
    have hget0 : (descentSeq D)[idx]'hdes_len = (descentSeq D).getD idx 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdes_len]
    rw [hget0]
    by_cases h0 : idx = 0
    · simp [h0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hm_lt : m < (descentSeq D).length := by omega
      have hgetm : (descentSeq D)[idx - 1]'(by
          rw [← length_ascentSeq_eq_length_descentSeq]; omega) =
          (descentSeq D).getD m 0 := by
        have hid : idx - 1 = m := by omega
        simp [hid, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), hgetm]
      simp [hm]
  · by_cases hmem : k ∈ ascentSeq D
    · have hidx : idx < (ascentSeq D).length := List.idxOf_lt_length_iff.mpr hmem
      have hne : ascentSeq D ≠ [] :=
        List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx)
      have hlast_idx : idx = (ascentSeq D).length - 1 := by omega
      have hpos : 0 < D.semilength := by
        have := mem_ascentSeq_pos_le hmem; omega
      have hlast := getLast?_ascentSeq hpos
      have hk_eq : k = D.semilength := by
        have hgl := List.getLast?_eq_some_getLast hne
        rw [List.getLast_eq_getElem hne] at hgl
        have hg : (ascentSeq D).getD ((ascentSeq D).length - 1) 0 = D.semilength := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one),
            Option.getD_some]
          exact Option.some.inj (hgl.symm.trans hlast)
        have hk' : (ascentSeq D).getD idx 0 = k := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          change (ascentSeq D)[(ascentSeq D).idxOf k]'hidx = k
          exact List.getElem_idxOf hidx
        rw [← hk', hlast_idx]; exact hg
      by_contra h0
      have := (rStep_pos_iff_mem_ascentSeq.mp (Nat.pos_of_ne_zero h0)).2; omega
    · exact rStep_eq_zero_of_not_mem_ascentSeq hmem

private lemma sStep_eq_sStepVal (D : DyckWord) (k : ℕ) :
    sStep D k = sStepVal (ascentSeq D) (descentSeq D) k := by
  dsimp only [sStepVal]
  set idx := (descentSeq D).idxOf k
  split_ifs with hlt
  · have hidx : idx < (descentSeq D).length := Nat.lt_of_succ_lt hlt
    have hk_eq : (descentSeq D)[idx]'hidx = k := by
      change (descentSeq D)[(descentSeq D).idxOf k]'hidx = k
      exact List.getElem_idxOf hidx
    have hs := sStep_eq_sub_of_mem_descentSeq hlt
    rw [hk_eq] at hs; rw [hs]
    have hasc1 : idx + 1 < (ascentSeq D).length := by
      rw [length_ascentSeq_eq_length_descentSeq]; exact hlt
    have hasc0 : idx < (ascentSeq D).length := Nat.lt_of_succ_lt hasc1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hasc1,
      List.getElem?_eq_getElem hasc0]
  · by_cases hmem : k ∈ descentSeq D
    · have hidx : idx < (descentSeq D).length := List.idxOf_lt_length_iff.mpr hmem
      have hne : descentSeq D ≠ [] :=
        List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx)
      have hlast_idx : idx = (descentSeq D).length - 1 := by omega
      have hpos : 0 < D.semilength := by
        have := mem_descentSeq_pos_le hmem; omega
      have hlast := getLast?_descentSeq hpos
      have hk_eq : k = D.semilength := by
        have hgl := List.getLast?_eq_some_getLast hne
        rw [List.getLast_eq_getElem hne] at hgl
        have hg : (descentSeq D).getD ((descentSeq D).length - 1) 0 = D.semilength := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one),
            Option.getD_some]
          exact Option.some.inj (hgl.symm.trans hlast)
        have hk' : (descentSeq D).getD idx 0 = k := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          change (descentSeq D)[(descentSeq D).idxOf k]'hidx = k
          exact List.getElem_idxOf hidx
        rw [← hk', hlast_idx]; exact hg
      by_contra h0
      have := (sStep_pos_iff_mem_descentSeq.mp (Nat.pos_of_ne_zero h0)).2; omega
    · exact sStep_eq_zero_of_not_mem_descentSeq hmem

private lemma starMotzkinOfDyck_toList_eq {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    (starMotzkinOfDyck hn D).1 =
      (List.range (n - 1)).map fun j ↦
        if 0 < rStepVal (ascentSeq D.1) (descentSeq D.1) (j + 1) then
          (if 0 < sStepVal (ascentSeq D.1) (descentSeq D.1) (j + 1) then .star else .down)
        else (if 0 < sStepVal (ascentSeq D.1) (descentSeq D.1) (j + 1) then .up else .level) := by
  refine List.ext_getElem (by simp [(starMotzkinOfDyck hn D).2.1]) fun j hj1 hj2 ↦ ?_
  rw [starMotzkinOfDyck_getElem hn D j hj1, List.getElem_map, List.getElem_range,
    rStep_eq_rStepVal, sStep_eq_sStepVal]

private lemma lStat_eq_range_prod {n : ℕ} (D : DyckPathN n) :
    lStat D.1 = ((List.range (n - 1)).map fun j ↦
      (rStepVal (ascentSeq D.1) (descentSeq D.1) (j + 1) +
        sStepVal (ascentSeq D.1) (descentSeq D.1) (j + 1)).choose
          (rStepVal (ascentSeq D.1) (descentSeq D.1) (j + 1))).prod := by
  rw [lStat_def, D.2]
  have hnodup : ((List.range (n - 1)).map (· + 1)).Nodup :=
    List.nodup_range.map (fun _ _ h ↦ by omega)
  have hset : ((List.range (n - 1)).map (· + 1)).toFinset = Finset.Icc 1 (n - 1) := by
    ext i; simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨j, hj, hji⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨i - 1, by omega, by omega⟩⟩
  rw [← hset, List.prod_toFinset _ hnodup, List.map_map]
  congr 1; refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply, rStep_eq_rStepVal, sStep_eq_sStepVal]

private def mkDyck (n : ℕ) (bs : List (ℕ × ℕ))
    (hU : (expandBlocks bs).count .U = n) (hD : (expandBlocks bs).count .D = n)
    (hpre : ∀ k : Fin ((expandBlocks bs).length + 1),
      ((expandBlocks bs).take k.1).count .D ≤ ((expandBlocks bs).take k.1).count .U) :
    DyckPathN n :=
  ⟨⟨expandBlocks bs, by rw [hU, hD], fun k ↦ by
      by_cases hk : k ≤ (expandBlocks bs).length
      · exact hpre ⟨k, Nat.lt_succ_of_le hk⟩
      · rw [List.take_of_length_le (by omega), hU, hD]⟩,
    by change (expandBlocks bs).count .U = n; exact hU⟩

private lemma mkDyck_seqs (n : ℕ) (bs : List (ℕ × ℕ)) (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hU : (expandBlocks bs).count .U = n) (hD : (expandBlocks bs).count .D = n)
    (hpre : ∀ k : Fin ((expandBlocks bs).length + 1),
      ((expandBlocks bs).take k.1).count .D ≤ ((expandBlocks bs).take k.1).count .U) :
    ascentSeq (mkDyck n bs hU hD hpre).1 = prefixSums 0 (bs.map Prod.fst) ∧
    descentSeq (mkDyck n bs hU hD hpre).1 = prefixSums 0 (bs.map Prod.snd) := by
  have hto : (mkDyck n bs hU hD hpre).1.toList = ofBlocks bs := expandBlocks_eq_ofBlocks bs
  rw [ascentSeq_eq_prefixSums, descentSeq_eq_prefixSums, hto, dyckBlocks_ofBlocks bs hbs]
  exact ⟨rfl, rfl⟩

/-- Counterexample to the literal first boundary clause of the single-star observation:
when `y = 0` and `x = 0`, the first `.up` exists (at 1-indexed position `2`), while `r = 1`. -/
theorem obsRS_bullet1_counterexample :
    ∃ (n r s : ℕ) (D : dyckSingleStar n r s),
      1 ≤ r ∧ 1 ≤ s ∧
      yStat D.2.one_le_n D.1 = 0 ∧
      oneIndexedPos? (· == .up) (starMotzkinOfDyck D.2.one_le_n D.1).1 1 ≠ some r ∧
      ∃ idx, oneIndexedPos? (· == .up) (starMotzkinOfDyck D.2.one_le_n D.1).1 1 = some idx := by
  let bs : List (ℕ × ℕ) := [(1, 1), (2, 1), (1, 2)]
  let D : DyckPathN 4 := mkDyck 4 bs (by decide) (by decide) (by decide)
  have ⟨hasc, hdes⟩ := mkDyck_seqs 4 bs (by decide) (by decide) (by decide) (by decide)
  have hasc' : ascentSeq D.1 = [1, 3, 4] := by simpa [bs] using hasc
  have hdes' : descentSeq D.1 = [1, 2, 4] := by simpa [bs] using hdes
  have hM : (starMotzkinOfDyck (by decide) D).1 = [.star, .up, .down] := by
    rw [starMotzkinOfDyck_toList_eq, hasc', hdes']; decide
  have hr1 : rStep D.1 1 = 1 := by rw [rStep_eq_rStepVal, hasc', hdes']; decide
  have hs1 : sStep D.1 1 = 2 := by rw [sStep_eq_sStepVal, hasc', hdes']; decide
  have hss : IsDyckSingleStar 4 1 2 D := by
    rw [isDyckSingleStar_iff]
    exact ⟨by decide, by rw [hM]; decide, 1, by decide, by omega, by omega, hr1, hs1⟩
  have hsi : starIndices (starMotzkinOfDyck (by decide) D).1 = [0] := by
    refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices _) (by simp) fun j ↦ ?_
    rw [mem_starIndices_iff, hM]; rcases j with _ | _ | _ | j <;> simp
  have hy0 : yStat (by decide) D = 0 := by
    rw [yStat_def, countBeforeStar_of_getElem? (k := 0) (by simp [hsi]), hM]; decide
  have hpos : oneIndexedPos? (· == .up) (starMotzkinOfDyck (by decide) D).1 1 = some 2 := by
    rw [oneIndexedPos?_eq_some_iff, hM]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨4, 1, 2, ⟨D, hss⟩, by decide, by decide, hy0, by rw [hpos]; decide, ⟨2, hpos⟩⟩

/-- Boundary counterexample with no `.up` steps at all (`n = 2`, `M^*_D = [*]`, `r = 1`,
`s = 1`). -/
theorem obsRS_bullet1_counterexample_no_up :
    ∃ (n r s : ℕ) (D : dyckSingleStar n r s),
      1 ≤ r ∧ 1 ≤ s ∧
      yStat D.2.one_le_n D.1 = 0 ∧
      oneIndexedPos? (· == .up) (starMotzkinOfDyck D.2.one_le_n D.1).1 1 = none := by
  let bs : List (ℕ × ℕ) := [(1, 1), (1, 1)]
  let D : DyckPathN 2 := mkDyck 2 bs (by decide) (by decide) (by decide)
  have ⟨hasc, hdes⟩ := mkDyck_seqs 2 bs (by decide) (by decide) (by decide) (by decide)
  have hasc' : ascentSeq D.1 = [1, 2] := by simpa [bs] using hasc
  have hdes' : descentSeq D.1 = [1, 2] := by simpa [bs] using hdes
  have hM : (starMotzkinOfDyck (by decide) D).1 = [.star] := by
    rw [starMotzkinOfDyck_toList_eq, hasc', hdes']; decide
  have hr1 : rStep D.1 1 = 1 := by rw [rStep_eq_rStepVal, hasc', hdes']; decide
  have hs1 : sStep D.1 1 = 1 := by rw [sStep_eq_sStepVal, hasc', hdes']; decide
  have hss : IsDyckSingleStar 2 1 1 D := by
    rw [isDyckSingleStar_iff]
    exact ⟨by decide, by rw [hM]; decide, 1, by decide, by omega, by omega, hr1, hs1⟩
  have hsi : starIndices (starMotzkinOfDyck (by decide) D).1 = [0] := by
    refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices _) (by simp) fun j ↦ ?_
    rw [mem_starIndices_iff, hM]; cases j <;> simp
  have hy0 : yStat (by decide) D = 0 := by
    rw [yStat_def, countBeforeStar_of_getElem? (k := 0) (by simp [hsi]), hM]; decide
  have hnone : oneIndexedPos? (· == .up) (starMotzkinOfDyck (by decide) D).1 1 = none := by
    rw [oneIndexedPos?_succ, hM, (nthIndex_eq_none_iff _ _ _).mpr (by decide)]; rfl
  exact ⟨2, 1, 1, ⟨D, hss⟩, by decide, by decide, hy0, hnone⟩

/-- Counterexample to the literal second boundary clause of the single-star observation:
when `x = #d` and all `.down` steps precede `.star`, the last `.down` exists (at 1-indexed
position `2`), while `n - s = 3`. -/
theorem obsRS_bullet2_counterexample :
    ∃ (n r s : ℕ) (D : dyckSingleStar n r s),
      1 ≤ r ∧ 1 ≤ s ∧
      xStat D.2.one_le_n D.1 = (starMotzkinOfDyck D.2.one_le_n D.1).1.count .down ∧
      oneIndexedPos? (· == .down) (starMotzkinOfDyck D.2.one_le_n D.1).1
        ((starMotzkinOfDyck D.2.one_le_n D.1).1.count .down) ≠ some (n - s) ∧
      ∃ idx, oneIndexedPos? (· == .down) (starMotzkinOfDyck D.2.one_le_n D.1).1
        ((starMotzkinOfDyck D.2.one_le_n D.1).1.count .down) = some idx := by
  let bs : List (ℕ × ℕ) := [(2, 1), (1, 2), (1, 1)]
  let D : DyckPathN 4 := mkDyck 4 bs (by decide) (by decide) (by decide)
  have ⟨hasc, hdes⟩ := mkDyck_seqs 4 bs (by decide) (by decide) (by decide) (by decide)
  have hasc' : ascentSeq D.1 = [2, 3, 4] := by simpa [bs] using hasc
  have hdes' : descentSeq D.1 = [1, 3, 4] := by simpa [bs] using hdes
  have hM : (starMotzkinOfDyck (by decide) D).1 = [.up, .down, .star] := by
    rw [starMotzkinOfDyck_toList_eq, hasc', hdes']; decide
  have hr3 : rStep D.1 3 = 2 := by rw [rStep_eq_rStepVal, hasc', hdes']; decide
  have hs3 : sStep D.1 3 = 1 := by rw [sStep_eq_sStepVal, hasc', hdes']; decide
  have hss : IsDyckSingleStar 4 2 1 D := by
    rw [isDyckSingleStar_iff]
    exact ⟨by decide, by rw [hM]; decide, 3, by decide, by omega, by omega, hr3, hs3⟩
  have hsi : starIndices (starMotzkinOfDyck (by decide) D).1 = [2] := by
    refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices _) (by simp) fun j ↦ ?_
    rw [mem_starIndices_iff, hM]; rcases j with _ | _ | _ | j <;> simp
  have hx1 : xStat (by decide) D = 1 := by
    rw [xStat_def, countBeforeStar_of_getElem? (k := 2) (by simp [hsi]), hM]; decide
  have hcd : (starMotzkinOfDyck (by decide) D).1.count .down = 1 := by rw [hM]; decide
  have hpos : oneIndexedPos? (· == .down) (starMotzkinOfDyck (by decide) D).1 1 = some 2 := by
    rw [oneIndexedPos?_eq_some_iff, hM]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  exact ⟨4, 2, 1, ⟨D, hss⟩, by decide, by decide, by rw [hx1, hcd],
    by rw [hcd, hpos]; decide, ⟨2, by rw [hcd, hpos]⟩⟩

private def mkL1OfBlocks (bs : List (ℕ × ℕ)) (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hU : (expandBlocks bs).count .U = 5) (hD : (expandBlocks bs).count .D = 5)
    (hpre : ∀ k : Fin ((expandBlocks bs).length + 1),
      ((expandBlocks bs).take k.1).count .D ≤ ((expandBlocks bs).take k.1).count .U)
    (hl : ((List.range 4).map fun j ↦
      (rStepVal (prefixSums 0 (bs.map Prod.fst)) (prefixSums 0 (bs.map Prod.snd)) (j + 1) +
        sStepVal (prefixSums 0 (bs.map Prod.fst)) (prefixSums 0 (bs.map Prod.snd)) (j + 1)).choose
          (rStepVal (prefixSums 0 (bs.map Prod.fst)) (prefixSums 0 (bs.map Prod.snd))
            (j + 1))).prod = 1) :
    dyckWithL 5 1 :=
  ⟨mkDyck 5 bs hU hD hpre, by
    rw [lStat_eq_range_prod, (mkDyck_seqs 5 bs hbs hU hD hpre).1,
      (mkDyck_seqs 5 bs hbs hU hD hpre).2]
    exact hl⟩

/-- Complete verification of the nine Dyck paths of semilength `5` with `L(D) = 1`, their
`r`-`s` arrays, modified Motzkin words, and corresponding length-`4` Motzkin paths. -/
theorem figure_L1 :
    ∃ L : List (dyckWithL 5 1),
      L.Nodup ∧ L.length = 9 ∧ Nat.motzkin 4 = 9 ∧ L.toFinset = Finset.univ ∧
      L.map (fun D ↦ D.1.1.toList) =
        [ofBlocks [(5, 5)],
         ofBlocks [(4, 1), (1, 4)],
         ofBlocks [(4, 2), (1, 3)],
         ofBlocks [(4, 3), (1, 2)],
         ofBlocks [(3, 1), (2, 4)],
         ofBlocks [(3, 2), (2, 3)],
         ofBlocks [(2, 1), (3, 4)],
         ofBlocks [(3, 1), (1, 1), (1, 3)],
         ofBlocks [(2, 1), (2, 2), (1, 2)]] ∧
      L.map (fun D ↦ (List.range 4).map (fun i ↦ rStep D.1.1 (i + 1))) =
        [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 2], [0, 0, 0, 3], [0, 0, 1, 0],
         [0, 0, 2, 0], [0, 1, 0, 0], [0, 0, 1, 1], [0, 1, 0, 2]] ∧
      L.map (fun D ↦ (List.range 4).map (fun i ↦ sStep D.1.1 (i + 1))) =
        [[0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [2, 0, 0, 0],
         [0, 2, 0, 0], [3, 0, 0, 0], [1, 1, 0, 0], [2, 0, 1, 0]] ∧
      L.map (fun D ↦ (starMotzkinOfDyck (by decide) D.1).1) =
        [[.level, .level, .level, .level],
         [.up, .level, .level, .down],
         [.level, .up, .level, .down],
         [.level, .level, .up, .down],
         [.up, .level, .down, .level],
         [.level, .up, .down, .level],
         [.up, .down, .level, .level],
         [.up, .up, .down, .down],
         [.up, .down, .up, .down]] ∧
      L.map (fun D ↦ (dyckWithLOneEquivMotzkin 5 (by decide) D).1) =
        [[.level, .level, .level, .level],
         [.up, .level, .level, .down],
         [.level, .up, .level, .down],
         [.level, .level, .up, .down],
         [.up, .level, .down, .level],
         [.level, .up, .down, .level],
         [.up, .down, .level, .level],
         [.up, .up, .down, .down],
         [.up, .down, .up, .down]] := by
  let D1 := mkL1OfBlocks [(5, 5)] (by decide) (by decide) (by decide) (by decide)
    (by simp [rStepVal, sStepVal])
  let D2 := mkL1OfBlocks [(4, 1), (1, 4)] (by decide) (by decide) (by decide) (by decide)
    (by
      simp only [rStepVal, sStepVal, prefixSums_cons, prefixSums_nil, List.map_cons,
        List.map_nil, zero_add]
      decide)
  let D3 := mkL1OfBlocks [(4, 2), (1, 3)] (by decide) (by decide) (by decide) (by decide)
    (by
      simp only [rStepVal, sStepVal, prefixSums_cons, prefixSums_nil, List.map_cons,
        List.map_nil, zero_add]
      decide)
  let D4 := mkL1OfBlocks [(4, 3), (1, 2)] (by decide) (by decide) (by decide) (by decide)
    (by
      simp only [rStepVal, sStepVal, prefixSums_cons, prefixSums_nil, List.map_cons,
        List.map_nil, zero_add]
      decide)
  let D5 := mkL1OfBlocks [(3, 1), (2, 4)] (by decide) (by decide) (by decide) (by decide)
    (by
      simp only [rStepVal, sStepVal, prefixSums_cons, prefixSums_nil, List.map_cons,
        List.map_nil, zero_add]
      decide)
  let D6 := mkL1OfBlocks [(3, 2), (2, 3)] (by decide) (by decide) (by decide) (by decide)
    (by
      simp only [rStepVal, sStepVal, prefixSums_cons, prefixSums_nil, List.map_cons,
        List.map_nil, zero_add]
      decide)
  let D7 := mkL1OfBlocks [(2, 1), (3, 4)] (by decide) (by decide) (by decide) (by decide)
    (by
      simp only [rStepVal, sStepVal, prefixSums_cons, prefixSums_nil, List.map_cons,
        List.map_nil, zero_add]
      decide)
  let D8 := mkL1OfBlocks [(3, 1), (1, 1), (1, 3)] (by decide) (by decide) (by decide) (by decide)
    (by
      simp only [rStepVal, sStepVal, prefixSums_cons, prefixSums_nil, List.map_cons,
        List.map_nil, zero_add]
      decide)
  let D9 := mkL1OfBlocks [(2, 1), (2, 2), (1, 2)] (by decide) (by decide) (by decide) (by decide)
    (by
      simp only [rStepVal, sStepVal, prefixSums_cons, prefixSums_nil, List.map_cons,
        List.map_nil, zero_add]
      decide)
  let L : List (dyckWithL 5 1) := [D1, D2, D3, D4, D5, D6, D7, D8, D9]
  have hlist : L.map (fun D ↦ D.1.1.toList) =
      [ofBlocks [(5, 5)], ofBlocks [(4, 1), (1, 4)], ofBlocks [(4, 2), (1, 3)],
       ofBlocks [(4, 3), (1, 2)], ofBlocks [(3, 1), (2, 4)], ofBlocks [(3, 2), (2, 3)],
       ofBlocks [(2, 1), (3, 4)], ofBlocks [(3, 1), (1, 1), (1, 3)],
       ofBlocks [(2, 1), (2, 2), (1, 2)]] := by
    simp only [L, D1, D2, D3, D4, D5, D6, D7, D8, D9, mkL1OfBlocks, mkDyck, List.map_cons,
      List.map_nil, expandBlocks_eq_ofBlocks]
  have hnodup : L.Nodup := List.Nodup.of_map (fun D ↦ D.1.1.toList) (by
    rw [hlist]; simp only [ofBlocks_cons, ofBlocks_nil]; decide)
  have hcard : Fintype.card (dyckWithL 5 1) = 9 := by
    rw [theoremL1 (by decide)]; exact Nat.motzkin_four
  have huniv : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_card L.toFinset (by rw [List.toFinset_card_of_nodup hnodup, hcard]; rfl)
  have h1 := mkDyck_seqs 5 [(5, 5)] (by decide) (by decide) (by decide) (by decide)
  have h2 := mkDyck_seqs 5 [(4, 1), (1, 4)] (by decide) (by decide) (by decide) (by decide)
  have h3 := mkDyck_seqs 5 [(4, 2), (1, 3)] (by decide) (by decide) (by decide) (by decide)
  have h4 := mkDyck_seqs 5 [(4, 3), (1, 2)] (by decide) (by decide) (by decide) (by decide)
  have h5 := mkDyck_seqs 5 [(3, 1), (2, 4)] (by decide) (by decide) (by decide) (by decide)
  have h6 := mkDyck_seqs 5 [(3, 2), (2, 3)] (by decide) (by decide) (by decide) (by decide)
  have h7 := mkDyck_seqs 5 [(2, 1), (3, 4)] (by decide) (by decide) (by decide) (by decide)
  have h8 := mkDyck_seqs 5 [(3, 1), (1, 1), (1, 3)] (by decide) (by decide) (by decide) (by decide)
  have h9 := mkDyck_seqs 5 [(2, 1), (2, 2), (1, 2)] (by decide) (by decide) (by decide) (by decide)
  have hM : L.map (fun D ↦ (starMotzkinOfDyck (by decide) D.1).1) =
      [[.level, .level, .level, .level], [.up, .level, .level, .down],
       [.level, .up, .level, .down], [.level, .level, .up, .down],
       [.up, .level, .down, .level], [.level, .up, .down, .level],
       [.up, .down, .level, .level], [.up, .up, .down, .down], [.up, .down, .up, .down]] := by
    simp only [L, D1, D2, D3, D4, D5, D6, D7, D8, D9, mkL1OfBlocks, List.map_cons, List.map_nil,
      starMotzkinOfDyck_toList_eq, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
      h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]
    simp only [rStepVal, sStepVal, prefixSums_cons, prefixSums_nil, zero_add]
    decide
  have hMot : L.map (fun D ↦ (dyckWithLOneEquivMotzkin 5 (by decide) D).1) =
      [[.level, .level, .level, .level], [.up, .level, .level, .down],
       [.level, .up, .level, .down], [.level, .level, .up, .down],
       [.up, .level, .down, .level], [.level, .up, .down, .level],
       [.up, .down, .level, .level], [.up, .up, .down, .down], [.up, .down, .up, .down]] := by
    have hmap := congrArg (List.map eraseStars) hM
    rw [List.map_map] at hmap
    have hcomp : (eraseStars ∘ fun D : dyckWithL 5 1 ↦ (starMotzkinOfDyck (by decide) D.1).1) =
        fun D ↦ (dyckWithLOneEquivMotzkin 5 (by decide) D).1 :=
      funext fun D ↦ (dyckWithLOneEquivMotzkin_apply 5 (by decide) D).symm
    rw [hcomp] at hmap; rw [hmap]; simp [eraseStars_def]
  refine ⟨L, hnodup, rfl, Nat.motzkin_four, huniv, hlist, ?_, ?_, hM, hMot⟩
  · simp only [L, D1, D2, D3, D4, D5, D6, D7, D8, D9, mkL1OfBlocks, List.map_cons, List.map_nil,
      rStep_eq_rStepVal, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
      h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]
    simp only [rStepVal, prefixSums_cons, prefixSums_nil, zero_add]
    decide
  · simp only [L, D1, D2, D3, D4, D5, D6, D7, D8, D9, mkL1OfBlocks, List.map_cons, List.map_nil,
      sStep_eq_sStepVal, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
      h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]
    simp only [sStepVal, prefixSums_cons, prefixSums_nil, zero_add]
    decide

/-- Verification of the worked semilength-`11` example `D = uuuuudduudddduuduudddd`. -/
theorem example_obsRS_n11 :
    ∃ D : DyckPathN 11,
      D.1.toList = ofBlocks [(5, 2), (2, 4), (2, 1), (2, 4)] ∧
      ascentSeq D.1 = [5, 7, 9, 11] ∧
      descentSeq D.1 = [2, 6, 7, 11] ∧
      (List.range 10).map (fun i ↦ rStep D.1 (i + 1)) = [0, 0, 0, 0, 2, 0, 4, 0, 1, 0] ∧
      (List.range 10).map (fun i ↦ sStep D.1 (i + 1)) = [0, 2, 0, 0, 0, 2, 2, 0, 0, 0] ∧
      lStat D.1 = 15 ∧
      IsDyckSingleStar 11 4 2 D ∧
      (starMotzkinOfDyck (by decide) D).1 =
        [.level, .up, .level, .level, .down, .up, .star, .level, .down, .level] ∧
      xStat (by decide) D = 2 ∧
      yStat (by decide) D = 1 := by
  let bs : List (ℕ × ℕ) := [(5, 2), (2, 4), (2, 1), (2, 4)]
  let D : DyckPathN 11 := mkDyck 11 bs (by decide) (by decide) (by decide)
  have ⟨hasc, hdes⟩ := mkDyck_seqs 11 bs (by decide) (by decide) (by decide) (by decide)
  have hasc' : ascentSeq D.1 = [5, 7, 9, 11] := by simpa [bs] using hasc
  have hdes' : descentSeq D.1 = [2, 6, 7, 11] := by simpa [bs] using hdes
  have hM : (starMotzkinOfDyck (by decide) D).1 =
      [.level, .up, .level, .level, .down, .up, .star, .level, .down, .level] := by
    rw [starMotzkinOfDyck_toList_eq, hasc', hdes']; decide
  have hr7 : rStep D.1 7 = 4 := by rw [rStep_eq_rStepVal, hasc', hdes']; decide
  have hs7 : sStep D.1 7 = 2 := by rw [sStep_eq_sStepVal, hasc', hdes']; decide
  have hss : IsDyckSingleStar 11 4 2 D := by
    rw [isDyckSingleStar_iff]
    exact ⟨by decide, by rw [hM]; decide, 7, by decide, by omega, by omega, hr7, hs7⟩
  have hsi : starIndices (starMotzkinOfDyck (by decide) D).1 = [6] := by
    refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices _) (by simp) fun j ↦ ?_
    rw [mem_starIndices_iff, hM]
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp
  have hx : xStat (by decide) D = 2 := by
    rw [xStat_def, countBeforeStar_of_getElem? (k := 6) (by simp [hsi]), hM]; decide
  have hy : yStat (by decide) D = 1 := by
    rw [yStat_def, countBeforeStar_of_getElem? (k := 6) (by simp [hsi]), hM]; decide
  have hL : lStat D.1 = 15 := by
    rw [lStat_eq_range_prod, hasc', hdes']; decide
  have hr_row : (List.range 10).map (fun i ↦ rStep D.1 (i + 1)) =
      [0, 0, 0, 0, 2, 0, 4, 0, 1, 0] := by
    simp only [rStep_eq_rStepVal, hasc', hdes']; decide
  have hs_row : (List.range 10).map (fun i ↦ sStep D.1 (i + 1)) =
      [0, 2, 0, 0, 0, 2, 2, 0, 0, 0] := by
    simp only [sStep_eq_sStepVal, hasc', hdes']; decide
  exact ⟨D, expandBlocks_eq_ofBlocks bs, hasc', hdes', hr_row, hs_row, hL, hss, hM, hx, hy⟩

end Papers.arxiv_2205_09686
