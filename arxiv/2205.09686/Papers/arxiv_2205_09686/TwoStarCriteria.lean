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
# Two-Star Dyck Paths with $L(D) = 4$: Adjacency Characterization

Adjacency characterization of two-star modified Motzkin words corresponding to Dyck paths in
$\widehat{\mathcal{D}}_n$, together with the semilength-11 worked example.

## Main declarations

- `isFollowedBy`, `IsTwoStarFourCriteria`, `isTwoStarFourCriteria_iff`,
  `isDyckTwoStarFour_dyckOfStarMotzkin_iff`, `isDyckTwoStarFour_iff_criteria`: adjacency
  characterization of $\widehat{\mathcal{D}}_n$.
- `example_twoStarFour_n11`: verification of the semilength-11 worked example.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:663–692` (Example 5.1, `Lemma \ref{DM}`): `IsTwoStarFourCriteria`,
  `isDyckTwoStarFour_dyckOfStarMotzkin_iff`, `isDyckTwoStarFour_iff_criteria`,
  `example_twoStarFour_n11`.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### Helper predicates and sequence identities -/

/-- Predicate asserting that the `m`-th (0-indexed) `p`-element of `w` is followed by a `p`-element.
-/
def isFollowedBy (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep) (m : ℕ) : Prop :=
  ∃ idx, nthIndex p w m = some idx ∧ (w[idx + 1]?).any p = true

theorem isFollowedBy_iff (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep) (m : ℕ) :
    isFollowedBy p w m ↔ ∃ idx, nthIndex p w m = some idx ∧ (w[idx + 1]?).any p = true := Iff.rfl

/-- The four local adjacency criteria characterizing two-star words in $\widehat{\mathcal{D}}_n$. -/
def IsTwoStarFourCriteria (n : ℕ) (w : List StarMotzkinStep) : Prop :=
  let pd : StarMotzkinStep → Bool := fun c ↦ c == .down || c == .star
  let pu : StarMotzkinStep → Bool := fun c ↦ c == .up || c == .star
  let x1 := countBeforeStar .up 0 w
  let y1 := countBeforeStar .down 0 w
  let x2 := countBeforeStar .up 1 w
  let y2 := countBeforeStar .down 1 w
  isFollowedBy pd w x1 ∧
  (isFollowedBy pd w (x2 + 1) ∨ (x2 = w.count .down ∧ (w[n - 2]?).any pd = true)) ∧
  ((y1 = 0 ∧ (w[0]?).any pu = true) ∨ (0 < y1 ∧ isFollowedBy pu w (y1 - 1))) ∧
  isFollowedBy pu w y2

theorem isTwoStarFourCriteria_iff (n : ℕ) (w : List StarMotzkinStep) :
    IsTwoStarFourCriteria n w ↔
      isFollowedBy (fun c ↦ c == .down || c == .star) w (countBeforeStar .up 0 w) ∧
      (isFollowedBy (fun c ↦ c == .down || c == .star) w (countBeforeStar .up 1 w + 1) ∨
        (countBeforeStar .up 1 w = w.count .down ∧
          (w[n - 2]?).any (fun c ↦ c == .down || c == .star) = true)) ∧
      ((countBeforeStar .down 0 w = 0 ∧
          (w[0]?).any (fun c ↦ c == .up || c == .star) = true) ∨
        (0 < countBeforeStar .down 0 w ∧
          isFollowedBy (fun c ↦ c == .up || c == .star) w (countBeforeStar .down 0 w - 1))) ∧
      isFollowedBy (fun c ↦ c == .up || c == .star) w (countBeforeStar .down 1 w) := Iff.rfl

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

private lemma positionsWhere_succ_eq_map (p : StarMotzkinStep → Bool) (w : List StarMotzkinStep)
    (j : ℕ) : positionsWhere p w (j + 1) = (positionsWhere p w j).map (· + 1) := by
  have h1 := (pairwise_lt_positionsWhere p w (j + 1)).1
  have h2 : ((positionsWhere p w j).map (· + 1)).Pairwise (· < ·) :=
    (pairwise_lt_positionsWhere p w j).1.map (· + 1) fun _ _ h ↦ Nat.add_lt_add_right h 1
  refine pairwise_lt_eq_of_mem_iff h1 h2 fun x ↦ ?_
  rw [mem_positionsWhere_iff, List.mem_map]
  constructor
  · rintro ⟨hj, hany⟩
    refine ⟨x - 1, (mem_positionsWhere_iff p w j (x - 1)).mpr ⟨by omega, ?_⟩, by omega⟩
    rwa [show x - 1 - j = x - (j + 1) by omega]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyj, hany⟩ := (mem_positionsWhere_iff p w j y).mp hy
    exact ⟨by omega, by rwa [show y + 1 - (j + 1) = y - j by omega]⟩

private lemma ascentSeq_dyckOfStarMotzkin_eq {n : ℕ} (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1)) :
    ascentSeq (dyckOfStarMotzkin hn M).1 =
      positionsWhere (fun c ↦ c == .down || c == .star) M.1 1 ++ [n] := by
  let pd : StarMotzkinStep → Bool := fun c ↦ c == .down || c == .star
  have hpw := pairwise_lt_positionsWhere pd M.1 1
  have hpw' : (positionsWhere pd M.1 1 ++ [n]).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨hpw.1, by simp, fun x hx y hy ↦ by
      rw [List.mem_singleton.mp hy]; have := (hpw.2 x hx).2; rw [M.2.1] at this; omega⟩
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_ascentSeq _) hpw' fun k ↦ ?_
  rw [ascentSeq_dyckOfStarMotzkin, List.mem_append, List.mem_singleton, mem_positionsWhere_iff]
  constructor
  · rintro (⟨h1, _, h | h⟩ | rfl)
    · exact Or.inl ⟨h1, by simp [h]⟩
    · exact Or.inl ⟨h1, by simp [h]⟩
    · exact Or.inr rfl
  · rintro (⟨h1, hany⟩ | rfl)
    · cases hc : M.1[k - 1]? with
      | none => simp [hc] at hany
      | some c =>
        have hlt : k - 1 < M.1.length := (List.getElem?_eq_some_iff.mp hc).1
        rw [M.2.1] at hlt
        simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
        exact Or.inl ⟨h1, by omega, by rcases hany with rfl | rfl <;> [left; right] <;> rfl⟩
    · exact Or.inr rfl

private lemma descentSeq_dyckOfStarMotzkin_eq {n : ℕ} (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1)) :
    descentSeq (dyckOfStarMotzkin hn M).1 =
      positionsWhere (fun c ↦ c == .up || c == .star) M.1 1 ++ [n] := by
  let pu : StarMotzkinStep → Bool := fun c ↦ c == .up || c == .star
  have hpw := pairwise_lt_positionsWhere pu M.1 1
  have hpw' : (positionsWhere pu M.1 1 ++ [n]).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨hpw.1, by simp, fun x hx y hy ↦ by
      rw [List.mem_singleton.mp hy]; have := (hpw.2 x hx).2; rw [M.2.1] at this; omega⟩
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_descentSeq _) hpw' fun k ↦ ?_
  rw [descentSeq_dyckOfStarMotzkin, List.mem_append, List.mem_singleton, mem_positionsWhere_iff]
  constructor
  · rintro (⟨h1, _, h | h⟩ | rfl)
    · exact Or.inl ⟨h1, by simp [h]⟩
    · exact Or.inl ⟨h1, by simp [h]⟩
    · exact Or.inr rfl
  · rintro (⟨h1, hany⟩ | rfl)
    · cases hc : M.1[k - 1]? with
      | none => simp [hc] at hany
      | some c =>
        have hlt : k - 1 < M.1.length := (List.getElem?_eq_some_iff.mp hc).1
        rw [M.2.1] at hlt
        simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
        exact Or.inl ⟨h1, by omega, by rcases hany with rfl | rfl <;> [left; right] <;> rfl⟩
    · exact Or.inr rfl

private lemma nthIndex_succ_eq_add_one_iff {p : StarMotzkinStep → Bool}
    {w : List StarMotzkinStep} {m idx idx' : ℕ}
    (h1 : nthIndex p w m = some idx) (h2 : nthIndex p w (m + 1) = some idx') :
    idx' = idx + 1 ↔ (w[idx + 1]?).any p = true := by
  constructor
  · rintro rfl
    have hlt := nthIndex_lt_length h2
    rw [List.getElem?_eq_getElem hlt, Option.any_some]; exact getElem_of_nthIndex h2
  · intro hany
    cases hc : w[idx + 1]? with
    | none => simp [hc] at hany
    | some c =>
      have hlt : idx + 1 < w.length := (List.getElem?_eq_some_iff.mp hc).1
      have hget : w[idx + 1]'hlt = c := (List.getElem?_eq_some_iff.mp hc).2
      have hpc : p (w[idx + 1]'hlt) = true := by simpa [hc, hget] using hany
      have hcnt : (w.take (idx + 1)).countP p = m + 1 := by
        rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length h1), Option.toList_some,
          List.countP_append, List.countP_singleton, countP_take_of_nthIndex h1,
          getElem_of_nthIndex h1]
        simp
      have h2' : nthIndex p w (m + 1) = some (idx + 1) :=
        (nthIndex_eq_some_iff p w (m + 1) (idx + 1)).mpr ⟨hlt, hpc, hcnt⟩
      exact Option.some.inj (h2.symm.trans h2')

private lemma isFollowedBy_iff_getElem_sub {p : StarMotzkinStep → Bool} {w : List StarMotzkinStep}
    {m : ℕ} (hm : m + 1 < (positionsWhere p w 0).length) :
    (positionsWhere p w 0)[m + 1]'hm -
        (positionsWhere p w 0)[m]'(Nat.lt_of_succ_lt hm) = 1 ↔ isFollowedBy p w m := by
  have hm0 := Nat.lt_of_succ_lt hm
  have h1 : nthIndex p w m = some ((positionsWhere p w 0)[m]'hm0) := by
    rw [nthIndex_eq_positionsWhere, List.getElem?_eq_getElem hm0]
  have h2 : nthIndex p w (m + 1) = some ((positionsWhere p w 0)[m + 1]'hm) := by
    rw [nthIndex_eq_positionsWhere, List.getElem?_eq_getElem hm]
  have hlt : (positionsWhere p w 0)[m]'hm0 < (positionsWhere p w 0)[m + 1]'hm :=
    nthIndex_lt_of_lt h1 h2 (Nat.lt_succ_self m)
  rw [isFollowedBy_iff]
  constructor
  · intro hsub
    exact ⟨_, h1, (nthIndex_succ_eq_add_one_iff h1 h2).mp (by omega)⟩
  · rintro ⟨idx, hidx, hany⟩
    have heq : idx = (positionsWhere p w 0)[m]'hm0 := Option.some.inj (hidx.symm.trans h1)
    subst heq
    have h3 := (nthIndex_succ_eq_add_one_iff h1 h2).mpr hany; omega

private lemma choose_add_ge_two {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ≤ (a + b).choose a := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [show a' + 1 + (b' + 1) = (a' + b' + 1) + 1 by omega, Nat.choose_succ_succ]
  have h1 := Nat.choose_pos (show a' ≤ a' + b' + 1 by omega)
  have h2 := Nat.choose_pos (show a'.succ ≤ a' + b' + 1 by omega)
  omega

private lemma choose_add_eq_two_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a + b).choose a = 2 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    by_contra hne
    have hgt : 2 ≤ a ∨ 2 ≤ b := by omega
    rcases hgt with ha2 | hb2
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha2
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
      have hle : (2 + 1).choose 2 ≤ (a' + 2 + (b' + 1)).choose (a' + 2) := by
        calc (2 + 1).choose 2
            = (2 + 1).choose 1 := Nat.choose_symm_add
          _ ≤ (a' + 2 + 1).choose 1 := Nat.choose_le_choose 1 (by omega)
          _ = (a' + 2 + 1).choose (a' + 2) := Nat.choose_symm_add.symm
          _ ≤ (a' + 2 + (b' + 1)).choose (a' + 2) := Nat.choose_le_choose _ (by omega)
      norm_num at hle; omega
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb2
      have hle : (1 + 2).choose 1 ≤ (a' + 1 + (b' + 2)).choose (a' + 1) := by
        calc (1 + 2).choose 1
            ≤ (1 + (b' + 2)).choose 1 := Nat.choose_le_choose 1 (by omega)
          _ = (1 + (b' + 2)).choose (b' + 2) := Nat.choose_symm_add
          _ ≤ (a' + 1 + (b' + 2)).choose (b' + 2) := Nat.choose_le_choose _ (by omega)
          _ = (a' + 1 + (b' + 2)).choose (a' + 1) := by
              rw [Nat.add_comm (a' + 1), Nat.choose_symm_add]
      norm_num at hle; omega
  · rintro ⟨rfl, rfl⟩; decide

private lemma mul_eq_four_of_ge_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * b = 4) :
    a = 2 ∧ b = 2 := ⟨by nlinarith, by nlinarith⟩

/-- Extract the two star indices and their prefix star counts from `w.count .star = 2`. -/
theorem starIndices_eq_two {w : List StarMotzkinStep} (hstar : w.count .star = 2) :
    ∃ k₁ k₂, k₁ < k₂ ∧ k₂ < w.length ∧ starIndices w = [k₁, k₂] ∧
      w[k₁]? = some .star ∧ w[k₂]? = some .star ∧
      (w.take k₁).count .star = 0 ∧ (w.take k₂).count .star = 1 := by
  have hlen : (starIndices w).length = 2 := by rw [starIndices_length, hstar]
  match hsi : starIndices w with
  | [k₁, k₂] =>
    have hpw := pairwise_lt_starIndices w; rw [hsi] at hpw
    have hlt12 : k₁ < k₂ := by simpa using (List.pairwise_cons.mp hpw).1
    have hm1 : w[k₁]? = some .star := (mem_starIndices_iff w k₁).mp (by simp [hsi])
    have hm2 : w[k₂]? = some .star := (mem_starIndices_iff w k₂).mp (by simp [hsi])
    have hk2 : k₂ < w.length := (List.getElem?_eq_some_iff.mp hm2).1
    have hn0 : nthIndex (· == .star) w 0 = some k₁ := by
      rw [nthIndex_star_eq_starIndices, hsi]; rfl
    have hn1 : nthIndex (· == .star) w 1 = some k₂ := by
      rw [nthIndex_star_eq_starIndices, hsi]; rfl
    have hc1 : (w.take k₁).count .star = 0 := by
      rw [List.count_eq_countP]; exact countP_take_of_nthIndex hn0
    have hc2 : (w.take k₂).count .star = 1 := by
      rw [List.count_eq_countP]; exact countP_take_of_nthIndex hn1
    exact ⟨k₁, k₂, hlt12, hk2, rfl, hm1, hm2, hc1, hc2⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp [hsi] at hlen

/-- Total `.up` and `.down` counts match in any `IsStarMotzkinList`. -/
theorem starMotzkin_count_up_eq_down {w : List StarMotzkinStep} (hw : IsStarMotzkinList w) :
    w.count .up = w.count .down := by
  have hbal := ((isMotzkinStepList_iff _).mp ((isStarMotzkinList_iff _).mp hw)).2
  rwa [count_eraseStars_up, count_eraseStars_down] at hbal

/-! ### Characterization of two-star words in $\widehat{\mathcal{D}}_n$ -/

/-- Characterization of two-star modified Motzkin words mapping to $\widehat{\mathcal{D}}_n$. -/
theorem isDyckTwoStarFour_dyckOfStarMotzkin_iff {n : ℕ} (hn : 1 ≤ n)
    (M : StarMotzkinWord (n - 1)) (hstar : M.1.count .star = 2) :
    IsDyckTwoStarFour n (dyckOfStarMotzkin hn M) ↔ IsTwoStarFourCriteria n M.1 := by
  let D := dyckOfStarMotzkin hn M
  have hSM : starMotzkinOfDyck hn D = M := by simpa [D] using (starMotzkinEquivDyck n hn).left_inv M
  set w := M.1
  have hwlen : w.length = n - 1 := M.2.1
  let pd : StarMotzkinStep → Bool := fun c ↦ c == .down || c == .star
  let pu : StarMotzkinStep → Bool := fun c ↦ c == .up || c == .star
  obtain ⟨k₁, k₂, hk12, hk2len, hsi, hm1, hm2, hst1, hst2⟩ := starIndices_eq_two hstar
  have hbal : w.count .up = w.count .down := starMotzkin_count_up_eq_down M.2.2
  have hN_d : (positionsWhere pd w 0).length = w.count .down + 2 := by
    rw [length_positionsWhere, ← count_add_star .down (by decide), hstar]
  have hN_u : (positionsWhere pu w 0).length = w.count .down + 2 := by
    rw [length_positionsWhere, ← count_add_star .up (by decide), hbal, hstar]
  have hN_d1 : (positionsWhere pd w 1).length = w.count .down + 2 := by
    rw [positionsWhere_succ_eq_map, List.length_map, hN_d]
  have hN_u1 : (positionsWhere pu w 1).length = w.count .down + 2 := by
    rw [positionsWhere_succ_eq_map, List.length_map, hN_u]
  set x1 := countBeforeStar .up 0 w
  set y1 := countBeforeStar .down 0 w
  set x2 := countBeforeStar .up 1 w
  set y2 := countBeforeStar .down 1 w
  have hx1_eq : x1 = (w.take k₁).count .up := countBeforeStar_of_getElem? (by simp [hsi])
  have hy1_eq : y1 = (w.take k₁).count .down := countBeforeStar_of_getElem? (by simp [hsi])
  have hx2_eq : x2 = (w.take k₂).count .up := countBeforeStar_of_getElem? (by simp [hsi])
  have hy2_eq : y2 = (w.take k₂).count .down := countBeforeStar_of_getElem? (by simp [hsi])
  have hy1_le_x1 : y1 ≤ x1 := countBeforeStar_down_le_up M 0
  have hy2_le_x2 : y2 ≤ x2 := countBeforeStar_down_le_up M 1
  have hx1_le_x2 : x1 ≤ x2 := by
    rw [hx1_eq, hx2_eq]
    have hsp : w.take k₁ ++ (w.take k₂).drop k₁ = w.take k₂ := by
      nth_rw 1 [show w.take k₁ = (w.take k₂).take k₁ by rw [List.take_take, min_eq_left hk12.le]]
      exact List.take_append_drop k₁ (w.take k₂)
    have hc := congrArg (List.count .up) hsp; rw [List.count_append] at hc; omega
  have hx2_le_tot : x2 ≤ w.count .down := by
    rw [hx2_eq, ← hbal]
    have hc := congrArg (List.count .up) (List.take_append_drop k₂ w)
    rw [List.count_append] at hc; omega
  have hasc : ascentSeq D.1 = positionsWhere pd w 1 ++ [n] := ascentSeq_dyckOfStarMotzkin_eq hn M
  have hdes : descentSeq D.1 = positionsWhere pu w 1 ++ [n] := descentSeq_dyckOfStarMotzkin_eq hn M
  have hk1len : k₁ < w.length := lt_trans hk12 hk2len
  have hget1 : w[k₁]'hk1len = .star := (List.getElem?_eq_some_iff.mp hm1).2
  have hget2 : w[k₂]'hk2len = .star := (List.getElem?_eq_some_iff.mp hm2).2
  have hnth_d1 : nthIndex pd w y1 = some k₁ :=
    (nthIndex_eq_some_iff pd w y1 k₁).mpr ⟨hk1len, by rw [hget1]; rfl,
      by rw [← count_add_star .down (by decide), hst1, hy1_eq, add_zero]⟩
  have hnth_d2 : nthIndex pd w (y2 + 1) = some k₂ :=
    (nthIndex_eq_some_iff pd w (y2 + 1) k₂).mpr ⟨hk2len, by rw [hget2]; rfl,
      by rw [← count_add_star .down (by decide), hst2, hy2_eq]⟩
  have hnth_u1 : nthIndex pu w x1 = some k₁ :=
    (nthIndex_eq_some_iff pu w x1 k₁).mpr ⟨hk1len, by rw [hget1]; rfl,
      by rw [← count_add_star .up (by decide), hst1, hx1_eq, add_zero]⟩
  have hnth_u2 : nthIndex pu w (x2 + 1) = some k₂ :=
    (nthIndex_eq_some_iff pu w (x2 + 1) k₂).mpr ⟨hk2len, by rw [hget2]; rfl,
      by rw [← count_add_star .up (by decide), hst2, hx2_eq]⟩
  have hasc_get : ∀ i (hi : i < (positionsWhere pd w 0).length),
      (ascentSeq D.1)[i]'(by rw [hasc, List.length_append, hN_d1]; omega) =
        (positionsWhere pd w 0)[i]'hi + 1 := fun i hi ↦ by
    have hi1 : i < (positionsWhere pd w 1).length := by omega
    simp only [hasc, List.getElem_append_left hi1]
    simp only [positionsWhere_succ_eq_map, List.getElem_map]
  have hdes_get : ∀ i (hi : i < (positionsWhere pu w 0).length),
      (descentSeq D.1)[i]'(by rw [hdes, List.length_append, hN_u1]; omega) =
        (positionsWhere pu w 0)[i]'hi + 1 := fun i hi ↦ by
    have hi1 : i < (positionsWhere pu w 1).length := by omega
    simp only [hdes, List.getElem_append_left hi1]
    simp only [positionsWhere_succ_eq_map, List.getElem_map]
  have hk1_asc : (ascentSeq D.1)[y1]'(by rw [hasc, List.length_append, hN_d1]; omega) = k₁ + 1 := by
    rw [hasc_get y1 (by omega)]
    have hq := nthIndex_eq_positionsWhere pd w y1
    rw [hnth_d1, List.getElem?_eq_getElem (by omega)] at hq
    exact congrArg (· + 1) (Option.some.inj hq.symm)
  have hk2_asc :
      (ascentSeq D.1)[y2 + 1]'(by rw [hasc, List.length_append, hN_d1]; omega) = k₂ + 1 := by
    rw [hasc_get (y2 + 1) (by omega)]
    have hq := nthIndex_eq_positionsWhere pd w (y2 + 1)
    rw [hnth_d2, List.getElem?_eq_getElem (by omega)] at hq
    exact congrArg (· + 1) (Option.some.inj hq.symm)
  have hk1_des :
      (descentSeq D.1)[x1]'(by rw [hdes, List.length_append, hN_u1]; omega) = k₁ + 1 := by
    rw [hdes_get x1 (by omega)]
    have hq := nthIndex_eq_positionsWhere pu w x1
    rw [hnth_u1, List.getElem?_eq_getElem (by omega)] at hq
    exact congrArg (· + 1) (Option.some.inj hq.symm)
  have hk2_des :
      (descentSeq D.1)[x2 + 1]'(by rw [hdes, List.length_append, hN_u1]; omega) = k₂ + 1 := by
    rw [hdes_get (x2 + 1) (by omega)]
    have hq := nthIndex_eq_positionsWhere pu w (x2 + 1)
    rw [hnth_u2, List.getElem?_eq_getElem (by omega)] at hq
    exact congrArg (· + 1) (Option.some.inj hq.symm)
  have hr1_eq : rStep D.1 (k₁ + 1) =
      (if y1 = 0 then (positionsWhere pu w 0)[0]'(by omega) + 1
      else (positionsWhere pu w 0)[y1]'(by omega) -
        (positionsWhere pu w 0)[y1 - 1]'(by omega)) := by
    by_cases hy0 : y1 = 0
    · have hr := rStep_eq_sub_of_mem_ascentSeq (D := D.1) (i := 0)
        (by rw [hasc, List.length_append, List.length_singleton, hN_d1]; omega)
      have hk0 : (ascentSeq D.1)[0]'(by rw [hasc, List.length_append, hN_d1]; omega) = k₁ + 1 := by
        simpa [hy0] using hk1_asc
      rw [hk0] at hr
      rw [hr, hdes_get 0 (by omega)]; simp [hy0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hy0
      have hr := rStep_eq_sub_of_mem_ascentSeq (D := D.1) (i := m + 1)
        (by rw [hasc, List.length_append, List.length_singleton, hN_d1]; omega)
      have hkm :
          (ascentSeq D.1)[m + 1]'(by rw [hasc, List.length_append, hN_d1]; omega) = k₁ + 1 := by
        simpa [hm] using hk1_asc
      rw [hkm] at hr
      rw [hr]; dsimp only
      rw [hdes_get (m + 1) (by omega), hdes_get m (by omega)]
      have hm' : y1 = m + 1 := hm
      simp only [hy0, ↓reduceIte]
      simp only [hm', Nat.add_sub_cancel]; omega
  have hr2_eq : rStep D.1 (k₂ + 1) =
      (positionsWhere pu w 0)[y2 + 1]'(by omega) - (positionsWhere pu w 0)[y2]'(by omega) := by
    have hr := rStep_eq_sub_of_mem_ascentSeq (D := D.1) (i := y2 + 1)
      (by rw [hasc, List.length_append, List.length_singleton, hN_d1]; omega)
    rw [hk2_asc] at hr
    rw [hr]; dsimp only
    rw [hdes_get (y2 + 1) (by omega), hdes_get y2 (by omega)]; omega
  have hs1_eq : sStep D.1 (k₁ + 1) =
      (positionsWhere pd w 0)[x1 + 1]'(by omega) - (positionsWhere pd w 0)[x1]'(by omega) := by
    have hs := sStep_eq_sub_of_mem_descentSeq (D := D.1) (i := x1)
      (by rw [hdes, List.length_append, List.length_singleton, hN_u1]; omega)
    rw [hk1_des] at hs; rw [hs, hasc_get (x1 + 1) (by omega), hasc_get x1 (by omega)]; omega
  have hs2_eq : sStep D.1 (k₂ + 1) =
      (if hlt : x2 < w.count .down then
        (positionsWhere pd w 0)[x2 + 2]'(by omega) - (positionsWhere pd w 0)[x2 + 1]'(by omega)
      else n - ((positionsWhere pd w 0)[x2 + 1]'(by omega) + 1)) := by
    have hs := sStep_eq_sub_of_mem_descentSeq (D := D.1) (i := x2 + 1)
      (by rw [hdes, List.length_append, List.length_singleton, hN_u1]; omega)
    rw [hk2_des] at hs; rw [hs, hasc_get (x2 + 1) (by omega)]
    split_ifs with hlt
    · rw [hasc_get (x2 + 2) (by omega)]; omega
    · have hlen_eq : x2 + 2 = (positionsWhere pd w 1).length := by omega
      have hlast :
          (ascentSeq D.1)[x2 + 2]'(by
            rw [hasc, List.length_append, List.length_singleton, hN_d1]; omega) = n := by
        simp [hasc, hlen_eq]
      rw [hlast]
  have hr1_pos : 1 ≤ rStep D.1 (k₁ + 1) :=
    rStep_pos_iff_mem_ascentSeq.mpr ⟨hk1_asc ▸ List.getElem_mem _, by rw [D.2]; omega⟩
  have hr2_pos : 1 ≤ rStep D.1 (k₂ + 1) :=
    rStep_pos_iff_mem_ascentSeq.mpr ⟨hk2_asc ▸ List.getElem_mem _, by rw [D.2]; omega⟩
  have hs1_pos : 1 ≤ sStep D.1 (k₁ + 1) :=
    sStep_pos_iff_mem_descentSeq.mpr ⟨hk1_des ▸ List.getElem_mem _, by rw [D.2]; omega⟩
  have hs2_pos : 1 ≤ sStep D.1 (k₂ + 1) :=
    sStep_pos_iff_mem_descentSeq.mpr ⟨hk2_des ▸ List.getElem_mem _, by rw [D.2]; omega⟩
  have hl_eq : lStat D.1 =
      (rStep D.1 (k₁ + 1) + sStep D.1 (k₁ + 1)).choose (rStep D.1 (k₁ + 1)) *
      (rStep D.1 (k₂ + 1) + sStep D.1 (k₂ + 1)).choose (rStep D.1 (k₂ + 1)) := by
    rw [lStat_eq_prod_star_positions hn D, hSM, hsi]; simp
  have hl4 : lStat D.1 = 4 ↔
      sStep D.1 (k₁ + 1) = 1 ∧ sStep D.1 (k₂ + 1) = 1 ∧
      rStep D.1 (k₁ + 1) = 1 ∧ rStep D.1 (k₂ + 1) = 1 := by
    rw [hl_eq]
    have hge1 := choose_add_ge_two hr1_pos hs1_pos
    have hge2 := choose_add_ge_two hr2_pos hs2_pos
    constructor
    · intro h4
      obtain ⟨hc1, hc2⟩ := mul_eq_four_of_ge_two hge1 hge2 h4
      obtain ⟨hr1, hs1⟩ := (choose_add_eq_two_iff hr1_pos hs1_pos).mp hc1
      obtain ⟨hr2, hs2⟩ := (choose_add_eq_two_iff hr2_pos hs2_pos).mp hc2
      exact ⟨hs1, hs2, hr1, hr2⟩
    · rintro ⟨hs1, hs2, hr1, hr2⟩; simp [hs1, hs2, hr1, hr2]
  have hb1 : sStep D.1 (k₁ + 1) = 1 ↔ isFollowedBy pd w x1 := by
    rw [hs1_eq, isFollowedBy_iff_getElem_sub (by omega)]
  have hb2 : sStep D.1 (k₂ + 1) = 1 ↔
      isFollowedBy pd w (x2 + 1) ∨ (x2 = w.count .down ∧ (w[n - 2]?).any pd = true) := by
    rw [hs2_eq]
    split_ifs with hlt
    · rw [isFollowedBy_iff_getElem_sub (by omega)]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ by omega⟩
    · have heq : x2 = w.count .down := by omega
      have hnot_fol : ¬ isFollowedBy pd w (x2 + 1) := by
        rintro ⟨idx, hidx, hany⟩
        have hlt_i : idx + 1 < w.length := by
          cases hc : w[idx + 1]? with
          | none => simp [hc] at hany
          | some _ => exact (List.getElem?_eq_some_iff.mp hc).1
        have hpc : pd (w[idx + 1]'hlt_i) = true := by
          rw [List.getElem?_eq_getElem hlt_i, Option.any_some] at hany; exact hany
        have hcnt : (w.take (idx + 1)).countP pd = x2 + 2 := by
          rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hidx),
            Option.toList_some, List.countP_append, List.countP_singleton,
            countP_take_of_nthIndex hidx, getElem_of_nthIndex hidx]; simp
        have hsome := (nthIndex_eq_some_iff pd w (x2 + 2) (idx + 1)).mpr ⟨hlt_i, hpc, hcnt⟩
        have hnone := (nthIndex_eq_none_iff pd w (x2 + 2)).mpr (by
          rw [← length_positionsWhere pd w 0, hN_d]; omega)
        rw [hnone] at hsome; contradiction
      rw [or_iff_right hnot_fol, and_iff_right heq]
      have hx2lt : x2 + 1 < (positionsWhere pd w 0).length := by omega
      have hbd := (pairwise_lt_positionsWhere pd w 0).2 _ (List.getElem_mem hx2lt)
      constructor
      · intro hsub
        have hpos : (positionsWhere pd w 0)[x2 + 1]'hx2lt = n - 2 := by omega
        have hmem : n - 2 ∈ positionsWhere pd w 0 := by rw [← hpos]; exact List.getElem_mem hx2lt
        simpa using ((mem_positionsWhere_iff pd w 0 (n - 2)).mp hmem).2
      · intro hany
        have hmem : n - 2 ∈ positionsWhere pd w 0 :=
          (mem_positionsWhere_iff pd w 0 (n - 2)).mpr ⟨Nat.zero_le _, by simpa using hany⟩
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
        have hjle : j ≤ x2 + 1 := by omega
        rcases eq_or_lt_of_le hjle with rfl | hjlt
        · omega
        · have hlt' := List.pairwise_iff_getElem.mp (pairwise_lt_positionsWhere pd w 0).1
            j (x2 + 1) hj hx2lt hjlt
          omega
  have hb3 : rStep D.1 (k₁ + 1) = 1 ↔
      (y1 = 0 ∧ (w[0]?).any pu = true) ∨ (0 < y1 ∧ isFollowedBy pu w (y1 - 1)) := by
    rw [hr1_eq]
    split_ifs with hy0
    · simp only [hy0, Nat.lt_irrefl, false_and, or_false, true_and]
      have h0lt : 0 < (positionsWhere pu w 0).length := by omega
      constructor
      · intro h1
        have h0 : (positionsWhere pu w 0)[0]'h0lt = 0 := by omega
        have hmem : 0 ∈ positionsWhere pu w 0 := by
          have hgm := List.getElem_mem h0lt; rwa [h0] at hgm
        exact ((mem_positionsWhere_iff pu w 0 0).mp hmem).2
      · intro hany
        have hmem : 0 ∈ positionsWhere pu w 0 :=
          (mem_positionsWhere_iff pu w 0 0).mpr ⟨le_rfl, hany⟩
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
        cases j with
        | zero => omega
        | succ j' =>
          have hlt' := List.pairwise_iff_getElem.mp (pairwise_lt_positionsWhere pu w 0).1
            0 (j' + 1) h0lt hj (Nat.zero_lt_succ _)
          omega
    · have hypos : 0 < y1 := Nat.pos_of_ne_zero hy0
      simp only [hy0, false_and, false_or, hypos, true_and]
      have h := isFollowedBy_iff_getElem_sub (p := pu) (w := w) (m := y1 - 1) (by omega)
      simpa [show y1 - 1 + 1 = y1 by omega] using h
  have hb4 : rStep D.1 (k₂ + 1) = 1 ↔ isFollowedBy pu w y2 := by
    rw [hr2_eq, isFollowedBy_iff_getElem_sub (by omega)]
  rw [isDyckTwoStarFour_iff, isTwoStarFourCriteria_iff]
  constructor
  · rintro ⟨h4, _, _⟩
    obtain ⟨h1, h2, h3, h4'⟩ := hl4.mp h4
    exact ⟨hb1.mp h1, hb2.mp h2, hb3.mp h3, hb4.mp h4'⟩
  · rintro ⟨h1, h2, h3, h4'⟩
    exact ⟨hl4.mpr ⟨hb1.mpr h1, hb2.mpr h2, hb3.mpr h3, hb4.mpr h4'⟩, hn, by rw [hSM]; exact hstar⟩

/-- Characterization of `IsDyckTwoStarFour n D` directly on `D : DyckPathN n`. -/
theorem isDyckTwoStarFour_iff_criteria {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    IsDyckTwoStarFour n D ↔
      (starMotzkinOfDyck hn D).1.count .star = 2 ∧
        IsTwoStarFourCriteria n (starMotzkinOfDyck hn D).1 := by
  have hD : D = dyckOfStarMotzkin hn (starMotzkinOfDyck hn D) := by
    simpa using ((starMotzkinEquivDyck n hn).right_inv D).symm
  constructor
  · intro h
    have hstar : (starMotzkinOfDyck hn D).1.count .star = 2 := by
      rw [isDyckTwoStarFour_iff] at h; exact h.2.2
    exact ⟨hstar, (isDyckTwoStarFour_dyckOfStarMotzkin_iff hn _ hstar).mp (hD ▸ h)⟩
  · rintro ⟨hstar, hcrit⟩
    rw [hD]
    exact (isDyckTwoStarFour_dyckOfStarMotzkin_iff hn _ hstar).mpr hcrit

/-- Verification of the worked semilength-11 two-star example $M^* = uh*uudd*hd$. -/
theorem example_twoStarFour_n11 :
    ∃ (M : StarMotzkinWord 10) (D : DyckPathN 11),
      M.1 = [.up, .level, .star, .up, .up, .down, .down, .star, .level, .down] ∧
      D = dyckOfStarMotzkin (by decide) M ∧
      ascentSeq D.1 = [3, 6, 7, 8, 10, 11] ∧
      descentSeq D.1 = [1, 3, 4, 5, 8, 11] ∧
      lStat D.1 = 4 ∧
      IsDyckTwoStarFour 11 D ∧
      x1Stat (by decide) D = 1 ∧
      y1Stat (by decide) D = 0 ∧
      x2Stat (by decide) D = 3 ∧
      y2Stat (by decide) D = 2 := by
  let w : List StarMotzkinStep :=
    [.up, .level, .star, .up, .up, .down, .down, .star, .level, .down]
  have her : eraseStars w = [.up, .level, .up, .up, .down, .down, .level, .down] := by
    rw [eraseStars_def]; simp [w]
  have hw_motz : IsStarMotzkinList w := by
    rw [isStarMotzkinList_iff, isMotzkinStepList_iff, her]
    refine ⟨fun k hk ↦ ?_, by decide⟩
    simp only [List.length_cons, List.length_nil] at hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | omega | decide
  let M : StarMotzkinWord 10 := ⟨w, by decide, hw_motz⟩
  let D : DyckPathN 11 := dyckOfStarMotzkin (by decide) M
  have hasc : ascentSeq D.1 = [3, 6, 7, 8, 10, 11] := by
    rw [ascentSeq_dyckOfStarMotzkin_eq]
    suffices h : positionsWhere (fun c ↦ c == .down || c == .star) w 1 = [3, 6, 7, 8, 10] by
      change positionsWhere _ w 1 ++ [11] = _; rw [h]; rfl
    refine pairwise_lt_eq_of_mem_iff (pairwise_lt_positionsWhere _ w 1).1 (by simp) fun k ↦ ?_
    rw [mem_positionsWhere_iff]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [w]
  have hdes : descentSeq D.1 = [1, 3, 4, 5, 8, 11] := by
    rw [descentSeq_dyckOfStarMotzkin_eq]
    suffices h : positionsWhere (fun c ↦ c == .up || c == .star) w 1 = [1, 3, 4, 5, 8] by
      change positionsWhere _ w 1 ++ [11] = _; rw [h]; rfl
    refine pairwise_lt_eq_of_mem_iff (pairwise_lt_positionsWhere _ w 1).1 (by simp) fun k ↦ ?_
    rw [mem_positionsWhere_iff]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [w]
  have hSM : (starMotzkinOfDyck (by decide) D).1 = w :=
    congrArg Subtype.val (by simpa [D] using (starMotzkinEquivDyck 11 (by decide)).left_inv M)
  have hsi : starIndices w = [2, 7] := by
    refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices w) (by simp) fun j ↦ ?_
    rw [mem_starIndices_iff]
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [w]
  have hx1w : countBeforeStar .up 0 w = 1 := by
    rw [countBeforeStar_of_getElem? (k := 2) (by simp [hsi])]; decide
  have hy1w : countBeforeStar .down 0 w = 0 := by
    rw [countBeforeStar_of_getElem? (k := 2) (by simp [hsi])]; decide
  have hx2w : countBeforeStar .up 1 w = 3 := by
    rw [countBeforeStar_of_getElem? (k := 7) (by simp [hsi])]; decide
  have hy2w : countBeforeStar .down 1 w = 2 := by
    rw [countBeforeStar_of_getElem? (k := 7) (by simp [hsi])]; decide
  have hcrit : IsTwoStarFourCriteria 11 w := by
    rw [isTwoStarFourCriteria_iff, hx1w, hy1w, hx2w, hy2w]
    refine ⟨⟨5, (nthIndex_eq_some_iff _ w 1 5).mpr ⟨by decide, by decide, by decide⟩, by decide⟩,
      Or.inr ⟨by decide, by decide⟩, Or.inl ⟨rfl, by decide⟩,
      ⟨3, (nthIndex_eq_some_iff _ w 2 3).mpr ⟨by decide, by decide, by decide⟩, by decide⟩⟩
  have h2s : IsDyckTwoStarFour 11 D :=
    (isDyckTwoStarFour_dyckOfStarMotzkin_iff (n := 11) (by decide) M
      (by change w.count .star = 2; decide)).mpr hcrit
  refine ⟨M, D, rfl, rfl, hasc, hdes, ((isDyckTwoStarFour_iff 11 D).mp h2s).1, h2s,
    ?_, ?_, ?_, ?_⟩
  · rw [x1Stat_eq_xStat, xStat_def, hSM, hx1w]
  · rw [y1Stat_eq_yStat, yStat_def, hSM, hy1w]
  · rw [x2Stat_def, hSM, hx2w]
  · rw [y2Stat_def, hSM, hy2w]

/-! ### Prefix bounds and occurrence-index consequences of `IsTwoStarFourCriteria` -/

theorem count_take_mono {α : Type*} [BEq α] (a : α) (w : List α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (w.take k₁).count a ≤ (w.take k₂).count a := by
  have h := congrArg (List.count a) (List.take_append_drop k₁ (w.take k₂))
  rw [List.take_take, min_eq_left hk, List.count_append] at h; omega

theorem countP_take_mono {α : Type*} (p : α → Bool) (w : List α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (w.take k₁).countP p ≤ (w.take k₂).countP p := by
  have h := congrArg (List.countP p) (List.take_append_drop k₁ (w.take k₂))
  rw [List.take_take, min_eq_left hk, List.countP_append] at h; omega

theorem starMotzkin_prefix_down_le_up {w : List StarMotzkinStep} (hw : IsStarMotzkinList w)
    (k : ℕ) : (w.take k).count .down ≤ (w.take k).count .up := by
  have h := congrArg eraseStars (List.take_append_drop k w)
  rw [eraseStars_append] at h
  have htake : (eraseStars w).take (eraseStars (w.take k)).length = eraseStars (w.take k) := by
    rw [← h, List.take_left]
  have h1 := ((isMotzkinStepList_iff _).mp ((isStarMotzkinList_iff _).mp hw)).1
    (eraseStars (w.take k)).length (by rw [← h]; simp)
  rwa [htake, count_eraseStars_down, count_eraseStars_up] at h1

theorem starMotzkin_two_mul_down_le {w : List StarMotzkinStep} (hw : IsStarMotzkinList w) :
    2 * w.count .down + w.count .star ≤ w.length := by
  have hbal := starMotzkin_count_up_eq_down hw
  have hcnt : w.count .up + w.count .down + w.count .star ≤ w.length := by
    clear hw hbal
    induction w with
    | nil => simp
    | cons c cs ih => cases c <;> simp <;> omega
  omega

theorem countP_or_star (s : StarMotzkinStep) (hs : s ≠ .star) :
    ∀ u : List StarMotzkinStep,
      u.countP (fun c ↦ c == s || c == .star) = u.count s + u.count .star
  | [] => rfl
  | c :: cs => by
    rw [List.countP_cons, List.count_cons, List.count_cons, countP_or_star s hs cs]
    cases c <;> cases s <;> simp at hs ⊢ <;> omega

theorem count_star_take_of_two_stars {w : List StarMotzkinStep} {k₁ k₂ : ℕ}
    (hstar : w.count .star = 2) (hsi : starIndices w = [k₁, k₂]) (idx : ℕ) :
    (w.take idx).count .star =
      if idx ≤ k₁ then 0 else if idx ≤ k₂ then 1 else 2 := by
  have hm1 : w[k₁]? = some .star := (mem_starIndices_iff w k₁).mp (by simp [hsi])
  have hm2 : w[k₂]? = some .star := (mem_starIndices_iff w k₂).mp (by simp [hsi])
  have hc1 : (w.take k₁).count .star = 0 := by
    rw [List.count_eq_countP]
    exact countP_take_of_nthIndex (by rw [nthIndex_star_eq_starIndices, hsi]; rfl)
  have hc2 : (w.take k₂).count .star = 1 := by
    rw [List.count_eq_countP]
    exact countP_take_of_nthIndex (by rw [nthIndex_star_eq_starIndices, hsi]; rfl)
  split_ifs with h1 h2
  · have := count_take_mono .star w h1; omega
  · have hge1 : (w.take (k₁ + 1)).count .star ≤ (w.take idx).count .star :=
      count_take_mono .star w (by omega)
    have hle2 := count_take_mono .star w h2
    rw [List.take_add_one, hm1, Option.toList_some, List.count_append, hc1] at hge1
    simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte] at hge1; omega
  · have hge2 : (w.take (k₂ + 1)).count .star ≤ (w.take idx).count .star :=
      count_take_mono .star w (by omega)
    have hle_all : (w.take idx).count .star ≤ w.count .star := by
      have := congrArg (List.count .star) (List.take_append_drop idx w)
      rw [List.count_append] at this; omega
    rw [List.take_add_one, hm2, Option.toList_some, List.count_append, hc2] at hge2
    simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte] at hge2; omega

theorem nthIndex_or_star_of_two_stars {w : List StarMotzkinStep} {k₁ k₂ : ℕ}
    (hstar : w.count .star = 2) (hsi : starIndices w = [k₁, k₂])
    {s : StarMotzkinStep} (hs : s ≠ .star) :
    let ps : StarMotzkinStep → Bool := fun c ↦ c == s || c == .star
    let c₁ := (w.take k₁).count s
    let c₂ := (w.take k₂).count s
    nthIndex ps w c₁ = some k₁ ∧
    nthIndex ps w (c₂ + 1) = some k₂ ∧
    (∀ m idx, nthIndex (· == s) w m = some idx →
      nthIndex ps w (m + (w.take idx).count .star) = some idx) ∧
    (∀ m idx, nthIndex ps w m = some idx →
      (m < c₁ → idx < k₁ ∧ nthIndex (· == s) w m = some idx) ∧
      (c₁ < m → m < c₂ + 1 → k₁ < idx ∧ idx < k₂ ∧ nthIndex (· == s) w (m - 1) = some idx) ∧
      (c₂ + 1 < m → k₂ < idx ∧ nthIndex (· == s) w (m - 2) = some idx)) := by
  intro ps c₁ c₂
  have hpw := pairwise_lt_starIndices w; rw [hsi] at hpw
  have hk12 : k₁ < k₂ := by simpa using (List.pairwise_cons.mp hpw).1
  have hm1 : w[k₁]? = some .star := (mem_starIndices_iff w k₁).mp (by simp [hsi])
  have hm2 : w[k₂]? = some .star := (mem_starIndices_iff w k₂).mp (by simp [hsi])
  have hk1_lt : k₁ < w.length := (List.getElem?_eq_some_iff.mp hm1).1
  have hk2_lt : k₂ < w.length := (List.getElem?_eq_some_iff.mp hm2).1
  have hgk1 : w[k₁]'hk1_lt = .star :=
    Option.some.inj ((List.getElem?_eq_getElem hk1_lt).symm.trans hm1)
  have hgk2 : w[k₂]'hk2_lt = .star :=
    Option.some.inj ((List.getElem?_eq_getElem hk2_lt).symm.trans hm2)
  have hst_k1 : nthIndex ps w c₁ = some k₁ := by
    rw [nthIndex_eq_some_iff]
    refine ⟨hk1_lt, by simp [ps, hgk1], ?_⟩
    rw [countP_or_star s hs, count_star_take_of_two_stars hstar hsi k₁]; simp [c₁]
  have hst_k2 : nthIndex ps w (c₂ + 1) = some k₂ := by
    rw [nthIndex_eq_some_iff]
    refine ⟨hk2_lt, by simp [ps, hgk2], ?_⟩
    rw [countP_or_star s hs, count_star_take_of_two_stars hstar hsi k₂]
    simp [c₂, show ¬k₂ ≤ k₁ by omega]
  refine ⟨hst_k1, hst_k2, fun m idx h ↦ ?_, fun m idx h ↦ ?_⟩
  · obtain ⟨hlt, hget, hcnt⟩ := (nthIndex_eq_some_iff (· == s) w m idx).mp h
    rw [nthIndex_eq_some_iff]
    refine ⟨hlt, by simp [ps, beq_iff_eq.mp hget], ?_⟩
    rw [countP_or_star s hs, List.count_eq_countP, hcnt]
  · obtain ⟨hlt, hget, hcnt⟩ := (nthIndex_eq_some_iff ps w m idx).mp h
    have hne_star_of : idx ≠ k₁ → idx ≠ k₂ → (w[idx]'hlt == s) = true := fun h1 h2 ↦ by
      simp only [ps, Bool.or_eq_true, beq_iff_eq] at hget
      rcases hget with rfl | hst
      · simp
      · have hmem : idx ∈ starIndices w :=
          (mem_starIndices_iff w idx).mpr (by rw [List.getElem?_eq_getElem hlt, hst])
        rw [hsi] at hmem; simp [h1, h2] at hmem
    refine ⟨fun hm ↦ ?_, fun hm1 hm2 ↦ ?_, fun hm ↦ ?_⟩
    · have hlt1 : idx < k₁ := nthIndex_lt_of_lt h hst_k1 hm
      refine ⟨hlt1, (nthIndex_eq_some_iff (· == s) w m idx).mpr
        ⟨hlt, hne_star_of (by omega) (by omega), ?_⟩⟩
      rw [countP_or_star s hs, count_star_take_of_two_stars hstar hsi idx] at hcnt
      simp only [hlt1.le, ↓reduceIte, add_zero] at hcnt
      rwa [← List.count_eq_countP]
    · have hgt1 : k₁ < idx := nthIndex_lt_of_lt hst_k1 h hm1
      have hlt2 : idx < k₂ := nthIndex_lt_of_lt h hst_k2 hm2
      refine ⟨hgt1, hlt2, (nthIndex_eq_some_iff (· == s) w (m - 1) idx).mpr ⟨hlt,
        hne_star_of (by omega) (by omega), ?_⟩⟩
      rw [countP_or_star s hs, count_star_take_of_two_stars hstar hsi idx] at hcnt
      simp only [show ¬idx ≤ k₁ by omega, hlt2.le, ↓reduceIte] at hcnt
      rw [← List.count_eq_countP]; omega
    · have hgt2 : k₂ < idx := nthIndex_lt_of_lt hst_k2 h hm
      refine ⟨hgt2, (nthIndex_eq_some_iff (· == s) w (m - 2) idx).mpr ⟨hlt,
        hne_star_of (by omega) (by omega), ?_⟩⟩
      rw [countP_or_star s hs, count_star_take_of_two_stars hstar hsi idx] at hcnt
      simp only [show ¬idx ≤ k₁ by omega, show ¬idx ≤ k₂ by omega, ↓reduceIte] at hcnt
      rw [← List.count_eq_countP]; omega

theorem twoStarFour_y1_lt_x1_of_ne {n : ℕ} {w : List StarMotzkinStep}
    (hw : IsStarMotzkinList w) (hstar : w.count .star = 2)
    (hcrit : IsTwoStarFourCriteria n w)
    (hne : countBeforeStar .up 0 w ≠ countBeforeStar .down 1 w) :
    countBeforeStar .down 0 w < countBeforeStar .up 0 w := by
  obtain ⟨k₁, k₂, _, _, hsi, hm1, _, _, _⟩ := starIndices_eq_two hstar
  have hx1 : countBeforeStar .up 0 w = (w.take k₁).count .up :=
    countBeforeStar_of_getElem? (by simp [hsi])
  have hy1 : countBeforeStar .down 0 w = (w.take k₁).count .down :=
    countBeforeStar_of_getElem? (by simp [hsi])
  have hy2 : countBeforeStar .down 1 w = (w.take k₂).count .down :=
    countBeforeStar_of_getElem? (by simp [hsi])
  have hle := starMotzkin_prefix_down_le_up hw k₁
  by_contra hnot
  have heq : (w.take k₁).count .up = (w.take k₁).count .down := by omega
  have h1 := ((isTwoStarFourCriteria_iff n w).mp hcrit).1
  rw [isFollowedBy_iff] at h1
  obtain ⟨idx, hnth, hany⟩ := h1
  rw [hx1, heq] at hnth
  have hk1_nth := (nthIndex_or_star_of_two_stars hstar hsi (s := .down) (by decide)).1
  have hidx_eq : idx = k₁ := Option.some.inj (hnth.symm.trans hk1_nth)
  subst idx
  cases hc : w[k₁ + 1]? with
  | none => simp [hc] at hany
  | some c =>
    simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
    rcases hany with rfl | rfl
    · have hbad := starMotzkin_prefix_down_le_up hw (k₁ + 2)
      rw [show k₁ + 2 = (k₁ + 1) + 1 by omega, List.take_add_one, hc, Option.toList_some,
        List.take_add_one, hm1, Option.toList_some,
        List.count_append, List.count_append, List.count_append, List.count_append] at hbad
      have hsu : ([StarMotzkinStep.star] : List StarMotzkinStep).count .up = 0 := by decide
      have hdu : ([StarMotzkinStep.down] : List StarMotzkinStep).count .up = 0 := by decide
      have hdd : ([StarMotzkinStep.down] : List StarMotzkinStep).count .down = 1 := by decide
      rw [hsu, hdu, hdd] at hbad; omega
    · have hmem : k₁ + 1 ∈ starIndices w := (mem_starIndices_iff w (k₁ + 1)).mpr hc
      rw [hsi] at hmem
      have hk2_eq : k₂ = k₁ + 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
      have hy2_eq : (w.take k₂).count .down = (w.take k₁).count .down := by
        rw [hk2_eq, List.take_add_one, hm1]; simp
      exact hne (by rw [hx1, hy2, hy2_eq, heq])

theorem twoStarFour_y2_lt_x2_of_ne {n : ℕ} {w : List StarMotzkinStep}
    (hw : IsStarMotzkinList w) (hstar : w.count .star = 2)
    (hcrit : IsTwoStarFourCriteria n w)
    (hne : countBeforeStar .up 0 w ≠ countBeforeStar .down 1 w) :
    countBeforeStar .down 1 w < countBeforeStar .up 1 w := by
  obtain ⟨k₁, k₂, hk12, _, hsi, _, _, _, _⟩ := starIndices_eq_two hstar
  have hx1 : countBeforeStar .up 0 w = (w.take k₁).count .up :=
    countBeforeStar_of_getElem? (by simp [hsi])
  have hx2 : countBeforeStar .up 1 w = (w.take k₂).count .up :=
    countBeforeStar_of_getElem? (by simp [hsi])
  have hy2 : countBeforeStar .down 1 w = (w.take k₂).count .down :=
    countBeforeStar_of_getElem? (by simp [hsi])
  have hle := starMotzkin_prefix_down_le_up hw k₂
  by_contra hnot
  have heq : (w.take k₂).count .up = (w.take k₂).count .down := by omega
  have hx1_lt : (w.take k₁).count .up < (w.take k₂).count .down := by
    have := count_take_mono .up w hk12.le; omega
  have h4 := ((isTwoStarFourCriteria_iff n w).mp hcrit).2.2.2
  rw [isFollowedBy_iff] at h4
  obtain ⟨idx, hnth, hany⟩ := h4
  rw [hy2] at hnth
  have hpu_props := nthIndex_or_star_of_two_stars hstar hsi (s := .up) (by decide)
  obtain ⟨_, hidx_k2, hu_nth⟩ := (hpu_props.2.2.2 _ idx hnth).2.1 hx1_lt (by omega)
  have hu_cnt := countP_take_of_nthIndex hu_nth
  rw [← List.count_eq_countP] at hu_cnt
  have hel_u : w[idx]'(nthIndex_lt_length hu_nth) = .up := by simpa using getElem_of_nthIndex hu_nth
  by_cases hsucc : idx + 1 = k₂
  · have hbad := starMotzkin_prefix_down_le_up hw idx
    have htk2 : (w.take k₂).count .down = (w.take idx).count .down := by
      rw [← hsucc, List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_nth),
        hel_u, Option.toList_some, List.count_append]
      have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .down = 0 := by decide
      omega
    omega
  · cases hc : w[idx + 1]? with
    | none => simp [hc] at hany
    | some c =>
      simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
      rcases hany with rfl | rfl
      · have hle_u := count_take_mono .up w (show idx + 2 ≤ k₂ by omega)
        rw [show idx + 2 = (idx + 1) + 1 by omega, List.take_add_one, hc, Option.toList_some,
          List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_nth), hel_u,
          Option.toList_some, List.count_append, List.count_append] at hle_u
        have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
        omega
      · have hmem : idx + 1 ∈ starIndices w := (mem_starIndices_iff w (idx + 1)).mpr hc
        rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega

theorem IsDyckTwoStarFour.lStat_eq {n : ℕ} {D : DyckPathN n} (h : IsDyckTwoStarFour n D) :
    lStat D.1 = 4 :=
  ((isDyckTwoStarFour_iff n D).mp h).1

theorem IsDyckTwoStarFour.one_le_n {n : ℕ} {D : DyckPathN n} (h : IsDyckTwoStarFour n D) :
    1 ≤ n :=
  let ⟨_, hn, _⟩ := (isDyckTwoStarFour_iff n D).mp h; hn

end Papers.arxiv_2205_09686
