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

public import Papers.arxiv_2205_09686.DyckBlocks

/-!
# Ascent/Descent Sequences, Statistic $L(D)$, and Returns

Ascent and descent sequences $\mathrm{Asc}(D)$ and $\mathrm{Des}(D)$, the equations expressing
$r_k(D)$ and $s_k(D)$ from $\mathrm{Asc}(D)$ and $\mathrm{Des}(D)$, the statistic $L(D)$, the
level set $\mathcal{D}_n^k$, and the return count $h(D)$.

## Main declarations

- `ascentSeq`, `descentSeq`, `length_ascentSeq_eq_length_descentSeq`, `pairwise_lt_ascentSeq`,
  `pairwise_lt_descentSeq`, `mem_ascentSeq_pos_le`, `mem_descentSeq_pos_le`, `getLast?_ascentSeq`,
  `getLast?_descentSeq`: $\mathrm{Asc}(D)$ and $\mathrm{Des}(D)$ and their basic properties.
- `rStep_eq_sub_of_mem_ascentSeq`, `sStep_eq_sub_of_mem_descentSeq`,
  `rStep_pos_iff_mem_ascentSeq`, `sStep_pos_iff_mem_descentSeq`,
  `rStep_eq_zero_of_not_mem_ascentSeq`, `sStep_eq_zero_of_not_mem_descentSeq`: Equations
  `\eqref{rs}` and `\eqref{rs2}` (`main.tex:191,195`).
- `ascentSeq_eq_sort_filter`, `descentSeq_eq_sort_filter`: sorted-filter characterizations.
- `lStat`, `lStat_def`, `lStat_eq_prod_choose_sStep`, `dyckWithL`, `lStat_pos`,
  `lStat_eq_one_iff`: the statistic $L(D)$ and level sets $\mathcal{D}_n^k$.
- `returnsCount`, `returnsCount_def`, `returnsCount_zero`: the number of returns $h(D)$.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:175–196` (Definition 2.1, Equations `\eqref{rs}` and `\eqref{rs2}`): ascent/descent
  sequences $\mathrm{Asc}(D), \mathrm{Des}(D)$, statistic $L(D)$, and level sets $\mathcal{D}_n^k$.
- `main.tex:146`: return count $h(D)$ (`returnsCount`).

## Formalization Notes

None.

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

private lemma getElem_last_of_getLast? {L : List ℕ} {x : ℕ} (h : L.getLast? = some x)
    (hne : L ≠ []) :
    L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) = x := by
  rw [← List.getLast_eq_getElem hne]
  exact Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h)

/-! ### Ascent and descent sequences -/

/-- Cumulative `U`-counts at the end of each maximal contiguous `U`-run (ascent) of `D`. -/
def ascentSeq (D : DyckWord) : List ℕ := prefixSums 0 ((dyckBlocks D.toList).map Prod.fst)

/-- Cumulative `D`-counts at the end of each maximal contiguous `D`-run (descent) of `D`. -/
def descentSeq (D : DyckWord) : List ℕ := prefixSums 0 ((dyckBlocks D.toList).map Prod.snd)

theorem ascentSeq_eq_prefixSums (D : DyckWord) :
    ascentSeq D = prefixSums 0 ((dyckBlocks D.toList).map Prod.fst) := by unfold ascentSeq; rfl

theorem descentSeq_eq_prefixSums (D : DyckWord) :
    descentSeq D = prefixSums 0 ((dyckBlocks D.toList).map Prod.snd) := by unfold descentSeq; rfl

theorem length_ascentSeq_eq_length_descentSeq (D : DyckWord) :
    (ascentSeq D).length = (descentSeq D).length := by
  rw [ascentSeq_eq_prefixSums, descentSeq_eq_prefixSums, length_prefixSums, length_prefixSums,
    List.length_map, List.length_map]

theorem pairwise_lt_ascentSeq (D : DyckWord) : (ascentSeq D).Pairwise (· < ·) := by
  rw [ascentSeq_eq_prefixSums]
  exact (pairwise_lt_prefixSums fun _ h ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact ((dyckBlocks_dyckWord_spec D).2.1 p hp).1).1

theorem pairwise_lt_descentSeq (D : DyckWord) : (descentSeq D).Pairwise (· < ·) := by
  rw [descentSeq_eq_prefixSums]
  exact (pairwise_lt_prefixSums fun _ h ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact ((dyckBlocks_dyckWord_spec D).2.1 p hp).2).1

theorem mem_ascentSeq_pos_le {D : DyckWord} {k : ℕ} (hk : k ∈ ascentSeq D) :
    1 ≤ k ∧ k ≤ D.semilength := by
  have h := dyckBlocks_dyckWord_spec D; rw [ascentSeq_eq_prefixSums] at hk
  simpa [h.2.2.1] using mem_prefixSums_pos_le
    (fun _ hm ↦ by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact (h.2.1 p hp).1) hk

theorem mem_descentSeq_pos_le {D : DyckWord} {k : ℕ} (hk : k ∈ descentSeq D) :
    1 ≤ k ∧ k ≤ D.semilength := by
  have h := dyckBlocks_dyckWord_spec D; rw [descentSeq_eq_prefixSums] at hk
  simpa [h.2.2.2] using mem_prefixSums_pos_le
    (fun _ hm ↦ by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact (h.2.1 p hp).2) hk

theorem getLast?_ascentSeq {D : DyckWord} (hD : 0 < D.semilength) :
    (ascentSeq D).getLast? = some D.semilength := by
  have h := dyckBlocks_dyckWord_spec D
  have hne : (dyckBlocks D.toList).map Prod.fst ≠ [] := fun heq ↦ by
    have := h.2.2.1; rw [heq] at this; simp at this; omega
  rw [ascentSeq_eq_prefixSums, prefixSums_getLast?_eq 0 _ hne, zero_add, h.2.2.1]

theorem getLast?_descentSeq {D : DyckWord} (hD : 0 < D.semilength) :
    (descentSeq D).getLast? = some D.semilength := by
  have h := dyckBlocks_dyckWord_spec D
  have hne : (dyckBlocks D.toList).map Prod.snd ≠ [] := fun heq ↦ by
    have := h.2.2.2; rw [heq] at this; simp at this; omega
  rw [descentSeq_eq_prefixSums, prefixSums_getLast?_eq 0 _ hne, zero_add, h.2.2.2]

/-! ### Block characterizations of `rStep` and `sStep` (`Equations (191), (195)`) -/

private lemma countBetweenSteps_U_D_ofBlocks_eq (bs : List (ℕ × ℕ))
    (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) (k : ℕ) :
    countBetweenSteps .U .D (ofBlocks bs) k =
      match bs with
      | [] => 0
      | (du, dd) :: rest =>
        if k = du then (if rest = [] then 0 else dd)
        else if du < k then countBetweenSteps .U .D (ofBlocks rest) (k - du) else 0 := by
  cases bs with
  | nil => simp
  | cons p rest =>
    rcases p with ⟨du, dd⟩; have hp := hbs (du, dd) (by simp)
    by_cases hk0 : k = 0
    · subst hk0; simp [show (0 : ℕ) ≠ du by omega]
    · simp only [ofBlocks_cons, List.append_assoc]
      rw [countBetweenSteps_replicate_same .U .D du _ k (Nat.pos_of_ne_zero hk0)]
      rcases lt_trichotomy k du with hlt | rfl | hgt
      · simp [hlt, show k ≠ du by omega, show ¬du < k by omega]
      · simp only [Nat.lt_irrefl, ↓reduceIte, hp.1]; cases rest with
        | nil =>
          simp only [ofBlocks_nil, List.append_nil, ↓reduceIte]
          exact countBeforeFirst_of_not_mem .U .D (by simp)
        | cons q qs =>
          have hq := hbs q (by simp)
          have hU : .U ∈ ofBlocks (q :: qs) := by
            rw [ofBlocks_cons]
            exact List.mem_append_left _
              (List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
          simp only [List.cons_ne_nil, ↓reduceIte]
          rw [countBeforeFirst_replicate_other .U .D (by decide) dd _ hU,
            ofBlocks_cons, List.append_assoc, countBeforeFirst_replicate_same .U .D q.1 _ hq.1,
            add_zero]
      · simp [show k ≠ du by omega, show ¬k < du by omega, hgt, countBetweenSteps_replicate_other]

private lemma countBetweenSteps_D_U_ofBlocks_eq (bs : List (ℕ × ℕ))
    (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) (k : ℕ) :
    countBetweenSteps .D .U (ofBlocks bs) k =
      match bs with
      | [] => 0
      | (_, dd) :: rest =>
        if k = dd then match rest with | [] => 0 | (du', _) :: _ => du'
        else if dd < k then countBetweenSteps .D .U (ofBlocks rest) (k - dd) else 0 := by
  cases bs with
  | nil => simp
  | cons p rest =>
    rcases p with ⟨du, dd⟩; have hp := hbs (du, dd) (by simp)
    by_cases hk0 : k = 0
    · subst hk0; simp [show (0 : ℕ) ≠ dd by omega]
    · simp only [ofBlocks_cons, List.append_assoc]
      rw [countBetweenSteps_replicate_other .D .U .U (by decide) du,
        countBetweenSteps_replicate_same .D .U dd _ k (Nat.pos_of_ne_zero hk0)]
      rcases lt_trichotomy k dd with hlt | rfl | hgt
      · simp [hlt, show k ≠ dd by omega, show ¬dd < k by omega]
      · simp only [Nat.lt_irrefl, ↓reduceIte, hp.2]; cases rest with
        | nil => simp [countBeforeFirst_of_not_mem]
        | cons q qs =>
          rcases q with ⟨du', dd'⟩; have hq := hbs (du', dd') (by simp)
          have hD : .D ∈ List.replicate dd' .D ++ ofBlocks qs :=
            List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
          rw [ofBlocks_cons, List.append_assoc,
            countBeforeFirst_replicate_other .D .U (by decide) du' _ hD,
            countBeforeFirst_replicate_same .D .U dd' _ hq.2, add_zero]
      · simp [show k ≠ dd by omega, show ¬k < dd by omega, hgt]

private lemma countBetweenSteps_U_D_ofBlocks_getElem :
    ∀ (bs : List (ℕ × ℕ)), (∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      ∀ (i : ℕ) (hi : i + 1 < bs.length),
        countBetweenSteps .U .D (ofBlocks bs)
          ((prefixSums 0 (bs.map Prod.fst))[i]'(by
            rw [length_prefixSums, List.length_map]; omega)) = (bs[i]'(by omega)).2
  | [], _, _, hi => by simp at hi
  | (du, dd) :: rest, hbs, 0, hi => by
    have hne : rest ≠ [] := by intro h; subst h; simp at hi
    rw [countBetweenSteps_U_D_ofBlocks_eq _ hbs]; simp [hne]
  | (du, dd) :: rest, hbs, i + 1, hi => by
    have hrest : ∀ q ∈ rest, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq ↦ hbs q (by simp [hq])
    have ih := countBetweenSteps_U_D_ofBlocks_getElem rest hrest i (by simpa using hi)
    set x := (prefixSums 0 (rest.map Prod.fst))[i]'(by
      rw [length_prefixSums, List.length_map]; simp at hi; omega)
    have hpos : 0 < x := (pairwise_lt_prefixSums fun _ hm ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact (hrest q hq).1).2 _ (List.getElem_mem _)
    have hget : (prefixSums 0 (((du, dd) :: rest).map Prod.fst))[i + 1]'(by
        rw [length_prefixSums, List.length_map]; exact Nat.lt_of_succ_lt hi) = du + x := by
      simp [x, prefixSums_eq_map du]
    rw [hget, countBetweenSteps_U_D_ofBlocks_eq _ hbs]
    simpa [hpos.ne', hpos] using ih

private lemma countBetweenSteps_D_U_ofBlocks_getElem :
    ∀ (bs : List (ℕ × ℕ)), (∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      ∀ (i : ℕ) (hi : i + 1 < bs.length),
        countBetweenSteps .D .U (ofBlocks bs)
          ((prefixSums 0 (bs.map Prod.snd))[i]'(by
            rw [length_prefixSums, List.length_map]; omega)) = (bs[i + 1]'hi).1
  | [], _, _, hi => by simp at hi
  | (_, _) :: [], _, _, hi => by simp at hi
  | (_, _) :: (_, _) :: _, hbs, 0, _ => by
    rw [countBetweenSteps_D_U_ofBlocks_eq _ hbs]; simp
  | (du, dd) :: rest, hbs, i + 1, hi => by
    have hrest : ∀ q ∈ rest, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq ↦ hbs q (by simp [hq])
    have ih := countBetweenSteps_D_U_ofBlocks_getElem rest hrest i (by simpa using hi)
    set x := (prefixSums 0 (rest.map Prod.snd))[i]'(by
      rw [length_prefixSums, List.length_map]; simp at hi; omega)
    have hpos : 0 < x := (pairwise_lt_prefixSums fun _ hm ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact (hrest q hq).2).2 _ (List.getElem_mem _)
    have hget : (prefixSums 0 (((du, dd) :: rest).map Prod.snd))[i + 1]'(by
        rw [length_prefixSums, List.length_map]; exact Nat.lt_of_succ_lt hi) = dd + x := by
      simp [x, prefixSums_eq_map dd]
    rw [hget, countBetweenSteps_D_U_ofBlocks_eq _ hbs]
    simpa [hpos.ne', hpos] using ih

private lemma pos_iff_prefixSums_of_blocks (f : List (ℕ × ℕ) → ℕ → ℕ) (proj : ℕ × ℕ → ℕ)
    (hproj : ∀ p, 1 ≤ p.1 ∧ 1 ≤ p.2 → 1 ≤ proj p) (hnil : ∀ k, f [] k = 0)
    (hcons : ∀ p rest, (∀ q ∈ p :: rest, 1 ≤ q.1 ∧ 1 ≤ q.2) → ∀ k,
      (k < proj p → f (p :: rest) k = 0) ∧
      (k = proj p → (0 < f (p :: rest) k ↔ rest ≠ [])) ∧
      (proj p < k → f (p :: rest) k = f rest (k - proj p))) :
    ∀ (bs : List (ℕ × ℕ)), (∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      ∀ k, 0 < f bs k ↔ k ∈ prefixSums 0 (bs.map proj) ∧ k < (bs.map proj).sum
  | [], _, k => by simp [hnil]
  | p :: rest, hbs, k => by
    have hp := hproj p (hbs p (by simp))
    have hrest : ∀ q ∈ rest, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq ↦ hbs q (by simp [hq])
    obtain ⟨hlt, heq, hgt⟩ := hcons p rest hbs k
    have ih := pos_iff_prefixSums_of_blocks f proj hproj hnil hcons rest hrest (k - proj p)
    simp only [List.map_cons, prefixSums_cons, zero_add, List.mem_cons, List.sum_cons]
    rcases lt_trichotomy k (proj p) with hk_lt | rfl | hk_gt
    · refine ⟨fun h ↦ by simp [hlt hk_lt] at h, ?_⟩
      rintro ⟨rfl | hm, _⟩
      · omega
      · rw [prefixSums_eq_map] at hm; rcases List.mem_map.mp hm with ⟨x, _, hx⟩; omega
    · rw [heq rfl]; cases rest with
      | nil => simp
      | cons q qs =>
        have hq := hproj q (hrest q (by simp))
        simp only [List.map_cons, List.sum_cons, ne_eq, List.cons_ne_nil,
          not_false_eq_true, true_iff]
        exact ⟨Or.inl trivial, by omega⟩
    · rw [hgt hk_gt, ih, prefixSums_eq_map (proj p), List.mem_map]
      constructor
      · rintro ⟨hx, hs⟩; exact ⟨Or.inr ⟨k - proj p, hx, by omega⟩, by omega⟩
      · rintro ⟨rfl | ⟨x, hx, hxk⟩, hs⟩
        · omega
        · exact ⟨by simpa [show x = k - proj p by omega] using hx, by omega⟩

private lemma countBetweenSteps_U_D_pos_iff_ofBlocks (bs : List (ℕ × ℕ))
    (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) (k : ℕ) :
    0 < countBetweenSteps .U .D (ofBlocks bs) k ↔
      k ∈ prefixSums 0 (bs.map Prod.fst) ∧ k < (bs.map Prod.fst).sum :=
  pos_iff_prefixSums_of_blocks (fun bs ↦ countBetweenSteps .U .D (ofBlocks bs)) Prod.fst
    (fun _ h ↦ h.1) (fun _ ↦ by simp)
    (fun p rest hbs' k' ↦ by
      have hp := hbs' p (by simp)
      refine ⟨fun h ↦ by rw [countBetweenSteps_U_D_ofBlocks_eq _ hbs']; simp [h.ne, h.not_gt],
        fun h ↦ by
          rcases p with ⟨du, dd⟩; subst h
          cases rest with
          | nil => rw [countBetweenSteps_U_D_ofBlocks_eq _ hbs']; simp
          | cons q qs =>
            rw [countBetweenSteps_U_D_ofBlocks_eq _ hbs']
            have hpos : 0 < dd := by omega
            simp [hpos],
        fun h ↦ by rw [countBetweenSteps_U_D_ofBlocks_eq _ hbs']; simp [h.ne', h]⟩)
    bs hbs k

private lemma countBetweenSteps_D_U_pos_iff_ofBlocks (bs : List (ℕ × ℕ))
    (hbs : ∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) (k : ℕ) :
    0 < countBetweenSteps .D .U (ofBlocks bs) k ↔
      k ∈ prefixSums 0 (bs.map Prod.snd) ∧ k < (bs.map Prod.snd).sum :=
  pos_iff_prefixSums_of_blocks (fun bs ↦ countBetweenSteps .D .U (ofBlocks bs)) Prod.snd
    (fun _ h ↦ h.2) (fun _ ↦ by simp)
    (fun p rest hbs' k' ↦ ⟨fun h ↦ by
        rw [countBetweenSteps_D_U_ofBlocks_eq _ hbs']; simp [h.ne, h.not_gt],
      fun h ↦ by
        rcases p with ⟨du, dd⟩
        rw [countBetweenSteps_D_U_ofBlocks_eq _ hbs']; subst h
        cases rest with
        | nil => simp
        | cons q qs =>
          rcases q with ⟨du', dd'⟩
          have hq := hbs' (du', dd') (by simp)
          have hpos : 0 < du' := by omega
          simp [hpos],
      fun h ↦ by rw [countBetweenSteps_D_U_ofBlocks_eq _ hbs']; simp [h.ne', h]⟩)
    bs hbs k

private lemma prefixSums_sub_prev :
    ∀ (d0 : ℕ) (ds : List ℕ) (j : ℕ) (hj : j < ds.length),
      (prefixSums d0 ds)[j]'(by rw [length_prefixSums]; exact hj) -
        (match j with
        | 0 => d0
        | m + 1 => (prefixSums d0 ds)[m]'(by rw [length_prefixSums]; omega)) = ds[j]'hj
  | _, [], _, hj => by simp at hj
  | _, _ :: _, 0, _ => by simp
  | d0, d :: ds, j + 1, hj => by
    have ih := prefixSums_sub_prev (d0 + d) ds j (by simpa using hj)
    cases j <;>
      simp only [prefixSums_cons, List.getElem_cons_succ, List.getElem_cons_zero] at ih ⊢ <;>
      omega

private lemma prefixSums_succ_sub :
    ∀ (u0 : ℕ) (ds : List ℕ) (j : ℕ) (hj : j + 1 < ds.length),
      (prefixSums u0 ds)[j + 1]'(by rw [length_prefixSums]; exact hj) -
        (prefixSums u0 ds)[j]'(by rw [length_prefixSums]; omega) = ds[j + 1]'hj
  | _, [], _, hj => by simp at hj
  | _, [_], _, hj => by simp at hj
  | _, _ :: _ :: _, 0, _ => by simp
  | u0, d :: ds, j + 1, hj => by
    simpa [prefixSums_cons] using prefixSums_succ_sub (u0 + d) ds j (by simpa using hj)

/-- Formula for `rStep D` at the `i`-th element of `ascentSeq D` in terms of `descentSeq D`. -/
theorem rStep_eq_sub_of_mem_ascentSeq {D : DyckWord} {i : ℕ}
    (hi : i + 1 < (ascentSeq D).length) :
    rStep D ((ascentSeq D)[i]'(Nat.lt_of_succ_lt hi)) =
      (descentSeq D)[i]'(by
        rw [← length_ascentSeq_eq_length_descentSeq]; exact Nat.lt_of_succ_lt hi) -
        (match i with
        | 0 => 0
        | j + 1 => (descentSeq D)[j]'(by
            rw [← length_ascentSeq_eq_length_descentSeq]; omega)) := by
  have hspec := dyckBlocks_dyckWord_spec D
  have hasc := ascentSeq_eq_prefixSums D; have hdes := descentSeq_eq_prefixSums D
  have hi_bs : i + 1 < (dyckBlocks D.toList).length := by
    rwa [← List.length_map Prod.fst, ← length_prefixSums 0, ← hasc]
  set k := (ascentSeq D)[i]'(Nat.lt_of_succ_lt hi)
  have hpb := mem_ascentSeq_pos_le (List.getElem_mem (Nat.lt_of_succ_lt hi))
  have hne : ascentSeq D ≠ [] := List.ne_nil_of_length_pos (Nat.lt_trans (Nat.zero_lt_succ i) hi)
  have hk_lt : k < D.semilength := by
    rw [← getElem_last_of_getLast? (getLast?_ascentSeq (by omega)) hne]
    exact List.pairwise_iff_getElem.mp (pairwise_lt_ascentSeq D) _ _
      (Nat.lt_of_succ_lt hi) (Nat.sub_lt (by omega) Nat.zero_lt_one) (by omega)
  rw [rStep_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hpb.1, hk_lt⟩ h), ← hspec.1]
  have hk_eq : k = (prefixSums 0 ((dyckBlocks D.toList).map Prod.fst))[i]'(by
      rw [length_prefixSums, List.length_map]; omega) := by simp [k, hasc]
  rw [hk_eq, countBetweenSteps_U_D_ofBlocks_getElem _ hspec.2.1 i hi_bs]
  have hd := prefixSums_sub_prev 0 ((dyckBlocks D.toList).map Prod.snd) i (by
    rw [List.length_map]; exact Nat.lt_of_succ_lt hi_bs)
  rw [List.getElem_map] at hd; cases i <;> simp only [← hdes] at hd ⊢ <;> omega

/-- Formula for `sStep D` at the `i`-th element of `descentSeq D` in terms of `ascentSeq D`. -/
theorem sStep_eq_sub_of_mem_descentSeq {D : DyckWord} {i : ℕ}
    (hi : i + 1 < (descentSeq D).length) :
    sStep D ((descentSeq D)[i]'(Nat.lt_of_succ_lt hi)) =
      (ascentSeq D)[i + 1]'(by rw [length_ascentSeq_eq_length_descentSeq]; exact hi) -
        (ascentSeq D)[i]'(by
          rw [length_ascentSeq_eq_length_descentSeq]; exact Nat.lt_of_succ_lt hi) := by
  have hspec := dyckBlocks_dyckWord_spec D
  have hasc := ascentSeq_eq_prefixSums D; have hdes := descentSeq_eq_prefixSums D
  have hi_bs : i + 1 < (dyckBlocks D.toList).length := by
    rwa [← List.length_map Prod.snd, ← length_prefixSums 0, ← hdes]
  set k := (descentSeq D)[i]'(Nat.lt_of_succ_lt hi)
  have hpb := mem_descentSeq_pos_le (List.getElem_mem (Nat.lt_of_succ_lt hi))
  have hne : descentSeq D ≠ [] := List.ne_nil_of_length_pos (Nat.lt_trans (Nat.zero_lt_succ i) hi)
  have hk_lt : k < D.semilength := by
    rw [← getElem_last_of_getLast? (getLast?_descentSeq (by omega)) hne]
    exact List.pairwise_iff_getElem.mp (pairwise_lt_descentSeq D) _ _
      (Nat.lt_of_succ_lt hi) (Nat.sub_lt (by omega) Nat.zero_lt_one) (by omega)
  rw [sStep_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hpb.1, hk_lt⟩ h), ← hspec.1]
  have hk_eq : k = (prefixSums 0 ((dyckBlocks D.toList).map Prod.snd))[i]'(by
      rw [length_prefixSums, List.length_map]; omega) := by simp [k, hdes]
  rw [hk_eq, countBetweenSteps_D_U_ofBlocks_getElem _ hspec.2.1 i hi_bs]
  have hd := prefixSums_succ_sub 0 ((dyckBlocks D.toList).map Prod.fst) i (by
    rw [List.length_map]; exact hi_bs)
  rw [List.getElem_map] at hd; simp only [← hasc] at hd ⊢; omega

/-- `0 < rStep D k` if and only if `k ∈ ascentSeq D` and `k < D.semilength`. -/
theorem rStep_pos_iff_mem_ascentSeq {D : DyckWord} {k : ℕ} :
    0 < rStep D k ↔ k ∈ ascentSeq D ∧ k < D.semilength := by
  have hspec := dyckBlocks_dyckWord_spec D
  have hpos_iff := countBetweenSteps_U_D_pos_iff_ofBlocks _ hspec.2.1 k
  rw [hspec.1, ← ascentSeq_eq_prefixSums, hspec.2.2.1] at hpos_iff
  rw [rStep_def]; split_ifs with h
  · exact hpos_iff
  · exact ⟨fun hp ↦ by omega, fun ⟨hm, hlt⟩ ↦ absurd ⟨(mem_ascentSeq_pos_le hm).1, hlt⟩ h⟩

/-- `0 < sStep D k` if and only if `k ∈ descentSeq D` and `k < D.semilength`. -/
theorem sStep_pos_iff_mem_descentSeq {D : DyckWord} {k : ℕ} :
    0 < sStep D k ↔ k ∈ descentSeq D ∧ k < D.semilength := by
  have hspec := dyckBlocks_dyckWord_spec D
  have hpos_iff := countBetweenSteps_D_U_pos_iff_ofBlocks _ hspec.2.1 k
  rw [hspec.1, ← descentSeq_eq_prefixSums, hspec.2.2.2] at hpos_iff
  rw [sStep_def]; split_ifs with h
  · exact hpos_iff
  · exact ⟨fun hp ↦ by omega, fun ⟨hm, hlt⟩ ↦ absurd ⟨(mem_descentSeq_pos_le hm).1, hlt⟩ h⟩

/-- `rStep D k = 0` when `k ∉ ascentSeq D`. -/
theorem rStep_eq_zero_of_not_mem_ascentSeq {D : DyckWord} {k : ℕ} (hk : k ∉ ascentSeq D) :
    rStep D k = 0 := by
  by_contra hne; exact hk (rStep_pos_iff_mem_ascentSeq.mp (Nat.pos_of_ne_zero hne)).1

/-- `sStep D k = 0` when `k ∉ descentSeq D`. -/
theorem sStep_eq_zero_of_not_mem_descentSeq {D : DyckWord} {k : ℕ} (hk : k ∉ descentSeq D) :
    sStep D k = 0 := by
  by_contra hne; exact hk (sStep_pos_iff_mem_descentSeq.mp (Nat.pos_of_ne_zero hne)).1

private lemma pairwise_lt_sort (s : Finset ℕ) : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
  (Finset.pairwise_sort s (· ≤ ·)).imp₂ (fun {_ _} hle hne ↦ Nat.lt_of_le_of_ne hle hne)
    (Finset.sort_nodup s (· ≤ ·))

private lemma seq_eq_sort_filter (n : ℕ) (seq : List ℕ) (step : ℕ → ℕ)
    (hpw : seq.Pairwise (· < ·)) (hpb : ∀ x ∈ seq, 1 ≤ x ∧ x ≤ n)
    (hlast : 0 < n → seq.getLast? = some n)
    (hpos : ∀ k, 0 < step k ↔ k ∈ seq ∧ k < n) :
    seq = ((Finset.Icc 1 (n - 1)).filter (fun i ↦ 0 < step i) ∪
      if 0 < n then {n} else ∅).sort (· ≤ ·) := by
  refine pairwise_lt_eq_of_mem_iff hpw (pairwise_lt_sort _) fun x ↦ ?_
  rw [Finset.mem_sort, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hx; have h := hpb x hx
    rcases eq_or_lt_of_le h.2 with rfl | hlt
    · exact Or.inr (by rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd h.1 (by omega))]; exact
        Finset.mem_singleton_self _)
    · exact Or.inl ⟨⟨h.1, by omega⟩, (hpos x).mpr ⟨hx, hlt⟩⟩
  · rintro (⟨_, hs⟩ | hx)
    · exact ((hpos x).mp hs).1
    · split_ifs at hx with hn
      · rw [Finset.mem_singleton.mp hx]; exact List.mem_of_getLast? (hlast hn)
      · simp at hx

/-- Characterization of `ascentSeq D` as sorted `{1 ≤ i < n | 0 < rStep D i}` plus `n`. -/
theorem ascentSeq_eq_sort_filter (D : DyckWord) :
    ascentSeq D =
      ((Finset.Icc 1 (D.semilength - 1)).filter (fun i ↦ 0 < rStep D i) ∪
        if 0 < D.semilength then {D.semilength} else ∅).sort (· ≤ ·) :=
  seq_eq_sort_filter D.semilength (ascentSeq D) (rStep D) (pairwise_lt_ascentSeq D)
    (fun _ h ↦ mem_ascentSeq_pos_le h) getLast?_ascentSeq (fun _ ↦ rStep_pos_iff_mem_ascentSeq)

/-- Characterization of `descentSeq D` as sorted `{1 ≤ i < n | 0 < sStep D i}` plus `n`. -/
theorem descentSeq_eq_sort_filter (D : DyckWord) :
    descentSeq D =
      ((Finset.Icc 1 (D.semilength - 1)).filter (fun i ↦ 0 < sStep D i) ∪
        if 0 < D.semilength then {D.semilength} else ∅).sort (· ≤ ·) :=
  seq_eq_sort_filter D.semilength (descentSeq D) (sStep D) (pairwise_lt_descentSeq D)
    (fun _ h ↦ mem_descentSeq_pos_le h) getLast?_descentSeq (fun _ ↦ sStep_pos_iff_mem_descentSeq)

/-! ### The statistic $L(D)$, level sets $\mathcal{D}_n^k$, and returns $h(D)$ -/

/-- The statistic $L(D) = \prod_{i=1}^{n-1} \binom{r_i(D) + s_i(D)}{r_i(D)}$. -/
def lStat (D : DyckWord) : ℕ :=
  ∏ i ∈ Finset.Icc 1 (D.semilength - 1), (rStep D i + sStep D i).choose (rStep D i)

theorem lStat_def (D : DyckWord) :
    lStat D = ∏ i ∈ Finset.Icc 1 (D.semilength - 1),
      (rStep D i + sStep D i).choose (rStep D i) := by unfold lStat; rfl

/-- Symmetry form of `lStat` using `sStep D i` as the lower binomial index. -/
theorem lStat_eq_prod_choose_sStep (D : DyckWord) :
    lStat D = ∏ i ∈ Finset.Icc 1 (D.semilength - 1),
      (rStep D i + sStep D i).choose (sStep D i) := by
  rw [lStat_def]; exact Finset.prod_congr rfl fun i _ ↦ Nat.choose_symm_add

/-- The set $\mathcal{D}_n^k$ of Dyck paths of semilength `n` with $L(D) = k$. -/
abbrev dyckWithL (n k : ℕ) : Type := { D : DyckPathN n // lStat D.1 = k }

/-- Every Dyck word has `0 < lStat D`. -/
theorem lStat_pos (D : DyckWord) : 0 < lStat D := by
  rw [lStat_def]; exact Finset.prod_pos fun i _ ↦ Nat.choose_pos (Nat.le_add_right _ _)

/-- `lStat D = 1` iff `rStep D i = 0 ∨ sStep D i = 0` for all `1 ≤ i < D.semilength`. -/
theorem lStat_eq_one_iff (D : DyckWord) :
    lStat D = 1 ↔ ∀ i, 1 ≤ i → i < D.semilength → rStep D i = 0 ∨ sStep D i = 0 := by
  rw [lStat_def, Finset.prod_eq_one_iff]
  constructor
  · intro h i hi1 hilt
    have hch := h i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
    by_contra hnot; push Not at hnot
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hnot.1)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hnot.2)
    rw [ha, hb, show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, Nat.choose_succ_succ] at hch
    have h1 := Nat.choose_pos (by omega : a ≤ a + b + 1)
    have h2 := Nat.choose_pos (by omega : a.succ ≤ a + b + 1)
    omega
  · intro h i hi; rw [Finset.mem_Icc] at hi
    rcases h i hi.1 (by omega) with h0 | h0 <;> simp [h0]

/-- Number of returns $h(D)$ to the $x$-axis in `D : DyckPathN n`. -/
def returnsCount {n : ℕ} (D : DyckPathN n) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k ↦
    (D.1.toList.take (2 * k)).count DyckStep.U = (D.1.toList.take (2 * k)).count DyckStep.D)).card

theorem returnsCount_def {n : ℕ} (D : DyckPathN n) :
    returnsCount D = ((Finset.Icc 1 n).filter (fun k ↦
      (D.1.toList.take (2 * k)).count DyckStep.U =
        (D.1.toList.take (2 * k)).count DyckStep.D)).card := by
  unfold returnsCount; rfl

@[simp] theorem returnsCount_zero (D : DyckPathN 0) : returnsCount D = 0 := by
  rw [returnsCount_def]; simp

end Papers.arxiv_2205_09686
