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

/-!
# Bijection Between Modified Motzkin Words and Dyck Paths (`Definition \ref{theta}`)

The fundamental bijection between $\mathcal{M}^*_{n-1}$ (`StarMotzkinWord (n - 1)`) and
$\mathcal{D}_n$ (`DyckPathN n`) for $n \ge 1$, product expressions for $L(D)$ over star
positions, star-before-count statistics `xStat`, `yStat`, `x1Stat`, `y1Stat`, `x2Stat`, `y2Stat`,
and the single-star and two-star families $\mathcal{D}_n^{r,s}$ and $\widehat{\mathcal{D}}_n$.

## Main declarations

- `starMotzkinOfDyck`, `dyckOfStarMotzkin`, `starMotzkinEquivDyck`: bijection between
  $\mathcal{M}^*_{n-1}$ and $\mathcal{D}_n$ (`Definition \ref{theta}`).
- `ascentSeq_dyckOfStarMotzkin`, `descentSeq_dyckOfStarMotzkin`: ascent and descent sequence
  characterizations of $D_{M^*}$.
- `starCount_starMotzkinOfDyck`, `lStat_eq_prod_filter_star`, `lStat_eq_prod_star_positions`:
  expressing $L(D)$ over the star positions of $M^*_D$.
- `xStat`, `yStat`, `x1Stat`, `y1Stat`, `x2Stat`, `y2Stat`: counts of `u` and `d` before stars.
- `IsDyckSingleStar`, `dyckSingleStar`, `IsDyckTwoStarFour`, `dyckTwoStarFour`: the families
  $\mathcal{D}_n^{r,s}$ and $\widehat{\mathcal{D}}_n$.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:226–239` (`Definition \ref{theta}`): bijection between $\mathcal{M}^*_{n-1}$ and
  $\mathcal{D}_n$.
- `main.tex:382–388, 661`: families $\mathcal{D}_n^{r,s}$ (`dyckSingleStar`),
  $\widehat{\mathcal{D}}_n$ (`dyckTwoStarFour`), and statistics $x, y, x_1, y_1, x_2, y_2$.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

private lemma take_filterMap_eq_filterMap_take {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (k : ℕ), ∃ k' ≤ l.length, (l.filterMap f).take k = (l.take k').filterMap f
  | [], _ => ⟨0, Nat.le_refl 0, by simp⟩
  | a :: as, k => by
    cases hfa : f a with
    | none =>
      obtain ⟨k', hk', hEq⟩ := take_filterMap_eq_filterMap_take f as k
      exact ⟨k' + 1, Nat.succ_le_succ hk', by simp [hfa, List.take_succ_cons, hEq]⟩
    | some b => cases k with
      | zero => exact ⟨0, Nat.zero_le _, by simp⟩
      | succ k =>
        obtain ⟨k', hk', hEq⟩ := take_filterMap_eq_filterMap_take f as k
        exact ⟨k' + 1, Nat.succ_le_succ hk', by simp [hfa, List.take_succ_cons, hEq]⟩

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

private def starStepOfRS (r s : ℕ) : StarMotzkinStep :=
  if 0 < r then (if 0 < s then .star else .down) else (if 0 < s then .up else .level)

private lemma countP_take_ofFn_shift {m : ℕ} (f : Fin m → StarMotzkinStep)
    (q : StarMotzkinStep → Bool) (P : ℕ → Bool) (hP : ∀ j : Fin m, q (f j) = P (j.1 + 1))
    (k : ℕ) :
    ((List.ofFn f).take k).countP q =
      ((Finset.Icc 1 (min k m)).filter (fun i ↦ P i = true)).card := by
  have htake : (List.ofFn f).take k = List.ofFn (fun j : Fin (min k m) ↦ f ⟨j.1, by omega⟩) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hlen : ∀ {r : ℕ} (g : Fin r → StarMotzkinStep),
      ((List.ofFn g).filter q).length = (Finset.univ.filter (fun j : Fin r ↦ q (g j))).card := by
    intro r g; induction r with
    | zero => simp
    | succ r ih =>
      rw [List.ofFn_succ, List.filter_cons]
      have hc : (Finset.univ.filter (fun j : Fin (r + 1) ↦ q (g j))).card =
          (if q (g 0) then 1 else 0) +
            (Finset.univ.filter (fun j : Fin r ↦ q (g j.succ))).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      rw [hc, ← ih (fun j ↦ g j.succ)]; split_ifs <;> simp [Nat.add_comm]
  rw [htake, List.countP_eq_length_filter, hlen]
  refine Finset.card_bij (fun j _ ↦ j.1 + 1) ?_ (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, by rw [← hP ⟨j.1, by omega⟩]; exact hj⟩
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    rcases hi with ⟨⟨hi1, hi2⟩, hPi⟩; have hle := le_trans hi2 (min_le_right k m)
    refine ⟨⟨i - 1, by omega⟩, ?_, by dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hP ⟨i - 1, by omega⟩, show i - 1 + 1 = i by omega]; exact hPi

private lemma card_filter_ascentSeq_le_descentSeq (D : DyckWord) (k : ℕ) :
    ((Finset.Icc 1 k).filter (· ∈ ascentSeq D)).card ≤
      ((Finset.Icc 1 k).filter (· ∈ descentSeq D)).card := by
  refine Finset.card_le_card_of_injOn
    (fun a ↦ ((descentSeq D)[(ascentSeq D).idxOf a]?.getD 0)) ?_ ?_
  · intro a ha; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    have hi : (ascentSeq D).idxOf a < (ascentSeq D).length := List.idxOf_lt_length_iff.mpr ha.2
    have hi' : (ascentSeq D).idxOf a < (descentSeq D).length := by
      rw [← length_ascentSeq_eq_length_descentSeq]; exact hi
    rw [List.getElem?_eq_getElem hi', Option.getD_some]
    have hmem : (descentSeq D)[(ascentSeq D).idxOf a]'hi' ∈ descentSeq D := List.getElem_mem _
    have hdes := count_D_le_U_prefixSums D ((ascentSeq D).idxOf a)
      (by
        rw [← List.length_map Prod.fst, ← length_prefixSums 0, ← ascentSeq_eq_prefixSums]
        exact hi)
    simp only [← ascentSeq_eq_prefixSums, ← descentSeq_eq_prefixSums] at hdes
    rw [List.getElem_idxOf hi] at hdes
    exact ⟨⟨(mem_descentSeq_pos_le hmem).1, hdes.trans ha.1.2⟩, hmem⟩
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    dsimp only at h
    have hi₁ : (ascentSeq D).idxOf a₁ < (descentSeq D).length := by
      rw [← length_ascentSeq_eq_length_descentSeq]; exact List.idxOf_lt_length_iff.mpr ha₁.2
    have hi₂ : (ascentSeq D).idxOf a₂ < (descentSeq D).length := by
      rw [← length_ascentSeq_eq_length_descentSeq]; exact List.idxOf_lt_length_iff.mpr ha₂.2
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.getD_some, Option.getD_some] at h
    have hinjD := (pairwise_lt_descentSeq D).nodup.getElem_inj_iff.mp h
    have hidx₁ := List.idxOf_lt_length_iff.mpr ha₁.2
    have hidx₂ := List.idxOf_lt_length_iff.mpr ha₂.2
    rw [← List.getElem_idxOf hidx₁, ← List.getElem_idxOf hidx₂]; simp only [hinjD]

/-- Map `D ↦ M^*_D` sending `D : DyckPathN n` (`1 ≤ n`) to `StarMotzkinWord (n - 1)`. -/
def starMotzkinOfDyck {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) : StarMotzkinWord (n - 1) := by
  let f : Fin (n - 1) → StarMotzkinStep :=
    fun j ↦ starStepOfRS (rStep D.1 (j.1 + 1)) (sStep D.1 (j.1 + 1))
  let w := List.ofFn f
  have hcount : ∀ (k : ℕ) (hk : k ≤ n - 1),
      (w.take k).count .down + (w.take k).count .star =
        ((Finset.Icc 1 k).filter (· ∈ ascentSeq D.1)).card ∧
      (w.take k).count .up + (w.take k).count .star =
        ((Finset.Icc 1 k).filter (· ∈ descentSeq D.1)).card := fun k hk ↦ by
    have hD := countP_take_ofFn_shift f (fun c ↦ c == .down || c == .star)
      (fun i ↦ decide (i ∈ ascentSeq D.1)) (fun j ↦ by
        have hr' : (j.1 + 1 ∈ ascentSeq D.1) ↔ 0 < rStep D.1 (j.1 + 1) := by
          rw [rStep_pos_iff_mem_ascentSeq, D.2]; exact ⟨fun hm ↦ ⟨hm, by omega⟩, (·.1)⟩
        by_cases hrp : 0 < rStep D.1 (j.1 + 1) <;> by_cases hsp : 0 < sStep D.1 (j.1 + 1) <;>
          simp [f, starStepOfRS, hrp, hsp, hr']) k
    have hU := countP_take_ofFn_shift f (fun c ↦ c == .up || c == .star)
      (fun i ↦ decide (i ∈ descentSeq D.1)) (fun j ↦ by
        have hs' : (j.1 + 1 ∈ descentSeq D.1) ↔ 0 < sStep D.1 (j.1 + 1) := by
          rw [sStep_pos_iff_mem_descentSeq, D.2]; exact ⟨fun hm ↦ ⟨hm, by omega⟩, (·.1)⟩
        by_cases hrp : 0 < rStep D.1 (j.1 + 1) <;> by_cases hsp : 0 < sStep D.1 (j.1 + 1) <;>
          simp [f, starStepOfRS, hrp, hsp, hs']) k
    rw [min_eq_left hk] at hD hU
    exact ⟨by simpa [count_add_star .down (by decide), w] using hD,
      by simpa [count_add_star .up (by decide), w] using hU⟩
  refine ⟨w, List.length_ofFn,
    (isStarMotzkinList_iff w).mpr ((isMotzkinStepList_iff _).mpr ⟨fun k hk ↦ ?_, ?_⟩)⟩
  · obtain ⟨k', hk', htake⟩ := take_filterMap_eq_filterMap_take starToMotzkinStep? w k
    have hk'' : k' ≤ n - 1 := by simpa [w] using hk'
    rw [eraseStars_def, htake, ← eraseStars_def, count_eraseStars_down, count_eraseStars_up]
    have hm := hcount k' hk''; have hle := card_filter_ascentSeq_le_descentSeq D.1 k'; omega
  · rw [count_eraseStars_up, count_eraseStars_down]
    have hfull := hcount (n - 1) le_rfl; rw [List.take_of_length_le (by simp [w])] at hfull
    have hcard : ∀ (s : List ℕ) (hlast : s.getLast? = some D.1.semilength)
        (hpw : s.Pairwise (· < ·)) (hpos : ∀ x ∈ s, 1 ≤ x ∧ x ≤ D.1.semilength),
        ((Finset.Icc 1 (n - 1)).filter (· ∈ s)).card + 1 = s.length := by
      intro s hlast hpw hpos
      have hpart : (Finset.Icc 1 (n - 1)).filter (· ∈ s) = s.toFinset.erase D.1.semilength := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase, List.mem_toFinset]
        exact ⟨fun ⟨_, hm⟩ ↦ ⟨by rw [D.2]; omega, hm⟩, fun ⟨hne, hm⟩ ↦
          ⟨⟨(hpos i hm).1, by have := (hpos i hm).2; rw [D.2] at this hne; omega⟩, hm⟩⟩
      have hmem : D.1.semilength ∈ s.toFinset := List.mem_toFinset.mpr (List.mem_of_getLast? hlast)
      rw [hpart, Finset.card_erase_of_mem hmem, List.toFinset_card_of_nodup hpw.nodup]
      have hlen : 0 < s.length := List.length_pos_of_mem (List.mem_toFinset.mp hmem); omega
    have hA := hcard (ascentSeq D.1) (getLast?_ascentSeq (by rw [D.2]; omega))
      (pairwise_lt_ascentSeq D.1) (fun _ h ↦ mem_ascentSeq_pos_le h)
    have hD := hcard (descentSeq D.1) (getLast?_descentSeq (by rw [D.2]; omega))
      (pairwise_lt_descentSeq D.1) (fun _ h ↦ mem_descentSeq_pos_le h)
    have heq := length_ascentSeq_eq_length_descentSeq D.1; omega

theorem starMotzkinOfDyck_getElem? {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) (j : ℕ)
    (hj : j < n - 1) :
    (starMotzkinOfDyck hn D).1[j]? =
      some (if 0 < rStep D.1 (j + 1) then
          (if 0 < sStep D.1 (j + 1) then .star else .down)
        else (if 0 < sStep D.1 (j + 1) then .up else .level)) := by
  unfold starMotzkinOfDyck; simp [hj, starStepOfRS]

theorem starMotzkinOfDyck_getElem {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) (j : ℕ)
    (hj : j < (starMotzkinOfDyck hn D).1.length) :
    (starMotzkinOfDyck hn D).1[j] =
      if 0 < rStep D.1 (j + 1) then (if 0 < sStep D.1 (j + 1) then .star else .down)
      else (if 0 < sStep D.1 (j + 1) then .up else .level) := by
  have hj' : j < n - 1 := by rwa [(starMotzkinOfDyck hn D).2.1] at hj
  have h := starMotzkinOfDyck_getElem? hn D j hj'
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at h; exact h

private lemma length_filter_le_getElem {L : List ℕ} (hpw : L.Pairwise (· < ·))
    {i : ℕ} (hi : i < L.length) : i + 1 ≤ (L.filter (· ≤ L[i])).length := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih => cases i with
    | zero => simp
    | succ i =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
      have hlt := hx _ (List.getElem_mem (by simpa using hi))
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true_eq,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_of_lt hlt) h)]
      have ih' := ih hxs (by simpa using hi); simp only [List.length_cons] at ih' ⊢; omega

private lemma getElem_le_of_le_length_filter {L : List ℕ} (hpw : L.Pairwise (· < ·))
    {a i : ℕ} (h : i + 1 ≤ (L.filter (· ≤ a)).length) : ∃ hi : i < L.length, L[i]'hi ≤ a := by
  induction L generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
    cases i with
    | zero =>
      have hne : ((x :: xs).filter (· ≤ a)) ≠ [] :=
        List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one h)
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      simp only [List.mem_filter, List.mem_cons, decide_eq_true_eq] at hy
      rcases hy.1 with rfl | hyxs
      · exact ⟨Nat.zero_lt_succ _, hy.2⟩
      · exact ⟨Nat.zero_lt_succ _, (Nat.le_of_lt (hx y hyxs)).trans hy.2⟩
    | succ i =>
      have h' : i + 1 ≤ (xs.filter (· ≤ a)).length := by
        by_cases hxle : x ≤ a
        · rw [List.filter_cons_of_pos (by simp [hxle]), List.length_cons] at h; omega
        · rw [List.filter_cons_of_neg (by simp [hxle])] at h; omega
      obtain ⟨hi, hle⟩ := ih hxs h'; exact ⟨Nat.succ_lt_succ hi, hle⟩

private def dyckBlocksOfStarMotzkin (n : ℕ) (M : StarMotzkinWord (n - 1)) : List (ℕ × ℕ) :=
  blocksFromSeqs 0 0
    (positionsWhere (fun c ↦ c == .down || c == .star) M.1 1 ++ [n])
    (positionsWhere (fun c ↦ c == .up || c == .star) M.1 1 ++ [n])

private lemma dyckBlocksOfStarMotzkin_spec {n : ℕ} (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1)) :
    (∀ p ∈ dyckBlocksOfStarMotzkin n M, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
    prefixSums 0 ((dyckBlocksOfStarMotzkin n M).map Prod.fst) =
      positionsWhere (fun c ↦ c == .down || c == .star) M.1 1 ++ [n] ∧
    prefixSums 0 ((dyckBlocksOfStarMotzkin n M).map Prod.snd) =
      positionsWhere (fun c ↦ c == .up || c == .star) M.1 1 ++ [n] ∧
    (∀ k, ((ofBlocks (dyckBlocksOfStarMotzkin n M)).take k).count .D ≤
      ((ofBlocks (dyckBlocksOfStarMotzkin n M)).take k).count .U) := by
  let pd : StarMotzkinStep → Bool := fun c ↦ c == .down || c == .star
  let pu : StarMotzkinStep → Bool := fun c ↦ c == .up || c == .star
  set asc := positionsWhere pd M.1 1 ++ [n]; set des := positionsWhere pu M.1 1 ++ [n]
  have hlen_eq : asc.length = des.length := by
    simp only [asc, des, List.length_append, List.length_singleton, length_positionsWhere]
    have hd := count_add_star .down (by decide) M.1
    have hu := count_add_star .up (by decide) M.1
    dsimp only [pd, pu]; rw [← hd, ← hu]
    have hbal := ((isMotzkinStepList_iff _).mp ((isStarMotzkinList_iff _).mp M.2.2)).2
    rw [count_eraseStars_up, count_eraseStars_down] at hbal; omega
  have hpeq : (positionsWhere pu M.1 1).length = (positionsWhere pd M.1 1).length := by
    simpa [asc, des] using hlen_eq.symm
  have hpw_app : ∀ (q : StarMotzkinStep → Bool),
      (positionsWhere q M.1 1 ++ [n]).Pairwise (· < ·) ∧
      ∀ x ∈ positionsWhere q M.1 1 ++ [n], 0 < x := fun q ↦ by
    have h := pairwise_lt_positionsWhere q M.1 1
    refine ⟨List.pairwise_append.mpr ⟨h.1, by simp, fun x hx y hy ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rw [List.mem_singleton.mp hy]; have := (h.2 x hx).2; rw [M.2.1] at this; omega
    · rcases List.mem_append.mp hx with hx | hx
      · exact Nat.lt_of_lt_of_le Nat.zero_lt_one (h.2 x hx).1
      · rw [List.mem_singleton.mp hx]; omega
  have hdom : ∀ i (hi : i < asc.length), des[i]'(hlen_eq ▸ hi) ≤ asc[i]'hi := by
    intro i hi
    by_cases hlast : i = (positionsWhere pd M.1 1).length
    · simp [asc, des, hlast, ← hpeq]
    · have hi' : i < (positionsWhere pd M.1 1).length := by
        simp only [asc, List.length_append, List.length_singleton] at hi; omega
      have hi'' : i < (positionsWhere pu M.1 1).length := by omega
      rw [List.getElem_append_left hi', List.getElem_append_left hi'']
      set a := (positionsWhere pd M.1 1)[i]'hi'
      have h1 := length_filter_le_getElem (pairwise_lt_positionsWhere pd M.1 1).1 hi'
      have hf : ∀ p, (positionsWhere p M.1 1).filter (· ≤ a) =
          (positionsWhere p M.1 1).filter (· < 1 + a) := fun p ↦ by
        congr 1; funext x; simp [Nat.lt_one_add_iff]
      rw [hf, ← positionsWhere_take_eq_filter, length_positionsWhere] at h1
      have hd := count_add_star .down (by decide) (M.1.take a)
      dsimp only [pd] at h1; rw [← hd] at h1
      have htake_eq : eraseStars (M.1.take a) =
          (eraseStars M.1).take (eraseStars (M.1.take a)).length := by
        have h := congrArg eraseStars (List.take_append_drop a M.1)
        rw [eraseStars_append] at h; conv_rhs => rw [← h, List.take_left]
      have hlen_le : (eraseStars (M.1.take a)).length ≤ (eraseStars M.1).length := by
        have h := congrArg (List.length ∘ eraseStars) (List.take_append_drop a M.1)
        simp only [Function.comp_apply, eraseStars_append, List.length_append] at h; omega
      have hMpre := ((isMotzkinStepList_iff _).mp ((isStarMotzkinList_iff _).mp M.2.2)).1
        (eraseStars (M.1.take a)).length hlen_le
      rw [← htake_eq, count_eraseStars_down, count_eraseStars_up] at hMpre
      have h2 : i + 1 ≤ ((positionsWhere pu M.1 1).filter (· ≤ a)).length := by
        rw [hf, ← positionsWhere_take_eq_filter, length_positionsWhere]
        have hu := count_add_star .up (by decide) (M.1.take a)
        dsimp only [pu]; rw [← hu]; omega
      exact (getElem_le_of_le_length_filter (pairwise_lt_positionsWhere pu M.1 1).1 h2).2
  simpa [dyckBlocksOfStarMotzkin, zero_add] using
    blocksFromSeqs_spec 0 0 asc des hlen_eq (hpw_app pd).1 (hpw_app pu).1
      (hpw_app pd).2 (hpw_app pu).2 hdom le_rfl

/-- Inverse map `M^* ↦ D_{M^*}` sending a modified Motzkin word of length `n - 1` to the
corresponding Dyck path of semilength `n`. -/
def dyckOfStarMotzkin {n : ℕ} (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1)) : DyckPathN n :=
  let bs := dyckBlocksOfStarMotzkin n M
  have hs := dyckBlocksOfStarMotzkin_spec hn M
  have hne : bs ≠ [] := fun heq ↦ by
    have := hs.2.1; simp [bs, heq] at this
  have hsumU : (bs.map Prod.fst).sum = n := by
    have hlast := prefixSums_getLast?_eq 0 (bs.map Prod.fst) (by simp [hne])
    rw [zero_add, hs.2.1] at hlast; exact Option.some.inj (hlast.symm.trans (by simp))
  have hsumD : (bs.map Prod.snd).sum = n := by
    have hlast := prefixSums_getLast?_eq 0 (bs.map Prod.snd) (by simp [hne])
    rw [zero_add, hs.2.2.1] at hlast; exact Option.some.inj (hlast.symm.trans (by simp))
  ⟨⟨ofBlocks bs, by rw [(ofBlocks_count bs).1, (ofBlocks_count bs).2, hsumU, hsumD], hs.2.2.2⟩,
    by change (ofBlocks bs).count .U = n; rw [(ofBlocks_count bs).1, hsumU]⟩

private lemma dyckOfStarMotzkin_toList {n : ℕ} (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1)) :
    (dyckOfStarMotzkin hn M).1.toList = ofBlocks (dyckBlocksOfStarMotzkin n M) := by
  unfold dyckOfStarMotzkin; rfl

private lemma mem_positionsWhere_add_singleton {n : ℕ} (M : StarMotzkinWord (n - 1))
    (c₀ : StarMotzkinStep) (k : ℕ) :
    k ∈ positionsWhere (fun c ↦ c == c₀ || c == .star) M.1 1 ++ [n] ↔
      (1 ≤ k ∧ k ≤ n - 1 ∧ (M.1[k - 1]? = some c₀ ∨ M.1[k - 1]? = some .star)) ∨ k = n := by
  rw [List.mem_append, List.mem_singleton, mem_positionsWhere_iff]
  constructor
  · rintro (⟨h1, hany⟩ | rfl)
    · cases hc : M.1[k - 1]? with
      | none => simp [hc] at hany
      | some c =>
        have hlt : k - 1 < M.1.length := (List.getElem?_eq_some_iff.mp hc).1
        rw [M.2.1] at hlt
        simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
        exact Or.inl ⟨h1, by omega, by simpa [hc] using hany⟩
    · exact Or.inr rfl
  · rintro (⟨h1, _, h | h⟩ | rfl) <;> [left; left; right] <;> simp_all

theorem ascentSeq_dyckOfStarMotzkin {n : ℕ} (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1)) :
    ∀ k, k ∈ ascentSeq (dyckOfStarMotzkin hn M).1 ↔
      (1 ≤ k ∧ k ≤ n - 1 ∧ (M.1[k - 1]? = some .down ∨ M.1[k - 1]? = some .star)) ∨ k = n := by
  intro k; have hs := dyckBlocksOfStarMotzkin_spec hn M
  rw [ascentSeq_eq_prefixSums, dyckOfStarMotzkin_toList, dyckBlocks_ofBlocks _ hs.1, hs.2.1]
  exact mem_positionsWhere_add_singleton M .down k

theorem descentSeq_dyckOfStarMotzkin {n : ℕ} (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1)) :
    ∀ k, k ∈ descentSeq (dyckOfStarMotzkin hn M).1 ↔
      (1 ≤ k ∧ k ≤ n - 1 ∧ (M.1[k - 1]? = some .up ∨ M.1[k - 1]? = some .star)) ∨ k = n := by
  intro k; have hs := dyckBlocksOfStarMotzkin_spec hn M
  rw [descentSeq_eq_prefixSums, dyckOfStarMotzkin_toList, dyckBlocks_ofBlocks _ hs.1, hs.2.2.1]
  exact mem_positionsWhere_add_singleton M .up k

private lemma blocks_eq_of_prefixSums_eq :
    ∀ (u0 d0 : ℕ) {bs₁ bs₂ : List (ℕ × ℕ)},
      prefixSums u0 (bs₁.map Prod.fst) = prefixSums u0 (bs₂.map Prod.fst) →
      prefixSums d0 (bs₁.map Prod.snd) = prefixSums d0 (bs₂.map Prod.snd) →
      (∀ p ∈ bs₁, 1 ≤ p.1 ∧ 1 ≤ p.2) → (∀ q ∈ bs₂, 1 ≤ q.1 ∧ 1 ≤ q.2) → bs₁ = bs₂
  | _, _, [], [], _, _, _, _ => rfl
  | _, _, [], _ :: _, h1, _, _, _ => by simp at h1
  | _, _, _ :: _, [], h1, _, _, _ => by simp at h1
  | u0, d0, p :: bs₁, q :: bs₂, h1, h2, hp1, hp2 => by
    simp only [List.map_cons, prefixSums_cons, List.cons.injEq] at h1 h2
    have hpq : p = q := Prod.ext (by omega) (by omega)
    subst hpq; congr 1
    exact blocks_eq_of_prefixSums_eq (u0 + p.1) (d0 + p.2) h1.2 h2.2
      (fun r hr ↦ hp1 r (by simp [hr])) (fun r hr ↦ hp2 r (by simp [hr]))

private lemma starMotzkin_seq_eq {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n)
    (p : StarMotzkinStep → Bool) (seq : List ℕ) (step : ℕ → ℕ)
    (hpw : seq.Pairwise (· < ·)) (hpb : ∀ x ∈ seq, 1 ≤ x ∧ x ≤ n)
    (hlast : seq.getLast? = some n) (hpos : ∀ k, 0 < step k ↔ k ∈ seq ∧ k < n)
    (hcond : ∀ k, k < n - 1 →
      ((starMotzkinOfDyck hn D).1[k]?.any p = true ↔ 0 < step (k + 1))) :
    positionsWhere p (starMotzkinOfDyck hn D).1 1 ++ [n] = seq := by
  have hpw' : (positionsWhere p (starMotzkinOfDyck hn D).1 1 ++ [n]).Pairwise (· < ·) := by
    have h := pairwise_lt_positionsWhere p (starMotzkinOfDyck hn D).1 1
    refine List.pairwise_append.mpr ⟨h.1, by simp, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton.mp hy]; have := (h.2 x hx).2
    rw [(starMotzkinOfDyck hn D).2.1] at this; omega
  refine pairwise_lt_eq_of_mem_iff hpw' hpw fun k ↦ ?_
  rw [List.mem_append, List.mem_singleton, mem_positionsWhere_iff]
  constructor
  · rintro (⟨h1, hany⟩ | hkn)
    · have hlt : k - 1 < n - 1 := by
        cases hopt : (starMotzkinOfDyck hn D).1[k - 1]? with
        | none => simp [hopt] at hany
        | some _ => rw [← (starMotzkinOfDyck hn D).2.1]; exact (List.getElem?_eq_some_iff.mp hopt).1
      have hst := (hcond (k - 1) hlt).mp hany
      rw [show k - 1 + 1 = k by omega] at hst; exact ((hpos k).mp hst).1
    · rw [hkn]; exact List.mem_of_getLast? hlast
  · intro hk; have hb := hpb k hk
    rcases eq_or_lt_of_le hb.2 with rfl | hlt
    · exact Or.inr rfl
    · refine Or.inl ⟨hb.1, (hcond (k - 1) (by omega)).mpr ?_⟩
      rw [show k - 1 + 1 = k by omega]; exact (hpos k).mpr ⟨hk, hlt⟩

/-- Bijection `StarMotzkinWord (n - 1) ≃ DyckPathN n` between modified Motzkin words of length
`n - 1` and Dyck paths of semilength `n` for `1 ≤ n`. -/
def starMotzkinEquivDyck (n : ℕ) (hn : 1 ≤ n) : StarMotzkinWord (n - 1) ≃ DyckPathN n where
  toFun := dyckOfStarMotzkin hn
  invFun := starMotzkinOfDyck hn
  left_inv M := StarMotzkinWord.ext <| by
    refine List.ext_getElem (by simp [(starMotzkinOfDyck hn _).2.1, M.2.1]) fun j hj1 hj2 ↦ ?_
    rw [starMotzkinOfDyck_getElem hn _ j hj1]
    have hj' : j < n - 1 := by rwa [M.2.1] at hj2
    have hlt : j + 1 < n := by omega
    have hr : 0 < rStep (dyckOfStarMotzkin hn M).1 (j + 1) ↔
        M.1[j]? = some .down ∨ M.1[j]? = some .star := by
      rw [rStep_pos_iff_mem_ascentSeq, ascentSeq_dyckOfStarMotzkin, (dyckOfStarMotzkin hn M).2]
      simp [hlt, show j + 1 ≠ n by omega, show 1 ≤ j + 1 by omega, show j + 1 ≤ n - 1 by omega]
    have hs : 0 < sStep (dyckOfStarMotzkin hn M).1 (j + 1) ↔
        M.1[j]? = some .up ∨ M.1[j]? = some .star := by
      rw [sStep_pos_iff_mem_descentSeq, descentSeq_dyckOfStarMotzkin, (dyckOfStarMotzkin hn M).2]
      simp [hlt, show j + 1 ≠ n by omega, show 1 ≤ j + 1 by omega, show j + 1 ≤ n - 1 by omega]
    have hm : M.1[j]? = some M.1[j] := List.getElem?_eq_getElem hj2
    cases hc : M.1[j] <;> simp [hc] at hm <;> simp [hm, hr, hs]
  right_inv D := DyckPathN.ext <| by
    have hspec := dyckBlocks_dyckWord_spec D.1
    have hbs := dyckBlocksOfStarMotzkin_spec hn (starMotzkinOfDyck hn D)
    have hsem : D.1.semilength = n := D.2
    have hasc_eq :
        prefixSums 0 ((dyckBlocksOfStarMotzkin n (starMotzkinOfDyck hn D)).map Prod.fst) =
          ascentSeq D.1 := by
      rw [hbs.2.1]
      refine starMotzkin_seq_eq hn D (fun c ↦ c == .down || c == .star) (ascentSeq D.1)
        (rStep D.1) (pairwise_lt_ascentSeq D.1) (fun _ h ↦ by
          have := mem_ascentSeq_pos_le h; rwa [hsem] at this)
        (by rw [getLast?_ascentSeq (by rw [hsem]; omega), hsem])
        (fun k ↦ by rw [rStep_pos_iff_mem_ascentSeq, hsem]) (fun k hk ↦ by
          rw [starMotzkinOfDyck_getElem? hn D k hk]; split_ifs <;> simp_all)
    have hdes_eq :
        prefixSums 0 ((dyckBlocksOfStarMotzkin n (starMotzkinOfDyck hn D)).map Prod.snd) =
          descentSeq D.1 := by
      rw [hbs.2.2.1]
      refine starMotzkin_seq_eq hn D (fun c ↦ c == .up || c == .star) (descentSeq D.1)
        (sStep D.1) (pairwise_lt_descentSeq D.1) (fun _ h ↦ by
          have := mem_descentSeq_pos_le h; rwa [hsem] at this)
        (by rw [getLast?_descentSeq (by rw [hsem]; omega), hsem])
        (fun k ↦ by rw [sStep_pos_iff_mem_descentSeq, hsem]) (fun k hk ↦ by
          rw [starMotzkinOfDyck_getElem? hn D k hk]; split_ifs <;> simp_all)
    rw [dyckOfStarMotzkin_toList, ← hspec.1]
    exact congrArg ofBlocks <| blocks_eq_of_prefixSums_eq 0 0
      (hasc_eq.trans (ascentSeq_eq_prefixSums D.1))
      (hdes_eq.trans (descentSeq_eq_prefixSums D.1)) hbs.1 hspec.2.1

@[simp] theorem starMotzkinEquivDyck_apply (n : ℕ) (hn : 1 ≤ n) (M : StarMotzkinWord (n - 1)) :
    starMotzkinEquivDyck n hn M = dyckOfStarMotzkin hn M := by
  unfold starMotzkinEquivDyck; rfl

@[simp] theorem starMotzkinEquivDyck_symm_apply (n : ℕ) (hn : 1 ≤ n) (D : DyckPathN n) :
    (starMotzkinEquivDyck n hn).symm D = starMotzkinOfDyck hn D := by
  unfold starMotzkinEquivDyck; rfl

/-- Number of `.star` entries in `M^*_D` equals `#{1 ≤ i ≤ n - 1 | 0 < r_i ∧ 0 < s_i}`. -/
theorem starCount_starMotzkinOfDyck {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    (starMotzkinOfDyck hn D).1.count .star =
      ((Finset.Icc 1 (n - 1)).filter (fun i ↦ 0 < rStep D.1 i ∧ 0 < sStep D.1 i)).card := by
  let f : Fin (n - 1) → StarMotzkinStep :=
    fun j ↦ starStepOfRS (rStep D.1 (j.1 + 1)) (sStep D.1 (j.1 + 1))
  have hw : (starMotzkinOfDyck hn D).1 = List.ofFn f := by unfold starMotzkinOfDyck; rfl
  have hcp := countP_take_ofFn_shift f (· == .star)
    (fun i ↦ decide (0 < rStep D.1 i ∧ 0 < sStep D.1 i)) (fun j ↦ by
      by_cases hrp : 0 < rStep D.1 (j.1 + 1) <;> by_cases hsp : 0 < sStep D.1 (j.1 + 1) <;>
        simp [f, starStepOfRS, hrp, hsp]) (n - 1)
  rw [List.take_of_length_le (by simp), min_self, ← List.count_eq_countP, ← hw] at hcp
  simpa using hcp

/-- `lStat D.1` as product of binomials over 1-indexed star positions in `M^*_D`. -/
theorem lStat_eq_prod_filter_star {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    lStat D.1 =
      ∏ i ∈ (Finset.Icc 1 (n - 1)).filter
          (fun i ↦ (starMotzkinOfDyck hn D).1[i - 1]? = some .star),
        (rStep D.1 i + sStep D.1 i).choose (rStep D.1 i) := by
  rw [lStat_def, D.2, Finset.prod_filter_of_ne]; intro i hi hne
  rw [Finset.mem_Icc] at hi
  rw [starMotzkinOfDyck_getElem? hn D (i - 1) (by omega), show i - 1 + 1 = i by omega]
  split_ifs with hr hs
  · rfl
  · exact absurd (by simp [show sStep D.1 i = 0 by omega]) hne
  · exact absurd (by simp [show rStep D.1 i = 0 by omega]) hne
  · exact absurd (by simp [show rStep D.1 i = 0 by omega]) hne

/-- `lStat D.1` as the product over `starIndices (starMotzkinOfDyck hn D).1`. -/
theorem lStat_eq_prod_star_positions {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    lStat D.1 =
      ((starIndices (starMotzkinOfDyck hn D).1).map (fun j ↦
        (rStep D.1 (j + 1) + sStep D.1 (j + 1)).choose (rStep D.1 (j + 1)))).prod := by
  rw [lStat_eq_prod_filter_star hn D]
  have hnodup : ((starIndices (starMotzkinOfDyck hn D).1).map (· + 1)).Nodup :=
    (pairwise_lt_starIndices _).nodup.map (fun _ _ h ↦ by omega)
  have hset : ((starIndices (starMotzkinOfDyck hn D).1).map (· + 1)).toFinset =
      (Finset.Icc 1 (n - 1)).filter (fun i ↦ (starMotzkinOfDyck hn D).1[i - 1]? = some .star) := by
    ext i
    simp only [List.mem_toFinset, List.mem_map, mem_starIndices_iff, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hjlt : j < n - 1 := by
        rw [← (starMotzkinOfDyck hn D).2.1]; exact (List.getElem?_eq_some_iff.mp hj).1
      exact ⟨⟨by omega, by omega⟩, by simpa using hj⟩
    · rintro ⟨hi, hget⟩
      exact ⟨i - 1, hget, by omega⟩
  rw [← hset, List.prod_toFinset _ hnodup, List.map_map]; rfl

/-! ### Star statistics and single- and two-star Dyck path families -/

/-- Number of `.up` steps before the first `.star` in `M^*_D`. -/
def xStat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) : ℕ :=
  countBeforeStar .up 0 (starMotzkinOfDyck hn D).1

/-- Number of `.down` steps before the first `.star` in `M^*_D`. -/
def yStat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) : ℕ :=
  countBeforeStar .down 0 (starMotzkinOfDyck hn D).1

/-- Number of `.up` steps before the first `.star` in `M^*_D`. -/
def x1Stat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) : ℕ :=
  countBeforeStar .up 0 (starMotzkinOfDyck hn D).1

/-- Number of `.down` steps before the first `.star` in `M^*_D`. -/
def y1Stat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) : ℕ :=
  countBeforeStar .down 0 (starMotzkinOfDyck hn D).1

/-- Number of `.up` steps before the second `.star` in `M^*_D`. -/
def x2Stat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) : ℕ :=
  countBeforeStar .up 1 (starMotzkinOfDyck hn D).1

/-- Number of `.down` steps before the second `.star` in `M^*_D`. -/
def y2Stat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) : ℕ :=
  countBeforeStar .down 1 (starMotzkinOfDyck hn D).1

@[simp] theorem x1Stat_eq_xStat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    x1Stat hn D = xStat hn D := by unfold x1Stat xStat; rfl

@[simp] theorem y1Stat_eq_yStat {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    y1Stat hn D = yStat hn D := by unfold y1Stat yStat; rfl

theorem xStat_def {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    xStat hn D = countBeforeStar .up 0 (starMotzkinOfDyck hn D).1 := by unfold xStat; rfl
theorem yStat_def {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    yStat hn D = countBeforeStar .down 0 (starMotzkinOfDyck hn D).1 := by unfold yStat; rfl
theorem x2Stat_def {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    x2Stat hn D = countBeforeStar .up 1 (starMotzkinOfDyck hn D).1 := by unfold x2Stat; rfl
theorem y2Stat_def {n : ℕ} (hn : 1 ≤ n) (D : DyckPathN n) :
    y2Stat hn D = countBeforeStar .down 1 (starMotzkinOfDyck hn D).1 := by unfold y2Stat; rfl

/-- Predicate for $\mathcal{D}_n^{r,s}$: `M^*_D` has unique `*` at `k` with `r_k = r, s_k = s`. -/
def IsDyckSingleStar (n r s : ℕ) (D : DyckPathN n) : Prop :=
  ∃ hn : 1 ≤ n, (starMotzkinOfDyck hn D).1.count .star = 1 ∧
    ∃ k ∈ Finset.Icc 1 (n - 1),
      0 < rStep D.1 k ∧ 0 < sStep D.1 k ∧ rStep D.1 k = r ∧ sStep D.1 k = s

theorem isDyckSingleStar_iff (n r s : ℕ) (D : DyckPathN n) :
    IsDyckSingleStar n r s D ↔
      ∃ hn : 1 ≤ n, (starMotzkinOfDyck hn D).1.count .star = 1 ∧
        ∃ k ∈ Finset.Icc 1 (n - 1),
          0 < rStep D.1 k ∧ 0 < sStep D.1 k ∧ rStep D.1 k = r ∧ sStep D.1 k = s := Iff.rfl

instance instDecidablePredIsDyckSingleStar (n r s : ℕ) :
    DecidablePred (IsDyckSingleStar n r s) := fun D ↦
  if hn : 1 ≤ n then
    decidable_of_iff
      ((starMotzkinOfDyck hn D).1.count .star = 1 ∧
        ∃ k : Fin n, 1 ≤ k.1 ∧ k.1 ≤ n - 1 ∧
          0 < rStep D.1 k.1 ∧ 0 < sStep D.1 k.1 ∧ rStep D.1 k.1 = r ∧ sStep D.1 k.1 = s)
      (by
        rw [isDyckSingleStar_iff]
        exact ⟨fun ⟨hc, k, hk1, hk2, h⟩ ↦ ⟨hn, hc, k.1, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, h⟩,
          fun ⟨_, hc, k, hk, h⟩ ↦ by
            rw [Finset.mem_Icc] at hk
            exact ⟨hc, ⟨k, by omega⟩, hk.1, hk.2, h⟩⟩)
  else isFalse fun h ↦ by rw [isDyckSingleStar_iff] at h; exact hn h.1

theorem IsDyckSingleStar.one_le_n {n r s : ℕ} {D : DyckPathN n} (h : IsDyckSingleStar n r s D) :
    1 ≤ n := h.1

theorem IsDyckSingleStar.one_le_r {n r s : ℕ} {D : DyckPathN n} (h : IsDyckSingleStar n r s D) :
    1 ≤ r := by obtain ⟨_, _, _, _, hr, _, rfl, _⟩ := h; exact hr

theorem IsDyckSingleStar.one_le_s {n r s : ℕ} {D : DyckPathN n} (h : IsDyckSingleStar n r s D) :
    1 ≤ s := by obtain ⟨_, _, _, _, _, hs, _, rfl⟩ := h; exact hs

theorem IsDyckSingleStar.lStat_eq {n r s : ℕ} {D : DyckPathN n} (h : IsDyckSingleStar n r s D) :
    lStat D.1 = (r + s).choose s := by
  obtain ⟨hn, hcnt, k, hk, hr, hs, rfl, rfl⟩ := h
  rw [Finset.mem_Icc] at hk
  have hlen : (starIndices (starMotzkinOfDyck hn D).1).length = 1 := by
    rw [starIndices_length, hcnt]
  have hmem : k - 1 ∈ starIndices (starMotzkinOfDyck hn D).1 := by
    rw [mem_starIndices_iff, starMotzkinOfDyck_getElem? hn D (k - 1) (by omega),
      show k - 1 + 1 = k by omega]
    simp [hr, hs]
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hlen
  have hjk : j = k - 1 := (by simpa [hj] using hmem : k - 1 = j).symm
  rw [lStat_eq_prod_star_positions hn D, hj, hjk, List.map_singleton, List.prod_singleton,
    show k - 1 + 1 = k by omega, Nat.choose_symm_add]

/-- The family $\mathcal{D}_n^{r,s}$. -/
abbrev dyckSingleStar (n r s : ℕ) : Type := { D : DyckPathN n // IsDyckSingleStar n r s D }

/-- Predicate for $\widehat{\mathcal{D}}_n$: $L(D) = 4$ and $M^*_D$ has exactly two `.star`s. -/
def IsDyckTwoStarFour (n : ℕ) (D : DyckPathN n) : Prop :=
  lStat D.1 = 4 ∧ ∃ hn : 1 ≤ n, (starMotzkinOfDyck hn D).1.count .star = 2

theorem isDyckTwoStarFour_iff (n : ℕ) (D : DyckPathN n) :
    IsDyckTwoStarFour n D ↔
      lStat D.1 = 4 ∧ ∃ hn : 1 ≤ n, (starMotzkinOfDyck hn D).1.count .star = 2 := Iff.rfl

instance instDecidablePredIsDyckTwoStarFour (n : ℕ) :
    DecidablePred (IsDyckTwoStarFour n) := fun D ↦
  if hn : 1 ≤ n then
    decidable_of_iff (lStat D.1 = 4 ∧ (starMotzkinOfDyck hn D).1.count .star = 2)
      (by
        rw [isDyckTwoStarFour_iff]
        exact ⟨fun ⟨h4, hc⟩ ↦ ⟨h4, hn, hc⟩, fun ⟨h4, _, hc⟩ ↦ ⟨h4, hc⟩⟩)
  else isFalse fun h ↦ by rw [isDyckTwoStarFour_iff] at h; exact hn h.2.1

/-- The family $\widehat{\mathcal{D}}_n$ of Dyck paths with $L(D) = 4$ and two `*` entries. -/
abbrev dyckTwoStarFour (n : ℕ) : Type := { D : DyckPathN n // IsDyckTwoStarFour n D }

end Papers.arxiv_2205_09686
