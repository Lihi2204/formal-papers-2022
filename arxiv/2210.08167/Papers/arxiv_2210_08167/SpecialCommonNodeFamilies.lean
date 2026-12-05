module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.TwoToothRecurrences
public import Papers.arxiv_2210_08167.FourLSubOneFamily
public import Papers.arxiv_2210_08167.TwoShiftCommonNodeFamily

/-!
# Exhaustive Coverage for $|\mathbb{N}_q \setminus \mathcal{Q}| \le 2$ (`arXiv:2210.08167`)

Formalizes the end-of-Section-4 classification (`Comb_01.tex:862–895`) proving that every
nonempty set $\mathcal{Q}$ of positive integers with $a = |\mathbb{N}_q \setminus \mathcal{Q}|
\le 2$ falls under Theorem 4.2 (`T:2r>=q`), the post-Theorem-4.2 finite-metatile $2r \ge q$
regime, Theorem 4.4 (`T:wb`), Theorem 4.7 (`T:min1arc`), Theorem 4.8 (`T:4l-1`), or
Theorem 4.9 (`T:p2`), together with the corresponding `tilingKCount` and `tilingCount`
recurrences.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 4, lines 424–461 (Theorem 4.2 and finite-metatile $2r \ge q$ regime):
  `IsTwoToothFamily`, `IsFiniteMetatileTwoRGeQ`, `IsTwoToothFamily.recurrences`,
  `IsFiniteMetatileTwoRGeQ.recurrences`.
- Section 4, lines 862–895 (Exhaustive coverage for $a \le 2$):
  `isWellBased_of_allowedDiffs_empty`, `covered_of_allowedDiffs_card_eq_one`,
  `covered_of_allowedDiffs_card_eq_two`, `all_allowedDiffs_card_le_two_covered`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Section 4 Family Wrappers for Two-Tooth and Finite-Metatile Regimes -/

section FamilyPredicates

/-- Predicate characterizing sets `Q` covered by Theorem 4.2 (`T:2r>=q`). -/
def IsTwoToothFamily (Q : Finset ℕ) : Prop :=
  ∃ l r q : ℕ, 1 ≤ q ∧ 1 ≤ l ∧ q ≤ 2 * r ∧ l + r ≤ q + 1 ∧ Q = Q_twoTooth l r q

/-- Definitional unfolding of `IsTwoToothFamily`. -/
theorem isTwoToothFamily_def (Q : Finset ℕ) :
    IsTwoToothFamily Q =
      (∃ l r q : ℕ, 1 ≤ q ∧ 1 ≤ l ∧ q ≤ 2 * r ∧ l + r ≤ q + 1 ∧ Q = Q_twoTooth l r q) := by
  rfl

/-- Characterization of `IsTwoToothFamily`. -/
theorem isTwoToothFamily_iff {Q : Finset ℕ} :
    IsTwoToothFamily Q ↔
      ∃ l r q : ℕ, 1 ≤ q ∧ 1 ≤ l ∧ q ≤ 2 * r ∧ l + r ≤ q + 1 ∧ Q = Q_twoTooth l r q := by
  rfl

/-- Every set in `IsTwoToothFamily` satisfies the Theorem 4.2 `tilingKCount` and `tilingCount`
recurrences. -/
theorem IsTwoToothFamily.recurrences {Q : Finset ℕ} (h : IsTwoToothFamily Q) :
    ∃ (l r q : ℕ) (hq : 1 ≤ q) (h2r : q ≤ 2 * r), 1 ≤ l ∧ l + r ≤ q + 1 ∧
      Q = Q_twoTooth l r q ∧
      (∀ n : ℤ,
        let C := combOfSet (Q_twoTooth l r q) (Q_twoTooth_nonempty l hq h2r)
          (Q_twoTooth_pos l r q)
        (tilingCount C n : ℤ) =
          (if n = 0 then 1 else 0) + tilingCount C (n - 1) + tilingCount C (n - q - 1) +
            if q + 1 = l + r then 0
            else ∑ j ∈ Finset.Icc 0 (q - l - r),
              oneLBonacci l j * tilingCount C (n - l - q - 1 - j)) ∧
      (∀ n k : ℤ,
        let C := combOfSet (Q_twoTooth l r q) (Q_twoTooth_nonempty l hq h2r)
          (Q_twoTooth_pos l r q)
        (tilingKCount C n k : ℤ) =
          (if n = 0 ∧ k = 0 then 1 else 0) + tilingKCount C (n - 1) k +
            tilingKCount C (n - q - 1) (k - 1) +
            if q + 1 = l + r then 0
            else ∑ j ∈ Finset.Icc 0 (q - l - r), ∑ i ∈ Finset.Icc 0 (j / l),
              (j - (l - 1) * i).choose i *
                tilingKCount C (n - l - q - 1 - j) (k - 2 - i)) := by
  rcases h with ⟨l, r, q, hq, hl, h2r, hlr, rfl⟩
  exact ⟨l, r, q, hq, h2r, hl, hlr, rfl,
    fun n ↦ by exact_mod_cast twoTooth_tilingCount_eq hq hl h2r hlr n,
    fun n k ↦ by exact_mod_cast twoTooth_tilingKCount_eq hq hl h2r hlr n k⟩

/-- Predicate characterizing sets `Q` covered by the finite-metatile $2r \ge q$ remark
(`Comb_01.tex:455–461`) right after Theorem 4.2: `allowedDiffs Q` is nonempty with maximum
`maxSep Q - r` and `maxSep Q ≤ 2 * r`. -/
def IsFiniteMetatileTwoRGeQ (Q : Finset ℕ) : Prop :=
  Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧
    ∃ (r : ℕ) (hA : (allowedDiffs Q).Nonempty),
      (allowedDiffs Q).max' hA = maxSep Q - r ∧ maxSep Q ≤ 2 * r

/-- Definitional unfolding of `IsFiniteMetatileTwoRGeQ`. -/
theorem isFiniteMetatileTwoRGeQ_def (Q : Finset ℕ) :
    IsFiniteMetatileTwoRGeQ Q =
      (Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧
        ∃ (r : ℕ) (hA : (allowedDiffs Q).Nonempty),
          (allowedDiffs Q).max' hA = maxSep Q - r ∧ maxSep Q ≤ 2 * r) := by
  rfl

/-- Characterization of `IsFiniteMetatileTwoRGeQ`. -/
theorem isFiniteMetatileTwoRGeQ_iff {Q : Finset ℕ} :
    IsFiniteMetatileTwoRGeQ Q ↔
      Q.Nonempty ∧ (∀ x ∈ Q, 1 ≤ x) ∧
        ∃ (r : ℕ) (hA : (allowedDiffs Q).Nonempty),
          (allowedDiffs Q).max' hA = maxSep Q - r ∧ maxSep Q ≤ 2 * r := by
  rfl

/-- Nonemptiness extracted from `IsFiniteMetatileTwoRGeQ Q`. -/
theorem IsFiniteMetatileTwoRGeQ.nonempty {Q : Finset ℕ} (h : IsFiniteMetatileTwoRGeQ Q) :
    Q.Nonempty := h.1

/-- Positivity of elements extracted from `IsFiniteMetatileTwoRGeQ Q`. -/
theorem IsFiniteMetatileTwoRGeQ.pos {Q : Finset ℕ} (h : IsFiniteMetatileTwoRGeQ Q) :
    ∀ x ∈ Q, 1 ≤ x := h.2.1

/-- Every set in `IsFiniteMetatileTwoRGeQ` has finite metatile space and satisfies the Lemma 4.1
finite-metatile recurrences. -/
theorem IsFiniteMetatileTwoRGeQ.recurrences {Q : Finset ℕ} (h : IsFiniteMetatileTwoRGeQ Q) :
    Nonempty (Fintype (Metatile (combOfSet Q h.nonempty h.pos))) ∧
      ∀ [Fintype (Metatile (combOfSet Q h.nonempty h.pos))],
        (∀ n : ℤ, tilingCount (combOfSet Q h.nonempty h.pos) n =
          (if n = 0 then 1 else 0) +
            ∑ M : Metatile (combOfSet Q h.nonempty h.pos),
              tilingCount (combOfSet Q h.nonempty h.pos) (n - M.1)) ∧
        (∀ n k : ℤ, tilingKCount (combOfSet Q h.nonempty h.pos) n k =
          (if n = 0 ∧ k = 0 then 1 else 0) +
            ∑ M : Metatile (combOfSet Q h.nonempty h.pos),
              tilingKCount (combOfSet Q h.nonempty h.pos) (n - M.1) (k - M.2.1.numCombs)) := by
  rcases h with ⟨hQ, hpos, r, hA, hmax, h2r⟩
  exact finite_metatile_recurrences_of_max'_allowedDiffs hQ hpos hA hmax h2r

end FamilyPredicates

/-! ### Exhaustive Coverage for $a = |\mathbb{N}_q \setminus \mathcal{Q}| \le 2$ -/

section SmallDiffCoverage

private lemma allowedDiff_mem_of_idx {Q : Finset ℕ} {i : ℕ}
    (hi : i < (allowedDiffList Q).length) :
    1 ≤ (allowedDiffList Q)[i] ∧ (allowedDiffList Q)[i] ≤ maxSep Q ∧
      (allowedDiffList Q)[i] ∉ Q :=
  mem_allowedDiffs.mp (mem_allowedDiffList.mp (List.getElem_mem hi))

private lemma allowedDiffList_strictMono {Q : Finset ℕ} {i j : ℕ}
    (hi : i < (allowedDiffList Q).length) (hj : j < (allowedDiffList Q).length) (hij : i < j) :
    (allowedDiffList Q)[i] < (allowedDiffList Q)[j] :=
  List.pairwise_iff_getElem.mp (allowedDiffList_sorted Q) i j hi hj hij

private lemma Q_eq_Icc_sdiff_allowedDiffs {Q : Finset ℕ} (hpos : ∀ x ∈ Q, 1 ≤ x) :
    Q = Finset.Icc 1 (maxSep Q) \ allowedDiffs Q := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, mem_allowedDiffs]
  exact ⟨fun hx ↦ ⟨⟨hpos x hx, le_maxSep_of_mem hx⟩, fun h' ↦ h'.2.2 hx⟩,
    fun ⟨⟨h1, h2⟩, hn⟩ ↦ by by_contra hxQ; exact hn ⟨h1, h2, hxQ⟩⟩

private lemma max'_allowedDiffs_eq {Q : Finset ℕ} (hne : allowedDiffList Q ≠ [])
    (hA : (allowedDiffs Q).Nonempty) :
    (allowedDiffs Q).max' hA = (allowedDiffList Q).getLast hne := by
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
    (Finset.le_max' _ _ (mem_allowedDiffList.mp (List.getLast_mem hne)))
  rcases List.getElem_of_mem (mem_allowedDiffList.mpr hy) with ⟨k, hk, rfl⟩
  rw [List.getLast_eq_getElem hne]
  exact (eq_or_lt_of_le (by omega : k ≤ (allowedDiffList Q).length - 1)).elim
    (fun he ↦ he ▸ le_rfl) fun hlt ↦ (allowedDiffList_strictMono hk (by omega) hlt).le

/-- Case `a = 0` (`Comb_01.tex:863–865`): if `allowedDiffs Q = ∅`, then `IsWellBased Q` holds. -/
theorem isWellBased_of_allowedDiffs_empty {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : allowedDiffs Q = ∅) : IsWellBased Q :=
  isWellBased_iff.mpr ⟨hQ, hpos, fun x hx ↦ by simp [ha] at hx⟩

/-- Case `a = 1` (`Comb_01.tex:865–869`): every nonempty positive `Q` with `#(allowedDiffs Q) = 1`
satisfies `IsTwoToothFamily Q` (and `IsFiniteMetatileTwoRGeQ Q`) when `l ≤ r`, and
`IsWellBased Q` when `r < l`. -/
theorem covered_of_allowedDiffs_card_eq_one {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : #(allowedDiffs Q) = 1) :
    (IsTwoToothFamily Q ∧ IsFiniteMetatileTwoRGeQ Q) ∨ IsWellBased Q := by
  have hlen : (allowedDiffList Q).length = 1 := by rw [length_allowedDiffList, ha]
  rcases List.length_eq_one_iff.mp hlen with ⟨l, hl⟩
  have hl_mem : l ∈ allowedDiffs Q := mem_allowedDiffList.mp (by rw [hl]; simp)
  rcases mem_allowedDiffs.mp hl_mem with ⟨hl1, hlq, hlQ⟩
  set q := maxSep Q
  have hq_mem : q ∈ Q := maxSep_mem hQ
  have hq_pos : 1 ≤ q := maxSep_pos hQ hpos
  have hl_lt : l < q := lt_of_le_of_ne hlq fun heq ↦ hlQ (heq ▸ hq_mem)
  set r := q - l
  have had_eq : allowedDiffs Q = {l} := by
    ext x; rw [← mem_allowedDiffList, hl, List.mem_singleton, Finset.mem_singleton]
  by_cases hlr : l ≤ r
  · left
    have hQ_eq : Q = Q_twoTooth l r q := by
      rw [Q_eq_Icc_sdiff_allowedDiffs hpos, had_eq]; ext x
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton, mem_Q_twoTooth]; omega
    have hA : (allowedDiffs Q).Nonempty := ⟨l, hl_mem⟩
    have hmax_mem : (allowedDiffs Q).max' hA ∈ ({l} : Finset ℕ) :=
      had_eq ▸ Finset.max'_mem (allowedDiffs Q) hA
    have hmax' : (allowedDiffs Q).max' hA = q - r := by
      rw [Finset.mem_singleton.mp hmax_mem]; omega
    exact ⟨⟨l, r, q, hq_pos, hl1, by omega, by omega, hQ_eq⟩,
      isFiniteMetatileTwoRGeQ_iff.mpr ⟨hQ, hpos, r, hA, hmax', by omega⟩⟩
  · right
    refine isWellBased_iff.mpr ⟨hQ, hpos, fun x hx y hy hxy ↦ ?_⟩
    rw [had_eq, Finset.mem_singleton] at hx hy; subst hx; subst hy
    have hle := le_maxSep_of_mem hxy; omega

private lemma isWellBased_of_allowedDiffs_pair_gt {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) {p₁ p₂ : ℕ} (had : allowedDiffs Q = {p₁, p₂})
    (hsum : maxSep Q < 2 * p₁) (hle : p₁ ≤ p₂) : IsWellBased Q := by
  refine isWellBased_iff.mpr ⟨hQ, hpos, fun x hx y hy hxy ↦ ?_⟩
  rw [had, Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hle_max := le_maxSep_of_mem hxy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

private lemma isOneArcFamily_of_card_two {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x)
    (hlen : (allowedDiffList Q).length = 2) {l p₂ : ℕ}
    (hp0 : (allowedDiffList Q)[0]'(by omega) = l)
    (hp1 : (allowedDiffList Q)[1]'(by omega) = p₂)
    (hshift : ∀ d ∈ Finset.Icc 1 (maxSep Q), d ∈ Q ∨ l + d ∈ Q)
    (hcond : maxSep Q = 2 * (maxSep Q - p₂) + 1 ∨
      (2 * (maxSep Q - p₂) + 1 < maxSep Q ∧ 1 ≤ l ∧ l ≤ maxSep Q - p₂)) :
    IsOneArcFamily Q := by
  have hne : allowedDiffList Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hr : (combOfSet Q hQ hpos).lastTooth = maxSep Q - p₂ := by
    rw [lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList hQ hpos hne,
      List.getLast_eq_getElem hne]
    simp only [hlen, Nat.add_one_sub_one, hp1]
  refine (isOneArcFamily_iff_shift hQ hpos).mpr ⟨by omega, fun i d hd ↦ ?_, ?_⟩
  · have hi0 : i.1 = 0 := by have := i.2; omega
    simpa [hi0, hp0] using hshift d hd
  · simpa [hlen, hp0, hr] using hcond

/-- Case `a = 2` (`Comb_01.tex:869–895`): every nonempty positive `Q` with `#(allowedDiffs Q) = 2`
is covered by `IsTwoToothFamily`, `IsFiniteMetatileTwoRGeQ` (`2r ≥ q`), `IsWellBased`,
`IsOneArcFamily` (specifically Classes `(i)`, `(ii)`, or `(iii)`), `IsFourLSubOneFamily`, or
`IsP2Family`. -/
theorem covered_of_allowedDiffs_card_eq_two {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : #(allowedDiffs Q) = 2) :
    IsTwoToothFamily Q ∨ IsFiniteMetatileTwoRGeQ Q ∨ IsWellBased Q ∨
      IsOneArcFamily Q ∨ IsFourLSubOneFamily Q ∨ IsP2Family Q := by
  have hlen : (allowedDiffList Q).length = 2 := by rw [length_allowedDiffList, ha]
  have hne : allowedDiffList Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  let l := (allowedDiffList Q)[0]'(by omega)
  let p₂ := (allowedDiffList Q)[1]'(by omega)
  set q := maxSep Q
  have hl_mem := allowedDiff_mem_of_idx (Q := Q) (i := 0) (by omega)
  have hp₂_mem := allowedDiff_mem_of_idx (Q := Q) (i := 1) (by omega)
  have hlp₂ : l < p₂ := allowedDiffList_strictMono (by omega) (by omega) Nat.zero_lt_one
  have hp₂_lt : p₂ < q := lt_of_le_of_ne hp₂_mem.2.1 fun heq ↦
    hp₂_mem.2.2 (show p₂ ∈ Q from heq ▸ maxSep_mem hQ)
  set r := q - p₂
  have hl1 : 1 ≤ l := hl_mem.1
  have hr1 : 1 ≤ r := by omega
  have hlist : allowedDiffList Q = [l, p₂] := by
    match h : allowedDiffList Q, hlen with
    | [a, b], _ => simp [l, p₂, h]
  have hp_head : (allowedDiffList Q).head hne = l := by simp [List.head_eq_getElem, l]
  have hp_last : (allowedDiffList Q).getLast hne = p₂ := by
    simp [List.getLast_eq_getElem, hlen, p₂]
  have had : allowedDiffs Q = {l, p₂} := by
    ext x; rw [← mem_allowedDiffList, hlist, List.mem_cons, List.mem_singleton,
      Finset.mem_insert, Finset.mem_singleton]
  have hmemQ : ∀ x, x ∈ Q ↔ 1 ≤ x ∧ x ≤ q ∧ x ≠ l ∧ x ≠ p₂ := fun x ↦ by
    rw [Q_eq_Icc_sdiff_allowedDiffs hpos, had, Finset.mem_sdiff, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton]; omega
  have hQ_sdiff : Q = Finset.Icc 1 q \ {l, p₂} := by
    ext x; rw [hmemQ, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]; omega
  by_cases hgap : p₂ = l + 1
  · -- `(l, 2, r)`-comb: `q = l + r + 1`
    have hq_eq : q = l + r + 1 := by omega
    by_cases hlr : l < r
    · refine .inl ⟨l, r, q, by omega, hl1, by omega, by omega, ?_⟩
      rw [hQ_sdiff]; ext x
      simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
        mem_Q_twoTooth]; omega
    · by_cases hle : l = r
      · by_cases hl_eq1 : l = 1
        · refine .inr (.inr (.inr (.inr (.inl (isFourLSubOneFamily_iff.mpr
            ⟨hQ, hpos, hne, l, hp_head, by rw [hp_last]; omega, .inl (by omega)⟩)))))
        · refine .inr (.inr (.inr (.inl (isOneArcFamily_of_card_two hQ hpos hlen rfl rfl
            (fun d hd ↦ ?_) (.inl (by omega))))))
          rw [Finset.mem_Icc] at hd; by_cases hdQ : d ∈ Q
          · exact Or.inl hdQ
          · right; rw [hmemQ] at hdQ ⊢; omega
      · by_cases hlr1 : l = r + 1
        · exact .inr (.inr (.inr (.inr (.inr (isP2Family_iff.mpr
            ⟨hQ, hpos, hne, l, r, hp_head, by rw [hp_last]; omega, by omega, .inl (by omega)⟩)))))
        · exact .inr (.inr (.inl
            (isWellBased_of_allowedDiffs_pair_gt hQ hpos had (by omega) hlp₂.le)))
  · -- `(l, 1, m, 1, r)`-comb with `m = p₂ - l - 1 ≥ 1`: `q = l + m + r + 1`
    set m := p₂ - l - 1
    have hm1 : 1 ≤ m := by omega
    have hq_eq : q = l + m + r + 1 := by omega
    by_cases h2r : q ≤ 2 * r
    · have hA : (allowedDiffs Q).Nonempty := ⟨p₂, had ▸ by simp⟩
      have hmax' : (allowedDiffs Q).max' hA = q - r := by
        rw [max'_allowedDiffs_eq hne hA, hp_last]; omega
      exact .inr (.inl (isFiniteMetatileTwoRGeQ_iff.mpr ⟨hQ, hpos, r, hA, hmax', h2r⟩))
    · by_cases hml : l = m + 1
      · by_cases hrl : r < l
        · refine .inr (.inr (.inl (isWellBased_iff.mpr ⟨hQ, hpos, fun x hx y hy hxy ↦ ?_⟩)))
          rw [had, Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hle_max := le_maxSep_of_mem hxy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hp₂_mem.2.2 (by rwa [show l + l = p₂ by omega] at hxy)
          · omega
          · omega
          · omega
        · refine .inr (.inr (.inr (.inr (.inl (isFourLSubOneFamily_iff.mpr
            ⟨hQ, hpos, hne, l, hp_head, by rw [hp_last]; omega, ?_⟩)))))
          by_cases hq4 : q = 4 * l - 1
          · exact .inl hq4
          · exact .inr ⟨by omega, by omega, by
              change (allowedDiffList Q)[(allowedDiffList Q).length - 2] ≤ q - 2 * l
              have hidx0 : (allowedDiffList Q).length - 2 = 0 := by omega
              simp only [hidx0, l]; omega⟩
      · by_cases hl_eq1 : l = 1
        · refine .inr (.inr (.inr (.inl (isOneArcFamily_of_card_two hQ hpos hlen rfl rfl
            (fun d hd ↦ ?_) ?_))))
          · rw [Finset.mem_Icc] at hd; by_cases hdQ : d ∈ Q
            · exact Or.inl hdQ
            · right; rw [hmemQ] at hdQ ⊢; omega
          · by_cases hq2r1 : q = 2 * r + 1
            · exact .inl (by omega)
            · exact .inr ⟨by omega, hl1, by omega⟩
        · by_cases hlr : l ≤ r
          · refine .inr (.inr (.inr (.inl (isOneArcFamily_of_card_two hQ hpos hlen rfl rfl
              (fun d hd ↦ ?_) ?_))))
            · rw [Finset.mem_Icc] at hd; by_cases hdQ : d ∈ Q
              · exact Or.inl hdQ
              · right; rw [hmemQ] at hdQ ⊢; omega
            · by_cases hq2r1 : q = 2 * r + 1
              · exact .inl (by omega)
              · exact .inr ⟨by omega, hl1, by omega⟩
          · by_cases hlmr : l ≤ m + r + 1
            · exact .inr (.inr (.inr (.inr (.inr (isP2Family_iff.mpr
                ⟨hQ, hpos, hne, l, r, hp_head, by rw [hp_last]; omega, by omega,
                  .inr ⟨hlen, by omega, by omega⟩⟩)))))
            · exact .inr (.inr (.inl
                (isWellBased_of_allowedDiffs_pair_gt hQ hpos had (by omega) hlp₂.le)))

/-- End-of-Section-4 exhaustive coverage (`Comb_01.tex:862–895`): every nonempty set `Q` of
positive integers with `#(allowedDiffs Q) ≤ 2` is covered by Theorem 4.2 (`IsTwoToothFamily`),
the finite-metatile `2r ≥ q` remark (`IsFiniteMetatileTwoRGeQ`), Theorem 4.4 (`IsWellBased`),
Theorem 4.7 (`IsOneArcFamily`), Theorem 4.8 (`IsFourLSubOneFamily`), or Theorem 4.9
(`IsP2Family`). -/
theorem all_allowedDiffs_card_le_two_covered {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (ha : #(allowedDiffs Q) ≤ 2) :
    IsTwoToothFamily Q ∨ IsFiniteMetatileTwoRGeQ Q ∨ IsWellBased Q ∨
      IsOneArcFamily Q ∨ IsFourLSubOneFamily Q ∨ IsP2Family Q := by
  rcases (by omega : #(allowedDiffs Q) = 0 ∨ #(allowedDiffs Q) = 1 ∨ #(allowedDiffs Q) = 2) with
    h0 | h1 | h2
  · exact .inr (.inr (.inl (isWellBased_of_allowedDiffs_empty hQ hpos (Finset.card_eq_zero.mp h0))))
  · rcases covered_of_allowedDiffs_card_eq_one hQ hpos h1 with ⟨h2t, _⟩ | hwb
    · exact .inl h2t
    · exact .inr (.inr (.inl hwb))
  · exact covered_of_allowedDiffs_card_eq_two hQ hpos h2

end SmallDiffCoverage

end Papers.arxiv_2210_08167
