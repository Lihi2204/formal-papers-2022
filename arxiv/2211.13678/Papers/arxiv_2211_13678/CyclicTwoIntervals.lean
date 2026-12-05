module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13678.Preliminaries

/-!
# Cyclic Intervals and Two-Interval Three-Fold Sumset Bounds in $\mathbb{Z}_k$

This module develops cyclic intervals in $\mathbb{Z}_k$, decomposes subsets $S \subseteq
\mathbb{Z}_k$ according to the boundary count $|S \setminus (1 + S)| \le 2$, and proves that for
every modulus $k = 6m + 1 \ge 7$ and disjoint cyclic intervals $I_1, I_2 \subseteq \mathbb{Z}_k$
with $|I_1| + |I_2| = (k - 1) / 3$, the three-fold sumset $3(I_1 \cup I_2)$ never has cardinality
$k - 2$. These results formalize the cyclic two-interval analysis in Claim 3 of Section 4 of
Béla Bajnok and Péter Pál Pach, *On sumsets of nonbases of maximum size* (`arXiv:2211.13678`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_13678.zmodInterval`: cyclic interval $\{a, a + 1, \dots, a + r - 1\}$ in
  `ZMod k`, with `zmodInterval_def`, `mem_zmodInterval_iff`, `card_zmodInterval`,
  `zmodInterval_add_zmodInterval`, and `three_nsmul_zmodInterval`.
- `Papers.arxiv_2211_13678.eq_empty_or_univ_of_card_sdiff_one_vadd_eq_zero`,
  `Papers.arxiv_2211_13678.exists_zmodInterval_of_card_sdiff_one_vadd_eq_one`,
  `Papers.arxiv_2211_13678.exists_two_zmodIntervals_of_card_sdiff_one_vadd_eq_two`:
  classification of `S : Finset (ZMod k)` with `#(S \ ((1 : ZMod k) +ᵥ S)) ∈ {0, 1, 2}`.
- `Papers.arxiv_2211_13678.card_three_nsmul_two_intervals_ne_sub_two`: for `k = 6 * m + 1`
  (`1 ≤ m`) and separated intervals of total length `2 * m`, `#(3 • (I₁ ∪ I₂)) ≠ k - 2`.
- `Papers.arxiv_2211_13678.card_three_nsmul_ne_sub_two_of_sdiff_vadd_le_two`,
  `Papers.arxiv_2211_13678.card_three_nsmul_ne_sub_two_of_mod_six_eq_one`: combined corollaries
  for subsets `S ⊆ ZMod k` with `#(S \ (1 +ᵥ S)) ≤ 2`.

## Source correspondence

- Section 4 (`arXiv:2211.13678`, lines 569–616): cyclic interval decomposition and Case (3) of
  Claim 3 in the proof of Theorem 4.4.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

/-! ### 1. Cyclic Intervals in `ZMod k` and Sumset Formulas -/

section ZModIntervals

/-- The cyclic interval `{a, a + 1, ..., a + r - 1}` in `ZMod k`, defined as the image of
`Finset.range r` under `j ↦ ((a + j : ℕ) : ZMod k)`. -/
def zmodInterval (k a r : ℕ) : Finset (ZMod k) :=
  (Finset.range r).image (fun j : ℕ ↦ ((a + j : ℕ) : ZMod k))

/-- Definitional unfolding of `zmodInterval`. -/
theorem zmodInterval_def (k a r : ℕ) :
    zmodInterval k a r = (Finset.range r).image (fun j : ℕ ↦ ((a + j : ℕ) : ZMod k)) := by
  rw [zmodInterval]

@[simp]
theorem mem_zmodInterval_iff {k a r : ℕ} {x : ZMod k} :
    x ∈ zmodInterval k a r ↔ ∃ j < r, ((a + j : ℕ) : ZMod k) = x := by
  rw [zmodInterval, Finset.mem_image]
  simp only [Finset.mem_range]

@[simp]
theorem zmodInterval_zero_right (k a : ℕ) : zmodInterval k a 0 = ∅ := by
  rw [zmodInterval, Finset.range_zero, Finset.image_empty]

/-- For `1 ≤ k` and `r ≤ k`, `zmodInterval k a r` has cardinality `r`. -/
theorem card_zmodInterval_of_le {k a r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) :
    #(zmodInterval k a r) = r := by
  have : NeZero k := ⟨by omega⟩
  rw [zmodInterval, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  have hj₁_lt : j₁ < k := (Finset.mem_range.mp hj₁).trans_le hr
  have hj₂_lt : j₂ < k := (Finset.mem_range.mp hj₂).trans_le hr
  dsimp only at heq
  rw [Nat.cast_add, Nat.cast_add] at heq
  have hval := congrArg ZMod.val (add_left_cancel heq)
  rwa [ZMod.val_cast_of_lt hj₁_lt, ZMod.val_cast_of_lt hj₂_lt] at hval

/-- For `1 ≤ k`, `#(zmodInterval k a r) = min k r`. -/
theorem card_zmodInterval {k : ℕ} (hk : 1 ≤ k) (a r : ℕ) :
    #(zmodInterval k a r) = min k r := by
  rcases le_or_gt r k with hr | hgt
  · rw [Nat.min_eq_right hr, card_zmodInterval_of_le hk hr]
  · have : NeZero k := ⟨by omega⟩
    rw [Nat.min_eq_left hgt.le]
    have hsub : zmodInterval k a k ⊆ zmodInterval k a r := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := mem_zmodInterval_iff.mp hx
      exact mem_zmodInterval_iff.mpr ⟨j, hj.trans hgt, rfl⟩
    have hle1 : k ≤ #(zmodInterval k a r) := by
      calc k = #(zmodInterval k a k) := (card_zmodInterval_of_le hk le_rfl).symm
        _ ≤ #(zmodInterval k a r) := Finset.card_le_card hsub
    have hle2 : #(zmodInterval k a r) ≤ k :=
      (Finset.card_le_univ _).trans (by rw [ZMod.card])
    omega

/-- Pointwise sum of two nonempty cyclic intervals in `ZMod k`. -/
theorem zmodInterval_add_zmodInterval (k a₁ r₁ a₂ r₂ : ℕ) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    zmodInterval k a₁ r₁ + zmodInterval k a₂ r₂ =
      zmodInterval k (a₁ + a₂) (r₁ + r₂ - 1) := by
  ext x
  simp only [Finset.mem_add, mem_zmodInterval_iff]
  constructor
  · rintro ⟨_, ⟨j₁, hj₁, rfl⟩, _, ⟨j₂, hj₂, rfl⟩, rfl⟩
    exact ⟨j₁ + j₂, by omega, by push_cast; ring⟩
  · rintro ⟨j, hj, rfl⟩
    let j₁ := min j (r₁ - 1)
    let j₂ := j - j₁
    refine ⟨((a₁ + j₁ : ℕ) : ZMod k), ⟨j₁, by omega, rfl⟩,
      ((a₂ + j₂ : ℕ) : ZMod k), ⟨j₂, by omega, rfl⟩, ?_⟩
    rw [← Nat.cast_add]; congr 1; omega

/-- Cardinality of the sumset of two nonempty cyclic intervals in `ZMod k` (`1 ≤ k`). -/
theorem card_zmodInterval_add_zmodInterval {k : ℕ} (hk : 1 ≤ k) (a₁ : ℕ) {r₁ : ℕ} (hr₁ : 1 ≤ r₁)
    (a₂ : ℕ) {r₂ : ℕ} (hr₂ : 1 ≤ r₂) :
    #(zmodInterval k a₁ r₁ + zmodInterval k a₂ r₂) = min k (r₁ + r₂ - 1) := by
  rw [zmodInterval_add_zmodInterval k a₁ r₁ a₂ r₂ hr₁ hr₂, card_zmodInterval hk]

/-- Three-fold sumset of a nonempty cyclic interval in `ZMod k`. -/
theorem three_nsmul_zmodInterval (k a r : ℕ) (hr : 1 ≤ r) :
    3 • zmodInterval k a r = zmodInterval k (3 * a) (3 * r - 2) := by
  have h3 : (3 : ℕ) • zmodInterval k a r =
      (zmodInterval k a r + zmodInterval k a r) + zmodInterval k a r := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
  rw [h3, zmodInterval_add_zmodInterval k a r a r hr hr,
    zmodInterval_add_zmodInterval k (a + a) (r + r - 1) a r (by omega) hr]
  congr 1 <;> omega

/-- Cardinality of the three-fold sumset of a nonempty cyclic interval in `ZMod k` (`1 ≤ k`). -/
theorem card_three_nsmul_zmodInterval {k : ℕ} (hk : 1 ≤ k) (a : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    #(3 • zmodInterval k a r) = min k (3 * r - 2) := by
  rw [three_nsmul_zmodInterval k a r hr, card_zmodInterval hk]

private lemma vadd_zmodInterval {k : ℕ} (g : ZMod k) (a b r : ℕ)
    (hg : g + (a : ZMod k) = (b : ZMod k)) :
    g +ᵥ zmodInterval k a r = zmodInterval k b r := by
  ext x
  simp only [Finset.mem_vadd_finset, mem_zmodInterval_iff]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨j, hj, ?_⟩
    change ((b + j : ℕ) : ZMod k) = g + ((a + j : ℕ) : ZMod k)
    rw [Nat.cast_add, Nat.cast_add, ← add_assoc, hg]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨((a + j : ℕ) : ZMod k), ⟨j, hj, rfl⟩, ?_⟩
    change g + ((a + j : ℕ) : ZMod k) = ((b + j : ℕ) : ZMod k)
    rw [Nat.cast_add, Nat.cast_add, ← add_assoc, hg]

private lemma vadd_neg_zmodInterval {k : ℕ} (c : ZMod k) (a b : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (hc : (b : ZMod k) + ((a + (r - 1) : ℕ) : ZMod k) = c) :
    c +ᵥ (zmodInterval k a r).map (AddEquiv.neg (ZMod k)).toEmbedding = zmodInterval k b r := by
  ext x
  simp only [Finset.mem_vadd_finset, Finset.mem_map, mem_zmodInterval_iff, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
    refine ⟨r - 1 - j, by omega, ?_⟩
    change ((b + (r - 1 - j) : ℕ) : ZMod k) = c + -((a + j : ℕ) : ZMod k)
    refine eq_add_neg_of_add_eq ?_
    calc ((b + (r - 1 - j) : ℕ) : ZMod k) + ((a + j : ℕ) : ZMod k)
        = (((b + (r - 1 - j)) + (a + j) : ℕ) : ZMod k) := (Nat.cast_add _ _).symm
      _ = ((b + (a + (r - 1)) : ℕ) : ZMod k) := by congr 1; omega
      _ = c := by rw [Nat.cast_add, hc]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨-((a + (r - 1 - i) : ℕ) : ZMod k), ⟨_, ⟨r - 1 - i, by omega, rfl⟩, rfl⟩, ?_⟩
    change c + -((a + (r - 1 - i) : ℕ) : ZMod k) = ((b + i : ℕ) : ZMod k)
    refine (eq_add_neg_of_add_eq ?_).symm
    calc ((b + i : ℕ) : ZMod k) + ((a + (r - 1 - i) : ℕ) : ZMod k)
        = (((b + i) + (a + (r - 1 - i)) : ℕ) : ZMod k) := (Nat.cast_add _ _).symm
      _ = ((b + (a + (r - 1)) : ℕ) : ZMod k) := by congr 1; omega
      _ = c := by rw [Nat.cast_add, hc]

end ZModIntervals

/-! ### 2. Decomposition of `S : Finset (ZMod k)` by `#(S \ ((1 : ZMod k) +ᵥ S))` -/

section ShiftBoundaryDecomposition

private lemma mem_sdiff_one_vadd_iff {k : ℕ} {S : Finset (ZMod k)} {x : ZMod k} :
    x ∈ S \ ((1 : ZMod k) +ᵥ S) ↔ x ∈ S ∧ x - 1 ∉ S := by
  rw [Finset.mem_sdiff, Finset.mem_vadd_finset]
  refine and_congr_right fun _ ↦ not_congr ?_
  refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun hx ↦ ⟨x - 1, hx, add_sub_cancel 1 x⟩⟩
  change (1 : ZMod k) + y = x at h
  rwa [← h, add_sub_cancel_left]

private lemma eq_empty_or_eq_univ_of_pred_closed {k : ℕ} [NeZero k] (T : Finset (ZMod k))
    (hclosed : ∀ y ∈ T, y - 1 ∈ T) :
    T = ∅ ∨ T = Finset.univ := by
  by_cases hne : T.Nonempty
  · right
    obtain ⟨y₀, hy₀⟩ := hne
    have hiter : ∀ n : ℕ, y₀ - (n : ZMod k) ∈ T := by
      intro n
      induction n with
      | zero => simpa using hy₀
      | succ n ih =>
        have hstep : y₀ - ((n + 1 : ℕ) : ZMod k) = (y₀ - (n : ZMod k)) - 1 := by
          push_cast; ring
        rw [hstep]
        exact hclosed _ ih
    ext z
    simp only [Finset.mem_univ, iff_true]
    have hz := hiter (y₀ - z).val
    rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at hz
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)

private lemma extract_maximal_run {k : ℕ} [NeZero k] {S : Finset (ZMod k)}
    (hne_univ : S ≠ Finset.univ) {x₀ : ZMod k} (hx₀ : x₀ ∈ S) :
    ∃ r : ℕ, 1 ≤ r ∧ r < k ∧ x₀ + (r : ZMod k) ∉ S ∧
      zmodInterval k x₀.val r ⊆ S ∧
      (∀ z ∈ zmodInterval k x₀.val r, z - 1 ∉ S → z = x₀) ∧
      (∀ y ∈ S, y - 1 ∈ zmodInterval k x₀.val r → y ∈ zmodInterval k x₀.val r) := by
  classical
  have hex_out : ∃ m : ℕ, 1 ≤ m ∧ m < k ∧ x₀ + (m : ZMod k) ∉ S := by
    have hnot_all : ¬ ∀ w : ZMod k, w ∈ S := fun hall ↦
      hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    push Not at hnot_all
    obtain ⟨w, hw⟩ := hnot_all
    let m := (w - x₀).val
    have hm_lt : m < k := ZMod.val_lt _
    have hsum : x₀ + (m : ZMod k) = w := by
      dsimp [m]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, Nat.cast_zero, add_zero] at hsum
      exact hw (hsum ▸ hx₀)
    exact ⟨m, hm_pos, hm_lt, hsum ▸ hw⟩
  let r := Nat.find hex_out
  obtain ⟨hr1, hr_lt, hr_out⟩ := Nat.find_spec hex_out
  have hin_S : ∀ j < r, x₀ + (j : ZMod k) ∈ S := by
    intro j hj
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
    · simpa using hx₀
    · by_contra hj_out
      exact Nat.find_min hex_out hj ⟨hj_pos, hj.trans hr_lt, hj_out⟩
  have hcast_x₀ : ∀ j : ℕ, ((x₀.val + j : ℕ) : ZMod k) = x₀ + (j : ZMod k) := fun j ↦ by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  refine ⟨r, hr1, hr_lt, hr_out, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_zmodInterval_iff.mp hz
    rw [hcast_x₀]; exact hin_S j hj
  · intro z hz hz_pred
    obtain ⟨j, hj, rfl⟩ := mem_zmodInterval_iff.mp hz
    rw [hcast_x₀] at hz_pred ⊢
    rcases j with _ | t
    · simp
    · exfalso
      have hpred_eq : x₀ + ((t + 1 : ℕ) : ZMod k) - 1 = x₀ + (t : ZMod k) := by push_cast; ring
      rw [hpred_eq] at hz_pred
      exact hz_pred (hin_S t (by omega))
  · intro y hy hy_pred
    obtain ⟨j, hj, hj_eq⟩ := mem_zmodInterval_iff.mp hy_pred
    rw [hcast_x₀] at hj_eq
    have hy_eq : y = x₀ + ((j + 1 : ℕ) : ZMod k) := by
      calc y = (y - 1) + 1 := (sub_add_cancel y 1).symm
        _ = (x₀ + (j : ZMod k)) + 1 := by rw [← hj_eq]
        _ = x₀ + ((j + 1 : ℕ) : ZMod k) := by push_cast; ring
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj_lt | hj_r
    · exact mem_zmodInterval_iff.mpr ⟨j + 1, hj_lt, by rw [hcast_x₀, ← hy_eq]⟩
    · change j + 1 = r at hj_r
      rw [hj_r] at hy_eq
      exact absurd (hy_eq ▸ hy) hr_out

/-- If `#(S \ ((1 : ZMod k) +ᵥ S)) = 0` (`[NeZero k]`), then `S = ∅` or `S = Finset.univ`. -/
theorem eq_empty_or_univ_of_card_sdiff_one_vadd_eq_zero {k : ℕ} [NeZero k]
    {S : Finset (ZMod k)} (h0 : #(S \ ((1 : ZMod k) +ᵥ S)) = 0) :
    S = ∅ ∨ S = Finset.univ := by
  have hemp : S \ ((1 : ZMod k) +ᵥ S) = ∅ := Finset.card_eq_zero.mp h0
  refine eq_empty_or_eq_univ_of_pred_closed S fun y hy ↦ ?_
  by_contra hy_not
  have hmem : y ∈ S \ ((1 : ZMod k) +ᵥ S) := mem_sdiff_one_vadd_iff.mpr ⟨hy, hy_not⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty y hmem

/-- If `#(S \ ((1 : ZMod k) +ᵥ S)) = 1` (`2 ≤ k`), then `S` is a single cyclic interval
`zmodInterval k a #S`. -/
theorem exists_zmodInterval_of_card_sdiff_one_vadd_eq_one {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (ZMod k)} (h1 : #(S \ ((1 : ZMod k) +ᵥ S)) = 1) :
    ∃ a : ℕ, S = zmodInterval k a #S := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp h1
  have hx₀_mem : x₀ ∈ S \ ((1 : ZMod k) +ᵥ S) := hx₀_eq ▸ Finset.mem_singleton_self x₀
  obtain ⟨hx₀_S, hx₀_pred⟩ := mem_sdiff_one_vadd_iff.mp hx₀_mem
  have hne_univ : S ≠ Finset.univ := fun huniv ↦ hx₀_pred (by simp [huniv])
  obtain ⟨r, hr1, hr_lt, _, hI_sub, _, hI_step⟩ := extract_maximal_run hne_univ hx₀_S
  let I := zmodInterval k x₀.val r
  have hx₀_in_I : x₀ ∈ I := mem_zmodInterval_iff.mpr ⟨0, hr1, by simp⟩
  have hdiff_closed : ∀ y ∈ S \ I, y - 1 ∈ S \ I := by
    intro y hy
    obtain ⟨hyS, hy_notI⟩ := Finset.mem_sdiff.mp hy
    have hy_ne : y ≠ x₀ := fun h ↦ hy_notI (h ▸ hx₀_in_I)
    have hy_pred_S : y - 1 ∈ S := by
      by_contra hnot
      have hm : y ∈ S \ ((1 : ZMod k) +ᵥ S) := mem_sdiff_one_vadd_iff.mpr ⟨hyS, hnot⟩
      rw [hx₀_eq, Finset.mem_singleton] at hm
      exact hy_ne hm
    exact Finset.mem_sdiff.mpr ⟨hy_pred_S, fun hpredI ↦ hy_notI (hI_step y hyS hpredI)⟩
  rcases eq_empty_or_eq_univ_of_pred_closed (S \ I) hdiff_closed with hemp | huniv
  · have hSI : S = I := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hI_sub
    have hcard : #S = r := by rw [hSI, card_zmodInterval_of_le (by omega) hr_lt.le]
    exact ⟨x₀.val, by rw [hcard]; exact hSI⟩
  · exfalso
    exact (Finset.mem_sdiff.mp (huniv ▸ Finset.mem_univ x₀)).2 hx₀_in_I

/-- If `#(S \ ((1 : ZMod k) +ᵥ S)) = 2` (`2 ≤ k`), then some translate of `S` is a union of two
nonempty cyclic intervals `zmodInterval k 0 r₁ ∪ zmodInterval k s r₂` separated by nonempty gaps
(`r₁ + 1 ≤ s` and `s + r₂ + 1 ≤ k`) with `r₁ + r₂ = #S`. -/
theorem exists_two_zmodIntervals_of_card_sdiff_one_vadd_eq_two {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (ZMod k)} (h2 : #(S \ ((1 : ZMod k) +ᵥ S)) = 2) :
    ∃ (g : ZMod k) (r₁ r₂ s : ℕ),
      1 ≤ r₁ ∧ 1 ≤ r₂ ∧ r₁ + r₂ = #S ∧ r₁ + 1 ≤ s ∧ s + r₂ + 1 ≤ k ∧
        g +ᵥ S = zmodInterval k 0 r₁ ∪ zmodInterval k s r₂ := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨x₁, x₂, hx₁₂, hpair⟩ := Finset.card_eq_two.mp h2
  have hx₁_mem : x₁ ∈ S \ ((1 : ZMod k) +ᵥ S) := by rw [hpair]; simp
  have hx₂_mem : x₂ ∈ S \ ((1 : ZMod k) +ᵥ S) := by rw [hpair]; simp
  obtain ⟨hx₁_S, hx₁_pred⟩ := mem_sdiff_one_vadd_iff.mp hx₁_mem
  obtain ⟨hx₂_S, hx₂_pred⟩ := mem_sdiff_one_vadd_iff.mp hx₂_mem
  have hne_univ : S ≠ Finset.univ := fun huniv ↦ hx₁_pred (by simp [huniv])
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_out, hI₁_sub, _, hI₁_step⟩ :=
    extract_maximal_run hne_univ hx₁_S
  obtain ⟨r₂, hr₂_pos, hr₂_lt, hr₂_out, hI₂_sub, hI₂_head, hI₂_step⟩ :=
    extract_maximal_run hne_univ hx₂_S
  let I₁ := zmodInterval k x₁.val r₁
  let I₂ := zmodInterval k x₂.val r₂
  have hx₁_in_I₁ : x₁ ∈ I₁ := mem_zmodInterval_iff.mpr ⟨0, hr₁_pos, by simp⟩
  have hx₂_in_I₂ : x₂ ∈ I₂ := mem_zmodInterval_iff.mpr ⟨0, hr₂_pos, by simp⟩
  have hdisj : Disjoint I₁ I₂ := by
    have hno : ∀ j₁ < r₁, x₁ + (j₁ : ZMod k) ∉ I₂ := by
      intro j₁
      induction j₁ with
      | zero =>
        intro _ h0
        simp only [Nat.cast_zero, add_zero] at h0
        exact hx₁₂ (hI₂_head x₁ h0 hx₁_pred)
      | succ t ih =>
        intro ht_lt hz_in
        have ht_in_I₁ : x₁ + (t : ZMod k) ∈ I₁ :=
          mem_zmodInterval_iff.mpr ⟨t, by omega, by rw [Nat.cast_add, ZMod.natCast_zmod_val]⟩
        have hz_pred_S : (x₁ + ((t + 1 : ℕ) : ZMod k)) - 1 ∈ S := by
          have heq : (x₁ + ((t + 1 : ℕ) : ZMod k)) - 1 = x₁ + (t : ZMod k) := by push_cast; ring
          rw [heq]; exact hI₁_sub ht_in_I₁
        obtain ⟨j₂, hj₂, hj₂_eq⟩ := mem_zmodInterval_iff.mp hz_in
        rw [Nat.cast_add, ZMod.natCast_zmod_val] at hj₂_eq
        rcases j₂ with _ | u
        · simp only [Nat.cast_zero, add_zero] at hj₂_eq
          exact hx₂_pred (hj₂_eq ▸ hz_pred_S)
        · refine ih (by omega) (mem_zmodInterval_iff.mpr ⟨u, by omega, ?_⟩)
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
          calc x₂ + (u : ZMod k) = x₂ + ((u + 1 : ℕ) : ZMod k) - 1 := by push_cast; ring
            _ = x₁ + ((t + 1 : ℕ) : ZMod k) - 1 := by rw [hj₂_eq]
            _ = x₁ + (t : ZMod k) := by push_cast; ring
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨j₁, hj₁, rfl⟩ := mem_zmodInterval_iff.mp hz₁
    rw [Nat.cast_add, ZMod.natCast_zmod_val] at hz₂
    exact hno j₁ hj₁ hz₂
  have hdiff_closed : ∀ y ∈ S \ (I₁ ∪ I₂), y - 1 ∈ S \ (I₁ ∪ I₂) := by
    intro y hy
    obtain ⟨hyS, hy_notU⟩ := Finset.mem_sdiff.mp hy
    have hy_not₁ : y ∉ I₁ := fun h ↦ hy_notU (Finset.mem_union_left _ h)
    have hy_not₂ : y ∉ I₂ := fun h ↦ hy_notU (Finset.mem_union_right _ h)
    have hy_pred_S : y - 1 ∈ S := by
      by_contra hnot
      have hm : y ∈ S \ ((1 : ZMod k) +ᵥ S) := mem_sdiff_one_vadd_iff.mpr ⟨hyS, hnot⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hy_not₁ hx₁_in_I₁
      · exact hy_not₂ hx₂_in_I₂
    refine Finset.mem_sdiff.mpr ⟨hy_pred_S, fun hU ↦ ?_⟩
    rcases Finset.mem_union.mp hU with h1 | h2
    · exact hy_not₁ (hI₁_step y hyS h1)
    · exact hy_not₂ (hI₂_step y hyS h2)
  have hS_eq : S = I₁ ∪ I₂ := by
    rcases eq_empty_or_eq_univ_of_pred_closed (S \ (I₁ ∪ I₂)) hdiff_closed with hemp | huniv
    · exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        (Finset.union_subset hI₁_sub hI₂_sub)
    · exfalso
      exact (Finset.mem_sdiff.mp (huniv ▸ Finset.mem_univ x₁)).2
        (Finset.mem_union_left _ hx₁_in_I₁)
  have hcard_S : r₁ + r₂ = #S := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj,
      card_zmodInterval_of_le (by omega) hr₁_lt.le, card_zmodInterval_of_le (by omega) hr₂_lt.le]
  let s := (x₂ - x₁).val
  have hs_lt : s < k := ZMod.val_lt _
  have hs_cast : (s : ZMod k) = x₂ - x₁ := ZMod.natCast_zmod_val _
  have hvadd_eq : (-x₁) +ᵥ S = zmodInterval k 0 r₁ ∪ zmodInterval k s r₂ := by
    rw [hS_eq, Finset.vadd_finset_union,
      vadd_zmodInterval (-x₁) x₁.val 0 r₁ (by rw [ZMod.natCast_zmod_val]; simp),
      vadd_zmodInterval (-x₁) x₂.val s r₂ (by rw [ZMod.natCast_zmod_val, hs_cast]; ring)]
  have hs_lo : r₁ + 1 ≤ s := by
    by_contra hle
    rcases lt_or_eq_of_le (show s ≤ r₁ by omega) with hlt | heq
    · have hx₂_in_I₁ : x₂ ∈ I₁ := mem_zmodInterval_iff.mpr
        ⟨s, hlt, by rw [Nat.cast_add, ZMod.natCast_zmod_val, hs_cast, add_sub_cancel]⟩
      exact Finset.disjoint_left.mp hdisj hx₂_in_I₁ hx₂_in_I₂
    · have hx₂_eq : x₁ + (r₁ : ZMod k) = x₂ := by rw [← heq, hs_cast, add_sub_cancel]
      exact hr₁_out (hx₂_eq ▸ hx₂_S)
  have hs_hi : s + r₂ + 1 ≤ k := by
    by_contra hgt
    rcases lt_or_eq_of_le (show k ≤ s + r₂ by omega) with hlt | heq
    · have hx₁_in_I₂ : x₁ ∈ I₂ := by
        refine mem_zmodInterval_iff.mpr ⟨k - s, by omega, ?_⟩
        have h2 : (s : ZMod k) + ((k - s : ℕ) : ZMod k) = 0 := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hs_lt.le, ZMod.natCast_self]
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        calc x₂ + ((k - s : ℕ) : ZMod k)
            = x₁ + ((s : ZMod k) + ((k - s : ℕ) : ZMod k)) := by rw [hs_cast]; ring
          _ = x₁ := by rw [h2, add_zero]
      exact Finset.disjoint_left.mp hdisj hx₁_in_I₁ hx₁_in_I₂
    · have hx₁_eq : x₂ + (r₂ : ZMod k) = x₁ := by
        calc x₂ + (r₂ : ZMod k) = x₁ + ((s : ZMod k) + (r₂ : ZMod k)) := by rw [hs_cast]; ring
          _ = x₁ + ((s + r₂ : ℕ) : ZMod k) := by rw [Nat.cast_add]
          _ = x₁ := by rw [← heq, ZMod.natCast_self, add_zero]
      exact hr₂_out (hx₁_eq ▸ hx₁_S)
  exact ⟨-x₁, r₁, r₂, s, hr₁_pos, hr₂_pos, hcard_S, hs_lo, hs_hi, hvadd_eq⟩

end ShiftBoundaryDecomposition

/-! ### 3. Core Two-Interval Three-Fold Sumset Theorem -/

section TwoIntervalSumset

private lemma card_ne_sub_two_of_at_most_one_missing {k : ℕ} (hk : 2 ≤ k)
    {T : Finset (ZMod k)} (bad : ℕ) (hcov : ∀ z < k, z ≠ bad → (z : ZMod k) ∈ T) :
    #T ≠ k - 2 := by
  have : NeZero k := ⟨by omega⟩
  let R := (Finset.range k).erase bad
  have hR_card : k - 1 ≤ #R := by
    have h := Finset.pred_card_le_card_erase (s := Finset.range k) (a := bad)
    rwa [Finset.card_range] at h
  have hinj : Set.InjOn (fun z : ℕ ↦ (z : ZMod k)) R := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁_lt : z₁ < k := Finset.mem_range.mp (Finset.mem_of_mem_erase hz₁)
    have hz₂_lt : z₂ < k := Finset.mem_range.mp (Finset.mem_of_mem_erase hz₂)
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_cast_of_lt hz₁_lt, ZMod.val_cast_of_lt hz₂_lt] at hv
  have hsub : R.image (fun z : ℕ ↦ (z : ZMod k)) ⊆ T := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact hcov z (Finset.mem_range.mp (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz)
  have hle : k - 1 ≤ #T :=
    hR_card.trans ((Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_card hsub)
  omega

private def mulTwoAddEquiv (m : ℕ) : ZMod (6 * m + 1) ≃+ ZMod (6 * m + 1) where
  toFun x := (2 : ZMod (6 * m + 1)) * x
  invFun y := ((3 * m + 1 : ℕ) : ZMod (6 * m + 1)) * y
  left_inv x := by
    dsimp only
    have h : ((3 * m + 1 : ℕ) : ZMod (6 * m + 1)) * 2 = 1 := by
      calc ((3 * m + 1 : ℕ) : ZMod (6 * m + 1)) * 2
          = (((3 * m + 1) * 2 : ℕ) : ZMod (6 * m + 1)) := by push_cast; rfl
        _ = (((6 * m + 1) + 1 : ℕ) : ZMod (6 * m + 1)) := by congr 1; ring
        _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    rw [← mul_assoc, h, one_mul]
  right_inv y := by
    dsimp only
    have h : (2 : ZMod (6 * m + 1)) * ((3 * m + 1 : ℕ) : ZMod (6 * m + 1)) = 1 := by
      calc (2 : ZMod (6 * m + 1)) * ((3 * m + 1 : ℕ) : ZMod (6 * m + 1))
          = ((2 * (3 * m + 1) : ℕ) : ZMod (6 * m + 1)) := by push_cast; rfl
        _ = (((6 * m + 1) + 1 : ℕ) : ZMod (6 * m + 1)) := by congr 1; ring
        _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    rw [← mul_assoc, h, one_mul]
  map_add' x y := mul_add _ x y

private lemma card_three_nsmul_case_m_one :
    #(3 • (zmodInterval 7 0 1 ∪ zmodInterval 7 2 1)) ≠ 5 := by
  decide

private lemma card_three_nsmul_two_intervals_normalized {m r₁ r₂ s : ℕ} (hm : 1 ≤ m)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₂₁ : r₂ ≤ r₁) (hsum : r₁ + r₂ = 2 * m)
    (hs_lo : r₁ + 1 ≤ s) (hs_mid : s ≤ 2 * m + r₁) :
    #(3 • (zmodInterval (6 * m + 1) 0 r₁ ∪ zmodInterval (6 * m + 1) s r₂)) ≠ 6 * m + 1 - 2 := by
  let k := 6 * m + 1
  let I₁ := zmodInterval k 0 r₁
  let I₂ := zmodInterval k s r₂
  let S := I₁ ∪ I₂
  have hk2 : 2 ≤ k := by omega
  have h3S_eq : (3 : ℕ) • S = (S + S) + S := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]
  have hsub_add3 : ∀ A B C : Finset (ZMod k), A ⊆ S → B ⊆ S → C ⊆ S → (A + B) + C ⊆ 3 • S :=
    fun A B C hA hB hC ↦ h3S_eq ▸ Finset.add_subset_add (Finset.add_subset_add hA hB) hC
  have hJ_any : ∀ n : ℕ,
      (n ≤ 3 * r₁ - 3 ∨ (s ≤ n ∧ n ≤ s + 2 * r₁ + r₂ - 3) ∨
        (2 * s ≤ n ∧ n ≤ 2 * s + r₁ + 2 * r₂ - 3) ∨
        (3 * s ≤ n ∧ n ≤ 3 * s + 3 * r₂ - 3)) → (n : ZMod k) ∈ 3 • S := by
    rintro n (h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩)
    · have hI : (I₁ + I₁) + I₁ = zmodInterval k 0 (3 * r₁ - 2) := by
        rw [← two_nsmul, ← succ_nsmul]
        exact three_nsmul_zmodInterval k 0 r₁ hr₁
      refine hsub_add3 I₁ I₁ I₁ Finset.subset_union_left Finset.subset_union_left
        Finset.subset_union_left ?_
      rw [hI]; exact mem_zmodInterval_iff.mpr ⟨n, by omega, by simp⟩
    · have hI : (I₁ + I₁) + I₂ = zmodInterval k s (2 * r₁ + r₂ - 2) := by
        dsimp [I₁, I₂]
        rw [zmodInterval_add_zmodInterval k 0 r₁ 0 r₁ hr₁ hr₁,
          zmodInterval_add_zmodInterval k 0 (r₁ + r₁ - 1) s r₂ (by omega) hr₂]
        congr 1 <;> omega
      refine hsub_add3 I₁ I₁ I₂ Finset.subset_union_left Finset.subset_union_left
        Finset.subset_union_right ?_
      rw [hI]; exact mem_zmodInterval_iff.mpr ⟨n - s, by omega, by congr 1; omega⟩
    · have hI : (I₁ + I₂) + I₂ = zmodInterval k (2 * s) (r₁ + 2 * r₂ - 2) := by
        dsimp [I₁, I₂]
        rw [zmodInterval_add_zmodInterval k 0 r₁ s r₂ hr₁ hr₂,
          zmodInterval_add_zmodInterval k (0 + s) (r₁ + r₂ - 1) s r₂ (by omega) hr₂]
        congr 1 <;> omega
      refine hsub_add3 I₁ I₂ I₂ Finset.subset_union_left Finset.subset_union_right
        Finset.subset_union_right ?_
      rw [hI]; exact mem_zmodInterval_iff.mpr ⟨n - 2 * s, by omega, by congr 1; omega⟩
    · have hI : (I₂ + I₂) + I₂ = zmodInterval k (3 * s) (3 * r₂ - 2) := by
        rw [← two_nsmul, ← succ_nsmul]
        exact three_nsmul_zmodInterval k s r₂ hr₂
      refine hsub_add3 I₂ I₂ I₂ Finset.subset_union_right Finset.subset_union_right
        Finset.subset_union_right ?_
      rw [hI]; exact mem_zmodInterval_iff.mpr ⟨n - 3 * s, by omega, by congr 1; omega⟩
  by_cases hc1 : s ≤ 2 * m + r₂ - 2
  · exact card_ne_sub_two_of_at_most_one_missing hk2 k fun z hz _ ↦ hJ_any z (by omega)
  · by_cases hc2 : s ≤ 2 * m + r₁ - 2
    · by_cases hc2a : 6 * m - 1 ≤ 2 * s + r₁ + 2 * r₂ - 3
      · exact card_ne_sub_two_of_at_most_one_missing hk2 (6 * m) fun z hz hne ↦
          hJ_any z (by omega)
      · exact card_ne_sub_two_of_at_most_one_missing hk2 (6 * m - 1) fun z hz hne ↦
          hJ_any z (by omega)
    · by_cases hr₁_gt : m + 1 ≤ r₁
      · by_cases hc3a : 6 * m - 1 ≤ s + 2 * r₁ + r₂ - 3
        · exact card_ne_sub_two_of_at_most_one_missing hk2 (6 * m) fun z hz hne ↦
            hJ_any z (by omega)
        · exact card_ne_sub_two_of_at_most_one_missing hk2 (6 * m - 1) fun z hz hne ↦
            hJ_any z (by omega)
      · have hr₁_m : r₁ = m := by omega
        have hr₂_m : r₂ = m := by omega
        rcases (show s = 3 * m - 1 ∨ s = 3 * m by omega) with hs_sub1 | hs_eq
        · rcases eq_or_lt_of_le hm with hm1 | hm2
          · have hm_eq : m = 1 := hm1.symm
            have hr₁_eq : r₁ = 1 := by omega
            have hr₂_eq : r₂ = 1 := by omega
            have hs_eq2 : s = 2 := by omega
            subst hm_eq hr₁_eq hr₂_eq hs_eq2
            exact card_three_nsmul_case_m_one
          · refine card_ne_sub_two_of_at_most_one_missing hk2 (6 * m - 3) fun z hz hne ↦ ?_
            by_cases hwrap_case : z = 3 * m - 2
            · have hwrap : (z : ZMod k) = ((z + k : ℕ) : ZMod k) := by
                rw [Nat.cast_add, ZMod.natCast_self, add_zero]
              rw [hwrap]
              exact hJ_any (z + k) (by omega)
            · exact hJ_any z (by omega)
        · have hmap_eq :
              S.map (mulTwoAddEquiv m).toEmbedding = zmodInterval k (6 * m) (2 * m) := by
            have hS_def : S = zmodInterval k 0 m ∪ zmodInterval k (3 * m) m := by
              dsimp [S, I₁, I₂]; rw [hr₁_m, hr₂_m, hs_eq]
            rw [hS_def]
            ext x
            simp only [Finset.mem_map, Finset.mem_union, mem_zmodInterval_iff, zero_add,
              Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨w, (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩), rfl⟩
              · refine ⟨2 * i + 1, by omega, ?_⟩
                change ((6 * m + (2 * i + 1) : ℕ) : ZMod k) = 2 * (i : ZMod k)
                have hk_eq : 6 * m + (2 * i + 1) = k + 2 * i := by omega
                rw [hk_eq, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_mul, Nat.cast_two]
              · refine ⟨2 * j, by omega, ?_⟩
                change ((6 * m + 2 * j : ℕ) : ZMod k) = 2 * ((3 * m + j : ℕ) : ZMod k)
                have hmul : 6 * m + 2 * j = 2 * (3 * m + j) := by ring
                rw [hmul, Nat.cast_mul, Nat.cast_two]
            · rintro ⟨t, ht, rfl⟩
              rcases Nat.even_or_odd t with ⟨j, rfl⟩ | ⟨i, rfl⟩
              · refine ⟨((3 * m + j : ℕ) : ZMod k), Or.inr ⟨j, by omega, rfl⟩, ?_⟩
                change 2 * ((3 * m + j : ℕ) : ZMod k) = ((6 * m + (j + j) : ℕ) : ZMod k)
                have hmul : 6 * m + (j + j) = 2 * (3 * m + j) := by ring
                rw [hmul, Nat.cast_mul, Nat.cast_two]
              · refine ⟨(i : ZMod k), Or.inl ⟨i, by omega, rfl⟩, ?_⟩
                change 2 * (i : ZMod k) = ((6 * m + (2 * i + 1) : ℕ) : ZMod k)
                have hk_eq : 6 * m + (2 * i + 1) = k + 2 * i := by omega
                rw [hk_eq, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_mul, Nat.cast_two]
          have hcard_eq : #(3 • S) = 6 * m - 2 := by
            have hc := congrArg Finset.card (map_nsmul_addEquiv (mulTwoAddEquiv m) 3 S)
            rw [Finset.card_map, hmap_eq,
              card_three_nsmul_zmodInterval (by omega) (6 * m) (by omega)] at hc
            have hmin : min k (3 * (2 * m) - 2) = 6 * m - 2 := by omega
            exact hc.symm.trans hmin
          change #(3 • S) ≠ 6 * m + 1 - 2
          omega

private lemma card_three_nsmul_two_intervals_r2_le_r1 {m r₁ r₂ s : ℕ} (hm : 1 ≤ m)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hr₂₁ : r₂ ≤ r₁) (hsum : r₁ + r₂ = 2 * m)
    (hs_lo : r₁ + 1 ≤ s) (hs_hi : s + r₂ + 1 ≤ 6 * m + 1) :
    #(3 • (zmodInterval (6 * m + 1) 0 r₁ ∪ zmodInterval (6 * m + 1) s r₂)) ≠ 6 * m + 1 - 2 := by
  by_cases hs_mid : s ≤ 2 * m + r₁
  · exact card_three_nsmul_two_intervals_normalized hm hr₁ hr₂ hr₂₁ hsum hs_lo hs_mid
  · let k := 6 * m + 1
    let s' := k + r₁ - s - r₂
    let c : ZMod k := ((r₁ - 1 : ℕ) : ZMod k)
    let S := zmodInterval k 0 r₁ ∪ zmodInterval k s r₂
    let S' := zmodInterval k 0 r₁ ∪ zmodInterval k s' r₂
    have hrefl : c +ᵥ S.map (AddEquiv.neg (ZMod k)).toEmbedding = S' := by
      change c +ᵥ (zmodInterval k 0 r₁ ∪ zmodInterval k s r₂).map
        (AddEquiv.neg (ZMod k)).toEmbedding = zmodInterval k 0 r₁ ∪ zmodInterval k s' r₂
      rw [Finset.map_union, Finset.vadd_finset_union,
        vadd_neg_zmodInterval c 0 0 hr₁ (by simp [c]),
        vadd_neg_zmodInterval c s s' hr₂ ?_]
      rw [← Nat.cast_add, show s' + (s + (r₂ - 1)) = k + (r₁ - 1) by omega,
        Nat.cast_add, ZMod.natCast_self, zero_add]
    have hcard_eq : #(3 • S) = #(3 • S') := by
      rw [← hrefl, card_nsmul_vadd_finset,
        map_nsmul_addEquiv (AddEquiv.neg (ZMod k)) 3 S, Finset.card_map]
    change #(3 • S) ≠ 6 * m + 1 - 2
    rw [hcard_eq]
    exact card_three_nsmul_two_intervals_normalized hm hr₁ hr₂ hr₂₁ hsum (by omega) (by omega)

/-- For `k = 6 * m + 1` (`1 ≤ m`) and two nonempty cyclic intervals `zmodInterval k 0 r₁` and
`zmodInterval k s r₂` separated by nonempty gaps (`r₁ + 1 ≤ s` and `s + r₂ + 1 ≤ k`) of combined
size `r₁ + r₂ = 2 * m`, the three-fold sumset never has size `k - 2`. -/
theorem card_three_nsmul_two_intervals_ne_sub_two {m r₁ r₂ s : ℕ} (hm : 1 ≤ m)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hsum : r₁ + r₂ = 2 * m)
    (hs_lo : r₁ + 1 ≤ s) (hs_hi : s + r₂ + 1 ≤ 6 * m + 1) :
    #(3 • (zmodInterval (6 * m + 1) 0 r₁ ∪ zmodInterval (6 * m + 1) s r₂)) ≠ 6 * m + 1 - 2 := by
  rcases le_or_gt r₂ r₁ with hr₂₁ | hlt
  · exact card_three_nsmul_two_intervals_r2_le_r1 hm hr₁ hr₂ hr₂₁ hsum hs_lo hs_hi
  · let k := 6 * m + 1
    let s' := k - s
    let g : ZMod k := -(s : ZMod k)
    let S := zmodInterval k 0 r₁ ∪ zmodInterval k s r₂
    let S' := zmodInterval k 0 r₂ ∪ zmodInterval k s' r₁
    have hs'_cast : g + (0 : ZMod k) = (s' : ZMod k) := by
      rw [add_zero]
      refine (eq_neg_of_add_eq_zero_left ?_).symm
      rw [← Nat.cast_add, show s' + s = k by omega, ZMod.natCast_self]
    have hvadd : g +ᵥ S = S' := by
      dsimp [S, S']
      rw [Finset.vadd_finset_union, vadd_zmodInterval g 0 s' r₁ hs'_cast,
        vadd_zmodInterval g s 0 r₂ (by simp [g]), Finset.union_comm]
    have hcard_eq : #(3 • S) = #(3 • S') := by rw [← hvadd, card_nsmul_vadd_finset]
    change #(3 • S) ≠ 6 * m + 1 - 2
    rw [hcard_eq]
    exact card_three_nsmul_two_intervals_r2_le_r1 hm hr₂ hr₁ hlt.le (by omega) (by omega)
      (by omega)

/-! ### 4. Combined Boundary-Count Corollaries -/

/-- For `k = 6 * m + 1` (`1 ≤ m`) and `S : Finset (ZMod k)` of size `2 * m` with
`#(S \ ((1 : ZMod k) +ᵥ S)) ≤ 2`, `#(3 • S) ≠ k - 2`. -/
theorem card_three_nsmul_ne_sub_two_of_sdiff_vadd_le_two {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (ZMod (6 * m + 1))} (hS : #S = 2 * m)
    (hsdiff : #(S \ ((1 : ZMod (6 * m + 1)) +ᵥ S)) ≤ 2) :
    #(3 • S) ≠ 6 * m + 1 - 2 := by
  rcases (show #(S \ ((1 : ZMod (6 * m + 1)) +ᵥ S)) = 0 ∨
      #(S \ ((1 : ZMod (6 * m + 1)) +ᵥ S)) = 1 ∨
      #(S \ ((1 : ZMod (6 * m + 1)) +ᵥ S)) = 2 by omega) with h0 | h1 | h2
  · rcases eq_empty_or_univ_of_card_sdiff_one_vadd_eq_zero h0 with rfl | rfl
    · simp at hS; omega
    · rw [Finset.card_univ, ZMod.card] at hS; omega
  · obtain ⟨a, hS_eq⟩ := exists_zmodInterval_of_card_sdiff_one_vadd_eq_one (by omega) h1
    rw [hS] at hS_eq
    rw [hS_eq, card_three_nsmul_zmodInterval (by omega) a (by omega)]
    omega
  · obtain ⟨g, r₁, r₂, s, hr₁, hr₂, hsum, hs_lo, hs_hi, hvadd⟩ :=
      exists_two_zmodIntervals_of_card_sdiff_one_vadd_eq_two (by omega) h2
    rw [hS] at hsum
    rw [← card_nsmul_vadd_finset 3 g S, hvadd]
    exact card_three_nsmul_two_intervals_ne_sub_two hm hr₁ hr₂ hsum hs_lo hs_hi

/-- Modulo-`6` formulation of `card_three_nsmul_ne_sub_two_of_sdiff_vadd_le_two`: if `7 ≤ k`,
`k % 6 = 1`, `#S = (k - 1) / 3`, and `#(S \ ((1 : ZMod k) +ᵥ S)) ≤ 2`, then `#(3 • S) ≠ k - 2`. -/
theorem card_three_nsmul_ne_sub_two_of_mod_six_eq_one {k : ℕ} (hk7 : 7 ≤ k) (hk_mod : k % 6 = 1)
    {S : Finset (ZMod k)} (hS : #S = (k - 1) / 3)
    (hsdiff : #(S \ ((1 : ZMod k) +ᵥ S)) ≤ 2) :
    #(3 • S) ≠ k - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, 6 * m + 1 = k := ⟨k / 6, by omega⟩
  refine card_three_nsmul_ne_sub_two_of_sdiff_vadd_le_two (by omega) ?_ hsdiff
  omega

end TwoIntervalSumset

end Papers.arxiv_2211_13678
