module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tayo Charles Adefokun, Opeoluwa Lawrence
   Ogundipe, Kingsley Nosa Onaiwu, and Deborah Olayide Ajayi, "Hamiltonian Complete Number of
   Some Variants of Caterpillar Graphs", arXiv:2209.04204, https://arxiv.org/abs/2209.04204.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, Disclaimer of Warranties; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04204.CaterpillarRegular

/-!
# Segment Decomposition and Irregular Caterpillar Theorems

Formalizes the segment decomposition and exact completion-number formulas from Section 4 of
`main.tex` (`arXiv:2209.04204`):

- **Definitions 4.1–4.2**: maximal $(0, 1)$-leaf segments (`zeroOneSegmentCount`) and maximal
  $0$-leaf segments (`zeroSegmentCount`), counting all maximal contiguous runs including boundary
  segments.
- **Definition 4.3**: deserted (isolated) pendants (`IsDesertedPendant`, `desertedPendantCount`).
- **Remark 4.5 & Theorem 4.3**:
  $$\lambda_H(\mathrm{Cat}(p)) = \sum_{p(i) \ge 2} (p(i) - 1) + \gamma(p) + \tau(p)$$
  whenever every `1`-leaf spine vertex is a deserted pendant (summing over all
  $i \in \mathrm{Fin}\, n$ with $p(i) \ge 2$).
- **Theorem 4.2**:
  $$\lambda_H(\mathrm{Cat}(p)) = P_0(p) + \sum_{p(i) \ge 2} (p(i) - 1)$$
  whenever every spine vertex satisfies $p(i) = 0$ or $p(i) \ge 2$.
- **Lemma 4.2**: $\delta_H(\bar{P}_m) = k - 1$ for a $0$-leaf segment attached to a single claw
  $p = (0, \dots, 0, k)$ with $m \ge 2$ and $k \ge 2$.

## Main declarations

- `Papers.arxiv_2209_04204.IsZeroOneSegmentStart`,
  `Papers.arxiv_2209_04204.zeroOneSegmentCount`
- `Papers.arxiv_2209_04204.IsZeroSegmentStart`,
  `Papers.arxiv_2209_04204.zeroSegmentCount`
- `Papers.arxiv_2209_04204.IsDesertedPendant`,
  `Papers.arxiv_2209_04204.desertedPendantCount`
- `Papers.arxiv_2209_04204.heavyClawExcess`,
  `Papers.arxiv_2209_04204.zeroOneInternalEdges`
- `Papers.arxiv_2209_04204.maxLinearForestEdges_caterpillarGraph_of_deserted`
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_desertedSegments`: **Theorem 4.3**
- `Papers.arxiv_2209_04204.hamiltonianCompleteNumber_zeroOrGeTwo`: **Theorem 4.2**
- `Papers.arxiv_2209_04204.hamiltonianPathCompleteNumber_zeroLeafSegment`: **Lemma 4.2**

## Source correspondence

Corresponds to Section 4 (Definitions 4.1–4.3, Lemma 4.2, Theorem 4.2, Remark 4.5, and
Theorem 4.3) of `main.tex` (`arXiv:2209.04204v2`).

## Formalization notes

Definition 4.1 and Theorem 4.3 contain statement discrepancies (boundary-segment handling and the
printed summation upper limit $\gamma$ vs $n$) documented in `Papers/arxiv-2209.04204/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2209_04204

open SimpleGraph

/-! ### 1. Segment Runs and Deserted Pendants -/

section Segments

/-- A spine index `i : Fin n` starts a maximal $(0, 1)$-leaf segment (a maximal contiguous run of
spine vertices with `p i ≤ 1`) iff `p i ≤ 1` and either `i.val = 0` or `2 ≤ p (i - 1)`. -/
def IsZeroOneSegmentStart {n : ℕ} (p : Fin n → ℕ) (i : Fin n) : Prop :=
  p i ≤ 1 ∧ (∀ _h : 0 < i.val, 2 ≤ p ⟨i.val - 1, by omega⟩)

lemma isZeroOneSegmentStart_def {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    IsZeroOneSegmentStart p i =
      (p i ≤ 1 ∧ (∀ _h : 0 < i.val, 2 ≤ p ⟨i.val - 1, by omega⟩)) := by
  unfold IsZeroOneSegmentStart; rfl

@[simp, grind =] lemma isZeroOneSegmentStart_iff {n : ℕ} {p : Fin n → ℕ} {i : Fin n} :
    IsZeroOneSegmentStart p i ↔ p i ≤ 1 ∧ (∀ _h : 0 < i.val, 2 ≤ p ⟨i.val - 1, by omega⟩) := by
  rw [isZeroOneSegmentStart_def]

instance instDecidableIsZeroOneSegmentStart {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    Decidable (IsZeroOneSegmentStart p i) :=
  decidable_of_iff' _ isZeroOneSegmentStart_iff

/-- The number $\gamma(p)$ of maximal $(0, 1)$-leaf segments on the central path $P_n$ of
`caterpillarGraph p` (equals the number of starting indices of maximal contiguous runs of vertices
with $p(i) \le 1$). -/
def zeroOneSegmentCount {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ IsZeroOneSegmentStart p i)).card

lemma zeroOneSegmentCount_def {n : ℕ} (p : Fin n → ℕ) :
    zeroOneSegmentCount p =
      (Finset.univ.filter (fun i : Fin n ↦ IsZeroOneSegmentStart p i)).card := by
  unfold zeroOneSegmentCount; rfl

/-- A spine index `i : Fin n` starts a maximal $0$-leaf segment iff `p i = 0` and either
`i.val = 0` or `p (i - 1) ≠ 0`. -/
def IsZeroSegmentStart {n : ℕ} (p : Fin n → ℕ) (i : Fin n) : Prop :=
  p i = 0 ∧ (∀ _h : 0 < i.val, p ⟨i.val - 1, by omega⟩ ≠ 0)

lemma isZeroSegmentStart_def {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    IsZeroSegmentStart p i = (p i = 0 ∧ (∀ _h : 0 < i.val, p ⟨i.val - 1, by omega⟩ ≠ 0)) := by
  unfold IsZeroSegmentStart; rfl

@[simp, grind =] lemma isZeroSegmentStart_iff {n : ℕ} {p : Fin n → ℕ} {i : Fin n} :
    IsZeroSegmentStart p i ↔ p i = 0 ∧ (∀ _h : 0 < i.val, p ⟨i.val - 1, by omega⟩ ≠ 0) := by
  rw [isZeroSegmentStart_def]

instance instDecidableIsZeroSegmentStart {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    Decidable (IsZeroSegmentStart p i) :=
  decidable_of_iff' _ isZeroSegmentStart_iff

/-- The number $P_0(p)$ of maximal $0$-leaf segments on the central path $P_n$ of
`caterpillarGraph p`. -/
def zeroSegmentCount {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ IsZeroSegmentStart p i)).card

lemma zeroSegmentCount_def {n : ℕ} (p : Fin n → ℕ) :
    zeroSegmentCount p =
      (Finset.univ.filter (fun i : Fin n ↦ IsZeroSegmentStart p i)).card := by
  unfold zeroSegmentCount; rfl

/-- When every spine vertex satisfies `p i = 0 ∨ 2 ≤ p i`,
`zeroSegmentCount p = zeroOneSegmentCount p`. -/
theorem zeroSegmentCount_eq_zeroOneSegmentCount {n : ℕ} {p : Fin n → ℕ}
    (hp : ∀ i : Fin n, p i = 0 ∨ 2 ≤ p i) :
    zeroSegmentCount p = zeroOneSegmentCount p := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ IsZeroSegmentStart p i) =
      Finset.univ.filter (fun i : Fin n ↦ IsZeroOneSegmentStart p i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isZeroSegmentStart_iff, isZeroOneSegmentStart_iff]
    constructor
    · rintro ⟨h0, hprev⟩
      refine ⟨by omega, fun hpos ↦ ?_⟩
      rcases hp ⟨i.val - 1, by omega⟩ with h | h
      · exact absurd h (hprev hpos)
      · exact h
    · rintro ⟨hle1, hprev⟩
      refine ⟨?_, fun hpos h0 ↦ by have := hprev hpos; omega⟩
      rcases hp i with h | h
      · exact h
      · omega
  rw [zeroSegmentCount_def, zeroOneSegmentCount_def, hfilt]

/-- A spine vertex `i : Fin n` carries a *deserted* (or *isolated*) pendant if `p i = 1`, `i` is
an interior vertex of the central path (`0 < i.val` and `i.val + 1 < n`), and both neighboring
spine vertices have zero leaves (`p (i - 1) = 0` and `p (i + 1) = 0`). -/
def IsDesertedPendant {n : ℕ} (p : Fin n → ℕ) (i : Fin n) : Prop :=
  p i = 1 ∧ ∃ (_h0 : 0 < i.val) (hlt : i.val + 1 < n),
    p ⟨i.val - 1, by omega⟩ = 0 ∧ p ⟨i.val + 1, hlt⟩ = 0

lemma isDesertedPendant_def {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    IsDesertedPendant p i =
      (p i = 1 ∧ ∃ (_h0 : 0 < i.val) (hlt : i.val + 1 < n),
        p ⟨i.val - 1, by omega⟩ = 0 ∧ p ⟨i.val + 1, hlt⟩ = 0) := by
  unfold IsDesertedPendant; rfl

@[simp, grind =] lemma isDesertedPendant_iff {n : ℕ} {p : Fin n → ℕ} {i : Fin n} :
    IsDesertedPendant p i ↔
      p i = 1 ∧ ∃ (_h0 : 0 < i.val) (hlt : i.val + 1 < n),
        p ⟨i.val - 1, by omega⟩ = 0 ∧ p ⟨i.val + 1, hlt⟩ = 0 := by
  rw [isDesertedPendant_def]

instance instDecidableIsDesertedPendant {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    Decidable (IsDesertedPendant p i) :=
  decidable_of_iff' _ isDesertedPendant_iff

/-- The number $\tau(p)$ of deserted pendants along the central path of `caterpillarGraph p`. -/
def desertedPendantCount {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ IsDesertedPendant p i)).card

lemma desertedPendantCount_def {n : ℕ} (p : Fin n → ℕ) :
    desertedPendantCount p =
      (Finset.univ.filter (fun i : Fin n ↦ IsDesertedPendant p i)).card := by
  unfold desertedPendantCount; rfl

/-- The sum $\sum_{i : p(i) \ge 2} (p(i) - 1)$ of excess leaves at heavy claws (`2 ≤ p i`). -/
def heavyClawExcess {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i), (p i - 1)

lemma heavyClawExcess_def {n : ℕ} (p : Fin n → ℕ) :
    heavyClawExcess p = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i), (p i - 1) := by
  unfold heavyClawExcess; rfl

/-- The spine-edge count inside $(0, 1)$-segments: number of adjacent pairs `(i, i + 1)` with
`p i ≤ 1` and `p (i + 1) ≤ 1`. -/
def zeroOneInternalEdges {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter
    (fun i : Fin n ↦ ∃ h : i.val + 1 < n, p i ≤ 1 ∧ p ⟨i.val + 1, h⟩ ≤ 1)).card

lemma zeroOneInternalEdges_def {n : ℕ} (p : Fin n → ℕ) :
    zeroOneInternalEdges p =
      (Finset.univ.filter
        (fun i : Fin n ↦ ∃ h : i.val + 1 < n, p i ≤ 1 ∧ p ⟨i.val + 1, h⟩ ≤ 1)).card := by
  unfold zeroOneInternalEdges; rfl

private lemma card_le_one_eq_internal_add_segments {n : ℕ} (p : Fin n → ℕ) :
    (Finset.univ.filter (fun i : Fin n ↦ p i ≤ 1)).card =
      zeroOneInternalEdges p + zeroOneSegmentCount p := by
  classical
  let V01 := Finset.univ.filter (fun i : Fin n ↦ p i ≤ 1)
  let Starts := Finset.univ.filter (fun i : Fin n ↦ IsZeroOneSegmentStart p i)
  let Cont := Finset.univ.filter (fun i : Fin n ↦
    p i ≤ 1 ∧ ∃ _h : 0 < i.val, p ⟨i.val - 1, by omega⟩ ≤ 1)
  have hpart : V01 = Cont ∪ Starts := by
    ext i
    simp only [V01, Cont, Starts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      isZeroOneSegmentStart_iff]
    constructor
    · intro hi
      by_cases h0 : 0 < i.val
      · by_cases hp : p ⟨i.val - 1, by omega⟩ ≤ 1
        · exact Or.inl ⟨hi, h0, hp⟩
        · exact Or.inr ⟨hi, fun _ ↦ by omega⟩
      · exact Or.inr ⟨hi, fun h ↦ absurd h h0⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj : Disjoint Cont Starts := by
    rw [Finset.disjoint_left]
    intro i hiC hiS
    simp only [Cont, Starts, Finset.mem_filter, Finset.mem_univ, true_and,
      isZeroOneSegmentStart_iff] at hiC hiS
    obtain ⟨_, h0, hp⟩ := hiC
    have := hiS.2 h0
    omega
  have hcont_eq : Cont.card = zeroOneInternalEdges p := by
    rw [zeroOneInternalEdges_def]
    refine Finset.card_bij (fun i hi ↦ ⟨i.val - 1, by
        have := (Finset.mem_filter.mp hi).2.2; omega⟩)
      (fun i hi ↦ by
        obtain ⟨_, hi1, h0, hp⟩ := Finset.mem_filter.mp hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by dsimp; omega, hp, ?_⟩
        have hEq : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rwa [hEq])
      (fun a ha b hb hEq ↦ by
        have ha0 := (Finset.mem_filter.mp ha).2.2.1
        have hb0 := (Finset.mem_filter.mp hb).2.2.1
        have hv := congrArg Fin.val hEq; dsimp at hv
        exact Fin.ext (by omega))
      (fun j hj ↦ by
        obtain ⟨_, hlt, hj1, hjp1⟩ := Finset.mem_filter.mp hj
        refine ⟨⟨j.val + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp1, by simp, ?_⟩,
          Fin.ext (by simp)⟩
        have hEq : (⟨(⟨j.val + 1, hlt⟩ : Fin n).val - 1, by simp⟩ : Fin n) = j :=
          Fin.ext (by simp)
        rwa [hEq])
  have hstarts_eq : Starts.card = zeroOneSegmentCount p := by
    rw [zeroOneSegmentCount_def]
  rw [show (Finset.univ.filter (fun i : Fin n ↦ p i ≤ 1)) = V01 from rfl, hpart,
    Finset.card_union_of_disjoint hdisj, hcont_eq, hstarts_eq]

end Segments

/-! ### 2. Master Formula for Deserted-(0, 1) Caterpillars (Theorems 4.2–4.3 & Lemma 4.2) -/

section DesertedTheorems

private theorem caterpillarLinearForestScore_le_deserted {n : ℕ} {p : Fin n → ℕ}
    (hdes : ∀ i : Fin n, p i = 1 → IsDesertedPendant p i) (s : Fin n → Bool) :
    caterpillarLinearForestScore p s ≤
      2 * (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i)).card + zeroOneInternalEdges p := by
  classical
  let E_act := Finset.univ.filter (fun j : Fin n ↦ j.val + 1 < n ∧ s j = true)
  let E01 := Finset.univ.filter (fun j : Fin n ↦
    ∃ h : j.val + 1 < n, p j ≤ 1 ∧ p ⟨j.val + 1, h⟩ ≤ 1)
  let V_ge2 := Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i)
  let V_eq1 := Finset.univ.filter (fun i : Fin n ↦ p i = 1)
  let E_heavy := E_act.filter (fun j : Fin n ↦ j ∉ E01)
  let E_light := E_act.filter (fun j : Fin n ↦ j ∈ E01)
  have hact_split : activeSpineEdges s = E_heavy.card + E_light.card := by
    rw [activeSpineEdges_def]
    have hEact : (∑ i : Fin n, if i.val + 1 < n ∧ s i = true then 1 else 0) = E_act.card := by
      dsimp only [E_act]
      rw [Finset.card_filter]
    rw [hEact, ← E_act.card_filter_add_card_filter_not (fun j ↦ j ∈ E01), add_comm]
  have hleaf_split : ∑ i : Fin n, min (p i) (2 - spineAdjCount s i) =
      (∑ i ∈ V_ge2, min (p i) (2 - spineAdjCount s i)) +
      (∑ i ∈ V_eq1, min (p i) (2 - spineAdjCount s i)) := by
    have hdisj : Disjoint V_ge2 V_eq1 := by
      rw [Finset.disjoint_left]
      intro i h2 h1
      simp only [V_ge2, V_eq1, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h1
      omega
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [V_ge2, V_eq1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hi
    have hp0 : p i = 0 := by omega
    simp [hp0]
  have hheavy_bound : E_heavy.card + ∑ i ∈ V_ge2, min (p i) (2 - spineAdjCount s i) ≤
      2 * V_ge2.card := by
    have hEheavy_le : E_heavy.card ≤ ∑ i ∈ V_ge2, spineAdjCount s i := by
      let A := E_heavy.filter (fun j : Fin n ↦ 2 ≤ p j)
      let B := E_heavy.filter (fun j : Fin n ↦ ¬ 2 ≤ p j)
      have hAB : E_heavy.card = A.card + B.card :=
        (E_heavy.card_filter_add_card_filter_not (fun j : Fin n ↦ 2 ≤ p j)).symm
      have hA_le : A.card ≤ ∑ i ∈ V_ge2,
          (if _h : i.val + 1 < n then if s i then 1 else 0 else 0) := by
        have hsub : A ⊆ V_ge2.filter (fun i : Fin n ↦ i.val + 1 < n ∧ s i = true) := by
          intro j hj
          simp only [A, E_heavy, E_act, V_ge2, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj.2, hj.1.1⟩
        have hcard_f : (V_ge2.filter (fun i : Fin n ↦ i.val + 1 < n ∧ s i = true)).card =
            ∑ i ∈ V_ge2, (if _h : i.val + 1 < n then if s i then 1 else 0 else 0) := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h1 : i.val + 1 < n <;> by_cases h2 : s i = true <;> simp [h1, h2]
        exact (Finset.card_le_card hsub).trans_eq hcard_f
      have hB_le : B.card ≤ ∑ i ∈ V_ge2,
          (if _h : 0 < i.val then if s ⟨i.val - 1, by omega⟩ then 1 else 0 else 0) := by
        let V_ge2_L := V_ge2.filter (fun i : Fin n ↦
          ∃ _h : 0 < i.val, s ⟨i.val - 1, by omega⟩ = true)
        have hcard_L : V_ge2_L.card = ∑ i ∈ V_ge2,
            (if _h : 0 < i.val then if s ⟨i.val - 1, by omega⟩ then 1 else 0 else 0) := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h1 : 0 < i.val
          · by_cases h2 : s ⟨i.val - 1, by omega⟩ = true <;> simp [h1, h2]
          · simp [h1]
        rw [← hcard_L]
        refine Finset.card_le_card_of_injOn
          (fun j ↦ if h : j.val + 1 < n then ⟨j.val + 1, h⟩ else j)
          (fun j hj ↦ ?_) (fun a ha b hb hEq ↦ ?_)
        · simp only [B, E_heavy, E_act, E01, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, not_exists] at hj
          obtain ⟨⟨⟨hlt, hsj⟩, hnot01⟩, hnot2⟩ := hj
          have hpj1 : p j ≤ 1 := by omega
          have hjp1_ge2 : 2 ≤ p ⟨j.val + 1, hlt⟩ := by
            by_contra hc
            exact hnot01 hlt ⟨hpj1, by omega⟩
          simp only [hlt, ↓reduceDIte, V_ge2_L, V_ge2, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and]
          refine ⟨hjp1_ge2, by simp, ?_⟩
          have hsub : (⟨(⟨j.val + 1, hlt⟩ : Fin n).val - 1, by simp⟩ : Fin n) = j :=
            Fin.ext (by simp)
          rwa [hsub]
        · have ha_lt : a.val + 1 < n := (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1).2.1
          have hb_lt : b.val + 1 < n := (Finset.mem_filter.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1).2.1
          simp only [ha_lt, hb_lt, ↓reduceDIte] at hEq
          have hv := congrArg Fin.val hEq; dsimp at hv
          exact Fin.ext (by omega)
      simp only [spineAdjCount_def, Finset.sum_add_distrib]
      omega
    have hsum_ge2 : (∑ i ∈ V_ge2, min (p i) (2 - spineAdjCount s i)) +
        (∑ i ∈ V_ge2, spineAdjCount s i) ≤ 2 * V_ge2.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i ∈ V_ge2, (min (p i) (2 - spineAdjCount s i) + spineAdjCount s i)
          ≤ ∑ _i ∈ V_ge2, 2 := Finset.sum_le_sum fun i _ ↦ by
            have := spineAdjCount_le_two s i; omega
        _ = 2 * V_ge2.card := by simp [mul_comm]
    omega
  have hlight_bound : E_light.card + ∑ i ∈ V_eq1, min (p i) (2 - spineAdjCount s i) ≤ E01.card := by
    let pairOf : Fin n → Finset (Fin n) := fun i ↦
      if _h : 0 < i.val then {⟨i.val - 1, by omega⟩, i} else ∅
    have hpair_sub : ∀ i ∈ V_eq1, pairOf i ⊆ E01 := by
      intro i hi
      have hp1 : p i = 1 := (Finset.mem_filter.mp hi).2
      obtain ⟨_, h0, hlt, hpL, hpR⟩ := isDesertedPendant_iff.mp (hdes i hp1)
      intro j hj
      simp only [pairOf, h0, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by omega, ?_⟩
        have hEq : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        rw [hEq]; omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by omega, by omega⟩
    have hpair_card : ∀ i ∈ V_eq1, (pairOf i).card = 2 := by
      intro i hi
      obtain ⟨_, h0, _, _, _⟩ := isDesertedPendant_iff.mp (hdes i (Finset.mem_filter.mp hi).2)
      simp only [pairOf, h0, ↓reduceDIte]
      exact Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have hpair_disj : Set.PairwiseDisjoint (V_eq1 : Set (Fin n)) pairOf := by
      intro a ha b hb hab
      obtain ⟨hpa1, ha0, _, _, _⟩ := isDesertedPendant_iff.mp (hdes a (Finset.mem_filter.mp ha).2)
      obtain ⟨hpb1, hb0, _, _, _⟩ := isDesertedPendant_iff.mp (hdes b (Finset.mem_filter.mp hb).2)
      rw [Function.onFun, Finset.disjoint_left]
      intro j hja hjb
      simp only [pairOf, ha0, hb0, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hja hjb
      rcases hja with hja | hja <;> rcases hjb with hjb | hjb
      · have hv := congrArg Fin.val (hja.symm.trans hjb); dsimp at hv
        exact hab (Fin.ext (by omega))
      · have hb_eq : b = ⟨a.val - 1, by omega⟩ := hjb.symm.trans hja
        rw [hb_eq] at hpb1; omega
      · have ha_eq : a = ⟨b.val - 1, by omega⟩ := hja.symm.trans hjb
        rw [ha_eq] at hpa1; omega
      · exact hab (hja.symm.trans hjb)
    let U := V_eq1.biUnion pairOf
    have hU_sub : U ⊆ E01 := Finset.biUnion_subset.mpr hpair_sub
    have hU_card : U.card = 2 * V_eq1.card := by
      rw [Finset.card_biUnion hpair_disj]
      calc ∑ i ∈ V_eq1, (pairOf i).card = ∑ _i ∈ V_eq1, 2 := Finset.sum_congr rfl hpair_card
        _ = 2 * V_eq1.card := by simp [mul_comm]
    have hElight_split : E_light.card = (E_light ∩ U).card + (E_light \ U).card :=
      (Finset.card_inter_add_card_sdiff E_light U).symm
    have hsdiff_le : (E_light \ U).card ≤ (E01 \ U).card := by
      refine Finset.card_le_card (Finset.sdiff_subset_sdiff ?_ Finset.Subset.rfl)
      intro j hj; exact (Finset.mem_filter.mp hj).2
    have hE01_split : E01.card = U.card + (E01 \ U).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hU_sub]
    have hU_bound : (E_light ∩ U).card + ∑ i ∈ V_eq1, min (p i) (2 - spineAdjCount s i) ≤
        U.card := by
      have hinter_eq : (E_light ∩ U).card = ∑ i ∈ V_eq1, (E_light ∩ pairOf i).card := by
        have hbi : E_light ∩ U = V_eq1.biUnion (fun i ↦ E_light ∩ pairOf i) := by
          ext j
          simp only [U, Finset.mem_inter, Finset.mem_biUnion]
          exact ⟨fun ⟨h1, a, ha, h2⟩ ↦ ⟨a, ha, h1, h2⟩, fun ⟨a, ha, h1, h2⟩ ↦ ⟨h1, a, ha, h2⟩⟩
        rw [hbi, Finset.card_biUnion]
        intro a ha b hb hab
        exact (hpair_disj ha hb hab).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hinter_eq, hU_card, ← Finset.sum_add_distrib]
      calc ∑ i ∈ V_eq1, ((E_light ∩ pairOf i).card + min (p i) (2 - spineAdjCount s i))
          ≤ ∑ _i ∈ V_eq1, 2 := Finset.sum_le_sum fun i hi ↦ ?_
        _ = 2 * V_eq1.card := by simp [mul_comm]
      have hp1 : p i = 1 := (Finset.mem_filter.mp hi).2
      obtain ⟨_, h0, hlt, _, _⟩ := isDesertedPendant_iff.mp (hdes i hp1)
      have hcard_inter_le : (E_light ∩ pairOf i).card ≤ spineAdjCount s i := by
        have h1 : (E_light ∩ pairOf i) ⊆
            (if s ⟨i.val - 1, by omega⟩ then ({⟨i.val - 1, by omega⟩} : Finset (Fin n)) else ∅) ∪
            (if s i then ({i} : Finset (Fin n)) else ∅) := by
          intro j hj
          rw [Finset.mem_inter] at hj
          have hj_s : s j = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hj.1).1).2.2
          have hj_p := hj.2
          simp only [pairOf, h0, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hj_p
          rw [Finset.mem_union]
          rcases hj_p with rfl | rfl
          · left; simp [hj_s]
          · right; simp [hj_s]
        have h23 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        rw [spineAdjCount_def]
        simp only [h0, hlt, ↓reduceDIte]
        cases hL : s ⟨i.val - 1, by omega⟩ <;> cases hR : s i <;>
          simp [hL, hR] at h23 ⊢ <;> omega
      have hle2 := spineAdjCount_le_two s i
      omega
    omega
  rw [caterpillarLinearForestScore_def, hact_split, hleaf_split]
  have hV_eq : V_ge2.card = (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i)).card := rfl
  have hE01_eq : E01.card = zeroOneInternalEdges p := by
    rw [zeroOneInternalEdges_def]
  omega

private theorem deserted_bound_le_maxLinearForestEdges {n : ℕ} {p : Fin n → ℕ} :
    2 * (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i)).card + zeroOneInternalEdges p ≤
      maxLinearForestEdges (caterpillarGraph p) := by
  let s : Fin n → Bool := fun i ↦
    if h : i.val + 1 < n then decide (p i ≤ 1 ∧ p ⟨i.val + 1, h⟩ ≤ 1) else false
  have hscore_ge : 2 * (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i)).card +
      zeroOneInternalEdges p ≤ caterpillarLinearForestScore p s := by
    rw [caterpillarLinearForestScore_def]
    have hact : activeSpineEdges s = zeroOneInternalEdges p := by
      classical
      rw [activeSpineEdges_def, zeroOneInternalEdges_def, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hlt : i.val + 1 < n
      · by_cases hp : p i ≤ 1 ∧ p ⟨i.val + 1, hlt⟩ ≤ 1 <;> simp [s, hlt, hp]
      · simp [s, hlt]
    have hge2_zero : ∀ i : Fin n, 2 ≤ p i → spineAdjCount s i = 0 := by
      intro i hi
      rw [spineAdjCount_def]
      have hL : (if _h : 0 < i.val then if s ⟨i.val - 1, by omega⟩ then 1 else 0 else 0) = 0 := by
        split_ifs with h0 hs
        · have hlt' : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
          simp only [s, hlt', ↓reduceDIte, decide_eq_true_eq] at hs
          have hEq : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, hlt'⟩ : Fin n) = i :=
            Fin.ext (by dsimp; omega)
          rw [hEq] at hs; omega
        · rfl
        · rfl
      have hR : (if _h : i.val + 1 < n then if s i then 1 else 0 else 0) = 0 := by
        split_ifs with hlt hs
        · simp only [s, hlt, ↓reduceDIte, decide_eq_true_eq] at hs; omega
        · rfl
        · rfl
      omega
    have hleaf_ge : 2 * (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i)).card ≤
        ∑ i : Fin n, min (p i) (2 - spineAdjCount s i) := by
      calc 2 * (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i)).card
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i), 2 := by simp [mul_comm]
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i),
              min (p i) (2 - spineAdjCount s i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hp2 : 2 ≤ p i := (Finset.mem_filter.mp hi).2
            rw [hge2_zero i hp2]
            exact (min_eq_right hp2).symm
        _ ≤ ∑ i : Fin n, min (p i) (2 - spineAdjCount s i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rw [hact]
    omega
  exact hscore_ge.trans (caterpillarLinearForestScore_le_maxLinearForestEdges p s)

/-- Exact maximum linear-forest edge count for any caterpillar whose $1$-leaf spine vertices are
all deserted pendants. -/
theorem maxLinearForestEdges_caterpillarGraph_of_deserted {n : ℕ} {p : Fin n → ℕ}
    (hdes : ∀ i : Fin n, p i = 1 → IsDesertedPendant p i) :
    maxLinearForestEdges (caterpillarGraph p) =
      2 * (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i)).card + zeroOneInternalEdges p :=
  le_antisymm
    (maxLinearForestEdges_caterpillarGraph_le p (caterpillarLinearForestScore_le_deserted hdes))
    deserted_bound_le_maxLinearForestEdges

/-- **Theorem 4.3** (with Remark 4.5): exact Hamiltonian complete number for caterpillars
`caterpillarGraph p` with `3 ≤ n + ∑ i, p i` in which every `1`-leaf spine vertex is a deserted
pendant:
`hamiltonianCompleteNumber (caterpillarGraph p) =
heavyClawExcess p + zeroOneSegmentCount p + desertedPendantCount p`. -/
theorem hamiltonianCompleteNumber_desertedSegments {n : ℕ} {p : Fin n → ℕ}
    (hcard : 3 ≤ n + ∑ i : Fin n, p i)
    (hdes : ∀ i : Fin n, p i = 1 → IsDesertedPendant p i) :
    hamiltonianCompleteNumber (caterpillarGraph p) =
      heavyClawExcess p + zeroOneSegmentCount p + desertedPendantCount p := by
  classical
  have hcardV : 3 ≤ Fintype.card (Fin n ⊕ (Σ i : Fin n, Fin (p i))) := by
    rwa [card_caterpillarGraph_vertex]
  have hnotH : ¬ (caterpillarGraph p).IsHamiltonian :=
    not_isHamiltonian_of_isAcyclic (isAcyclic_caterpillarGraph p) hcardV
  rw [hamiltonianCompleteNumber_eq_card_sub_maxLinearForestEdges hcardV hnotH,
    card_caterpillarGraph_vertex, maxLinearForestEdges_caterpillarGraph_of_deserted hdes]
  let V_ge2 := Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i)
  let V_le1 := Finset.univ.filter (fun i : Fin n ↦ p i ≤ 1)
  let V_eq1 := Finset.univ.filter (fun i : Fin n ↦ p i = 1)
  have hn_split : n = V_ge2.card + V_le1.card := by
    have h := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
      (fun i : Fin n ↦ 2 ≤ p i)
    have hneg : Finset.univ.filter (fun i : Fin n ↦ ¬ 2 ≤ p i) = V_le1 := by
      ext i; simp [V_le1]
    rw [hneg, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hV_le1 : V_le1.card = zeroOneInternalEdges p + zeroOneSegmentCount p :=
    card_le_one_eq_internal_add_segments p
  have htau : desertedPendantCount p = V_eq1.card := by
    rw [desertedPendantCount_def]
    congr 1
    ext i
    simp only [V_eq1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ (isDesertedPendant_iff.mp h).1, hdes i⟩
  have hsum_p : ∑ i : Fin n, p i = heavyClawExcess p + V_ge2.card + V_eq1.card := by
    have hdisj : Disjoint V_ge2 V_eq1 := by
      rw [Finset.disjoint_left]
      intro i h2 h1
      simp only [V_ge2, V_eq1, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h1
      omega
    have hsub : ∑ i : Fin n, p i = (∑ i ∈ V_ge2, p i) + ∑ i ∈ V_eq1, p i := by
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [V_ge2, V_eq1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hi
      omega
    have hge2_sum : ∑ i ∈ V_ge2, p i = heavyClawExcess p + V_ge2.card := by
      rw [heavyClawExcess_def]
      have h1 : (∑ i ∈ V_ge2, (p i - 1)) + V_ge2.card = ∑ i ∈ V_ge2, ((p i - 1) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have : 2 ≤ p i := (Finset.mem_filter.mp hi).2
      omega
    have heq1_sum : ∑ i ∈ V_eq1, p i = V_eq1.card := by
      calc ∑ i ∈ V_eq1, p i = ∑ _i ∈ V_eq1, 1 :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = V_eq1.card := by simp
    rw [hsub, hge2_sum, heq1_sum]
  have hV_eq : V_ge2.card = (Finset.univ.filter (fun i : Fin n ↦ 2 ≤ p i)).card := rfl
  omega

/-- **Theorem 4.2**: exact Hamiltonian complete number for caterpillars `caterpillarGraph p` with
`3 ≤ n + ∑ i, p i` where every spine vertex has either `p i = 0` or `2 ≤ p i`:
`hamiltonianCompleteNumber (caterpillarGraph p) = zeroSegmentCount p + heavyClawExcess p`. -/
theorem hamiltonianCompleteNumber_zeroOrGeTwo {n : ℕ} {p : Fin n → ℕ}
    (hcard : 3 ≤ n + ∑ i : Fin n, p i)
    (hp : ∀ i : Fin n, p i = 0 ∨ 2 ≤ p i) :
    hamiltonianCompleteNumber (caterpillarGraph p) =
      zeroSegmentCount p + heavyClawExcess p := by
  have hdes : ∀ i : Fin n, p i = 1 → IsDesertedPendant p i := fun i hi ↦ by
    rcases hp i with h | h <;> omega
  have htau0 : desertedPendantCount p = 0 := by
    rw [desertedPendantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    rcases hp i with h0 | h2 <;> have := (isDesertedPendant_iff.mp h).1 <;> omega
  rw [hamiltonianCompleteNumber_desertedSegments hcard hdes,
    zeroSegmentCount_eq_zeroOneSegmentCount hp, htau0, add_zero, add_comm]

/-- **Lemma 4.2**: for a `0`-leaf segment attached to a single claw on `m ≥ 2` spine vertices
(`p i = 0` for `i.val + 1 < m` and `p (m - 1) = k ≥ 2`), the Hamiltonian path complete number
equals `k - 1`. -/
theorem hamiltonianPathCompleteNumber_zeroLeafSegment {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    hamiltonianPathCompleteNumber
      (caterpillarGraph (fun i : Fin m ↦ if i.val + 1 = m then k else 0)) = k - 1 := by
  let p : Fin m → ℕ := fun i ↦ if i.val + 1 = m then k else 0
  have hsum : ∑ i : Fin m, p i = k := by
    have hsingle : ∀ i : Fin m, p i = if i = ⟨m - 1, by omega⟩ then k else 0 := fun i ↦ by
      simp only [p, Fin.ext_iff]
      split_ifs <;> omega
    simp [hsingle]
  have hcard : 3 ≤ m + ∑ i : Fin m, p i := by omega
  have hcardV : 3 ≤ Fintype.card (Fin m ⊕ (Σ i : Fin m, Fin (p i))) := by
    rwa [card_caterpillarGraph_vertex]
  have hnotH : ¬ (caterpillarGraph p).IsHamiltonian :=
    not_isHamiltonian_of_isAcyclic (isAcyclic_caterpillarGraph p) hcardV
  have hp : ∀ i : Fin m, p i = 0 ∨ 2 ≤ p i := fun i ↦ by
    simp only [p]; split_ifs <;> omega
  have hP0 : zeroSegmentCount p = 1 := by
    rw [zeroSegmentCount_def]
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ IsZeroSegmentStart p i) =
        {⟨0, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isZeroSegmentStart_iff,
        Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro ⟨hi0, hprev⟩
        by_contra hne0
        have hpos : 0 < i.val := by omega
        have hlast : i.val + 1 ≠ m := by intro h; simp [p, h] at hi0; omega
        have hprev_eq0 : p ⟨i.val - 1, by omega⟩ = 0 := by
          simp only [p]; split_ifs with h <;> omega
        exact hprev hpos hprev_eq0
      · intro hi0
        refine ⟨by simp only [p]; split_ifs <;> omega, fun hpos ↦ by omega⟩
    rw [hfilt, Finset.card_singleton]
  have hexcess : heavyClawExcess p = k - 1 := by
    rw [heavyClawExcess_def]
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ 2 ≤ p i) = {⟨m - 1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, p]
      split_ifs with h <;> constructor <;> intro h2 <;> omega
    rw [hfilt, Finset.sum_singleton]
    simp [p, show m - 1 + 1 = m by omega]
  have hlam := hamiltonianCompleteNumber_zeroOrGeTwo hcard hp
  rw [hP0, hexcess] at hlam
  rw [hamiltonianPathCompleteNumber_eq_sub_one hcardV hnotH, hlam]
  omega

end DesertedTheorems

end Papers.arxiv_2209_04204
