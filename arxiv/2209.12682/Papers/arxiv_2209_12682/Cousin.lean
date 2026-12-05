module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude-Alain Faure, "The last proof of
   extreme value theorem and intermediate value theorem", arXiv:2209.12682 (v1),
   https://arxiv.org/abs/2209.12682v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.VariableWiener.TaggedBV
public import Papers.arxiv_2209_12682.KeyLemma

import Mathlib.Tactic.Linarith

/-!
# Gauges, Tagged Partitions, and Cousin's Theorem via Faure's Key-Lemma

Formalizes gauges, `δ`-fine tagged partitions (on the canonical `VariableWiener.TaggedPartition`
carrier), and Claude-Alain Faure's proof of Cousin's theorem (`arXiv:2209.12682v1`) via the
Key-lemma.

## Main declarations

- `Papers.arxiv_2209_12682.IsGaugeOn`: positivity condition for a gauge `δ : ℝ → ℝ` on `[a, b]`.
- `Papers.arxiv_2209_12682.TaggedPartition`: abbreviation for the canonical
  `VariableWiener.TaggedPartition` carrier.
- `Papers.arxiv_2209_12682.appendTaggedPartition`: concatenation of tagged partitions on `[r, s]`
  and `[s, t]`.
- `Papers.arxiv_2209_12682.IsFinePartition`: `δ`-fineness condition
  `[P.left i, P.right i] ⊆ [P.tag i - δ (P.tag i), P.tag i + δ (P.tag i)]`.
- `Papers.arxiv_2209_12682.isFinePartition_single`: `δ`-fineness of a single-cell tagged
  partition.
- `Papers.arxiv_2209_12682.isFinePartition_append`: `δ`-fineness of concatenated tagged
  partitions.
- `Papers.arxiv_2209_12682.cousinFamily`: interval family used in Faure's proof of Cousin's
  theorem.
- `Papers.arxiv_2209_12682.cousinTheorem`: existence of a `δ`-fine tagged partition of `[a, b]`.
- `Papers.arxiv_2209_12682.cousinTheorem_subtype`: subtype-gauge formulation for
  `δ : Set.Icc a b → ℝ`.
- `Papers.arxiv_2209_12682.cousinTheorem_nonvacuous`: unconditional non-degenerate witness on
  `[0, 1]` with `δ x = (x + 1) / 8`, yielding a `δ`-fine partition with `2 ≤ P.n`.

## Source correspondence

- `main.tex` (lines 156–193, `arXiv:2209.12682v1`): definitions of
  gauge, tagged partition, and `δ`-fine partition, together with Cousin's theorem and its proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_12682

/-- A *gauge* on `[a, b]` is a strictly positive function `δ : ℝ → ℝ` on `[a, b]`. -/
@[expose]
def IsGaugeOn (a b : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b, 0 < δ x

theorem isGaugeOn_def (a b : ℝ) (δ : ℝ → ℝ) :
    IsGaugeOn a b δ ↔ ∀ x ∈ Set.Icc a b, 0 < δ x :=
  Iff.rfl

@[simp]
theorem isGaugeOn_iff (a b : ℝ) (δ : ℝ → ℝ) :
    IsGaugeOn a b δ ↔ ∀ x ∈ Set.Icc a b, 0 < δ x :=
  Iff.rfl

/-- Canonical tagged partition carrier `VariableWiener.TaggedPartition` for finite subdivisions
`a = t₀ < t₁ < ... < tₙ = b` (`n ≥ 1`) with sample tags `tag k ∈ [tₖ, tₖ₊₁]`. -/
abbrev TaggedPartition := VariableWiener.TaggedPartition

private def appendPts {r s t : ℝ} (P₁ : TaggedPartition r s) (P₂ : TaggedPartition s t)
    (k : Fin (P₁.n + P₂.n + 1)) : ℝ :=
  if h : k.1 ≤ P₁.n then
    P₁.pts ⟨k.1, Nat.lt_succ_of_le h⟩
  else
    P₂.pts ⟨k.1 - P₁.n, by omega⟩

private lemma appendPts_of_le {r s t : ℝ} (P₁ : TaggedPartition r s) (P₂ : TaggedPartition s t)
    {k : Fin (P₁.n + P₂.n + 1)} (hk : k.1 ≤ P₁.n) :
    appendPts P₁ P₂ k = P₁.pts ⟨k.1, Nat.lt_succ_of_le hk⟩ := by
  simp [appendPts, hk]

private lemma appendPts_of_ge {r s t : ℝ} (P₁ : TaggedPartition r s) (P₂ : TaggedPartition s t)
    {k : Fin (P₁.n + P₂.n + 1)} (hk : P₁.n ≤ k.1) :
    appendPts P₁ P₂ k = P₂.pts ⟨k.1 - P₁.n, by omega⟩ := by
  unfold appendPts
  split_ifs with hle
  · have hEq : k.1 = P₁.n := le_antisymm hle hk
    have h₁ : (⟨k.1, Nat.lt_succ_of_le hle⟩ : Fin (P₁.n + 1)) =
        ⟨P₁.n, Nat.lt_succ_self P₁.n⟩ := Fin.ext hEq
    have h₂ : (⟨k.1 - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = 0 := Fin.ext (by simp; omega)
    rw [h₁, P₁.right_eq, h₂, P₂.left_eq]
  · rfl

private lemma appendPts_strictMono {r s t : ℝ} (P₁ : TaggedPartition r s)
    (P₂ : TaggedPartition s t) :
    StrictMono (appendPts P₁ P₂) := by
  intro i j hij
  by_cases hi : i.1 ≤ P₁.n
  · by_cases hj : j.1 ≤ P₁.n
    · rw [appendPts_of_le P₁ P₂ hi, appendPts_of_le P₁ P₂ hj]
      exact P₁.strictMono (Fin.mk_lt_mk.mpr hij)
    · rw [appendPts_of_le P₁ P₂ hi, appendPts_of_ge P₁ P₂ (by omega)]
      calc
        P₁.pts ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ P₁.pts ⟨P₁.n, Nat.lt_succ_self P₁.n⟩ :=
          P₁.strictMono.monotone (Fin.mk_le_mk.mpr hi)
        _ = s := P₁.right_eq
        _ = P₂.pts 0 := P₂.left_eq.symm
        _ < P₂.pts ⟨j.1 - P₁.n, by omega⟩ :=
          P₂.strictMono (Fin.mk_lt_mk.mpr (by simp; omega))
  · rw [appendPts_of_ge P₁ P₂ (by omega), appendPts_of_ge P₁ P₂ (by omega)]
    exact P₂.strictMono (Fin.mk_lt_mk.mpr (by omega))

private def appendTag {r s t : ℝ} (P₁ : TaggedPartition r s) (P₂ : TaggedPartition s t)
    (i : Fin (P₁.n + P₂.n)) : ℝ :=
  if h : i.1 < P₁.n then
    P₁.tag ⟨i.1, h⟩
  else
    P₂.tag ⟨i.1 - P₁.n, by omega⟩

private lemma appendTag_mem {r s t : ℝ} (P₁ : TaggedPartition r s) (P₂ : TaggedPartition s t)
    (i : Fin (P₁.n + P₂.n)) :
    appendPts P₁ P₂ i.castSucc ≤ appendTag P₁ P₂ i ∧
      appendTag P₁ P₂ i ≤ appendPts P₁ P₂ i.succ := by
  by_cases hi : i.1 < P₁.n
  · have hleft : appendPts P₁ P₂ i.castSucc = P₁.pts (⟨i.1, hi⟩ : Fin P₁.n).castSucc :=
      appendPts_of_le P₁ P₂ (by simp; omega)
    have hright : appendPts P₁ P₂ i.succ = P₁.pts (⟨i.1, hi⟩ : Fin P₁.n).succ :=
      appendPts_of_le P₁ P₂ (by simp; omega)
    have htag : appendTag P₁ P₂ i = P₁.tag ⟨i.1, hi⟩ := by simp [appendTag, hi]
    rw [hleft, hright, htag]
    exact P₁.tag_mem ⟨i.1, hi⟩
  · have hleft : appendPts P₁ P₂ i.castSucc =
        P₂.pts (⟨i.1 - P₁.n, by omega⟩ : Fin P₂.n).castSucc := by
      rw [appendPts_of_ge P₁ P₂ (by simp; omega)]
      rfl
    have hright : appendPts P₁ P₂ i.succ =
        P₂.pts (⟨i.1 - P₁.n, by omega⟩ : Fin P₂.n).succ := by
      rw [appendPts_of_ge P₁ P₂ (by simp; omega)]
      exact congrArg P₂.pts (Fin.ext (by simp; omega))
    have htag : appendTag P₁ P₂ i = P₂.tag ⟨i.1 - P₁.n, by omega⟩ := by
      simp [appendTag, hi]
    rw [hleft, hright, htag]
    exact P₂.tag_mem ⟨i.1 - P₁.n, by omega⟩

/-- Concatenation of a tagged partition of `[r, s]` and a tagged partition of `[s, t]` into a
tagged partition of `[r, t]`. -/
def appendTaggedPartition {r s t : ℝ} (P₁ : TaggedPartition r s) (P₂ : TaggedPartition s t) :
    TaggedPartition r t where
  n := P₁.n + P₂.n
  hn := Nat.add_pos_left P₁.hn P₂.n
  pts := appendPts P₁ P₂
  strictMono := appendPts_strictMono P₁ P₂
  left_eq := by
    rw [appendPts_of_le P₁ P₂ (Nat.zero_le P₁.n)]
    exact P₁.left_eq
  right_eq := by
    rw [appendPts_of_ge P₁ P₂ (Nat.le_add_right P₁.n P₂.n)]
    have hidx : (⟨P₁.n + P₂.n - P₁.n, by omega⟩ : Fin (P₂.n + 1)) =
        ⟨P₂.n, Nat.lt_succ_self P₂.n⟩ := Fin.ext (by simp)
    rw [hidx, P₂.right_eq]
  tag := appendTag P₁ P₂
  tag_mem := appendTag_mem P₁ P₂

@[simp]
theorem appendTaggedPartition_n {r s t : ℝ} (P₁ : TaggedPartition r s)
    (P₂ : TaggedPartition s t) :
    (appendTaggedPartition P₁ P₂).n = P₁.n + P₂.n := by
  rfl

/-- Given a gauge `δ` on `[a, b]`, a tagged partition `P` is *`δ`-fine* if
`[P.left i, P.right i] ⊆ [P.tag i - δ (P.tag i), P.tag i + δ (P.tag i)]` for every `i`. -/
@[expose]
def IsFinePartition {a b : ℝ} (P : TaggedPartition a b) (δ : ℝ → ℝ) : Prop :=
  ∀ i : Fin P.n,
    Set.Icc (P.left i) (P.right i) ⊆
      Set.Icc (P.tag i - δ (P.tag i)) (P.tag i + δ (P.tag i))

theorem isFinePartition_def {a b : ℝ} (P : TaggedPartition a b) (δ : ℝ → ℝ) :
    IsFinePartition P δ ↔
      ∀ i : Fin P.n,
        Set.Icc (P.left i) (P.right i) ⊆
          Set.Icc (P.tag i - δ (P.tag i)) (P.tag i + δ (P.tag i)) :=
  Iff.rfl

@[simp]
theorem isFinePartition_iff {a b : ℝ} (P : TaggedPartition a b) (δ : ℝ → ℝ) :
    IsFinePartition P δ ↔
      ∀ i : Fin P.n,
        Set.Icc (P.left i) (P.right i) ⊆
          Set.Icc (P.tag i - δ (P.tag i)) (P.tag i + δ (P.tag i)) :=
  Iff.rfl

/-- A single-interval tagged partition of `[r, s]` with tag `x` is `δ`-fine whenever
`[r, s] ⊆ [x - δ(x), x + δ(x)]`. -/
theorem isFinePartition_single {r s : ℝ} {hrs : r < s} {x : ℝ} {hx : x ∈ Set.Icc r s}
    {δ : ℝ → ℝ} (hsub : Set.Icc r s ⊆ Set.Icc (x - δ x) (x + δ x)) :
    IsFinePartition (VariableWiener.TaggedPartition.single hrs x hx) δ := by
  intro i
  simpa using hsub

/-- Concatenating two `δ`-fine tagged partitions produces a `δ`-fine tagged partition. -/
theorem isFinePartition_append {r s t : ℝ} {P₁ : TaggedPartition r s}
    {P₂ : TaggedPartition s t} {δ : ℝ → ℝ}
    (h₁ : IsFinePartition P₁ δ) (h₂ : IsFinePartition P₂ δ) :
    IsFinePartition (appendTaggedPartition P₁ P₂) δ := by
  rintro ⟨i, hi_lt⟩
  change i < P₁.n + P₂.n at hi_lt
  let j : Fin (P₁.n + P₂.n) := ⟨i, hi_lt⟩
  change Set.Icc (appendPts P₁ P₂ j.castSucc) (appendPts P₁ P₂ j.succ) ⊆
    Set.Icc (appendTag P₁ P₂ j - δ (appendTag P₁ P₂ j))
      (appendTag P₁ P₂ j + δ (appendTag P₁ P₂ j))
  by_cases hi : j.1 < P₁.n
  · have hleft : appendPts P₁ P₂ j.castSucc = P₁.left ⟨j.1, hi⟩ :=
      appendPts_of_le P₁ P₂ (by simp; omega)
    have hright : appendPts P₁ P₂ j.succ = P₁.right ⟨j.1, hi⟩ :=
      appendPts_of_le P₁ P₂ (by simp; omega)
    have htag : appendTag P₁ P₂ j = P₁.tag ⟨j.1, hi⟩ := by simp [appendTag, hi]
    rw [hleft, hright, htag]
    exact h₁ ⟨j.1, hi⟩
  · have hleft : appendPts P₁ P₂ j.castSucc = P₂.left ⟨j.1 - P₁.n, by omega⟩ := by
      rw [appendPts_of_ge P₁ P₂ (by simp; omega)]
      rfl
    have hright : appendPts P₁ P₂ j.succ = P₂.right ⟨j.1 - P₁.n, by omega⟩ := by
      rw [appendPts_of_ge P₁ P₂ (by simp; omega)]
      exact congrArg P₂.pts (Fin.ext (by simp; omega))
    have htag : appendTag P₁ P₂ j = P₂.tag ⟨j.1 - P₁.n, by omega⟩ := by
      simp [appendTag, hi]
    rw [hleft, hright, htag]
    exact h₂ ⟨j.1 - P₁.n, by omega⟩

/-- The interval family `ℐ = {I ⊆ [a, b] | there exists a δ-fine partition of I}` used in
Faure's proof of Cousin's theorem. -/
@[expose]
def cousinFamily (a b : ℝ) (δ : ℝ → ℝ) : Set (Set ℝ) :=
  {I | I ⊆ Set.Icc a b ∧
    ∃ (r s : ℝ) (P : TaggedPartition r s), I = Set.Icc r s ∧ IsFinePartition P δ}

theorem cousinFamily_def (a b : ℝ) (δ : ℝ → ℝ) :
    cousinFamily a b δ =
      {I | I ⊆ Set.Icc a b ∧
        ∃ (r s : ℝ) (P : TaggedPartition r s), I = Set.Icc r s ∧ IsFinePartition P δ} :=
  rfl

@[simp]
theorem mem_cousinFamily_iff {a b : ℝ} {δ : ℝ → ℝ} {I : Set ℝ} :
    I ∈ cousinFamily a b δ ↔
      I ⊆ Set.Icc a b ∧
        ∃ (r s : ℝ) (P : TaggedPartition r s), I = Set.Icc r s ∧ IsFinePartition P δ :=
  Iff.rfl

private lemma Icc_eq_Icc_iff {r₁ s₁ r₂ s₂ : ℝ} (h₁ : r₁ < s₁) :
    Set.Icc r₁ s₁ = Set.Icc r₂ s₂ ↔ r₁ = r₂ ∧ s₁ = s₂ := by
  constructor
  · intro heq
    have h₁_ne : (Set.Icc r₁ s₁).Nonempty := ⟨r₁, Set.left_mem_Icc.mpr h₁.le⟩
    have h₂_ne : (Set.Icc r₂ s₂).Nonempty := heq ▸ h₁_ne
    have h₂_le : r₂ ≤ s₂ := Set.nonempty_Icc.mp h₂_ne
    have hinf : sInf (Set.Icc r₁ s₁) = sInf (Set.Icc r₂ s₂) := congrArg sInf heq
    have hsup : sSup (Set.Icc r₁ s₁) = sSup (Set.Icc r₂ s₂) := congrArg sSup heq
    rw [csInf_Icc h₁.le, csInf_Icc h₂_le] at hinf
    rw [csSup_Icc h₁.le, csSup_Icc h₂_le] at hsup
    exact ⟨hinf, hsup⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma exists_fine_partition_of_Icc_mem_cousinFamily {a b r s : ℝ} {δ : ℝ → ℝ}
    (hrs : r < s) (hmem : Set.Icc r s ∈ cousinFamily a b δ) :
    ∃ P : TaggedPartition r s, IsFinePartition P δ := by
  obtain ⟨_, r', s', P', heq, hfine⟩ := hmem
  obtain ⟨hr_eq, hs_eq⟩ := (Icc_eq_Icc_iff hrs).mp heq
  subst hr_eq
  subst hs_eq
  exact ⟨P', hfine⟩

private lemma cousinFamily_isAdditiveOn (a b : ℝ) (δ : ℝ → ℝ) :
    IsAdditiveOn a b (cousinFamily a b δ) := by
  intro r s t har hrs hst htb hrs_mem hst_mem
  have ⟨_, r₁, s₁, P₁, heq₁, _⟩ := hrs_mem
  have ⟨_, s₂, t₂, P₂, heq₂, _⟩ := hst_mem
  have hrs_lt : r < s := by
    have hlt₁ := P₁.hab
    obtain ⟨hr_eq, hs_eq⟩ := (Icc_eq_Icc_iff hlt₁).mp heq₁.symm
    subst hr_eq
    subst hs_eq
    exact hlt₁
  have hst_lt : s < t := by
    have hlt₂ := P₂.hab
    obtain ⟨hs_eq, ht_eq⟩ := (Icc_eq_Icc_iff hlt₂).mp heq₂.symm
    subst hs_eq
    subst ht_eq
    exact hlt₂
  obtain ⟨Q₁, hQ₁⟩ := exists_fine_partition_of_Icc_mem_cousinFamily hrs_lt hrs_mem
  obtain ⟨Q₂, hQ₂⟩ := exists_fine_partition_of_Icc_mem_cousinFamily hst_lt hst_mem
  exact ⟨Set.Icc_subset_Icc har htb, r, t, appendTaggedPartition Q₁ Q₂, rfl,
    isFinePartition_append hQ₁ hQ₂⟩

private lemma cousinFamily_hasLeftLocalProperty {a b : ℝ} {δ : ℝ → ℝ} (hδ : IsGaugeOn a b δ) :
    HasLeftLocalProperty a b (cousinFamily a b δ) := by
  intro s hs
  have hs_icc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
  set η := min (δ s) (s - a)
  have hη_pos : 0 < η := lt_min (hδ s hs_icc) (sub_pos.mpr hs.1)
  refine ⟨η, hη_pos, min_le_right _ _, ?_⟩
  intro r hr
  have hrs : r < s := hr.2
  have hsub : Set.Icc r s ⊆ Set.Icc (s - δ s) (s + δ s) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hη_le_δ : η ≤ δ s := min_le_left _ _
      linarith [hr.1, hx.1]
    · have hδs_pos : 0 < δ s := hδ s hs_icc
      linarith [hx.2]
  refine ⟨Set.Icc_subset_Icc (by linarith [hr.1, min_le_right (δ s) (s - a)]) hs.2,
    r, s, VariableWiener.TaggedPartition.single hrs s (Set.right_mem_Icc.mpr hrs.le), rfl,
    isFinePartition_single hsub⟩

private lemma cousinFamily_hasRightLocalProperty {a b : ℝ} {δ : ℝ → ℝ} (hδ : IsGaugeOn a b δ) :
    HasRightLocalProperty a b (cousinFamily a b δ) := by
  intro s hs
  have hs_icc : s ∈ Set.Icc a b := ⟨hs.1, hs.2.le⟩
  set η := min (δ s) (b - s)
  have hη_pos : 0 < η := lt_min (hδ s hs_icc) (sub_pos.mpr hs.2)
  refine ⟨η, hη_pos, min_le_right _ _, ?_⟩
  intro t ht
  have hst : s < t := ht.1
  have hsub : Set.Icc s t ⊆ Set.Icc (s - δ s) (s + δ s) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hδs_pos : 0 < δ s := hδ s hs_icc
      linarith [hx.1]
    · have hη_le_δ : η ≤ δ s := min_le_left _ _
      linarith [ht.2, hx.2]
  refine ⟨Set.Icc_subset_Icc hs.1 (by linarith [ht.2, min_le_right (δ s) (b - s)]),
    s, t, VariableWiener.TaggedPartition.single hst s (Set.left_mem_Icc.mpr hst.le), rfl,
    isFinePartition_single hsub⟩

/-- **Cousin's Theorem** (`arXiv:2209.12682v1`): for every gauge `δ` on `[a, b]` (`a < b`),
there exists a `δ`-fine tagged partition of `[a, b]`. -/
theorem cousinTheorem {a b : ℝ} (hab : a < b) {δ : ℝ → ℝ} (hδ : IsGaugeOn a b δ) :
    ∃ P : TaggedPartition a b, IsFinePartition P δ := by
  have hab_in : Set.Icc a b ∈ cousinFamily a b δ :=
    keyLemma_of_rightLocal hab
      (cousinFamily_isAdditiveOn a b δ)
      (cousinFamily_hasLeftLocalProperty hδ)
      (cousinFamily_hasRightLocalProperty hδ)
  exact exists_fine_partition_of_Icc_mem_cousinFamily hab hab_in

/-- Subtype-gauge formulation of Cousin's theorem for `δ : Set.Icc a b → ℝ`. -/
theorem cousinTheorem_subtype {a b : ℝ} (hab : a < b) {δ : Set.Icc a b → ℝ}
    (hδ : ∀ x : Set.Icc a b, 0 < δ x) :
    ∃ P : TaggedPartition a b,
      ∀ i : Fin P.n,
        Set.Icc (P.left i) (P.right i) ⊆
          Set.Icc (P.tag i - δ ⟨P.tag i, P.tag_mem_Icc i⟩)
            (P.tag i + δ ⟨P.tag i, P.tag_mem_Icc i⟩) := by
  classical
  let δ' : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc a b then δ ⟨x, hx⟩ else 1
  have hδ'_val : ∀ {x : ℝ} (hx : x ∈ Set.Icc a b), δ' x = δ ⟨x, hx⟩ := by
    intro x hx
    dsimp only [δ']
    split_ifs
    rfl
  have hδ' : IsGaugeOn a b δ' := by
    intro x hx
    rw [hδ'_val hx]
    exact hδ ⟨x, hx⟩
  obtain ⟨P, hP⟩ := cousinTheorem hab hδ'
  refine ⟨P, fun i ↦ ?_⟩
  have htag := P.tag_mem_Icc i
  have hPi := hP i
  rwa [hδ'_val htag] at hPi

/-- Unconditional non-degenerate joint-hypothesis witness for `cousinTheorem` on `[0, 1]` with
the non-constant gauge `δ x = (x + 1) / 8`, showing that a `δ`-fine partition exists and
necessarily has at least two subintervals (`2 ≤ P.n`). -/
theorem cousinTheorem_nonvacuous :
    let δ : ℝ → ℝ := fun x ↦ (x + 1) / 8
    IsGaugeOn 0 1 δ ∧ ∃ P : TaggedPartition 0 1, IsFinePartition P δ ∧ 2 ≤ P.n := by
  intro δ
  have hδ : IsGaugeOn 0 1 δ := by
    intro x hx
    dsimp only [δ]
    linarith [hx.1]
  obtain ⟨P, hP⟩ := cousinTheorem (zero_lt_one : (0 : ℝ) < 1) hδ
  refine ⟨hδ, P, hP, ?_⟩
  by_contra hlt
  have hn1 : P.n = 1 := by
    have := P.hn
    omega
  let i : Fin P.n := ⟨0, P.hn⟩
  have hleft : P.left i = 0 := P.left_eq
  have hright : P.right i = 1 := by
    have hidx : i.succ = ⟨P.n, Nat.lt_succ_self P.n⟩ := Fin.ext (by simp [i, hn1])
    change P.pts i.succ = 1
    rw [hidx, P.right_eq]
  have hsub := hP i
  rw [hleft, hright] at hsub
  have h0 := hsub (Set.left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
  have h1 := hsub (Set.right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
  have htag := P.tag_mem_Icc i
  dsimp only [δ] at h0 h1
  linarith [h0.1, h1.2, htag.1, htag.2]

end Papers.arxiv_2209_12682
