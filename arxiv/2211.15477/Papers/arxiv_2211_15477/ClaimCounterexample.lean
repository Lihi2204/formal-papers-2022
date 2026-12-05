/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Bożyk, Oscar Defrain, Karolina
   Okrasa, Michał Pilipczuk, "On digraphs without onion star immersions", arXiv:2211.15477 (v1),
   https://arxiv.org/abs/2211.15477v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15477.ClaimCounterexampleDefs

/-!
# Counterexample to the Literal Untrimmed `cla:paths` Claim

This module analyzes the explicit family of finite loopless multidigraphs
`Papers.arxiv_2211_15477.untrimmedCounterexHom k` (for `k : ℕ`, used with `2 ≤ k`, defined in
`Papers.arxiv_2211_15477.ClaimCounterexampleDefs`) refuting the literal statement of
`\label{cla:paths}` in `wc-lemma.tex:129-137` when the paths
`P_1, P_2 ∈ S'` used to trim `Q'` are taken **untrimmed** rather than trimmed to
`Pbar_1, Pbar_2 ∈ Sbar'`.

For every `k ≥ 2`, the multidigraph `Papers.arxiv_2211_15477.untrimmedCounterexHom k` contains:
* a root vertex `UntrimmedCounterexVertex.root` (`x`) and a simple path `qWalk` (`Q`) ending at
  `root`;
* `k` pairwise arc-disjoint simple paths `untrimmedOutWalk i` (`P_i ∈ S'`) starting at `root`,
  each crossing `qWalk` at a unique arc `v1 i (k - 1) → qMid i`, whose strict prefix before
  that crossing is `trimmedOutWalk i` (`Pbar_i ∈ Sbar'`);
* `k` pairwise arc-disjoint simple paths `inWalk j` (`R_j ∈ Q'`) ending at `root` and
  arc-disjoint from `qWalk`, such that `(trimmedOutWalk, inWalk)` is well-crossing (every
  `trimmedOutWalk i` shares `u1 i j → v1 i j` with `inWalk j`).

However, after passing `qMid i`, every untrimmed path `untrimmedOutWalk i` also traverses
`u2 i j → v2 i j` on every `inWalk j` strictly after all `u1`/`v1` crossings. Consequently, for
any `i₁, i₂, j : Fin k`, the `<_{inWalk j}`-maximum arc `m` of
`(A(untrimmedOutWalk i₁) ∪ A(untrimmedOutWalk i₂)) ∩ A(inWalk j)` lies at or after
`u2 i₁ j → v2 i₁ j`, so `(inWalk j).suffixAfter hm` is completely arc-disjoint from every
`trimmedOutWalk i`, refuting the literal untrimmed `\label{cla:paths}` for all `k ≥ 2` and
all `n ≥ 1`.

## Main declarations

* `Papers.arxiv_2211_15477.qCrossingArc_mem_qWalk`,
  `Papers.arxiv_2211_15477.crossArc1_mem_trimmedOutWalk`,
  `Papers.arxiv_2211_15477.crossArc1_mem_untrimmedOutWalk`,
  `Papers.arxiv_2211_15477.crossArc2_mem_untrimmedOutWalk`,
  `Papers.arxiv_2211_15477.qCrossingArc_mem_untrimmedOutWalk`.
* `Papers.arxiv_2211_15477.untrimmedOutWalk_arrows_disjoint`,
  `Papers.arxiv_2211_15477.trimmedOutWalk_arrows_disjoint`,
  `Papers.arxiv_2211_15477.trimmedOutWalk_disjoint_qWalk`,
  `Papers.arxiv_2211_15477.eq_qCrossingArc_of_mem_untrimmedOutWalk_of_mem_qWalk`,
  `Papers.arxiv_2211_15477.prefixBefore_untrimmedOutWalk_eq`.
* `Papers.arxiv_2211_15477.crossArc1_mem_inWalk`,
  `Papers.arxiv_2211_15477.crossArc2_mem_inWalk`,
  `Papers.arxiv_2211_15477.inWalk_arrows_disjoint`,
  `Papers.arxiv_2211_15477.inWalk_disjoint_qWalk`,
  `Papers.arxiv_2211_15477.trimmedOutWalk_not_disjoint_inWalk`.
* `Papers.arxiv_2211_15477.untrimmedCommonArcs`,
  `Papers.arxiv_2211_15477.untrimmedClaimCounterexample_disjoint_suffix`,
  `Papers.arxiv_2211_15477.untrimmedClaimCounterexample_exists_max_disjoint`,
  `Papers.arxiv_2211_15477.not_exists_trimmedOutWalk_crossing_suffix`,
  `Papers.arxiv_2211_15477.untrimmedClaimCounterexample_refutes_claim`.

## Source correspondence

* `wc-lemma.tex`, lines 129–137:
  `Papers.arxiv_2211_15477.untrimmedClaimCounterexample_disjoint_suffix` and
  `Papers.arxiv_2211_15477.untrimmedClaimCounterexample_refutes_claim`.

## Formalization notes

Formalization note for `wc-lemma.tex:129-137`:
1. **Location**: `wc-lemma.tex`, lines 129–137 (`trimmedQ'(P_1, P_2)` and `\label{cla:paths}`).
2. **Untrimmed vs. trimmed suffix**: The definition of `trimmedQ'(P_1, P_2)` trims each `R ∈ Q'`
   after the `<_R`-latest arc shared with the *untrimmed* paths `P_1, P_2 ∈ S'`, rather than with
   their trimmed prefixes `Pbar_1, Pbar_2 ∈ Sbar'`. As a result, arcs of `P_1 \ Pbar_1` or
   `P_2 \ Pbar_2` lying later on `R` can eliminate all crossings between `Sbar'` and
   `trimmedQ'(P_1, P_2)`.
3. **Counterexample**: Formalized in this file
   (`Papers.arxiv_2211_15477.untrimmedCounterexHom k` for all `k ≥ 2` and all `n ≥ 1`).
4. **Repair**: Trim `Q'` with respect to the trimmed prefixes `Pbar_1, Pbar_2 ∈ Sbar'` (matching
   line 144 of the proof of `\label{cla:paths}`), noting that the onion constructed in lines
   173–177 only uses `P_2(→ e_2) = Pbar_2`, `P_1(→ e_1]`, and subwalks of `Q` (all disjoint from
   `Q'`, except possibly `e_1` which lies on `Q̄` and is already disjoint from `Q'`).
-/

public section

namespace Papers.arxiv_2211_15477

open TauCeti Finset

/-! ### Disjointness, Trimming, and Refutation of the Untrimmed Claim -/

section Counterexample

private def targetRow {k : ℕ} : UntrimmedCounterexVertex k → Option (Fin k)
  | .u1 i _ | .v1 i _ | .qMid i | .u2 i _ | .v2 i _ => some i
  | .root => none

private def sourceCol {k : ℕ} : UntrimmedCounterexVertex k → Option (Fin k)
  | .u1 _ j | .v1 _ j | .u2 _ j | .v2 _ j => some j
  | .root | .qMid _ => none

private lemma qCrossingArc_mem_qWalkTo {k : ℕ} (hk : 0 < k) :
    ∀ (i : ℕ) (hi : i < k) (r : Fin k), r.val ≤ i →
      qCrossingArc r ∈ (qWalkTo hk i hi).arrows
  | 0, hi, r, hr => by
      have hr0 : r = ⟨0, hi⟩ := Fin.ext (Nat.eq_zero_of_le_zero hr)
      subst hr0
      rw [qWalkTo_zero]
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton]
      rfl
  | i + 1, hi, r, hr => by
      rw [qWalkTo_succ]
      rw [mem_arrows_cons_cons]
      rcases Nat.lt_or_eq_of_le hr with hlt | heq
      · exact Or.inl (qCrossingArc_mem_qWalkTo hk i (Nat.lt_of_succ_lt hi) r
          (Nat.lt_succ_iff.1 hlt))
      · have hr' : r = ⟨i + 1, hi⟩ := Fin.ext heq
        subst hr'
        exact Or.inr (Or.inr rfl)

/-- For every `i : Fin k`, `qCrossingArc i` lies on `qWalk i.pos`. -/
theorem qCrossingArc_mem_qWalk {k : ℕ} (i : Fin k) :
    qCrossingArc i ∈ (qWalk i.pos).arrows := by
  rw [qWalk_def]
  rw [ArrowWalk.arrows_cons, List.mem_append]
  exact Or.inl (qCrossingArc_mem_qWalkTo i.pos (k - 1) (Nat.sub_lt i.pos zero_lt_one) i
    (Nat.le_sub_one_of_lt i.isLt))

private lemma mem_arrows_qWalkTo {k : ℕ} (hk : 0 < k) :
    ∀ (i : ℕ) (hi : i < k) {a : Σ u w, untrimmedCounterexHom k u w},
      a ∈ (qWalkTo hk i hi).arrows →
      (∃ r : Fin k, a = qCrossingArc r) ∨
      (∃ r r' : Fin k, a.1 = .qMid r ∧ a.2.1 = .v1 r' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)
  | 0, hi, a, ha => by
      rw [qWalkTo_zero] at ha
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton] at ha
      subst ha
      exact Or.inl ⟨⟨0, hi⟩, rfl⟩
  | i + 1, hi, a, ha => by
      rw [qWalkTo_succ] at ha
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
        List.mem_singleton, List.mem_singleton] at ha
      rcases ha with (ha | rfl) | rfl
      · exact mem_arrows_qWalkTo hk i (Nat.lt_of_succ_lt hi) ha
      · exact Or.inr ⟨⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩, rfl, rfl⟩
      · exact Or.inl ⟨⟨i + 1, hi⟩, rfl⟩

private lemma mem_arrows_qWalk {k : ℕ} (hk : 0 < k)
    {a : Σ u w, untrimmedCounterexHom k u w} (ha : a ∈ (qWalk hk).arrows) :
    (∃ r : Fin k, a = qCrossingArc r) ∨
    (∃ r : Fin k, a.1 = .qMid r ∧
      (a.2.1 = .root ∨ ∃ r' : Fin k, a.2.1 = .v1 r' ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)) := by
  rw [qWalk_def] at ha
  rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · rcases mem_arrows_qWalkTo hk (k - 1) (Nat.sub_lt hk zero_lt_one) ha with
        ⟨r, hr⟩ | ⟨r, r', h₁, h₂⟩
    · exact Or.inl ⟨r, hr⟩
    · exact Or.inr ⟨r, h₁, Or.inr ⟨r', h₂⟩⟩
  · exact Or.inr ⟨⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, rfl, Or.inl rfl⟩

private lemma mem_arrows_trimmedOutPrefix {k : ℕ} (i : Fin k) :
    ∀ (j : ℕ) (hj : j < k) {a : Σ u w, untrimmedCounterexHom k u w},
      a ∈ (trimmedOutPrefix i j hj).arrows →
      (a.1 = .root ∨ ∃ c : Fin k, a.1 = .u1 i c ∨ a.1 = .v1 i c) ∧
      (∃ c : Fin k, a.2.1 = .u1 i c ∨ a.2.1 = .v1 i c)
  | 0, hj, a, ha => by
      rw [trimmedOutPrefix_zero] at ha
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_append, List.mem_singleton, List.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨Or.inl rfl, ⟨⟨0, hj⟩, Or.inl rfl⟩⟩
      · exact ⟨Or.inr ⟨⟨0, hj⟩, Or.inl rfl⟩, ⟨⟨0, hj⟩, Or.inr rfl⟩⟩
  | j + 1, hj, a, ha => by
      rw [trimmedOutPrefix_succ] at ha
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
        List.mem_singleton, List.mem_singleton] at ha
      rcases ha with (ha | rfl) | rfl
      · exact mem_arrows_trimmedOutPrefix i j (Nat.lt_of_succ_lt hj) ha
      · exact ⟨Or.inr ⟨⟨j, Nat.lt_of_succ_lt hj⟩, Or.inr rfl⟩, ⟨⟨j + 1, hj⟩, Or.inl rfl⟩⟩
      · exact ⟨Or.inr ⟨⟨j + 1, hj⟩, Or.inl rfl⟩, ⟨⟨j + 1, hj⟩, Or.inr rfl⟩⟩

private lemma crossArc1_mem_trimmedOutPrefix {k : ℕ} (i : Fin k) :
    ∀ (j : ℕ) (hj : j < k) (c : Fin k), c.val ≤ j →
      crossArc1 i c ∈ (trimmedOutPrefix i j hj).arrows
  | 0, hj, c, hc => by
      have hc0 : c = ⟨0, hj⟩ := Fin.ext (Nat.eq_zero_of_le_zero hc)
      subst hc0
      rw [trimmedOutPrefix_zero]
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_append, List.mem_singleton]
      exact Or.inr (List.mem_singleton.2 rfl)
  | j + 1, hj, c, hc => by
      rw [trimmedOutPrefix_succ]
      rw [mem_arrows_cons_cons]
      rcases Nat.lt_or_eq_of_le hc with hlt | heq
      · exact Or.inl (crossArc1_mem_trimmedOutPrefix i j (Nat.lt_of_succ_lt hj) c
          (Nat.lt_succ_iff.1 hlt))
      · have hc' : c = ⟨j + 1, hj⟩ := Fin.ext heq
        subst hc'
        exact Or.inr (Or.inr rfl)

/-- For all `i, j : Fin k`, `crossArc1 i j` lies on `trimmedOutWalk i`. -/
theorem crossArc1_mem_trimmedOutWalk {k : ℕ} (i j : Fin k) :
    crossArc1 i j ∈ (trimmedOutWalk i).arrows :=
  crossArc1_mem_trimmedOutPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) j
    (Nat.le_sub_one_of_lt j.isLt)

private lemma mem_arrows_outTailPrefix {k : ℕ} (i : Fin k) :
    ∀ (j : ℕ) (hj : j < k) {a : Σ u w, untrimmedCounterexHom k u w},
      a ∈ (outTailPrefix i j hj).arrows →
      ∃ c : Fin k, a.2.1 = .u2 i c ∨ a.2.1 = .v2 i c
  | 0, hj, a, ha => by
      rw [outTailPrefix_zero] at ha
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_append, List.mem_singleton, List.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨⟨0, hj⟩, Or.inl rfl⟩
      · exact ⟨⟨0, hj⟩, Or.inr rfl⟩
  | j + 1, hj, a, ha => by
      rw [outTailPrefix_succ] at ha
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
        List.mem_singleton, List.mem_singleton] at ha
      rcases ha with (ha | rfl) | rfl
      · exact mem_arrows_outTailPrefix i j (Nat.lt_of_succ_lt hj) ha
      · exact ⟨⟨j + 1, hj⟩, Or.inl rfl⟩
      · exact ⟨⟨j + 1, hj⟩, Or.inr rfl⟩

private lemma crossArc2_mem_outTailPrefix {k : ℕ} (i : Fin k) :
    ∀ (j : ℕ) (hj : j < k) (c : Fin k), c.val ≤ j →
      crossArc2 i c ∈ (outTailPrefix i j hj).arrows
  | 0, hj, c, hc => by
      have hc0 : c = ⟨0, hj⟩ := Fin.ext (Nat.eq_zero_of_le_zero hc)
      subst hc0
      rw [outTailPrefix_zero]
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
        List.mem_append, List.mem_singleton]
      exact Or.inr (List.mem_singleton.2 rfl)
  | j + 1, hj, c, hc => by
      rw [outTailPrefix_succ]
      rw [mem_arrows_cons_cons]
      rcases Nat.lt_or_eq_of_le hc with hlt | heq
      · exact Or.inl (crossArc2_mem_outTailPrefix i j (Nat.lt_of_succ_lt hj) c
          (Nat.lt_succ_iff.1 hlt))
      · have hc' : c = ⟨j + 1, hj⟩ := Fin.ext heq
        subst hc'
        exact Or.inr (Or.inr rfl)

/-- For all `i, j : Fin k`, `crossArc1 i j` lies on `untrimmedOutWalk i`. -/
theorem crossArc1_mem_untrimmedOutWalk {k : ℕ} (i j : Fin k) :
    crossArc1 i j ∈ (untrimmedOutWalk i).arrows := by
  rw [untrimmedOutWalk_def]
  rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (crossArc1_mem_trimmedOutWalk i j))

/-- For all `i, j : Fin k`, `crossArc2 i j` lies on `untrimmedOutWalk i`. -/
theorem crossArc2_mem_untrimmedOutWalk {k : ℕ} (i j : Fin k) :
    crossArc2 i j ∈ (untrimmedOutWalk i).arrows := by
  rw [untrimmedOutWalk_def, outTailWalk_def]
  rw [ArrowWalk.arrows_comp, List.mem_append]
  exact Or.inr (crossArc2_mem_outTailPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) j
    (Nat.le_sub_one_of_lt j.isLt))

/-- For every `i : Fin k`, `qCrossingArc i` lies on `untrimmedOutWalk i`. -/
theorem qCrossingArc_mem_untrimmedOutWalk {k : ℕ} (i : Fin k) :
    qCrossingArc i ∈ (untrimmedOutWalk i).arrows := by
  rw [untrimmedOutWalk_def]
  rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
    List.mem_singleton]
  exact Or.inl (Or.inr rfl)

private lemma targetRow_eq_of_mem_untrimmedOutWalk {k : ℕ} (i : Fin k)
    {a : Σ u w, untrimmedCounterexHom k u w} (ha : a ∈ (untrimmedOutWalk i).arrows) :
    targetRow a.2.1 = some i := by
  rw [untrimmedOutWalk_def, outTailWalk_def] at ha
  rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
    List.mem_singleton] at ha
  rcases ha with (ha | rfl) | ha
  · obtain ⟨_, ⟨_, h | h⟩⟩ :=
        mem_arrows_trimmedOutPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) ha <;>
      rw [h] <;> rfl
  · rfl
  · obtain ⟨_, h | h⟩ :=
        mem_arrows_outTailPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) ha <;>
      rw [h] <;> rfl

/-- The untrimmed outgoing paths `untrimmedOutWalk i` are pairwise arrow-disjoint. -/
theorem untrimmedOutWalk_arrows_disjoint {k : ℕ} {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    (untrimmedOutWalk i₁).arrows.Disjoint (untrimmedOutWalk i₂).arrows := by
  intro a ha₁ ha₂
  have h1 := targetRow_eq_of_mem_untrimmedOutWalk i₁ ha₁
  have h2 := targetRow_eq_of_mem_untrimmedOutWalk i₂ ha₂
  exact hne (Option.some.inj (h1.symm.trans h2))

/-- The trimmed outgoing paths `trimmedOutWalk i` are pairwise arrow-disjoint. -/
theorem trimmedOutWalk_arrows_disjoint {k : ℕ} {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    (trimmedOutWalk i₁).arrows.Disjoint (trimmedOutWalk i₂).arrows := by
  intro a ha₁ ha₂
  have hsub : ∀ i : Fin k, (trimmedOutWalk i).arrows ⊆ (untrimmedOutWalk i).arrows := fun i ↦ by
    rw [untrimmedOutWalk_def]
    rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons]
    exact List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)
  exact untrimmedOutWalk_arrows_disjoint hne (hsub i₁ ha₁) (hsub i₂ ha₂)

/-- Every trimmed path `trimmedOutWalk i` is arrow-disjoint from `qWalk hk`. -/
theorem trimmedOutWalk_disjoint_qWalk {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (trimmedOutWalk i).arrows.Disjoint (qWalk hk).arrows := by
  intro a ha₁ ha₂
  obtain ⟨h1, ⟨_, h2 | h2⟩⟩ :=
    mem_arrows_trimmedOutPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) ha₁
  · rcases mem_arrows_qWalk hk ha₂ with ⟨_, rfl⟩ | ⟨_, hq1, _⟩
    · cases h2
    · rcases h1 with h1 | ⟨_, h1 | h1⟩ <;> [exact absurd hq1 (by rw [h1]; simp);
        exact absurd hq1 (by rw [h1]; simp); exact absurd hq1 (by rw [h1]; simp)]
  · rcases mem_arrows_qWalk hk ha₂ with ⟨_, rfl⟩ | ⟨_, hq1, _⟩
    · cases h2
    · rcases h1 with h1 | ⟨_, h1 | h1⟩ <;> [exact absurd hq1 (by rw [h1]; simp);
        exact absurd hq1 (by rw [h1]; simp); exact absurd hq1 (by rw [h1]; simp)]

/-- `qCrossingArc i` is the unique arc shared by `untrimmedOutWalk i` and `qWalk hk`. -/
theorem eq_qCrossingArc_of_mem_untrimmedOutWalk_of_mem_qWalk {k : ℕ} (hk : 0 < k) (i : Fin k)
    {a : Σ u w, untrimmedCounterexHom k u w}
    (ha₁ : a ∈ (untrimmedOutWalk i).arrows) (ha₂ : a ∈ (qWalk hk).arrows) :
    a = qCrossingArc i := by
  rw [untrimmedOutWalk_def, outTailWalk_def] at ha₁
  rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
    List.mem_singleton] at ha₁
  rcases ha₁ with (ha₁ | rfl) | ha₁
  · exact (trimmedOutWalk_disjoint_qWalk hk i ha₁ ha₂).elim
  · rfl
  · obtain ⟨_, ha₁⟩ := mem_arrows_outTailPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) ha₁
    rcases mem_arrows_qWalk hk ha₂ with ⟨_, rfl⟩ | ⟨_, _, hq | ⟨_, hq⟩⟩
    · rcases ha₁ with h | h <;> cases h
    · rcases ha₁ with h | h <;> rw [hq] at h <;> cases h
    · rcases ha₁ with h | h <;> rw [hq] at h <;> cases h

/-- Trimming `untrimmedOutWalk i` strictly before its unique crossing with `qWalk` yields
`trimmedOutWalk i`. -/
theorem prefixBefore_untrimmedOutWalk_eq {k : ℕ} (i : Fin k) :
    (untrimmedOutWalk i).prefixBefore (qCrossingArc_mem_untrimmedOutWalk i) =
      trimmedOutWalk i := by
  have heq : untrimmedOutWalk i = (trimmedOutWalk i).comp
      (((ArrowWalk.nil _).cons (qStepDownArc i)).comp (outTailWalk i)) := by
    apply ArrowWalk.arrows_injective
    rw [untrimmedOutWalk_def]
    rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp,
      ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.append_assoc]
  have hpre := (ArrowWalk.prefixBefore_comp_suffixFrom (untrimmedOutWalk i)
    (qCrossingArc_mem_untrimmedOutWalk i)).symm
  rw [ArrowWalk.suffixFrom_def] at hpre
  exact ((untrimmedOutWalk_isPath i).isTrail.split_unique hpre heq).1

private lemma mem_arrows_inWalk1 {k : ℕ} (j : Fin k) :
    ∀ (i : ℕ) (hi : i < k) {a : Σ u w, untrimmedCounterexHom k u w},
      a ∈ (inWalk1 j i hi).arrows →
      ∃ r : Fin k, a.1 = .u1 r j ∨ a.1 = .v1 r j
  | 0, hi, a, ha => by
      rw [inWalk1_zero] at ha
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton] at ha
      subst ha
      exact ⟨⟨0, hi⟩, Or.inl rfl⟩
  | i + 1, hi, a, ha => by
      rw [inWalk1_succ] at ha
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
        List.mem_singleton, List.mem_singleton] at ha
      rcases ha with (ha | rfl) | rfl
      · exact mem_arrows_inWalk1 j i (Nat.lt_of_succ_lt hi) ha
      · exact ⟨⟨i, Nat.lt_of_succ_lt hi⟩, Or.inr rfl⟩
      · exact ⟨⟨i + 1, hi⟩, Or.inl rfl⟩

private lemma crossArc1_mem_inWalk1 {k : ℕ} (j : Fin k) :
    ∀ (i : ℕ) (hi : i < k) (r : Fin k), r.val ≤ i →
      crossArc1 r j ∈ (inWalk1 j i hi).arrows
  | 0, hi, r, hr => by
      have hr0 : r = ⟨0, hi⟩ := Fin.ext (Nat.eq_zero_of_le_zero hr)
      subst hr0
      rw [inWalk1_zero]
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton]
      rfl
  | i + 1, hi, r, hr => by
      rw [inWalk1_succ]
      rw [mem_arrows_cons_cons]
      rcases Nat.lt_or_eq_of_le hr with hlt | heq
      · exact Or.inl (crossArc1_mem_inWalk1 j i (Nat.lt_of_succ_lt hi) r
          (Nat.lt_succ_iff.1 hlt))
      · have hr' : r = ⟨i + 1, hi⟩ := Fin.ext heq
        subst hr'
        exact Or.inr (Or.inr rfl)

private lemma mem_arrows_inWalk2 {k : ℕ} (j : Fin k) :
    ∀ (i : ℕ) (hi : i < k) {a : Σ u w, untrimmedCounterexHom k u w},
      a ∈ (inWalk2 j i hi).arrows →
      ∃ r : Fin k, a.1 = .u2 r j ∨ a.1 = .v2 r j
  | 0, hi, a, ha => by
      rw [inWalk2_zero] at ha
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton] at ha
      subst ha
      exact ⟨⟨0, hi⟩, Or.inl rfl⟩
  | i + 1, hi, a, ha => by
      rw [inWalk2_succ] at ha
      rw [mem_arrows_cons_cons] at ha
      rcases ha with ha | rfl | rfl
      · exact mem_arrows_inWalk2 j i (Nat.lt_of_succ_lt hi) ha
      · exact ⟨⟨i, Nat.lt_of_succ_lt hi⟩, Or.inr rfl⟩
      · exact ⟨⟨i + 1, hi⟩, Or.inl rfl⟩

private lemma crossArc2_mem_inWalk2 {k : ℕ} (j : Fin k) :
    ∀ (i : ℕ) (hi : i < k) (r : Fin k), r.val ≤ i →
      crossArc2 r j ∈ (inWalk2 j i hi).arrows
  | 0, hi, r, hr => by
      have hr0 : r = ⟨0, hi⟩ := Fin.ext (Nat.eq_zero_of_le_zero hr)
      subst hr0
      rw [inWalk2_zero]
      rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton]
      rfl
  | i + 1, hi, r, hr => by
      rw [inWalk2_succ]
      rw [mem_arrows_cons_cons]
      rcases Nat.lt_or_eq_of_le hr with hlt | heq
      · exact Or.inl (crossArc2_mem_inWalk2 j i (Nat.lt_of_succ_lt hi) r
          (Nat.lt_succ_iff.1 hlt))
      · have hr' : r = ⟨i + 1, hi⟩ := Fin.ext heq
        subst hr'
        exact Or.inr (Or.inr rfl)

private lemma mem_arrows_inWalkPre2 {k : ℕ} (j : Fin k) {a : Σ u w, untrimmedCounterexHom k u w}
    (ha : a ∈ (inWalkPre2 j).arrows) :
    ∃ r : Fin k, a.1 = .u1 r j ∨ a.1 = .v1 r j := by
  rw [inWalkPre2_def] at ha
  rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact mem_arrows_inWalk1 j (k - 1) (Nat.sub_lt j.pos zero_lt_one) ha
  · exact ⟨⟨k - 1, Nat.sub_lt j.pos zero_lt_one⟩, Or.inr rfl⟩

private lemma mem_arrows_inWalkPost2 {k : ℕ} (j : Fin k) {a : Σ u w, untrimmedCounterexHom k u w}
    (ha : a ∈ (inWalkPost2 j).arrows) :
    ∃ r : Fin k, a.1 = .u2 r j ∨ a.1 = .v2 r j := by
  rw [inWalkPost2_def] at ha
  rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact mem_arrows_inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one) ha
  · exact ⟨⟨k - 1, Nat.sub_lt j.pos zero_lt_one⟩, Or.inr rfl⟩

/-- For all `i, j : Fin k`, `crossArc1 i j` lies on `inWalk j`. -/
theorem crossArc1_mem_inWalk {k : ℕ} (i j : Fin k) : crossArc1 i j ∈ (inWalk j).arrows := by
  rw [inWalk_def, inWalkPre2_def]
  rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (crossArc1_mem_inWalk1 j (k - 1) (Nat.sub_lt j.pos zero_lt_one) i
    (Nat.le_sub_one_of_lt i.isLt)))

/-- For all `i, j : Fin k`, `crossArc2 i j` lies on `inWalk j`. -/
theorem crossArc2_mem_inWalk {k : ℕ} (i j : Fin k) : crossArc2 i j ∈ (inWalk j).arrows := by
  rw [inWalk_def, inWalkPost2_def]
  rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, List.mem_append, List.mem_append]
  exact Or.inr (Or.inl (crossArc2_mem_inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one) i
    (Nat.le_sub_one_of_lt i.isLt)))

private lemma sourceCol_eq_of_mem_inWalk {k : ℕ} (j : Fin k)
    {a : Σ u w, untrimmedCounterexHom k u w} (ha : a ∈ (inWalk j).arrows) :
    sourceCol a.1 = some j := by
  rw [inWalk_def] at ha
  rw [ArrowWalk.arrows_comp, List.mem_append] at ha
  rcases ha with ha | ha
  · obtain ⟨_, h | h⟩ := mem_arrows_inWalkPre2 j ha <;> rw [h] <;> rfl
  · obtain ⟨_, h | h⟩ := mem_arrows_inWalkPost2 j ha <;> rw [h] <;> rfl

/-- The incoming paths `inWalk j` are pairwise arrow-disjoint. -/
theorem inWalk_arrows_disjoint {k : ℕ} {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂) :
    (inWalk j₁).arrows.Disjoint (inWalk j₂).arrows := by
  intro a ha₁ ha₂
  exact hne (Option.some.inj
    ((sourceCol_eq_of_mem_inWalk j₁ ha₁).symm.trans (sourceCol_eq_of_mem_inWalk j₂ ha₂)))

private lemma target_ne_qMid_of_mem_inWalk {k : ℕ} (j : Fin k)
    {a : Σ u w, untrimmedCounterexHom k u w} (ha : a ∈ (inWalk j).arrows) (r : Fin k) :
    a.2.1 ≠ .qMid r := by
  rw [inWalk_def, inWalkPre2_def, inWalkPost2_def] at ha
  rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, List.mem_append,
    List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at ha
  rcases ha with (ha | rfl) | (ha | rfl)
  · have : ∀ (i : ℕ) (hi : i < k) {b : Σ u w, untrimmedCounterexHom k u w},
        b ∈ (inWalk1 j i hi).arrows → b.2.1 ≠ .qMid r := by
      intro i hi b hb
      induction i with
      | zero =>
        rw [inWalk1_zero] at hb
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton]
          at hb
        subst hb; simp
      | succ i ih =>
        rw [inWalk1_succ] at hb
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
          List.mem_singleton, List.mem_singleton] at hb
        rcases hb with (hb | rfl) | rfl
        · exact ih (Nat.lt_of_succ_lt hi) hb
        · simp
        · simp
    exact this (k - 1) (Nat.sub_lt j.pos zero_lt_one) ha
  · simp
  · have : ∀ (i : ℕ) (hi : i < k) {b : Σ u w, untrimmedCounterexHom k u w},
        b ∈ (inWalk2 j i hi).arrows → b.2.1 ≠ .qMid r := by
      intro i hi b hb
      induction i with
      | zero =>
        rw [inWalk2_zero] at hb
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton]
          at hb
        subst hb; simp
      | succ i ih =>
        rw [inWalk2_succ] at hb
        rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_cons, List.mem_append, List.mem_append,
          List.mem_singleton, List.mem_singleton] at hb
        rcases hb with (hb | rfl) | rfl
        · exact ih (Nat.lt_of_succ_lt hi) hb
        · simp
        · simp
    exact this (k - 1) (Nat.sub_lt j.pos zero_lt_one) ha
  · simp

/-- Every incoming path `inWalk j` is arrow-disjoint from `qWalk hk`. -/
theorem inWalk_disjoint_qWalk {k : ℕ} (hk : 0 < k) (j : Fin k) :
    (inWalk j).arrows.Disjoint (qWalk hk).arrows := by
  intro a ha₁ ha₂
  rcases mem_arrows_qWalk hk ha₂ with ⟨r, rfl⟩ | ⟨r, hq1, _⟩
  · exact target_ne_qMid_of_mem_inWalk j ha₁ r rfl
  · have hcol := sourceCol_eq_of_mem_inWalk j ha₁
    rw [hq1] at hcol
    cases hcol

/-- Every trimmed outgoing path `trimmedOutWalk i` crosses every incoming path `inWalk j`. -/
theorem trimmedOutWalk_not_disjoint_inWalk {k : ℕ} (i j : Fin k) :
    ¬ (trimmedOutWalk i).arrows.Disjoint (inWalk j).arrows :=
  fun h ↦ h (crossArc1_mem_trimmedOutWalk i j) (crossArc1_mem_inWalk i j)

private lemma arcLt_inWalk_of_pre_post {k : ℕ} (j : Fin k)
    {a b : Σ u w, untrimmedCounterexHom k u w}
    (ha : a ∈ (inWalkPre2 j).arrows) (hb : b ∈ (inWalkPost2 j).arrows) :
    (inWalk j).ArcLt a b := by
  obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
  have harrows : (inWalk j).arrows = (inWalkPre2 j).arrows ++ (inWalkPost2 j).arrows := by
    rw [inWalk_def, ArrowWalk.arrows_comp]
  have hlen : (inWalkPre2 j).arrows.length + (inWalkPost2 j).arrows.length =
      (inWalk j).arrows.length := by
    rw [harrows, List.length_append]
  rw [ArrowWalk.arcLt_iff]
  refine ⟨ia, (inWalkPre2 j).arrows.length + ib, by omega, by omega, by omega, ?_, ?_⟩
  · simp [harrows, List.getElem_append_left hia]
  · simp [harrows]

/-- **Core obstruction theorem**: for any `k : ℕ`, any `i₁, i₂, j : Fin k`, and any arc
`m ∈ (inWalk j).arrows` that is `≥_{inWalk j}` all common arcs of
`untrimmedOutWalk i₁ ∪ untrimmedOutWalk i₂` and `inWalk j`, every trimmed outgoing path
`trimmedOutWalk i` is completely arrow-disjoint from `(inWalk j).suffixAfter hm`. -/
theorem untrimmedClaimCounterexample_disjoint_suffix {k : ℕ} (i₁ i₂ j : Fin k)
    {m : Σ u w, untrimmedCounterexHom k u w} (hm : m ∈ (inWalk j).arrows)
    (hmax : ∀ y ∈ (inWalk j).arrows,
      (y ∈ (untrimmedOutWalk i₁).arrows ∨ y ∈ (untrimmedOutWalk i₂).arrows) →
      y ≠ m → (inWalk j).ArcLt y m) (i : Fin k) :
    (trimmedOutWalk i).arrows.Disjoint ((inWalk j).suffixAfter hm).arrows := by
  intro a ha_trim ha_suf
  have htrail := (inWalk_isPath j).isTrail
  have hma : (inWalk j).ArcLt m a := (htrail.mem_arrows_suffixAfter_iff hm).1 ha_suf
  have ha_in : a ∈ (inWalk j).arrows := ArrowWalk.arrows_suffixAfter_subset (inWalk j) hm ha_suf
  have hc2_in : crossArc2 i₁ j ∈ (inWalk j).arrows := crossArc2_mem_inWalk i₁ j
  have hc2_lt_a : (inWalk j).ArcLt (crossArc2 i₁ j) a := by
    by_cases heq : crossArc2 i₁ j = m
    · exact heq ▸ hma
    · exact htrail.arcLt_trans
        (hmax (crossArc2 i₁ j) hc2_in (Or.inl (crossArc2_mem_untrimmedOutWalk i₁ j)) heq) hma
  have ha_pre : a ∈ (inWalkPre2 j).arrows := by
    have hcomp : (inWalk j).arrows = (inWalkPre2 j).arrows ++ (inWalkPost2 j).arrows := by
      rw [inWalk_def, ArrowWalk.arrows_comp]
    rw [hcomp, List.mem_append] at ha_in
    refine ha_in.resolve_right fun ha_post ↦ ?_
    obtain ⟨r, hr⟩ := mem_arrows_inWalkPost2 j ha_post
    obtain ⟨h1, _⟩ := mem_arrows_trimmedOutPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) ha_trim
    rcases h1 with h1 | ⟨_, h1 | h1⟩ <;> rcases hr with hr | hr <;> rw [h1] at hr <;> cases hr
  have hc2_post : crossArc2 i₁ j ∈ (inWalkPost2 j).arrows := by
    rw [inWalkPost2_def]
    rw [ArrowWalk.arrows_cons, List.mem_append]
    exact Or.inl (crossArc2_mem_inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one) i₁
      (Nat.le_sub_one_of_lt i₁.isLt))
  exact htrail.arcLt_asymm hc2_lt_a (arcLt_inWalk_of_pre_post j ha_pre hc2_post)

/-- Finite set of common arcs shared by `untrimmedOutWalk i₁ ∪ untrimmedOutWalk i₂` and
`inWalk j`. -/
noncomputable def untrimmedCommonArcs {k : ℕ} (i₁ i₂ j : Fin k) :
    Finset (Σ u w, untrimmedCounterexHom k u w) :=
  ((inWalk j).arrows.toFinset).filter fun a ↦
    a ∈ (untrimmedOutWalk i₁).arrows ∨ a ∈ (untrimmedOutWalk i₂).arrows

/-- Definitional unfolding of `untrimmedCommonArcs`. -/
theorem untrimmedCommonArcs_def {k : ℕ} (i₁ i₂ j : Fin k) :
    untrimmedCommonArcs i₁ i₂ j =
      ((inWalk j).arrows.toFinset).filter (fun a ↦
        a ∈ (untrimmedOutWalk i₁).arrows ∨ a ∈ (untrimmedOutWalk i₂).arrows) := (rfl)

/-- Membership characterization for `untrimmedCommonArcs`. -/
@[simp, grind =]
theorem mem_untrimmedCommonArcs_iff {k : ℕ} {i₁ i₂ j : Fin k}
    {a : Σ u w, untrimmedCounterexHom k u w} :
    a ∈ untrimmedCommonArcs i₁ i₂ j ↔
      a ∈ (inWalk j).arrows ∧
        (a ∈ (untrimmedOutWalk i₁).arrows ∨ a ∈ (untrimmedOutWalk i₂).arrows) := by
  simp [untrimmedCommonArcs]

/-- Every `untrimmedCommonArcs i₁ i₂ j` is nonempty, has a unique `<_{inWalk j}`-maximum arc
`m`, and `(inWalk j).suffixAfter hm` is arrow-disjoint from every `trimmedOutWalk i`. -/
theorem untrimmedClaimCounterexample_exists_max_disjoint {k : ℕ} (i₁ i₂ j : Fin k) :
    ∃ (m : Σ u w, untrimmedCounterexHom k u w) (hm : m ∈ (inWalk j).arrows),
      m ∈ untrimmedCommonArcs i₁ i₂ j ∧
      (∀ y ∈ untrimmedCommonArcs i₁ i₂ j, y ≠ m → (inWalk j).ArcLt y m) ∧
      (∀ m', m' ∈ untrimmedCommonArcs i₁ i₂ j ∧
        (∀ y ∈ untrimmedCommonArcs i₁ i₂ j, y ≠ m' → (inWalk j).ArcLt y m') → m' = m) ∧
      ∀ i : Fin k, (trimmedOutWalk i).arrows.Disjoint ((inWalk j).suffixAfter hm).arrows := by
  have hSne : (untrimmedCommonArcs i₁ i₂ j).Nonempty :=
    ⟨crossArc2 i₁ j, mem_untrimmedCommonArcs_iff.2
      ⟨crossArc2_mem_inWalk i₁ j, Or.inl (crossArc2_mem_untrimmedOutWalk i₁ j)⟩⟩
  have hS : ∀ x ∈ untrimmedCommonArcs i₁ i₂ j, x ∈ (inWalk j).arrows := fun _ hx ↦
    (mem_untrimmedCommonArcs_iff.1 hx).1
  obtain ⟨m, ⟨hmS, hmmax⟩, hmuniq⟩ :=
    (inWalk_isPath j).isTrail.existsUnique_max_arcLt hSne hS
  have hm : m ∈ (inWalk j).arrows := hS m hmS
  refine ⟨m, hm, hmS, hmmax, hmuniq, untrimmedClaimCounterexample_disjoint_suffix i₁ i₂ j hm
    fun y hy_in hy_out hyne ↦ hmmax y (mem_untrimmedCommonArcs_iff.2 ⟨hy_in, hy_out⟩) hyne⟩

/-- No choice of indices `i₁ ≠ i₂` and `i, j : Fin k` produces a crossing between `trimmedOutWalk i`
and the untrimmed suffix `(inWalk j).suffixAfter hm`. -/
theorem not_exists_trimmedOutWalk_crossing_suffix (k : ℕ) :
    ¬ ∃ (i₁ i₂ i j : Fin k) (m : Σ u w, untrimmedCounterexHom k u w) (hm : m ∈ (inWalk j).arrows),
      i₁ ≠ i₂ ∧ m ∈ untrimmedCommonArcs i₁ i₂ j ∧
      (∀ y ∈ untrimmedCommonArcs i₁ i₂ j, y ≠ m → (inWalk j).ArcLt y m) ∧
      ¬ (trimmedOutWalk i).arrows.Disjoint ((inWalk j).suffixAfter hm).arrows := by
  rintro ⟨i₁, i₂, i, j, m, hm, _, _, hmmax, hcross⟩
  exact hcross (untrimmedClaimCounterexample_disjoint_suffix i₁ i₂ j hm
    (fun y hy_in hy_out hyne ↦ hmmax y (mem_untrimmedCommonArcs_iff.2 ⟨hy_in, hy_out⟩) hyne) i)

/-- **Refutation of untrimmed suffix pair-trimming**: for every `k ≥ 2` and every `n ≥ 1`, the
digraph `untrimmedCounterexHom k` is finite and loopless, contains at least two distinct paths
`untrimmedOutWalk ⟨0, hk0⟩` and `untrimmedOutWalk ⟨1, hk⟩`, satisfies all simple-path, pairwise
arrow-disjointness, `qWalk`-crossing uniqueness, `prefixBefore` trimming, pre-crossing safety
precedence, and well-crossing hypotheses, yet there do not exist distinct `i₁, i₂ : Fin k`
(`i₁ ≠ i₂`) and subfamilies `P₀, Q₀ : Finset (Fin k)` of size `2 * n` such that every
`trimmedOutWalk i` (`i ∈ P₀`) crosses the trimmed suffix of `inWalk j` (`j ∈ Q₀`) after the
`<_{inWalk j}`-latest common arc with `untrimmedOutWalk i₁ ∪ untrimmedOutWalk i₂`. -/
theorem untrimmedClaimCounterexample_refutes_claim {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    IsLoopless (untrimmedCounterexHom k) ∧
    (⟨_, untrimmedOutWalk ⟨0, by omega⟩⟩ :
      Σ t, ArrowWalk (untrimmedCounterexHom k) .root t) ≠
      ⟨_, untrimmedOutWalk ⟨1, hk⟩⟩ ∧
    (qWalk (by omega : 0 < k)).IsPath ∧
    (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
      (untrimmedOutWalk i₁).arrows.Disjoint (untrimmedOutWalk i₂).arrows ∧
      (trimmedOutWalk i₁).arrows.Disjoint (trimmedOutWalk i₂).arrows ∧
      (inWalk i₁).arrows.Disjoint (inWalk i₂).arrows) ∧
    (∀ i : Fin k, (untrimmedOutWalk i).IsPath ∧ (trimmedOutWalk i).IsPath ∧
      (inWalk i).IsPath ∧
      (trimmedOutWalk i).arrows.Disjoint (qWalk (by omega : 0 < k)).arrows ∧
      (inWalk i).arrows.Disjoint (qWalk (by omega : 0 < k)).arrows ∧
      qCrossingArc i ∈ (qWalk (by omega : 0 < k)).arrows ∧
      (∀ a ∈ (untrimmedOutWalk i).arrows,
        a ∈ (qWalk (by omega : 0 < k)).arrows → a = qCrossingArc i) ∧
      (untrimmedOutWalk i).prefixBefore (qCrossingArc_mem_untrimmedOutWalk i) =
        trimmedOutWalk i) ∧
    (∀ i j : Fin k, (untrimmedOutWalk i).ArcLt (crossArc1 i j) (qCrossingArc i) ∧
      ¬ (trimmedOutWalk i).arrows.Disjoint (inWalk j).arrows) ∧
    ¬ ∃ (i₁ i₂ : Fin k) (P₀ Q₀ : Finset (Fin k)),
      i₁ ≠ i₂ ∧ P₀.card = 2 * n ∧ Q₀.card = 2 * n ∧
      ∀ j ∈ Q₀, ∃ (m : Σ u w, untrimmedCounterexHom k u w) (hm : m ∈ (inWalk j).arrows),
        m ∈ untrimmedCommonArcs i₁ i₂ j ∧
        (∀ y ∈ untrimmedCommonArcs i₁ i₂ j, y ≠ m → (inWalk j).ArcLt y m) ∧
        ∀ i ∈ P₀, ¬ (trimmedOutWalk i).arrows.Disjoint ((inWalk j).suffixAfter hm).arrows := by
  have hk0 : 0 < k := by omega
  have h01 : (⟨0, hk0⟩ : Fin k) ≠ ⟨1, hk⟩ := fun h ↦ absurd (congrArg Fin.val h) (by simp)
  refine ⟨isLoopless_untrimmedCounterexHom k, fun h ↦ ?_, qWalk_isPath hk0,
    fun i₁ i₂ hne ↦ ⟨untrimmedOutWalk_arrows_disjoint hne, trimmedOutWalk_arrows_disjoint hne,
      inWalk_arrows_disjoint hne⟩,
    fun i ↦ ⟨untrimmedOutWalk_isPath i, trimmedOutWalk_isPath i,
      inWalk_isPath i, trimmedOutWalk_disjoint_qWalk hk0 i, inWalk_disjoint_qWalk hk0 i,
      qCrossingArc_mem_qWalk i, fun a ha₁ ha₂ ↦
        eq_qCrossingArc_of_mem_untrimmedOutWalk_of_mem_qWalk hk0 i ha₁ ha₂,
      prefixBefore_untrimmedOutWalk_eq i⟩,
    fun i j ↦ ⟨((untrimmedOutWalk_isPath i).isTrail.mem_arrows_prefixBefore_iff
        (qCrossingArc_mem_untrimmedOutWalk i)).1
        (by rw [prefixBefore_untrimmedOutWalk_eq i]; exact crossArc1_mem_trimmedOutWalk i j),
      trimmedOutWalk_not_disjoint_inWalk i j⟩, ?_⟩
  · have har := congrArg (fun p : Σ t, ArrowWalk (untrimmedCounterexHom k) .root t ↦ p.2.arrows) h
    exact untrimmedOutWalk_arrows_disjoint h01 (qCrossingArc_mem_untrimmedOutWalk ⟨0, hk0⟩)
      (har ▸ qCrossingArc_mem_untrimmedOutWalk ⟨0, hk0⟩)
  · rintro ⟨i₁, i₂, P₀, Q₀, hne, hPcard, hQcard, hcross⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < P₀.card)
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < Q₀.card)
    obtain ⟨m, hm, hmS, hmmax, hP⟩ := hcross j hj
    exact not_exists_trimmedOutWalk_crossing_suffix k
      ⟨i₁, i₂, i, j, m, hm, hne, hmS, hmmax, hP i hi⟩

end Counterexample

end Papers.arxiv_2211_15477
