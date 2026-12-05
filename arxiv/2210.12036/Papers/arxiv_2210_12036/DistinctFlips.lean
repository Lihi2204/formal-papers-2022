module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "On the Longest Flip Sequence to Untangle Segments in the Plane",
   arXiv:2210.12036v2, https://arxiv.org/abs/2210.12036v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12036.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinct Flips and the `O(n^{8/3})` Bound (`arXiv:2210.12036`, §4)

Under standard Lean axioms, this module formalizes Section 4 (`main.tex:223-262`) of Guilherme D.
da Fonseca, Yan Gerard, and Bastien Rivier, *"On the Longest Flip Sequence to Untangle Segments in
the Plane"* (`arXiv:2210.12036`):

* `flipLineDrop`: intrinsic potential drop `Φ(M) - Φ(f(M))` of a flip `f` on `allPointLines P`,
  proved independent of `M` (`totalLinePotential_sub_eq_flipLineDrop`) and invariant under
  4-segment flip equivalence `f₁.segmentSet = f₂.segmentSet` (`flipLineDrop_eq_of_segmentSet_eq`,
  `main.tex:226, 233`).
* `lem_bigDrops` and `lem_bigDrops_bigO`: **Lemma 4.2 (`lem:bigDrops`, `main.tex:235-238`)**
  bounding the number of steps with `Φ(M) - Φ(M') ≥ k` by `(2 * n ^ 3) / k` (`O(n³ / k)`) for
  `1 ≤ k`, paired with `not_bigDrops_bound_at_nonpos_k` documenting the `k ≤ 0` boundary
  clarification.
* `lem_smallDrops` and `lem_smallDrops_bigO`: **Lemma 4.3 (`lem:smallDrops`, `main.tex:243-259`)**
  bounding the number of distinct flips on `P` with `Φ(M) - Φ(M') < k` by `8 * n ^ 2 * k ^ 2`
  (`O(n² k²)`) for every integer `k : ℤ`.
* `thm_distinct`, `thm_distinct_bigO`, and version specializations (`thm_distinct_multigraph`,
  `thm_distinct_monochromaticMatching`, `thm_distinct_redBlueMatching`, `thm_distinct_tsp`):
  **Theorem 4.1 (`thm:distinct`, `main.tex:228-231, 261`)** establishing that in all versions with
  `n` segments, the number of distinct flips in any flip sequence is at most
  `34 * (n : ℝ) ^ (8 / 3 : ℝ)` (`O(n^{8/3})`).
-/

public section

open scoped Affine Sym2

namespace Papers.arxiv_2210_12036

open PaperLib PaperLib.EuclideanGeometry

/-! ### Intrinsic flip potential drop and 4-segment-set invariance (`main.tex:226, 233`) -/

/-- Intrinsic drop of `linePotential ℓ` induced by a flip `f`. -/
noncomputable def singleLineFlipDrop (ℓ : AffineSubspace ℝ Plane) (f : Flip) : ℤ := by
  classical
  exact ((if LineCrossesSegment ℓ f.s₁ then (1 : ℤ) else 0) +
    (if LineCrossesSegment ℓ f.s₂ then 1 else 0)) -
    ((if LineCrossesSegment ℓ f.s₁' then 1 else 0) +
      (if LineCrossesSegment ℓ f.s₂' then 1 else 0))

/-- Intrinsic potential drop `Φ_L(M) - Φ_L(f(M))` on `L = allPointLines P` (`main.tex:233`). -/
noncomputable def flipLineDrop (P : Finset Plane) (f : Flip) : ℤ :=
  ∑ ℓ ∈ allPointLines P, singleLineFlipDrop ℓ f

/-- `Φ_L(M) - Φ_L(f(M))` depends only on `P` and `f`, not on `M` (`main.tex:233`). -/
theorem totalLinePotential_sub_eq_flipLineDrop {P : Finset Plane} {f : Flip}
    {M : Multiset (Sym2 Plane)} (ha : f.Applicable P M) :
    (totalLinePotential (allPointLines P) M : ℤ) -
      (totalLinePotential (allPointLines P) (f.apply M) : ℤ) = flipLineDrop P f := by
  classical
  obtain ⟨R, hM, happ⟩ := ha.exists_decomp
  rw [totalLinePotential_sum_eq, totalLinePotential_sum_eq, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  unfold flipLineDrop
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [happ, hM, linePotential_cons, linePotential_cons, linePotential_cons, linePotential_cons]
  unfold singleLineFlipDrop
  by_cases c1 : LineCrossesSegment ℓ f.s₁ <;>
    by_cases c2 : LineCrossesSegment ℓ f.s₂ <;>
    by_cases c1' : LineCrossesSegment ℓ f.s₁' <;>
    by_cases c2' : LineCrossesSegment ℓ f.s₂' <;>
    simp [c1, c2, c1', c2'] <;> omega

/-- Every line in `allPointLines P` has `0 ≤ singleLineFlipDrop ℓ f` whenever `f.IsValidOn P`. -/
private theorem singleLineFlipDrop_nonneg_of_mem {P : Finset Plane} {f : Flip}
    (hval : f.IsValidOn P) {ℓ : AffineSubspace ℝ Plane} (hℓ : ℓ ∈ allPointLines P) :
    0 ≤ singleLineFlipDrop ℓ f := by
  classical
  rcases mem_allPointLines_iff.mp hℓ with ⟨u, _, v, _, huv, rfl⟩
  rcases flip_isValidOn_iff.mp hval with ⟨p₁, _, p₂, _, p₃, _, p₄, _, hcr, hs1, hs2, hs1', hs2'⟩
  have hmono := vanLeeuwen_line_drop_nonneg' huv hcr
  unfold singleLineFlipDrop
  rw [hs1, hs2, hs1', hs2']
  by_cases c1 : LineCrossesSegment line[ℝ, u, v] s(p₁, p₃) <;>
    by_cases c2 : LineCrossesSegment line[ℝ, u, v] s(p₂, p₄) <;>
    by_cases c1' : LineCrossesSegment line[ℝ, u, v] s(p₁, p₄) <;>
    by_cases c2' : LineCrossesSegment line[ℝ, u, v] s(p₂, p₃) <;>
    simp_all

/-- Every valid flip on a general-position set `P` satisfies `2 ≤ flipLineDrop P f`. -/
theorem two_le_flipLineDrop_of_isValidOn {P : Finset Plane}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    {f : Flip} (hval : f.IsValidOn P) :
    2 ≤ flipLineDrop P f := by
  let M : Multiset (Sym2 Plane) := f.s₁ ::ₘ f.s₂ ::ₘ 0
  have ha : f.Applicable P M :=
    flip_applicable_iff.mpr ⟨hval, Multiset.mem_cons_self _ _,
      Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
  have hdrop := ha.totalLinePotential_allPointLines_drop hgp
  have heq := totalLinePotential_sub_eq_flipLineDrop ha
  omega

/-- Segments sharing an endpoint never properly cross (`SegmentsCross`). -/
private theorem not_segmentsCross_of_mem_both {s₁ s₂ : Sym2 Plane} {p : Plane}
    (hp1 : p ∈ s₁) (hp2 : p ∈ s₂) : ¬ SegmentsCross s₁ s₂ := by
  induction s₁ using Sym2.ind with
  | _ a b =>
    induction s₂ using Sym2.ind with
    | _ c d =>
      intro hcr
      rcases hcr.pairwise_ne with ⟨_, _, hac, had, hbc, hbd⟩
      rcases Sym2.mem_iff.mp hp1 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hp2 with rfl | rfl
      · exact hac rfl
      · exact had rfl
      · exact hbc rfl
      · exact hbd rfl

/-- In any valid flip `f`, `{f.s₁, f.s₂}` is uniquely determined inside `f.segmentSet` as the
unique pair of crossing segments, and all four segments in `f.segmentSet` are pairwise distinct.
Consequently, `flipLineDrop P f` depends only on `f.segmentSet`. -/
theorem flipLineDrop_eq_of_segmentSet_eq {P : Finset Plane} {f₁ f₂ : Flip}
    (hv₁ : f₁.IsValidOn P) (hv₂ : f₂.IsValidOn P)
    (hset : f₁.segmentSet = f₂.segmentSet) :
    flipLineDrop P f₁ = flipLineDrop P f₂ := by
  classical
  -- Characterize crossing pairs inside `f.segmentSet` for any valid `f`.
  have hchar : ∀ {f : Flip}, f.IsValidOn P →
      f.segmentSet.card = 4 ∧
      ∀ a ∈ f.segmentSet, ∀ b ∈ f.segmentSet,
        SegmentsCross a b ↔ (a = f.s₁ ∧ b = f.s₂) ∨ (a = f.s₂ ∧ b = f.s₁) := by
    intro f hf
    rcases flip_isValidOn_iff.mp hf with
      ⟨p₁, _, p₂, _, p₃, _, p₄, _, hcr, hs1, hs2, hs1', hs2'⟩
    rcases hcr.pairwise_ne with ⟨hp13, hp24, hp12, hp14, hp32, hp34⟩
    have hn_opp : ¬ SegmentsCross s(p₁, p₄) s(p₂, p₃) :=
      not_segmentsCross_opposite_of_segmentsCross hcr
    -- Pairwise distinctness of the 4 segments `s₁, s₂, s₁', s₂'`.
    have h1_2 : s(p₁, p₃) ≠ s(p₂, p₄) := hcr.ne
    have h1_1' : s(p₁, p₃) ≠ s(p₁, p₄) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact hp34 h
      · exact hp14 h
    have h1_2' : s(p₁, p₃) ≠ s(p₂, p₃) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hp12 h
      · exact hp32 h
    have h2_1' : s(p₂, p₄) ≠ s(p₁, p₄) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hp12 h.symm
      · exact hp14 h.symm
    have h2_2' : s(p₂, p₄) ≠ s(p₂, p₃) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact hp34 h.symm
      · exact hp32 h.symm
    have h1'_2' : s(p₁, p₄) ≠ s(p₂, p₃) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact hp12 h
      · exact hp13 h
    have hseg_eq : f.segmentSet = {s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)} := by
      rw [Flip.segmentSet_eq, hs1, hs2, hs1', hs2']
    have hcard4 : f.segmentSet.card = 4 := by
      rw [hseg_eq,
        Finset.card_insert_of_notMem (by simp [h1_2, h1_1', h1_2']),
        Finset.card_insert_of_notMem (by simp [h2_1', h2_2']),
        Finset.card_pair h1'_2']
    refine ⟨hcard4, fun a ha b hb ↦ ?_⟩
    rw [hseg_eq] at ha hb
    rw [hs1, hs2]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    constructor
    · intro hab_cr
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact absurd hab_cr (not_segmentsCross_self _)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd hab_cr (not_segmentsCross_of_mem_both (p := p₁) (by simp) (by simp))
      · exact absurd hab_cr (not_segmentsCross_of_mem_both (p := p₃) (by simp) (by simp))
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd hab_cr (not_segmentsCross_self _)
      · exact absurd hab_cr (not_segmentsCross_of_mem_both (p := p₄) (by simp) (by simp))
      · exact absurd hab_cr (not_segmentsCross_of_mem_both (p := p₂) (by simp) (by simp))
      · exact absurd hab_cr (not_segmentsCross_of_mem_both (p := p₁) (by simp) (by simp))
      · exact absurd hab_cr (not_segmentsCross_of_mem_both (p := p₄) (by simp) (by simp))
      · exact absurd hab_cr (not_segmentsCross_self _)
      · exact absurd hab_cr hn_opp
      · exact absurd hab_cr (not_segmentsCross_of_mem_both (p := p₃) (by simp) (by simp))
      · exact absurd hab_cr (not_segmentsCross_of_mem_both (p := p₂) (by simp) (by simp))
      · exact absurd hab_cr (fun h ↦ hn_opp h.symm)
      · exact absurd hab_cr (not_segmentsCross_self _)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hcr
      · exact hcr.symm
  rcases hchar hv₁ with ⟨hcard1, hcr1_iff⟩
  rcases hchar hv₂ with ⟨_, hcr2_iff⟩
  have hs1_in2 : f₁.s₁ ∈ f₂.segmentSet := by
    rw [← hset, Flip.segmentSet_eq]; simp
  have hs2_in2 : f₁.s₂ ∈ f₂.segmentSet := by
    rw [← hset, Flip.segmentSet_eq]; simp
  have hrem_pair : (f₁.s₁ = f₂.s₁ ∧ f₁.s₂ = f₂.s₂) ∨ (f₁.s₁ = f₂.s₂ ∧ f₁.s₂ = f₂.s₁) :=
    (hcr2_iff f₁.s₁ hs1_in2 f₁.s₂ hs2_in2).mp hv₁.segmentsCross
  have hrem_finset : ({f₁.s₁, f₁.s₂} : Finset (Sym2 Plane)) = {f₂.s₁, f₂.s₂} := by
    rcases hrem_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Finset.pair_comm]
  have hadd_finset : ({f₁.s₁', f₁.s₂'} : Finset (Sym2 Plane)) = {f₂.s₁', f₂.s₂'} := by
    -- Both equal `segmentSet \ {s₁, s₂}` because `segmentSet` has cardinality 4!
    have hsdiff : ∀ {f : Flip}, f.IsValidOn P → f.segmentSet.card = 4 →
        f.segmentSet \ {f.s₁, f.s₂} = {f.s₁', f.s₂'} := by
      intro f hf hc4
      rw [Flip.segmentSet_eq] at hc4 ⊢
      have hdisj : f.s₁' ∉ ({f.s₁, f.s₂} : Finset (Sym2 Plane)) ∧
          f.s₂' ∉ ({f.s₁, f.s₂} : Finset (Sym2 Plane)) := by
        -- If `s₁' ∈ {s₁, s₂}` or `s₂' ∈ {s₁, s₂}`, `segmentSet.card ≤ 3 < 4`!
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hsub : ({f.s₁, f.s₂, f.s₁', f.s₂'} : Finset (Sym2 Plane)) ⊆
              {f.s₁, f.s₂, f.s₂'} := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx h ⊢
            rcases hx with rfl | rfl | rfl | rfl <;> rcases h with h | h <;> simp [h]
          have hc3 : ({f.s₁, f.s₂, f.s₂'} : Finset (Sym2 Plane)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
          have := (Finset.card_le_card hsub).trans hc3
          omega
        · have hsub : ({f.s₁, f.s₂, f.s₁', f.s₂'} : Finset (Sym2 Plane)) ⊆
              {f.s₁, f.s₂, f.s₁'} := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx h ⊢
            rcases hx with rfl | rfl | rfl | rfl <;> rcases h with h | h <;> simp [h]
          have hc3 : ({f.s₁, f.s₂, f.s₁'} : Finset (Sym2 Plane)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
          have := (Finset.card_le_card hsub).trans hc3
          omega
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hdisj ⊢
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr rfl) hnot
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hdisj.1⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hdisj.2⟩
    have hc4_2 : f₂.segmentSet.card = 4 := hset ▸ hcard1
    rw [← hsdiff hv₁ hcard1, ← hsdiff hv₂ hc4_2, hset, hrem_finset]
  have hadd_pair : (f₁.s₁' = f₂.s₁' ∧ f₁.s₂' = f₂.s₂') ∨
      (f₁.s₁' = f₂.s₂' ∧ f₁.s₂' = f₂.s₁') := by
    have h1'_ne_2' : f₁.s₁' ≠ f₁.s₂' := by
      intro heq
      rw [Flip.segmentSet_eq, heq] at hcard1
      have hc3 : ({f₁.s₁, f₁.s₂, f₁.s₂'} : Finset (Sym2 Plane)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      have hsub : ({f₁.s₁, f₁.s₂, f₁.s₂', f₁.s₂'} : Finset (Sym2 Plane)) =
          {f₁.s₁, f₁.s₂, f₁.s₂'} := by ext x; simp
      rw [hsub] at hcard1
      omega
    have hm1 : f₁.s₁' ∈ ({f₂.s₁', f₂.s₂'} : Finset (Sym2 Plane)) :=
      hadd_finset ▸ Finset.mem_insert_self _ _
    have hm2 : f₁.s₂' ∈ ({f₂.s₁', f₂.s₂'} : Finset (Sym2 Plane)) :=
      hadd_finset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact absurd (h1.trans h2.symm) h1'_ne_2'
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) h1'_ne_2'
  unfold flipLineDrop
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  unfold singleLineFlipDrop
  rcases hrem_pair with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩ <;>
    rcases hadd_pair with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
  · rw [hr1, hr2, ha1, ha2]
  · rw [hr1, hr2, ha1, ha2]; ring
  · rw [hr1, hr2, ha1, ha2]; ring
  · rw [hr1, hr2, ha1, ha2]; ring

/-! ### Lemma 4.2 (`lem:bigDrops`, `main.tex:235-238`) and Non-Positivity Counterexample -/

/-- Indices of flips in `seq` whose potential drop `Φ(M_{i-1}) - Φ(M_i)` on `allPointLines P` is at
least `k` (`main.tex:237`). -/
noncomputable def bigDropSteps (P : Finset Plane) {m : ℕ} (seq : FlipSequence P m) (k : ℤ) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦
    k ≤ (totalLinePotential (allPointLines P) (seq.states i.castSucc) : ℤ) -
      (totalLinePotential (allPointLines P) (seq.states i.succ) : ℤ)

/-- Multiplicative form of Lemma 4.2 (`main.tex:235-238`): for any `k : ℤ` and any flip sequence
`seq` on `P` (`P.card ≤ 2 * n`, `(seq.states 0).card ≤ n`),
`((bigDropSteps P seq k).card : ℤ) * k ≤ 2 * (n : ℤ) ^ 3`. -/
theorem lem_bigDrops_mul {P : Finset Plane} {n m : ℕ} (k : ℤ)
    (hP_card : P.card ≤ 2 * n)
    (seq : FlipSequence P m)
    (hM0_card : (seq.states 0).card ≤ n) :
    ((bigDropSteps P seq k).card : ℤ) * k ≤ 2 * (n : ℤ) ^ 3 := by
  classical
  let Φ : Fin (m + 1) → ℤ := fun t ↦ (totalLinePotential (allPointLines P) (seq.states t) : ℤ)
  have hstep_nn : ∀ i : Fin m, 0 ≤ Φ i.castSucc - Φ i.succ := by
    intro i
    dsimp [Φ]
    rw [seq.step_eq i, totalLinePotential_sub_eq_flipLineDrop (seq.applicable i)]
    exact Finset.sum_nonneg fun ℓ hℓ ↦
      singleLineFlipDrop_nonneg_of_mem (flip_applicable_iff.mp (seq.applicable i)).1 hℓ
  have htel : ∑ i : Fin m, (Φ i.castSucc - Φ i.succ) = Φ 0 - Φ (Fin.last m) := by
    have haux : ∀ r : ℕ, ∀ f : Fin (r + 1) → ℤ,
        (∑ i : Fin r, (f i.castSucc - f i.succ)) = f 0 - f (Fin.last r) := by
      intro r
      induction r with
      | zero => intro f; simp
      | succ r ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have hcs : ∀ i : Fin r, i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
        simp only [hcs]
        rw [ih (fun t ↦ f t.castSucc)]
        simp only [Fin.castSucc_zero]
        have hsu : (Fin.last r).succ = Fin.last (r + 1) := rfl
        rw [hsu]
        ring
    exact haux m Φ
  have h1 : ((bigDropSteps P seq k).card : ℤ) * k ≤
      ∑ i ∈ bigDropSteps P seq k, (Φ i.castSucc - Φ i.succ) := by
    calc ((bigDropSteps P seq k).card : ℤ) * k
        = ∑ _i ∈ bigDropSteps P seq k, k := by simp
      _ ≤ ∑ i ∈ bigDropSteps P seq k, (Φ i.castSucc - Φ i.succ) :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
  have h2 : ∑ i ∈ bigDropSteps P seq k, (Φ i.castSucc - Φ i.succ) ≤
      ∑ i : Fin m, (Φ i.castSucc - Φ i.succ) :=
    Finset.sum_le_univ_sum_of_nonneg hstep_nn
  have hΦ0_nat : totalLinePotential (allPointLines P) (seq.states 0) ≤ 2 * n ^ 3 := by
    calc totalLinePotential (allPointLines P) (seq.states 0)
        ≤ (allPointLines P).card * (seq.states 0).card := totalLinePotential_le _ _
      _ ≤ (2 * n ^ 2) * n :=
          Nat.mul_le_mul (card_allPointLines_le_two_mul_sq hP_card) hM0_card
      _ = 2 * n ^ 3 := by ring
  have hΦ0_int : Φ 0 ≤ 2 * (n : ℤ) ^ 3 := by dsimp [Φ]; exact_mod_cast hΦ0_nat
  have hΦ_last_nn : 0 ≤ Φ (Fin.last m) := Nat.cast_nonneg _
  linarith [h1, h2, htel]

/-- **Lemma 4.2 (`lem:bigDrops`, `main.tex:235-238`, explicit constant `c = 2`)**: for any integer
`k ≥ 1` and any flip sequence `seq` on `P` (`P.card ≤ 2 * n`, `(seq.states 0).card ≤ n`), the
number of steps with `Φ(M) - Φ(M') ≥ k` is at most `(2 * (n : ℤ) ^ 3) / k`. -/
theorem lem_bigDrops {P : Finset Plane} {n m : ℕ} {k : ℤ}
    (hk : 1 ≤ k)
    (hP_card : P.card ≤ 2 * n)
    (seq : FlipSequence P m)
    (hM0_card : (seq.states 0).card ≤ n) :
    ((bigDropSteps P seq k).card : ℤ) ≤ (2 * (n : ℤ) ^ 3) / k := by
  have hmul_le := lem_bigDrops_mul k hP_card seq hM0_card
  let k_nat : ℕ := k.toNat
  have hk_eq : (k_nat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hk_pos : 0 < k_nat := by omega
  have hmul_nat : (bigDropSteps P seq k).card * k_nat ≤ 2 * n ^ 3 := by
    have hcast : (((bigDropSteps P seq k).card * k_nat : ℕ) : ℤ) ≤ ((2 * n ^ 3 : ℕ) : ℤ) := by
      push_cast; rw [hk_eq]; exact hmul_le
    exact_mod_cast hcast
  have hqr := Nat.div_add_mod (2 * n ^ 3) k_nat
  have hr_lt : (2 * n ^ 3) % k_nat < k_nat := Nat.mod_lt _ hk_pos
  have hlt_succ : k_nat * (bigDropSteps P seq k).card <
      k_nat * ((2 * n ^ 3) / k_nat + 1) := by nlinarith
  have hnat_div : (bigDropSteps P seq k).card ≤ (2 * n ^ 3) / k_nat := by nlinarith
  have hdiv_cast : (2 * (n : ℤ) ^ 3) / k = (((2 * n ^ 3) / k_nat : ℕ) : ℤ) := by
    rw [← hk_eq, show (2 * (n : ℤ) ^ 3) = ((2 * n ^ 3 : ℕ) : ℤ) by push_cast; rfl]
    rfl
  rw [hdiv_cast]
  exact_mod_cast hnat_div

/-- **Lemma 4.2 (`lem:bigDrops`, `main.tex:235-238`, uniform `O(n³ / k)` form)**: there exists an
absolute constant `c : ℕ` such that for all `k ≥ 1`, `P.card ≤ 2 * n`, and
`(seq.states 0).card ≤ n`, `(bigDropSteps P seq k).card ≤ (c * n ^ 3) / k`. -/
theorem lem_bigDrops_bigO :
    ∃ c : ℕ, ∀ {P : Finset Plane} {n m : ℕ} {k : ℤ},
      1 ≤ k →
      P.card ≤ 2 * n →
      ∀ (seq : FlipSequence P m),
        (seq.states 0).card ≤ n →
        ((bigDropSteps P seq k).card : ℤ) ≤ ((c : ℤ) * (n : ℤ) ^ 3) / k :=
  ⟨2, fun hk hP seq hM0 ↦ lem_bigDrops hk hP seq hM0⟩

/-- **Boundary Counterexample for `k ≤ 0` in Lemma 4.2 (`README.md ## Formalization Notes`)**:
no nonnegative constant `c : ℕ` can satisfy `(bigDropSteps P seq k).card ≤ (c * n ^ 3) / k` for all
integers `k : ℤ` (specifically at `k ≤ 0`), because on the unit square (`n = 2, m = 1`) the unique
flip drops `Φ_L` by `2 ≥ 0 ≥ k` (`card = 1`), whereas `((c : ℤ) * 2 ^ 3) / k ≤ 0` for every
`k ≤ 0`. -/
theorem not_bigDrops_bound_at_nonpos_k :
    ¬ ∃ c : ℕ, ∀ (P : Finset Plane) (n m : ℕ) (k : ℤ) (seq : FlipSequence P m),
      EuclideanSpace.InAffineGeneralPosition (P : Set Plane) →
      P.card = 2 * n →
      (∀ t : Fin (m + 1), IsMonochromaticMatchingOn P n (seq.states t)) →
      ((bigDropSteps P seq k).card : ℤ) ≤ ((c : ℤ) * (n : ℤ) ^ 3) / k := by
  classical
  rintro ⟨c, hc⟩
  let p₁ : Plane := pt2 0 0
  let p₂ : Plane := pt2 1 0
  let p₃ : Plane := pt2 1 1
  let p₄ : Plane := pt2 0 1
  let P : Finset Plane := {p₁, p₂, p₃, p₄}
  have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₁, p₂] at this
  have hp13 : p₁ ≠ p₃ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₁, p₃] at this
  have hp14 : p₁ ≠ p₄ := fun h ↦ by have := congrArg (fun q ↦ q 1) h; norm_num [p₁, p₄] at this
  have hp23 : p₂ ≠ p₃ := fun h ↦ by have := congrArg (fun q ↦ q 1) h; norm_num [p₂, p₃] at this
  have hp24 : p₂ ≠ p₄ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₂, p₄] at this
  have hp34 : p₃ ≠ p₄ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₃, p₄] at this
  have hPcard : P.card = 4 := by
    dsimp [P]
    rw [Finset.card_insert_of_notMem (by simp [hp12, hp13, hp14]),
      Finset.card_insert_of_notMem (by simp [hp23, hp24]),
      Finset.card_pair hp34]
  have hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane) := by
    rw [inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero]
    intro a ha b hb d hd hab had hbd
    simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb hd
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hd with rfl | rfl | rfl | rfl
    all_goals
      first
      | contradiction
      | (simp only [p₁, p₂, p₃, p₄, sub_pt2, cross2D_pt2]; norm_num)
  have hcr : SegmentsCross s(p₁, p₃) s(p₂, p₄) := by
    rw [segmentsCross_iff_cross2D]
    simp only [p₁, p₂, p₃, p₄, sub_pt2, cross2D_pt2]
    norm_num
  let f : Flip := ⟨s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)⟩
  let M₀ : Multiset (Sym2 Plane) := s(p₁, p₃) ::ₘ s(p₂, p₄) ::ₘ 0
  have hf_val : f.IsValidOn P :=
    flip_isValidOn_iff.mpr ⟨p₁, by simp [P], p₂, by simp [P], p₃, by simp [P], p₄, by simp [P],
      hcr, rfl, rfl, rfl, rfl⟩
  have ha0 : f.Applicable P M₀ :=
    flip_applicable_iff.mpr ⟨hf_val, Multiset.mem_cons_self _ _,
      Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
  let seq : FlipSequence P 1 :=
    { states := ![M₀, f.apply M₀]
      flips := fun _ ↦ f
      applicable := fun i ↦ by fin_cases i; exact ha0
      step_eq := fun i ↦ by fin_cases i; rfl }
  have hmm0 : IsMonochromaticMatchingOn P 2 M₀ := by
    refine isMonochromaticMatchingOn_iff.mpr ⟨isMultigraphOn_iff.mpr ⟨by simp [M₀], ?_⟩,
      hPcard, ?_⟩
    · intro s hs
      simp only [M₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hs
      rcases hs with rfl | rfl
      · exact validSeg_mk_iff.mpr ⟨hp13, by simp [P], by simp [P]⟩
      · exact validSeg_mk_iff.mpr ⟨hp24, by simp [P], by simp [P]⟩
    · intro v hv
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
      dsimp [M₀]
      rw [vertexDegree_cons, ← Multiset.cons_zero, vertexDegree_cons, vertexDegree_zero]
      simp only [Sym2.mem_iff]
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [hp12, hp12.symm, hp13, hp13.symm, hp14, hp14.symm, hp23, hp23.symm,
          hp24, hp24.symm, hp34, hp34.symm]
  have hst : ∀ t : Fin 2, IsMonochromaticMatchingOn P 2 (seq.states t) := by
    intro t
    fin_cases t
    · exact hmm0
    · change IsMonochromaticMatchingOn P 2 (f.apply M₀)
      rcases isMonochromaticMatchingOn_iff.mp hmm0 with ⟨hmg0, _, hdeg0⟩
      rcases isMultigraphOn_iff.mp hmg0 with ⟨hc0, hv0⟩
      exact isMonochromaticMatchingOn_iff.mpr
        ⟨isMultigraphOn_iff.mpr ⟨ha0.card_apply.trans hc0, ha0.validSeg_apply hv0⟩,
          hPcard, fun v hv ↦ (ha0.vertexDegree_apply v).trans (hdeg0 v hv)⟩
  have h0_mem : (0 : Fin 1) ∈ bigDropSteps P seq 0 := by
    unfold bigDropSteps
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ 0, ?_⟩
    change (0 : ℤ) ≤ (totalLinePotential (allPointLines P) M₀ : ℤ) -
      (totalLinePotential (allPointLines P) (f.apply M₀) : ℤ)
    have hd := ha0.totalLinePotential_allPointLines_drop hgp
    omega
  have hcard1 : 1 ≤ (bigDropSteps P seq 0).card :=
    Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hbound := hc P 2 1 0 seq hgp hPcard hst
  rw [Int.ediv_zero] at hbound
  omega

/-! ### Lemma 4.3 (`lem:smallDrops`, `main.tex:243-259`): Angular Sweep Bound -/

/-- Set of all distinct 4-segment flip sets on `P` whose intrinsic line-potential drop
`flipLineDrop P f` is strictly less than `k` (`main.tex:244, 247`). -/
noncomputable def smallDropDistinctFlipSets (P : Finset Plane) (k : ℤ) :
    Finset (Finset (Sym2 Plane)) := by
  classical
  let all4 := (P ×ˢ P) ×ˢ (P ×ˢ P)
  exact (all4.filter fun q ↦
    let f : Flip := ⟨s(q.1.1, q.2.1), s(q.1.2, q.2.2), s(q.1.1, q.2.2), s(q.1.2, q.2.1)⟩
    f.IsValidOn P ∧ flipLineDrop P f < k).image fun q ↦
      ({s(q.1.1, q.2.1), s(q.1.2, q.2.2), s(q.1.1, q.2.2), s(q.1.2, q.2.1)} :
        Finset (Sym2 Plane))

/-- Membership characterization for `smallDropDistinctFlipSets P k`. -/
theorem mem_smallDropDistinctFlipSets_iff {P : Finset Plane} {k : ℤ}
    {F : Finset (Sym2 Plane)} :
    F ∈ smallDropDistinctFlipSets P k ↔
      ∃ f : Flip, f.IsValidOn P ∧ f.segmentSet = F ∧ flipLineDrop P f < k := by
  classical
  unfold smallDropDistinctFlipSets
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨p₁, p₂, p₃, p₄, ⟨_, hval, hlt⟩, rfl⟩
    refine ⟨⟨s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)⟩, hval, ?_, hlt⟩
    rw [Flip.segmentSet_eq]
  · rintro ⟨f, hval, rfl, hlt⟩
    rcases flip_isValidOn_iff.mp hval with
      ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcr, hs1, hs2, hs1', hs2'⟩
    have hf_eq : f = ⟨s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)⟩ :=
      Flip.ext hs1 hs2 hs1' hs2'
    subst hf_eq
    exact ⟨p₁, p₂, p₃, p₄, ⟨⟨⟨hp₁, hp₂⟩, ⟨hp₃, hp₄⟩⟩, hval, hlt⟩,
      (Flip.segmentSet_eq ⟨s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)⟩).symm⟩

/-- Rank-filter bottom-`k` subset of a finite set `H` under an injective real key: contains at most
`k` elements, and every excluded element `x ∈ H` has at least `k` predecessors in `H`. -/
private noncomputable def bottomK (H : Finset Plane) (key : Plane → ℝ) (k : ℕ) : Finset Plane := by
  classical
  exact H.filter fun x ↦ (H.filter fun y ↦ key y < key x).card < k

private theorem card_bottomK_le {H : Finset Plane} {key : Plane → ℝ}
    (hinj : Set.InjOn key (H : Set Plane)) (k : ℕ) :
    (bottomK H key k).card ≤ k := by
  classical
  let rk : Plane → ℕ := fun x ↦ (H.filter fun y ↦ key y < key x).card
  have hrk_inj : Set.InjOn rk (bottomK H key k : Set Plane) := by
    intro a ha b hb hrk_eq
    have haH : a ∈ H := (Finset.mem_filter.mp ha).1
    have hbH : b ∈ H := (Finset.mem_filter.mp hb).1
    by_contra hne
    have hkey_ne : key a ≠ key b := fun h ↦ hne (hinj haH hbH h)
    rcases lt_or_gt_of_ne hkey_ne with hlt | hgt
    · have hssub : (H.filter fun y ↦ key y < key a) ⊂ (H.filter fun y ↦ key y < key b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
        · rcases Finset.mem_filter.mp hy with ⟨hyH, hya⟩
          exact Finset.mem_filter.mpr ⟨hyH, hya.trans hlt⟩
        · have ha_in : a ∈ H.filter (fun y ↦ key y < key b) :=
            Finset.mem_filter.mpr ⟨haH, hlt⟩
          rw [← heq, Finset.mem_filter] at ha_in
          exact lt_irrefl (key a) ha_in.2
      exact (Finset.card_lt_card hssub).ne hrk_eq
    · have hssub : (H.filter fun y ↦ key y < key b) ⊂ (H.filter fun y ↦ key y < key a) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
        · rcases Finset.mem_filter.mp hy with ⟨hyH, hyb⟩
          exact Finset.mem_filter.mpr ⟨hyH, hyb.trans hgt⟩
        · have hb_in : b ∈ H.filter (fun y ↦ key y < key a) :=
            Finset.mem_filter.mpr ⟨hbH, hgt⟩
          rw [← heq, Finset.mem_filter] at hb_in
          exact lt_irrefl (key b) hb_in.2
      exact (Finset.card_lt_card hssub).ne hrk_eq.symm
  have himg_sub : (bottomK H key k).image rk ⊆ Finset.range k := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  calc (bottomK H key k).card
      = ((bottomK H key k).image rk).card := (Finset.card_image_of_injOn hrk_inj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card himg_sub
    _ = k := Finset.card_range k

/-- Angular-sweep candidate set `Q(a, b)` of size `≤ 2 * k` around the directed ray `a → b`
(`main.tex:256`). -/
private noncomputable def sweepCandidates (P : Finset Plane) (k : ℕ) (a b : Plane) :
    Finset Plane := by
  classical
  let d := b - a
  let Hpos := P.filter fun q ↦ 0 < cross2D d (q - a)
  let Hneg := P.filter fun q ↦ cross2D d (q - a) < 0
  let keyPos : Plane → ℝ :=
    fun q ↦ -(d 0 * (q 0 - a 0) + d 1 * (q 1 - a 1)) / cross2D d (q - a)
  let keyNeg : Plane → ℝ :=
    fun q ↦ (d 0 * (q 0 - a 0) + d 1 * (q 1 - a 1)) / cross2D d (q - a)
  exact bottomK Hpos keyPos k ∪ bottomK Hneg keyNeg k

/-- Key properties of `sweepCandidates P k p₁ p₄` (`main.tex:256-258`):
1. `(sweepCandidates P k p₁ p₄).card ≤ 2 * k`;
2. for every valid flip `f : s(p₁, p₃), s(p₂, p₄) ↠ s(p₁, p₄), s(p₂, p₃)` on general-position `P`
   with `flipLineDrop P f < (k : ℤ)`, `p₃ ∈ sweepCandidates P k p₁ p₄`. -/
private theorem sweepCandidates_spec {P : Finset Plane}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (k : ℕ) {p₁ p₄ : Plane} (hp₁ : p₁ ∈ P) (hp₄ : p₄ ∈ P) (hp14 : p₁ ≠ p₄) :
    (sweepCandidates P k p₁ p₄).card ≤ 2 * k ∧
      ∀ {p₂ p₃ : Plane}, p₂ ∈ P → p₃ ∈ P →
        SegmentsCross s(p₁, p₃) s(p₂, p₄) →
        flipLineDrop P ⟨s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)⟩ < (k : ℤ) →
        p₃ ∈ sweepCandidates P k p₁ p₄ := by
  classical
  have hgp_cr := (inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero (P : Set Plane)).mp hgp
  let d := p₄ - p₁
  have hd_sq : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    by_contra hle
    have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    apply hp14
    rw [ext_fin_two]
    dsimp [d] at h0 h1
    exact ⟨by linarith, by linarith⟩
  let Hpos := P.filter fun q ↦ 0 < cross2D d (q - p₁)
  let Hneg := P.filter fun q ↦ cross2D d (q - p₁) < 0
  let keyPos : Plane → ℝ :=
    fun q ↦ -(d 0 * (q 0 - p₁ 0) + d 1 * (q 1 - p₁ 1)) / cross2D d (q - p₁)
  let keyNeg : Plane → ℝ :=
    fun q ↦ (d 0 * (q 0 - p₁ 0) + d 1 * (q 1 - p₁ 1)) / cross2D d (q - p₁)
  -- Order equivalence for `keyPos` on `Hpos` and `keyNeg` on `Hneg`.
  have hkeyPos_iff : ∀ q₁ ∈ Hpos, ∀ q₂ ∈ Hpos,
      keyPos q₁ < keyPos q₂ ↔ 0 < cross2D (q₁ - p₁) (q₂ - p₁) := by
    intro q₁ hq₁ q₂ hq₂
    have hs1 : 0 < cross2D d (q₁ - p₁) := (Finset.mem_filter.mp hq₁).2
    have hs2 : 0 < cross2D d (q₂ - p₁) := (Finset.mem_filter.mp hq₂).2
    dsimp [keyPos]
    rw [div_lt_div_iff₀ hs1 hs2]
    have hid := norm_sq_mul_cross2D_eq d (q₁ - p₁) (q₂ - p₁)
    simp only [PiLp.sub_apply] at hid
    exact ⟨fun h ↦ (mul_pos_iff_of_pos_left hd_sq).mp (by linarith),
      fun h ↦ by have := mul_pos hd_sq h; linarith⟩
  have hkeyNeg_iff : ∀ q₁ ∈ Hneg, ∀ q₂ ∈ Hneg,
      keyNeg q₁ < keyNeg q₂ ↔ cross2D (q₁ - p₁) (q₂ - p₁) < 0 := by
    intro q₁ hq₁ q₂ hq₂
    have hs1 : cross2D d (q₁ - p₁) < 0 := (Finset.mem_filter.mp hq₁).2
    have hs2 : cross2D d (q₂ - p₁) < 0 := (Finset.mem_filter.mp hq₂).2
    have hns1 : 0 < -cross2D d (q₁ - p₁) := neg_pos.mpr hs1
    have hns2 : 0 < -cross2D d (q₂ - p₁) := neg_pos.mpr hs2
    have hrw1 : keyNeg q₁ = -(d 0 * (q₁ 0 - p₁ 0) + d 1 * (q₁ 1 - p₁ 1)) /
        (-cross2D d (q₁ - p₁)) := (neg_div_neg_eq _ _).symm
    have hrw2 : keyNeg q₂ = -(d 0 * (q₂ 0 - p₁ 0) + d 1 * (q₂ 1 - p₁ 1)) /
        (-cross2D d (q₂ - p₁)) := (neg_div_neg_eq _ _).symm
    rw [hrw1, hrw2, div_lt_div_iff₀ hns1 hns2]
    have hid := norm_sq_mul_cross2D_eq d (q₁ - p₁) (q₂ - p₁)
    simp only [PiLp.sub_apply] at hid
    constructor
    · intro h
      have hneg : (d 0 ^ 2 + d 1 ^ 2) * cross2D (q₁ - p₁) (q₂ - p₁) < 0 := by linarith
      nlinarith
    · intro h
      have hneg : (d 0 ^ 2 + d 1 ^ 2) * cross2D (q₁ - p₁) (q₂ - p₁) < 0 :=
        mul_neg_of_pos_of_neg hd_sq h
      linarith
  have hinj_pos : Set.InjOn keyPos (Hpos : Set Plane) := by
    intro a ha b hb heq
    rcases Finset.mem_filter.mp ha with ⟨haP, ha_s⟩
    rcases Finset.mem_filter.mp hb with ⟨hbP, hb_s⟩
    have ha1 : a ≠ p₁ := fun h ↦ by rw [h, sub_self, cross2D_zero_right] at ha_s; linarith
    have hb1 : b ≠ p₁ := fun h ↦ by rw [h, sub_self, cross2D_zero_right] at hb_s; linarith
    by_contra hab
    have hn1 : ¬ 0 < cross2D (a - p₁) (b - p₁) :=
      fun hp ↦ (lt_irrefl (keyPos a)) (heq ▸ (hkeyPos_iff a ha b hb).mpr hp)
    have hn2 : ¬ 0 < cross2D (b - p₁) (a - p₁) :=
      fun hp ↦ (lt_irrefl (keyPos a)) (heq ▸ (hkeyPos_iff b hb a ha).mpr hp)
    rw [cross2D_anticomm] at hn2
    exact hgp_cr p₁ hp₁ a haP b hbP ha1.symm hb1.symm hab (by linarith)
  have hinj_neg : Set.InjOn keyNeg (Hneg : Set Plane) := by
    intro a ha b hb heq
    rcases Finset.mem_filter.mp ha with ⟨haP, ha_s⟩
    rcases Finset.mem_filter.mp hb with ⟨hbP, hb_s⟩
    have ha1 : a ≠ p₁ := fun h ↦ by rw [h, sub_self, cross2D_zero_right] at ha_s; linarith
    have hb1 : b ≠ p₁ := fun h ↦ by rw [h, sub_self, cross2D_zero_right] at hb_s; linarith
    by_contra hab
    have hn1 : ¬ cross2D (a - p₁) (b - p₁) < 0 :=
      fun hp ↦ (lt_irrefl (keyNeg a)) (heq ▸ (hkeyNeg_iff a ha b hb).mpr hp)
    have hn2 : ¬ cross2D (b - p₁) (a - p₁) < 0 :=
      fun hp ↦ (lt_irrefl (keyNeg a)) (heq ▸ (hkeyNeg_iff b hb a ha).mpr hp)
    rw [cross2D_anticomm] at hn2
    exact hgp_cr p₁ hp₁ a haP b hbP ha1.symm hb1.symm hab (by linarith)
  have hcard_le : (sweepCandidates P k p₁ p₄).card ≤ 2 * k := by
    have hU : (sweepCandidates P k p₁ p₄).card ≤
        (bottomK Hpos keyPos k).card + (bottomK Hneg keyNeg k).card := by
      unfold sweepCandidates
      exact (Finset.card_union_le _ _).trans (le_of_eq (by congr!))
    have h1 := card_bottomK_le hinj_pos k
    have h2 := card_bottomK_le hinj_neg k
    omega
  refine ⟨hcard_le, fun {p₂ p₃} hp₂ hp₃ hcr hlt_drop ↦ ?_⟩
  let f : Flip := ⟨s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)⟩
  have hf_val : f.IsValidOn P :=
    flip_isValidOn_iff.mpr ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcr, rfl, rfl, rfl, rfl⟩
  -- Express `px ∈ openSegment p₁ p₃ ∩ openSegment p₂ p₄` to relate `p₃ - p₁` and `p₂ - p₁`.
  obtain ⟨px, hpx1, hpx2, _⟩ := hcr.exists_inter_openSegment
  rw [segOpen_mk, openSegment_eq_image] at hpx1 hpx2
  rcases hpx1 with ⟨α, ⟨hα0, _⟩, hαpx⟩
  rcases hpx2 with ⟨β, ⟨hβ0, hβ1⟩, hβpx⟩
  dsimp only at hαpx hβpx
  have hvec_rel : α • (p₃ - p₁) = (1 - β) • (p₂ - p₁) + β • d := by
    dsimp [d]
    have h1 : px - p₁ = α • (p₃ - p₁) := by
      rw [← hαpx]; ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h2 : px - p₁ = (1 - β) • (p₂ - p₁) + β • (p₄ - p₁) := by
      rw [← hβpx]; ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact h1.symm.trans h2
  have hcr_rel : α * cross2D d (p₃ - p₁) = (1 - β) * cross2D d (p₂ - p₁) := by
    have h := congrArg (cross2D d) hvec_rel
    rw [cross2D_smul_right, cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
      cross2D_self, mul_zero, add_zero] at h
    exact h
  have hdot_rel : α * (d 0 * (p₃ 0 - p₁ 0) + d 1 * (p₃ 1 - p₁ 1)) =
      (1 - β) * (d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) + β * (d 0 ^ 2 + d 1 ^ 2) := by
    have h0 := congrArg (fun x : Plane ↦ x 0) hvec_rel
    have h1 := congrArg (fun x : Plane ↦ x 1) hvec_rel
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
    linear_combination d 0 * h0 + d 1 * h1
  rcases hcr.pairwise_ne with ⟨hp13, _, hp12, _, _, _⟩
  have hp3_side_ne : cross2D d (p₃ - p₁) ≠ 0 :=
    hgp_cr p₁ hp₁ p₄ hp₄ p₃ hp₃ hp14 hp13 hcr.pairwise_ne.2.2.2.2.2.symm
  by_contra hp3_not_cand
  -- Unpack `sweepCandidates` membership equivalence.
  have hnot_both : p₃ ∉ bottomK Hpos keyPos k ∧ p₃ ∉ bottomK Hneg keyNeg k := by
    have heq : sweepCandidates P k p₁ p₄ = bottomK Hpos keyPos k ∪ bottomK Hneg keyNeg k := by
      unfold sweepCandidates; congr!
    rw [heq, Finset.mem_union, not_or] at hp3_not_cand
    exact hp3_not_cand
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  -- In both cases (`p₃ ∈ Hpos` vs `p₃ ∈ Hneg`), construct `k` distinct lines `line[ℝ, p₁, q]` in
  -- `allPointLines P`, each having `singleLineFlipDrop = 1`, contradicting `flipLineDrop P f < k`!
  suffices hexists_L' : ∃ L' : Finset (AffineSubspace ℝ Plane),
      L' ⊆ allPointLines P ∧ L'.card = k ∧ ∀ ℓ ∈ L', 1 ≤ singleLineFlipDrop ℓ f by
    obtain ⟨L', hL'_sub, hL'_card, hL'_one⟩ := hexists_L'
    have hge_k : (k : ℤ) ≤ flipLineDrop P f := by
      unfold flipLineDrop
      calc (k : ℤ) = ∑ _ℓ ∈ L', (1 : ℤ) := by simp [hL'_card]
        _ ≤ ∑ ℓ ∈ L', singleLineFlipDrop ℓ f := Finset.sum_le_sum hL'_one
        _ ≤ ∑ ℓ ∈ allPointLines P, singleLineFlipDrop ℓ f :=
            Finset.sum_le_sum_of_subset_of_nonneg hL'_sub fun ℓ hℓ _ ↦
              singleLineFlipDrop_nonneg_of_mem hf_val hℓ
    linarith
  rcases lt_or_gt_of_ne hp3_side_ne with hs3_neg | hs3_pos
  · -- Case `p₃ ∈ Hneg` (`cross2D d (p₃ - p₁) < 0`).
    have hp3_Hneg : p₃ ∈ Hneg := Finset.mem_filter.mpr ⟨hp₃, hs3_neg⟩
    have hs2_neg : cross2D d (p₂ - p₁) < 0 := by nlinarith
    have hp2_Hneg : p₂ ∈ Hneg := Finset.mem_filter.mpr ⟨hp₂, hs2_neg⟩
    have hkey_32 : keyNeg p₃ < keyNeg p₂ := by
      have hns3 : 0 < -cross2D d (p₃ - p₁) := neg_pos.mpr hs3_neg
      have hns2 : 0 < -cross2D d (p₂ - p₁) := neg_pos.mpr hs2_neg
      have hrw3 : keyNeg p₃ = -(d 0 * (p₃ 0 - p₁ 0) + d 1 * (p₃ 1 - p₁ 1)) /
          (-cross2D d (p₃ - p₁)) := (neg_div_neg_eq _ _).symm
      have hrw2 : keyNeg p₂ = -(d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) /
          (-cross2D d (p₂ - p₁)) := (neg_div_neg_eq _ _).symm
      rw [hrw3, hrw2, div_lt_div_iff₀ hns3 hns2]
      have hpos_β : 0 < β * (d 0 ^ 2 + d 1 ^ 2) * (-cross2D d (p₂ - p₁)) :=
        mul_pos (mul_pos hβ0 hd_sq) hns2
      -- Multiply by `α > 0`:
      suffices hmul : α * (-(d 0 * (p₃ 0 - p₁ 0) + d 1 * (p₃ 1 - p₁ 1)) * (-cross2D d (p₂ - p₁))) <
          α * (-(d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) * (-cross2D d (p₃ - p₁))) by
        nlinarith
      calc α * (-(d 0 * (p₃ 0 - p₁ 0) + d 1 * (p₃ 1 - p₁ 1)) * (-cross2D d (p₂ - p₁)))
          = -(α * (d 0 * (p₃ 0 - p₁ 0) + d 1 * (p₃ 1 - p₁ 1))) * (-cross2D d (p₂ - p₁)) := by ring
        _ = -((1 - β) * (d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) +
              β * (d 0 ^ 2 + d 1 ^ 2)) * (-cross2D d (p₂ - p₁)) := by rw [hdot_rel]
        _ < -((1 - β) * (d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1))) *
              (-cross2D d (p₂ - p₁)) := by linarith
        _ = -(d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) *
              (-((1 - β) * cross2D d (p₂ - p₁))) := by ring
        _ = -(d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) *
              (-(α * cross2D d (p₃ - p₁))) := by rw [← hcr_rel]
        _ = α * (-(d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) * (-cross2D d (p₃ - p₁))) := by ring
    have hk_le : k ≤ (Hneg.filter fun q ↦ keyNeg q < keyNeg p₃).card := by
      have hnot := hnot_both.2
      unfold bottomK at hnot
      rw [Finset.mem_filter, not_and, not_lt] at hnot
      exact hnot hp3_Hneg
    obtain ⟨Qk, hQk_sub, hQk_card⟩ := Finset.exists_subset_card_eq hk_le
    let L' := Qk.image fun q ↦ line[ℝ, p₁, q]
    have hinj_line : Set.InjOn (fun q ↦ line[ℝ, p₁, q]) (Qk : Set Plane) := by
      intro q₁ hq₁ q₂ hq₂ hline
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp (hQk_sub hq₁)).1
      have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp (hQk_sub hq₂)).1
      have hne1 : p₁ ≠ q₁ :=
        fun h ↦ by rw [← h, sub_self, cross2D_zero_right] at h1; linarith [h1.2]
      have hne2 : p₁ ≠ q₂ :=
        fun h ↦ by rw [← h, sub_self, cross2D_zero_right] at h2; linarith [h2.2]
      have hsym := (line_eq_line_iff_pair_eq_of_inAffineGeneralPosition hgp
        hp₁ h1.1 hp₁ h2.1 hne1 hne2).mp hline
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hne2
    refine ⟨L', ?_, ?_, ?_⟩
    · intro ℓ hℓ
      rcases Finset.mem_image.mp hℓ with ⟨q, hq, rfl⟩
      have hqH := Finset.mem_filter.mp (Finset.mem_filter.mp (hQk_sub hq)).1
      have hne : p₁ ≠ q :=
        fun h ↦ by rw [← h, sub_self, cross2D_zero_right] at hqH; linarith [hqH.2]
      exact mem_allPointLines_iff.mpr ⟨p₁, hp₁, q, hqH.1, hne, rfl⟩
    · rw [Finset.card_image_of_injOn hinj_line, hQk_card]
    · intro ℓ hℓ
      rcases Finset.mem_image.mp hℓ with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp (hQk_sub hq) with ⟨hq_Hneg, hkey_q3⟩
      rcases Finset.mem_filter.mp hq_Hneg with ⟨_, hq_neg⟩
      have hne : p₁ ≠ q := fun h ↦ by rw [← h, sub_self, cross2D_zero_right] at hq_neg; linarith
      have hc_q3 : cross2D (q - p₁) (p₃ - p₁) < 0 :=
        (hkeyNeg_iff q hq_Hneg p₃ hp3_Hneg).mp hkey_q3
      have hc_q2 : cross2D (q - p₁) (p₂ - p₁) < 0 :=
        (hkeyNeg_iff q hq_Hneg p₂ hp2_Hneg).mp (hkey_q3.trans hkey_32)
      have hc_q4 : 0 < cross2D (q - p₁) (p₄ - p₁) := by
        dsimp [d] at hq_neg
        rw [cross2D_anticomm]
        linarith
      -- Swap `line[ℝ, p₁, q] = line[ℝ, q, p₁]` or use `vanLeeuwen_line_drop_eq_one_of_critical`
      -- directly on `line[ℝ, p₁, q]` (`u = p₁, v = q`)!
      have hd1 := vanLeeuwen_line_drop_eq_one_of_critical' (p₁ := p₁) (p₂ := p₂) (p₃ := p₃)
        (p₄ := p₄) hne
        (by rw [sub_self, cross2D_zero_right]) hc_q4.le
        (Or.inl (by rw [sub_self, cross2D_zero_right]))
        (by rw [sub_self, cross2D_zero_right, zero_add]; exact hc_q4) hc_q2 hc_q3
      unfold singleLineFlipDrop
      dsimp [f]
      by_cases c1 : LineCrossesSegment line[ℝ, p₁, q] s(p₁, p₃) <;>
        by_cases c2 : LineCrossesSegment line[ℝ, p₁, q] s(p₂, p₄) <;>
        by_cases c1' : LineCrossesSegment line[ℝ, p₁, q] s(p₁, p₄) <;>
        by_cases c2' : LineCrossesSegment line[ℝ, p₁, q] s(p₂, p₃) <;>
        simp only [c1, c2, c1', c2', ↓reduceIte] at hd1 ⊢ <;> omega
  · -- Case `p₃ ∈ Hpos` (`0 < cross2D d (p₃ - p₁)`).
    have hp3_Hpos : p₃ ∈ Hpos := Finset.mem_filter.mpr ⟨hp₃, hs3_pos⟩
    have hs2_pos : 0 < cross2D d (p₂ - p₁) := by nlinarith
    have hp2_Hpos : p₂ ∈ Hpos := Finset.mem_filter.mpr ⟨hp₂, hs2_pos⟩
    have hkey_32 : keyPos p₃ < keyPos p₂ := by
      dsimp [keyPos]
      rw [div_lt_div_iff₀ hs3_pos hs2_pos]
      have hpos_β : 0 < β * (d 0 ^ 2 + d 1 ^ 2) * cross2D d (p₂ - p₁) :=
        mul_pos (mul_pos hβ0 hd_sq) hs2_pos
      suffices hmul : α * (-(d 0 * (p₃ 0 - p₁ 0) + d 1 * (p₃ 1 - p₁ 1)) * cross2D d (p₂ - p₁)) <
          α * (-(d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) * cross2D d (p₃ - p₁)) by
        nlinarith
      calc α * (-(d 0 * (p₃ 0 - p₁ 0) + d 1 * (p₃ 1 - p₁ 1)) * cross2D d (p₂ - p₁))
          = -(α * (d 0 * (p₃ 0 - p₁ 0) + d 1 * (p₃ 1 - p₁ 1))) * cross2D d (p₂ - p₁) := by ring
        _ = -((1 - β) * (d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) +
              β * (d 0 ^ 2 + d 1 ^ 2)) * cross2D d (p₂ - p₁) := by rw [hdot_rel]
        _ < -((1 - β) * (d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1))) *
              cross2D d (p₂ - p₁) := by linarith
        _ = -(d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) *
              ((1 - β) * cross2D d (p₂ - p₁)) := by ring
        _ = -(d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) *
              (α * cross2D d (p₃ - p₁)) := by rw [← hcr_rel]
        _ = α * (-(d 0 * (p₂ 0 - p₁ 0) + d 1 * (p₂ 1 - p₁ 1)) * cross2D d (p₃ - p₁)) := by ring
    have hk_le : k ≤ (Hpos.filter fun q ↦ keyPos q < keyPos p₃).card := by
      have hnot := hnot_both.1
      unfold bottomK at hnot
      rw [Finset.mem_filter, not_and, not_lt] at hnot
      exact hnot hp3_Hpos
    obtain ⟨Qk, hQk_sub, hQk_card⟩ := Finset.exists_subset_card_eq hk_le
    let L' := Qk.image fun q ↦ line[ℝ, p₁, q]
    have hinj_line : Set.InjOn (fun q ↦ line[ℝ, p₁, q]) (Qk : Set Plane) := by
      intro q₁ hq₁ q₂ hq₂ hline
      have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp (hQk_sub hq₁)).1
      have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp (hQk_sub hq₂)).1
      have hne1 : p₁ ≠ q₁ :=
        fun h ↦ by rw [← h, sub_self, cross2D_zero_right] at h1; linarith [h1.2]
      have hne2 : p₁ ≠ q₂ :=
        fun h ↦ by rw [← h, sub_self, cross2D_zero_right] at h2; linarith [h2.2]
      have hsym := (line_eq_line_iff_pair_eq_of_inAffineGeneralPosition hgp
        hp₁ h1.1 hp₁ h2.1 hne1 hne2).mp hline
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hne2
    refine ⟨L', ?_, ?_, ?_⟩
    · intro ℓ hℓ
      rcases Finset.mem_image.mp hℓ with ⟨q, hq, rfl⟩
      have hqH := Finset.mem_filter.mp (Finset.mem_filter.mp (hQk_sub hq)).1
      have hne : p₁ ≠ q :=
        fun h ↦ by rw [← h, sub_self, cross2D_zero_right] at hqH; linarith [hqH.2]
      exact mem_allPointLines_iff.mpr ⟨p₁, hp₁, q, hqH.1, hne, rfl⟩
    · rw [Finset.card_image_of_injOn hinj_line, hQk_card]
    · intro ℓ hℓ
      rcases Finset.mem_image.mp hℓ with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp (hQk_sub hq) with ⟨hq_Hpos, hkey_q3⟩
      rcases Finset.mem_filter.mp hq_Hpos with ⟨_, hq_pos⟩
      have hne : p₁ ≠ q := fun h ↦ by rw [← h, sub_self, cross2D_zero_right] at hq_pos; linarith
      have hc_q3 : 0 < cross2D (q - p₁) (p₃ - p₁) :=
        (hkeyPos_iff q hq_Hpos p₃ hp3_Hpos).mp hkey_q3
      have hc_q2 : 0 < cross2D (q - p₁) (p₂ - p₁) :=
        (hkeyPos_iff q hq_Hpos p₂ hp2_Hpos).mp (hkey_q3.trans hkey_32)
      have hc_q4 : cross2D (q - p₁) (p₄ - p₁) < 0 := by
        dsimp [d] at hq_pos
        rw [cross2D_anticomm]
        linarith
      -- Rewrite `line[ℝ, p₁, q] = line[ℝ, q, p₁]` so `cross2D (p₁ - q) (x - q)` negates signs!
      have hflip : ∀ x : Plane, cross2D (p₁ - q) (x - q) = -cross2D (q - p₁) (x - p₁) := by
        intro x
        have hp : p₁ - q = (-1 : ℝ) • (q - p₁) := by
          ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hx : x - q = (x - p₁) - (q - p₁) := by abel
        rw [hp, hx, cross2D_smul_left, cross2D_sub_right, cross2D_self]
        ring
      have hd1 := vanLeeuwen_line_drop_eq_one_of_critical' (p₁ := p₁) (p₂ := p₂) (p₃ := p₃)
        (p₄ := p₄) hne.symm
        (by rw [cross2D_self]) (by rw [hflip p₄]; linarith)
        (Or.inl (by rw [cross2D_self]))
        (by rw [cross2D_self, hflip p₄]; linarith)
        (by rw [hflip p₂]; linarith) (by rw [hflip p₃]; linarith)
      rw [AffineSubspace.affineSpan_pair_comm (k := ℝ) (p₁ := q) (p₂ := p₁)] at hd1
      unfold singleLineFlipDrop
      dsimp [f]
      by_cases c1 : LineCrossesSegment line[ℝ, p₁, q] s(p₁, p₃) <;>
        by_cases c2 : LineCrossesSegment line[ℝ, p₁, q] s(p₂, p₄) <;>
        by_cases c1' : LineCrossesSegment line[ℝ, p₁, q] s(p₁, p₄) <;>
        by_cases c2' : LineCrossesSegment line[ℝ, p₁, q] s(p₂, p₃) <;>
        simp only [c1, c2, c1', c2', ↓reduceIte] at hd1 ⊢ <;> omega

/-- **Lemma 4.3 (`lem:smallDrops`, `main.tex:243-259`, explicit constant `c = 8` for all `k : ℤ`)**:
for any integer `k : ℤ` and any planar point set `P` in affine general position with
`P.card ≤ 2 * n`, the number of distinct flips `f` on `P` with `Φ(M) - Φ(M') < k` is at most
`8 * (n : ℤ) ^ 2 * k ^ 2`. -/
theorem lem_smallDrops {P : Finset Plane} {n : ℕ}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (hP_card : P.card ≤ 2 * n) (k : ℤ) :
    ((smallDropDistinctFlipSets P k).card : ℤ) ≤ 8 * (n : ℤ) ^ 2 * k ^ 2 := by
  classical
  -- When `k ≤ 2`, `smallDropDistinctFlipSets P k = ∅` because `2 ≤ flipLineDrop P f`!
  by_cases hk2 : k ≤ 2
  · have hemp : smallDropDistinctFlipSets P k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro F hF
      rcases mem_smallDropDistinctFlipSets_iff.mp hF with ⟨f, hval, _, hlt⟩
      have hge2 := two_le_flipLineDrop_of_isValidOn hgp hval
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hk2
    let k_nat : ℕ := k.toNat
    have hk_eq : (k_nat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [← hk_eq]
    exact_mod_cast (show (smallDropDistinctFlipSets P (k_nat : ℤ)).card ≤
        8 * n ^ 2 * k_nat ^ 2 from by
      let Epairs := P.sym2.filter fun e ↦ ¬ e.IsDiag
      have hEpairs_card : Epairs.card ≤ 2 * n ^ 2 := by
        -- Each `e ∈ Epairs` corresponds to 2 ordered pairs in `P.offDiag`!
        have hfib : ∀ e ∈ Epairs, 2 ≤ (P.offDiag.filter fun uv ↦ s(uv.1, uv.2) = e).card := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heP, hnd⟩
          induction e using Sym2.ind with
          | _ a b =>
            have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
            have ha : a ∈ P := Finset.mem_sym2_iff.mp heP a (by simp)
            have hb : b ∈ P := Finset.mem_sym2_iff.mp heP b (by simp)
            have hne_pair : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
            have hsub2 : ({(a, b), (b, a)} : Finset (Plane × Plane)) ⊆
                P.offDiag.filter (fun uv ↦ s(uv.1, uv.2) = s(a, b)) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
              · exact Finset.mem_filter.mpr
                  ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩, Sym2.eq_swap⟩
            calc 2 = ({(a, b), (b, a)} : Finset (Plane × Plane)).card :=
                  (Finset.card_pair hne_pair).symm
              _ ≤ _ := Finset.card_le_card hsub2
        have h2E : 2 * Epairs.card ≤ P.offDiag.card := by
          have himg_sub : Epairs ⊆ P.offDiag.image (fun uv ↦ s(uv.1, uv.2)) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heP, hnd⟩
            induction e using Sym2.ind with
            | _ a b =>
              have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
              exact Finset.mem_image.mpr
                ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_sym2_iff.mp heP a (by simp),
                  Finset.mem_sym2_iff.mp heP b (by simp), hab⟩, rfl⟩
          calc 2 * Epairs.card = ∑ _e ∈ Epairs, 2 := by simp [Nat.mul_comm]
            _ ≤ ∑ e ∈ Epairs, (P.offDiag.filter fun uv ↦ s(uv.1, uv.2) = e).card :=
                Finset.sum_le_sum hfib
            _ ≤ ∑ e ∈ P.offDiag.image (fun uv ↦ s(uv.1, uv.2)),
                  (P.offDiag.filter fun uv ↦ s(uv.1, uv.2) = e).card :=
                Finset.sum_le_sum_of_subset himg_sub
            _ = P.offDiag.card := (Finset.card_eq_sum_card_image _ _).symm
        have hoff : P.offDiag.card ≤ 4 * n ^ 2 := by
          calc P.offDiag.card ≤ P.card * P.card := by
                rw [Finset.offDiag_card]; exact Nat.sub_le _ _
            _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hP_card hP_card
            _ = 4 * n ^ 2 := by ring
        omega
      -- Cover `smallDropDistinctFlipSets` by `biUnion` over `e ∈ Epairs` of
      -- `sweepCandidates(p₁, p₄) ×ˢ sweepCandidates(p₄, p₁)`.
      let fiberSet : Sym2 Plane → Finset (Finset (Sym2 Plane)) := fun e ↦
        let p₁ := e.out.1
        let p₄ := e.out.2
        ((sweepCandidates P k_nat p₁ p₄) ×ˢ (sweepCandidates P k_nat p₄ p₁)).image fun p32 ↦
          ({s(p₁, p32.1), s(p32.2, p₄), s(p₁, p₄), s(p32.2, p32.1)} : Finset (Sym2 Plane))
      have hcover : smallDropDistinctFlipSets P (k_nat : ℤ) ⊆ Epairs.biUnion fiberSet := by
        intro F hF
        rcases mem_smallDropDistinctFlipSets_iff.mp hF with ⟨f, hval, rfl, hlt⟩
        rcases flip_isValidOn_iff.mp hval with
          ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hcr, hs1, hs2, hs1', hs2'⟩
        rcases hcr.pairwise_ne with ⟨_, _, _, ha14, _, _⟩
        let e := s(a₁, a₄)
        have he_mem : e ∈ Epairs := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_sym2_iff.mpr ?_, ?_⟩
          · intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
          · simpa [e, Sym2.mk_isDiag_iff] using ha14
        let p₁ := e.out.1
        let p₄ := e.out.2
        have hout_eq : s(p₁, p₄) = s(a₁, a₄) := Quot.out_eq e
        -- Either `(p₁, p₄) = (a₁, a₄)` (put `(p₃, p₂) = (a₃, a₂)`) or `(p₁, p₄) = (a₄, a₁)`
        -- (put `(p₃, p₂) = (a₂, a₃)`)!
        obtain ⟨p₂, hp₂, p₃, hp₃, hcr', hF_eq⟩ :
            ∃ p₂ ∈ P, ∃ p₃ ∈ P, SegmentsCross s(p₁, p₃) s(p₂, p₄) ∧
              f.segmentSet = {s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)} := by
          rcases Sym2.eq_iff.mp hout_eq with ⟨h1, h4⟩ | ⟨h1, h4⟩
          · refine ⟨a₂, ha₂, a₃, ha₃, ?_, ?_⟩
            · rw [h1, h4]; exact hcr
            · rw [Flip.segmentSet_eq, hs1, hs2, hs1', hs2', h1, h4]
          · refine ⟨a₃, ha₃, a₂, ha₂, ?_, ?_⟩
            · rw [h1, h4, Sym2.eq_swap (a := a₄), Sym2.eq_swap (a := a₃)]
              exact hcr.symm
            · rw [Flip.segmentSet_eq, hs1, hs2, hs1', hs2', h1, h4,
                Sym2.eq_swap (a := a₄) (b := a₂), Sym2.eq_swap (a := a₃) (b := a₁),
                Sym2.eq_swap (a := a₄) (b := a₁), Sym2.eq_swap (a := a₃) (b := a₂)]
              ext x
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto
        have hp₁P : p₁ ∈ P := by
          rcases Sym2.eq_iff.mp hout_eq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rwa [h1]
        have hp₄P : p₄ ∈ P := by
          rcases Sym2.eq_iff.mp hout_eq with ⟨_, h4⟩ | ⟨_, h4⟩ <;> rwa [h4]
        have hp14 : p₁ ≠ p₄ := hcr'.pairwise_ne.2.2.2.1
        let f' : Flip := ⟨s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)⟩
        have hf'_val : f'.IsValidOn P :=
          flip_isValidOn_iff.mpr ⟨p₁, hp₁P, p₂, hp₂, p₃, hp₃, p₄, hp₄P, hcr', rfl, rfl, rfl, rfl⟩
        have hf'_set : f'.segmentSet = f.segmentSet := by
          rw [Flip.segmentSet_eq, hF_eq]
        have hlt' : flipLineDrop P f' < (k_nat : ℤ) := by
          rw [flipLineDrop_eq_of_segmentSet_eq hf'_val hval hf'_set]
          exact hlt
        have hp₃_cand : p₃ ∈ sweepCandidates P k_nat p₁ p₄ :=
          (sweepCandidates_spec hgp k_nat hp₁P hp₄P hp14).2 hp₂ hp₃ hcr' hlt'
        -- Symmetrically `p₂ ∈ sweepCandidates P k_nat p₄ p₁` via `f'' : s(p₄, p₂), s(p₃, p₁) ↠
        -- s(p₄, p₁), s(p₃, p₂)`!
        let f'' : Flip := ⟨s(p₄, p₂), s(p₃, p₁), s(p₄, p₁), s(p₃, p₂)⟩
        have hcr'' : SegmentsCross s(p₄, p₂) s(p₃, p₁) := by
          rw [Sym2.eq_swap (a := p₄), Sym2.eq_swap (a := p₃)]
          exact hcr'.symm
        have hf''_val : f''.IsValidOn P :=
          flip_isValidOn_iff.mpr
            ⟨p₄, hp₄P, p₃, hp₃, p₂, hp₂, p₁, hp₁P, hcr'', rfl, rfl, rfl, rfl⟩
        have hf''_set : f''.segmentSet = f'.segmentSet := by
          rw [Flip.segmentSet_eq, Flip.segmentSet_eq]
          dsimp [f'', f']
          rw [Sym2.eq_swap (a := p₄) (b := p₂), Sym2.eq_swap (a := p₃) (b := p₁),
            Sym2.eq_swap (a := p₄) (b := p₁), Sym2.eq_swap (a := p₃) (b := p₂)]
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hlt'' : flipLineDrop P f'' < (k_nat : ℤ) := by
          rw [flipLineDrop_eq_of_segmentSet_eq hf''_val hf'_val hf''_set]
          exact hlt'
        have hp₂_cand : p₂ ∈ sweepCandidates P k_nat p₄ p₁ :=
          (sweepCandidates_spec hgp k_nat hp₄P hp₁P hp14.symm).2 hp₃ hp₂ hcr'' hlt''
        rw [Finset.mem_biUnion]
        refine ⟨e, he_mem, ?_⟩
        dsimp [fiberSet]
        exact Finset.mem_image.mpr
          ⟨(p₃, p₂), Finset.mem_product.mpr ⟨hp₃_cand, hp₂_cand⟩, hF_eq.symm⟩
      have hfib_card : ∀ e ∈ Epairs, (fiberSet e).card ≤ 4 * k_nat ^ 2 := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heP, hnd⟩
        let p₁ := e.out.1
        let p₄ := e.out.2
        have hout_eq : s(p₁, p₄) = e := Quot.out_eq e
        have hp14 : p₁ ≠ p₄ := by rw [← hout_eq, Sym2.mk_isDiag_iff] at hnd; exact hnd
        have hp₁P : p₁ ∈ P := Finset.mem_sym2_iff.mp heP p₁ (by rw [← hout_eq]; simp)
        have hp₄P : p₄ ∈ P := Finset.mem_sym2_iff.mp heP p₄ (by rw [← hout_eq]; simp)
        have hc1 := (sweepCandidates_spec hgp k_nat hp₁P hp₄P hp14).1
        have hc2 := (sweepCandidates_spec hgp k_nat hp₄P hp₁P hp14.symm).1
        dsimp [fiberSet]
        calc _ ≤ ((sweepCandidates P k_nat p₁ p₄) ×ˢ (sweepCandidates P k_nat p₄ p₁)).card :=
              Finset.card_image_le
          _ = (sweepCandidates P k_nat p₁ p₄).card * (sweepCandidates P k_nat p₄ p₁).card :=
              Finset.card_product _ _
          _ ≤ (2 * k_nat) * (2 * k_nat) := Nat.mul_le_mul hc1 hc2
          _ = 4 * k_nat ^ 2 := by ring
      calc (smallDropDistinctFlipSets P (k_nat : ℤ)).card
          ≤ (Epairs.biUnion fiberSet).card := Finset.card_le_card hcover
        _ ≤ ∑ e ∈ Epairs, (fiberSet e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ Epairs, (4 * k_nat ^ 2) := Finset.sum_le_sum hfib_card
        _ = Epairs.card * (4 * k_nat ^ 2) := by simp
        _ ≤ (2 * n ^ 2) * (4 * k_nat ^ 2) := Nat.mul_le_mul_right _ hEpairs_card
        _ = 8 * n ^ 2 * k_nat ^ 2 := by ring)

/-- **Lemma 4.3 (`lem:smallDrops`, `main.tex:243-245`, uniform `O(n² k²)` form)**: there exists an
absolute constant `c : ℕ` such that for every planar general-position set `P` (`P.card ≤ 2 * n`)
and every integer `k : ℤ`, `(smallDropDistinctFlipSets P k).card ≤ c * n ^ 2 * k ^ 2`. -/
theorem lem_smallDrops_bigO :
    ∃ c : ℕ, ∀ {P : Finset Plane} {n : ℕ},
      EuclideanSpace.InAffineGeneralPosition (P : Set Plane) →
      P.card ≤ 2 * n →
      ∀ k : ℤ, ((smallDropDistinctFlipSets P k).card : ℤ) ≤ (c : ℤ) * (n : ℤ) ^ 2 * k ^ 2 :=
  ⟨8, fun hgp hP k ↦ lem_smallDrops hgp hP k⟩

/-! ### Theorem 4.1 (`thm:distinct`, `main.tex:228-231, 261`): `O(n^{8/3})` Distinct Flips -/

/-- **Theorem 4.1 (`thm:distinct`, `main.tex:228-231`, explicit constant `c = 34`)**: in every
version `V : SegmentVersion n` with `n` segments, the number of distinct flips in any valid flip
sequence `seq` is at most `34 * (n : ℝ) ^ (8 / 3 : ℝ)`. -/
theorem thm_distinct {n m : ℕ} {V : SegmentVersion n} {P : Finset Plane}
    (seq : FlipSequence P m) (hv : ValidVersionSeq V seq) :
    (seq.distinctFlipCount : ℝ) ≤ 34 * (n : ℝ) ^ (8 / 3 : ℝ) := by
  classical
  rcases hv.to_multigraph_states with ⟨hgp, hmg_st⟩
  rcases isMultigraphOn_iff.mp (hmg_st 0) with ⟨hcard0, hval0⟩
  rcases eq_or_ne n 0 with rfl | hn_ne
  · -- `n = 0`: `m ≤ 0 ^ 3 = 0`, so `distinctFlipCount = 0`.
    have hm0 : m ≤ 0 ^ 3 := flipSequence_length_le_cube hgp seq hcard0 hval0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have hdc0 : seq.distinctFlipCount = 0 := by
      rw [FlipSequence.distinctFlipCount_eq, FlipSequence.distinctFlipSets_eq]
      simp
    rw [hdc0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn_ne
    -- Restrict `seq` to `P₀ := activeVertices P (seq.states 0)` so `P₀.card ≤ 2 * n`.
    let P₀ := activeVertices P (seq.states 0)
    have hgp₀ : EuclideanSpace.InAffineGeneralPosition (P₀ : Set Plane) :=
      hgp.subset (Finset.coe_subset.mpr (activeVertices_subset P (seq.states 0)))
    have hP₀_card : P₀.card ≤ 2 * n := hcard0 ▸ card_activeVertices_le hval0
    let seq₀ := seq.restrictActive
    have hdc_eq : seq₀.distinctFlipCount = seq.distinctFlipCount :=
      seq.restrictActive_distinctFlipCount
    rw [← hdc_eq]
    -- Balancing parameter `k_nat = ⌊n^{1/3}⌋₊ + 1` (`main.tex:261`).
    let r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hr_ge1 : 1 ≤ r := Real.one_le_rpow hn_real (by norm_num)
    have hr_pos : 0 < r := by linarith
    have hr3 : r ^ 3 = (n : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    have hr8 : r ^ 8 = (n : ℝ) ^ (8 / 3 : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    let k_nat : ℕ := ⌊r⌋₊ + 1
    have hk_pos : 1 ≤ (k_nat : ℤ) := by dsimp [k_nat]; omega
    have hr_le_k : r ≤ (k_nat : ℝ) := by
      dsimp [k_nat]
      rw [Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one r).le
    have hk_le_2r : (k_nat : ℝ) ≤ 2 * r := by
      dsimp [k_nat]
      rw [Nat.cast_add, Nat.cast_one]
      have hfl : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr_pos.le
      linarith
    -- Every `F ∈ seq₀.distinctFlipSets` lies in `(bigDropSteps.image ...) ∪
    -- smallDropDistinctFlipSets`.
    have hcover : seq₀.distinctFlipSets ⊆
        (bigDropSteps P₀ seq₀ (k_nat : ℤ)).image (fun i ↦ (seq₀.flips i).segmentSet) ∪
          smallDropDistinctFlipSets P₀ (k_nat : ℤ) := by
      intro F hF
      rw [FlipSequence.distinctFlipSets_eq, Finset.mem_image] at hF
      rcases hF with ⟨i, _, rfl⟩
      by_cases hbig : (k_nat : ℤ) ≤
          (totalLinePotential (allPointLines P₀) (seq₀.states i.castSucc) : ℤ) -
            (totalLinePotential (allPointLines P₀) (seq₀.states i.succ) : ℤ)
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbig⟩, rfl⟩)
      · push Not at hbig
        refine Finset.mem_union_right _ (mem_smallDropDistinctFlipSets_iff.mpr
          ⟨seq₀.flips i, (flip_applicable_iff.mp (seq₀.applicable i)).1, rfl, ?_⟩)
        rw [seq₀.step_eq i, totalLinePotential_sub_eq_flipLineDrop (seq₀.applicable i)] at hbig
        exact hbig
    have hcnt_split : seq₀.distinctFlipCount ≤
        (bigDropSteps P₀ seq₀ (k_nat : ℤ)).card +
          (smallDropDistinctFlipSets P₀ (k_nat : ℤ)).card := by
      rw [FlipSequence.distinctFlipCount_eq]
      calc seq₀.distinctFlipSets.card
          ≤ ((bigDropSteps P₀ seq₀ (k_nat : ℤ)).image (fun i ↦ (seq₀.flips i).segmentSet) ∪
              smallDropDistinctFlipSets P₀ (k_nat : ℤ)).card := Finset.card_le_card hcover
        _ ≤ ((bigDropSteps P₀ seq₀ (k_nat : ℤ)).image (fun i ↦ (seq₀.flips i).segmentSet)).card +
              (smallDropDistinctFlipSets P₀ (k_nat : ℤ)).card := Finset.card_union_le _ _
        _ ≤ (bigDropSteps P₀ seq₀ (k_nat : ℤ)).card +
              (smallDropDistinctFlipSets P₀ (k_nat : ℤ)).card :=
            Nat.add_le_add_right Finset.card_image_le _
    -- Bound the big-drop term by `2 * r ^ 8` using Lemma 4.2.
    have hbig_int : ((bigDropSteps P₀ seq₀ (k_nat : ℤ)).card : ℤ) * (k_nat : ℤ) ≤
        2 * (n : ℤ) ^ 3 :=
      lem_bigDrops_mul (k_nat : ℤ) hP₀_card seq₀
        (by rw [seq.restrictActive_states, hcard0])
    have hbig_real : ((bigDropSteps P₀ seq₀ (k_nat : ℤ)).card : ℝ) ≤ 2 * r ^ 8 := by
      have hreal_prod :
          ((bigDropSteps P₀ seq₀ (k_nat : ℤ)).card : ℝ) * (k_nat : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by
        exact_mod_cast hbig_int
      have h1 : ((bigDropSteps P₀ seq₀ (k_nat : ℤ)).card : ℝ) * r ≤
          ((bigDropSteps P₀ seq₀ (k_nat : ℤ)).card : ℝ) * (k_nat : ℝ) :=
        mul_le_mul_of_nonneg_left hr_le_k (Nat.cast_nonneg _)
      have h2 : 2 * (n : ℝ) ^ 3 = (2 * r ^ 8) * r := by
        rw [← hr3]; ring
      nlinarith
    -- Bound the small-drop term by `32 * r ^ 8` using Lemma 4.3.
    have hsmall_int := lem_smallDrops hgp₀ hP₀_card (k_nat : ℤ)
    have hsmall_real : ((smallDropDistinctFlipSets P₀ (k_nat : ℤ)).card : ℝ) ≤ 32 * r ^ 8 := by
      have hcast : ((smallDropDistinctFlipSets P₀ (k_nat : ℤ)).card : ℝ) ≤
          8 * (n : ℝ) ^ 2 * (k_nat : ℝ) ^ 2 := by exact_mod_cast hsmall_int
      have hk2_le : (k_nat : ℝ) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
      have hn2 : (n : ℝ) ^ 2 = r ^ 6 := by rw [← hr3]; ring
      calc ((smallDropDistinctFlipSets P₀ (k_nat : ℤ)).card : ℝ)
          ≤ 8 * (n : ℝ) ^ 2 * (k_nat : ℝ) ^ 2 := hcast
        _ ≤ 8 * r ^ 6 * (4 * r ^ 2) := by
            rw [hn2]
            exact mul_le_mul_of_nonneg_left hk2_le (by positivity)
        _ = 32 * r ^ 8 := by ring
    have hcnt_real : (seq₀.distinctFlipCount : ℝ) ≤
        ((bigDropSteps P₀ seq₀ (k_nat : ℤ)).card : ℝ) +
          ((smallDropDistinctFlipSets P₀ (k_nat : ℤ)).card : ℝ) := by
      exact_mod_cast hcnt_split
    rw [← hr8]
    linarith

/-- **Theorem 4.1 (`thm:distinct`, `main.tex:228-231`, uniform `O(n^{8/3})` form across all
versions)**: there exists an absolute constant `c : ℝ` (`0 < c`) such that for every `n : ℕ`,
every version `V : SegmentVersion n`, and every valid flip sequence `seq` for `V`,
`(seq.distinctFlipCount : ℝ) ≤ c * (n : ℝ) ^ (8 / 3 : ℝ)`. -/
theorem thm_distinct_bigO :
    ∃ c : ℝ, 0 < c ∧ ∀ {n m : ℕ} {V : SegmentVersion n} {P : Finset Plane}
      (seq : FlipSequence P m), ValidVersionSeq V seq →
        (seq.distinctFlipCount : ℝ) ≤ c * (n : ℝ) ^ (8 / 3 : ℝ) :=
  ⟨34, by norm_num, fun seq hv ↦ thm_distinct seq hv⟩

/-- Specialization of **Theorem 4.1 (`thm:distinct`)** to the multigraph version `G`. -/
theorem thm_distinct_multigraph {P : Finset Plane} {n m : ℕ}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (seq : FlipSequence P m)
    (hst : ∀ k : Fin (m + 1), IsMultigraphOn P n (seq.states k)) :
    (seq.distinctFlipCount : ℝ) ≤ 34 * (n : ℝ) ^ (8 / 3 : ℝ) :=
  thm_distinct (V := multigraphVersion n) seq
    (validVersionSeq_iff.mpr
      ⟨hgp, { M | IsMultigraphOn P n M }, mem_multigraphVersion_instances P n, hst⟩)

/-- Specialization of **Theorem 4.1 (`thm:distinct`)** to the monochromatic matching version
`MM`. -/
theorem thm_distinct_monochromaticMatching {P : Finset Plane} {n m : ℕ}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (seq : FlipSequence P m)
    (hst : ∀ k : Fin (m + 1), IsMonochromaticMatchingOn P n (seq.states k)) :
    (seq.distinctFlipCount : ℝ) ≤ 34 * (n : ℝ) ^ (8 / 3 : ℝ) :=
  thm_distinct (V := monochromaticMatchingVersion n) seq
    (validVersionSeq_iff.mpr
      ⟨hgp, { M | IsMonochromaticMatchingOn P n M },
        mem_monochromaticMatchingVersion_instances P n, hst⟩)

/-- Specialization of **Theorem 4.1 (`thm:distinct`)** to the red-blue matching version `RB`. -/
theorem thm_distinct_redBlueMatching {R B : Finset Plane} {n m : ℕ}
    (hgp : EuclideanSpace.InAffineGeneralPosition ((R ∪ B : Finset Plane) : Set Plane))
    (seq : FlipSequence (R ∪ B) m)
    (hst : ∀ k : Fin (m + 1), IsRedBlueMatchingOn R B n (seq.states k)) :
    (seq.distinctFlipCount : ℝ) ≤ 34 * (n : ℝ) ^ (8 / 3 : ℝ) :=
  thm_distinct (V := redBlueMatchingVersion n) seq
    (validVersionSeq_iff.mpr
      ⟨hgp, { M | IsRedBlueMatchingOn R B n M }, mem_redBlueMatchingVersion_instances R B n, hst⟩)

/-- Specialization of **Theorem 4.1 (`thm:distinct`)** to the TSP tour version `TSP`. -/
theorem thm_distinct_tsp {P : Finset Plane} {n m : ℕ}
    (hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane))
    (seq : FlipSequence P m)
    (hst : ∀ k : Fin (m + 1), IsTSPTourOn P n (seq.states k)) :
    (seq.distinctFlipCount : ℝ) ≤ 34 * (n : ℝ) ^ (8 / 3 : ℝ) :=
  thm_distinct (V := tspVersion n) seq
    (validVersionSeq_iff.mpr ⟨hgp, { M | IsTSPTourOn P n M }, mem_tspVersion_instances P n, hst⟩)

end Papers.arxiv_2210_12036
