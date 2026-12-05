module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, Audie Warren, "A
   convex set with a rich difference", arXiv:2208.03258, https://arxiv.org/abs/2208.03258.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03258.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Convex Sets with a Rich Difference

This module formalizes the explicit construction of additively convex finite sets of size `2 * m`
having a nonzero difference of multiplicity at least `m`, both over `ℝ` and over `ℤ`, following
Section "The construction" of Oliver Roche-Newton and Audie Warren, *A convex set with a rich
difference* (`arXiv:2208.03258`).

## Main declarations

* `Papers.arxiv_2208_03258.constructionSeq`: `1`-indexed real sequence `a_1, ..., a_{2m}`
  parameterized by `δ : ℝ`.
* `Papers.arxiv_2208_03258.constructionSet`: the finset `(Finset.Icc 1 (2 * m)).image
  (constructionSeq m δ)`.
* `Papers.arxiv_2208_03258.strictMonoOn_constructionSeq`,
  `Papers.arxiv_2208_03258.card_constructionSet`,
  `Papers.arxiv_2208_03258.isAddConvex_constructionSet`,
  `Papers.arxiv_2208_03258.addDiffCount_constructionSet_ge`: monotonicity, cardinality `2 * m`,
  additive convexity, and multiplicity `m ≤ r_{A - A}(a_{m + 1})` for `m ≥ 1`, `δ > 0`, and
  `(m - 2) * δ < 1`.
* `Papers.arxiv_2208_03258.exists_isAddConvex_card_two_mul_and_addDiffCount_ge`: existence of
  an additively convex subset `A ⊆ ℝ` of size `2 * m` and `d ∈ A - A \ {0}` with
  `m ≤ r_{A - A}(d)`.
* `Papers.arxiv_2208_03258.intConstructionSeq`,
  `Papers.arxiv_2208_03258.intConstructionSet`,
  `Papers.arxiv_2208_03258.exists_isAddConvex_int_card_two_mul_and_addDiffCount_ge`: integer
  realization obtained by clearing denominators at `δ = 1 / m`.

## Source correspondence

* `main.tex`, Section "The construction":
  * `\label{thm:construction}`: `exists_isAddConvex_card_two_mul_and_addDiffCount_ge`.
  * Integer remark at the end of Section "The construction":
    `exists_isAddConvex_int_card_two_mul_and_addDiffCount_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2208_03258

/-! ### Real Construction -/

/-- Explicit `1`-indexed real sequence `a_1, ..., a_{2m}` of the construction with step parameter
`δ`. For `1 ≤ k ≤ m + 1`, `a_k = (k - 1) + δ * (k - 2) * (k - 1) / 2`, and for
`1 ≤ i ≤ m - 1`, `a_{m + 1 + i} = a_{1 + 2i} + a_{m + 1}`. -/
noncomputable def constructionSeq (m : ℕ) (δ : ℝ) : ℕ → ℝ
  | k =>
    if _ : k ≤ m + 1 then
      ((k : ℝ) - 1) + δ * (((k : ℝ) - 2) * ((k : ℝ) - 1) / 2)
    else if _ : k ≤ 2 * m then
      constructionSeq m δ (1 + 2 * (k - (m + 1))) +
        ((m : ℝ) + δ * ((m : ℝ) * ((m : ℝ) - 1) / 2))
    else 0
termination_by k => k
decreasing_by omega

/-- Evaluation of `constructionSeq` on the first half `k ≤ m + 1`. -/
lemma constructionSeq_le {m k : ℕ} (δ : ℝ) (hk : k ≤ m + 1) :
    constructionSeq m δ k = ((k : ℝ) - 1) + δ * (((k : ℝ) - 2) * ((k : ℝ) - 1) / 2) := by
  rw [constructionSeq]
  split_ifs
  rfl

/-- Initial value `a_1 = 0` of `constructionSeq`. -/
@[simp, grind =]
lemma constructionSeq_one (m : ℕ) (δ : ℝ) : constructionSeq m δ 1 = 0 := by
  rw [constructionSeq_le δ (by omega)]
  norm_num

/-- Second element `a_2 = 1` of `constructionSeq` for `m ≥ 1`. -/
lemma constructionSeq_two {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) : constructionSeq m δ 2 = 1 := by
  rw [constructionSeq_le δ (by omega)]
  norm_num

/-- Third element `a_3 = 2 + δ` of `constructionSeq` for `m ≥ 2`. -/
lemma constructionSeq_three {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) :
    constructionSeq m δ 3 = 2 + δ := by
  rw [constructionSeq_le δ (by omega)]
  norm_num

/-- Midpoint element `a_{m + 1} = m + δ * m * (m - 1) / 2` of `constructionSeq`. -/
lemma constructionSeq_succ_self (m : ℕ) (δ : ℝ) :
    constructionSeq m δ (m + 1) = (m : ℝ) + δ * ((m : ℝ) * ((m : ℝ) - 1) / 2) := by
  rw [constructionSeq_le δ le_rfl]
  push_cast
  ring

/-- Recurrence `a_{m + 1 + i} = a_{1 + 2i} + a_{m + 1}` for `0 ≤ i ≤ m - 1`. -/
lemma constructionSeq_add_eq {m i : ℕ} (δ : ℝ) (hi : i ≤ m - 1) :
    constructionSeq m δ (m + 1 + i) =
      constructionSeq m δ (1 + 2 * i) + constructionSeq m δ (m + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp
  · have hm : 1 ≤ m := by omega
    rw [constructionSeq]
    split_ifs <;> try omega
    rw [show (m + 1 + i) - (m + 1) = i by omega, constructionSeq_succ_self]

/-- The `2m`-element real finset `{a_1, ..., a_{2m}}` of the construction. -/
noncomputable def constructionSet (m : ℕ) (δ : ℝ) : Finset ℝ :=
  (Finset.Icc 1 (2 * m)).image (constructionSeq m δ)

/-- Definitional equality unfolding `constructionSet`. -/
lemma constructionSet_def (m : ℕ) (δ : ℝ) :
    constructionSet m δ = (Finset.Icc 1 (2 * m)).image (constructionSeq m δ) := rfl

/-- Membership characterization for `constructionSet`. -/
@[simp, grind =]
lemma mem_constructionSet_iff {m : ℕ} {δ x : ℝ} :
    x ∈ constructionSet m δ ↔ ∃ k ∈ Finset.Icc 1 (2 * m), constructionSeq m δ k = x := by
  simp [constructionSet_def]

/-- Consecutive differences in the first half `k ≤ m` satisfy
`a_{k + 1} - a_k = 1 + (k - 1) * δ`. -/
lemma constructionSeq_sub_first_half {m k : ℕ} (δ : ℝ) (hk : k ≤ m) :
    constructionSeq m δ (k + 1) - constructionSeq m δ k = 1 + ((k : ℝ) - 1) * δ := by
  rw [constructionSeq_le δ (by omega), constructionSeq_le δ (by omega)]
  push_cast
  ring

/-- For `m ≥ 2`, the bridge gap between the two halves is `a_{m + 2} - a_{m + 1} = 2 + δ`. -/
lemma constructionSeq_sub_bridge {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) :
    constructionSeq m δ (m + 2) - constructionSeq m δ (m + 1) = 2 + δ := by
  have h1 : constructionSeq m δ (m + 2) =
      constructionSeq m δ 3 + constructionSeq m δ (m + 1) := by
    simpa [show m + 1 + 1 = m + 2 by omega] using
      constructionSeq_add_eq (m := m) (i := 1) δ (by omega)
  rw [h1, constructionSeq_three hm δ]
  ring

/-- Consecutive differences in the second half satisfy
`a_{m + 2 + i} - a_{m + 1 + i} = a_{2i + 3} - a_{2i + 1}` for `m ≥ 2` and `i ≤ m - 2`. -/
lemma constructionSeq_sub_second_half {m i : ℕ} (hm : 2 ≤ m) (δ : ℝ) (hi : i ≤ m - 2) :
    constructionSeq m δ (m + 2 + i) - constructionSeq m δ (m + 1 + i) =
      constructionSeq m δ (2 * i + 3) - constructionSeq m δ (2 * i + 1) := by
  have h1 := constructionSeq_add_eq (m := m) (i := i + 1) δ (by omega)
  have h2 := constructionSeq_add_eq (m := m) (i := i) δ (by omega)
  rw [show m + 1 + (i + 1) = m + 2 + i by omega,
    show 1 + 2 * (i + 1) = 2 * i + 3 by omega] at h1
  rw [show 1 + 2 * i = 2 * i + 1 by omega] at h2
  rw [h1, h2]
  ring

/-- When `m ≥ 2` and `2 * i + 3 ≤ m + 1`, the second-half consecutive difference evaluates
explicitly to `2 + (4 * i + 1) * δ`. -/
lemma constructionSeq_sub_second_half_of_le {m i : ℕ} (hm : 2 ≤ m) (δ : ℝ) (hi : i ≤ m - 2)
    (hle : 2 * i + 3 ≤ m + 1) :
    constructionSeq m δ (m + 2 + i) - constructionSeq m δ (m + 1 + i) =
      2 + (4 * (i : ℝ) + 1) * δ := by
  rw [constructionSeq_sub_second_half hm δ hi, constructionSeq_le δ hle,
    constructionSeq_le δ (by omega)]
  push_cast
  ring

private lemma constructionSeq_prefix_step_and_convex {m : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : ((m : ℝ) - 2) * δ < 1) :
    ∀ N : ℕ, N ≤ 2 * m →
      (∀ k : ℕ, 1 ≤ k → k + 1 ≤ N →
        constructionSeq m δ k < constructionSeq m δ (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → k + 2 ≤ N →
        constructionSeq m δ (k + 1) - constructionSeq m δ k <
          constructionSeq m δ (k + 2) - constructionSeq m δ (k + 1)) := by
  intro N
  induction N with
  | zero =>
    intro _
    exact ⟨fun _ _ h ↦ by omega, fun _ _ h ↦ by omega⟩
  | succ N ih =>
    intro hN2m
    rcases le_or_gt (N + 1) (m + 1) with hle | hgt
    · refine ⟨fun k hk1 hk2 ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
      · rw [← sub_pos, constructionSeq_sub_first_half δ (by omega)]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        nlinarith
      · rw [constructionSeq_sub_first_half δ (by omega),
          constructionSeq_sub_first_half δ (by omega)]
        push_cast
        linarith
    · obtain ⟨ih_step, ih_conv⟩ := ih (by omega)
      have hm2 : 2 ≤ m := by omega
      obtain ⟨j, hjN⟩ : ∃ j : ℕ, N = m + 1 + j := ⟨N - (m + 1), by omega⟩
      have hj_le : j ≤ m - 2 := by omega
      have hnew_conv :
          constructionSeq m δ (m + j + 1) - constructionSeq m δ (m + j) <
            constructionSeq m δ (m + j + 2) - constructionSeq m δ (m + j + 1) := by
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [show m + 0 + 1 = m + 1 by omega, show m + 0 = m by omega,
            show m + 0 + 2 = m + 2 by omega,
            constructionSeq_sub_first_half δ le_rfl,
            constructionSeq_sub_bridge hm2 δ]
          linarith
        · have hsub1 :
              constructionSeq m δ (m + j + 2) - constructionSeq m δ (m + j + 1) =
                constructionSeq m δ (2 * j + 3) - constructionSeq m δ (2 * j + 1) := by
            simpa [show m + 2 + j = m + j + 2 by omega,
              show m + 1 + j = m + j + 1 by omega] using
              constructionSeq_sub_second_half hm2 δ hj_le
          have hsub0 :
              constructionSeq m δ (m + j + 1) - constructionSeq m δ (m + j) =
                constructionSeq m δ (2 * j + 1) - constructionSeq m δ (2 * j - 1) := by
            have h := constructionSeq_sub_second_half (m := m) (i := j - 1) hm2 δ (by omega)
            rwa [show m + 2 + (j - 1) = m + j + 1 by omega,
              show m + 1 + (j - 1) = m + j by omega,
              show 2 * (j - 1) + 3 = 2 * j + 1 by omega,
              show 2 * (j - 1) + 1 = 2 * j - 1 by omega] at h
          rw [hsub0, hsub1]
          have hc1 := ih_conv (2 * j - 1) (by omega) (by omega)
          have hc2 := ih_conv (2 * j) (by omega) (by omega)
          have hc3 := ih_conv (2 * j + 1) (by omega) (by omega)
          rw [show (2 * j - 1) + 1 = 2 * j by omega,
            show (2 * j - 1) + 2 = 2 * j + 1 by omega] at hc1
          linarith
      refine ⟨fun k hk1 hk2 ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
      · rcases le_or_gt (k + 1) N with hkN | hkN
        · exact ih_step k hk1 hkN
        · have hk_eq : k = m + j + 1 := by omega
          subst hk_eq
          have hprev : 0 < constructionSeq m δ (m + j + 1) - constructionSeq m δ (m + j) :=
            sub_pos.mpr (ih_step (m + j) (by omega) (by omega))
          rw [← sub_pos]
          linarith
      · rcases le_or_gt (k + 2) N with hkN | hkN
        · exact ih_conv k hk1 hkN
        · have hk_eq : k = m + j := by omega
          subst hk_eq
          exact hnew_conv

/-- For `m ≥ 1`, `δ > 0`, and `(m - 2) * δ < 1`, the sequence `constructionSeq m δ` is
strictly increasing on `Finset.Icc 1 (2 * m)`. -/
theorem strictMonoOn_constructionSeq {m : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : ((m : ℝ) - 2) * δ < 1) :
    StrictMonoOn (constructionSeq m δ) (Finset.Icc 1 (2 * m)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
  have hstep := (constructionSeq_prefix_step_and_convex hm hδ0 hδ1 (2 * m) le_rfl).1
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, y = x + (d + 1) := ⟨y - x - 1, by omega⟩
  induction d with
  | zero => exact hstep x hx.1 (by omega)
  | succ d ih =>
    exact (ih (by omega) (by omega)).trans (hstep (x + (d + 1)) (by omega) (by omega))

/-- The finset `constructionSet m δ` has cardinality `2 * m` for `m ≥ 1`, `δ > 0`, and
`(m - 2) * δ < 1`. -/
theorem card_constructionSet {m : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : ((m : ℝ) - 2) * δ < 1) :
    (constructionSet m δ).card = 2 * m := by
  rw [constructionSet_def,
    Finset.card_image_of_injOn (strictMonoOn_constructionSeq hm hδ0 hδ1).injOn,
    Nat.card_Icc]
  omega

/-- The finset `constructionSet m δ` is additively convex for `m ≥ 1`, `δ > 0`, and
`(m - 2) * δ < 1`. -/
theorem isAddConvex_constructionSet {m : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : ((m : ℝ) - 2) * δ < 1) :
    (constructionSet m δ).IsAddConvex := by
  rw [constructionSet_def, Finset.isAddConvex_image_Icc_nat_iff]
  · exact (constructionSeq_prefix_step_and_convex hm hδ0 hδ1 (2 * m) le_rfl).2
  · intro x hx y hy hxy
    exact strictMonoOn_constructionSeq hm hδ0 hδ1 hx hy hxy

/-- For `m ≥ 1`, `δ > 0`, and `(m - 2) * δ < 1`, the difference
`d = constructionSeq m δ (m + 1)` belongs to `constructionSet m δ - constructionSet m δ`,
is nonzero, and has at least `m` representations in `constructionSet m δ ×ˢ constructionSet m δ`. -/
theorem addDiffCount_constructionSet_ge {m : ℕ} {δ : ℝ}
    (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : ((m : ℝ) - 2) * δ < 1) :
    constructionSeq m δ (m + 1) ∈ constructionSet m δ - constructionSet m δ ∧
      constructionSeq m δ (m + 1) ≠ 0 ∧
      m ≤ Finset.addDiffCount (constructionSet m δ) (constructionSet m δ)
        (constructionSeq m δ (m + 1)) := by
  have hdpos : 0 < constructionSeq m δ (m + 1) := by
    rw [constructionSeq_succ_self]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hnonneg : 0 ≤ δ * ((m : ℝ) * ((m : ℝ) - 1) / 2) := by positivity
    linarith
  refine ⟨?_, hdpos.ne', ?_⟩
  · have hmem1 : constructionSeq m δ (m + 1) ∈ constructionSet m δ :=
      mem_constructionSet_iff.mpr ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hmem0 : (0 : ℝ) ∈ constructionSet m δ :=
      mem_constructionSet_iff.mpr
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, constructionSeq_one m δ⟩
    simpa using Finset.sub_mem_sub hmem1 hmem0
  · rw [Finset.addDiffCount_def]
    let f : ℕ → ℝ × ℝ := fun i ↦
      (constructionSeq m δ (m + 1 + i), constructionSeq m δ (1 + 2 * i))
    have hinj : Set.InjOn f (Finset.range m : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have h2 : constructionSeq m δ (1 + 2 * i) = constructionSeq m δ (1 + 2 * j) :=
        (Prod.mk.inj hij).2
      have heq := (strictMonoOn_constructionSeq hm hδ0 hδ1).injOn
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h2
      omega
    have hmaps : Set.MapsTo f (Finset.range m : Set ℕ)
        (((constructionSet m δ ×ˢ constructionSet m δ).filter
          fun p ↦ p.1 + -p.2 = constructionSeq m δ (m + 1)) : Set (ℝ × ℝ)) := by
      intro i hi
      rw [Finset.mem_coe, Finset.mem_range] at hi
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨mem_constructionSet_iff.mpr
          ⟨m + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
        mem_constructionSet_iff.mpr
          ⟨1 + 2 * i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩, ?_⟩
      dsimp [f]
      rw [constructionSeq_add_eq δ (by omega)]
      ring
    simpa using Finset.card_le_card_of_injOn f hmaps hinj

/-- For every integer `m ≥ 1`, there exist an additively convex finite set `A ⊆ ℝ` of size
`2 * m` and a nonzero difference `d ∈ A - A` with at least `m` representations in `A ×ˢ A`. -/
theorem exists_isAddConvex_card_two_mul_and_addDiffCount_ge {m : ℕ} (hm : 1 ≤ m) :
    ∃ (A : Finset ℝ) (d : ℝ),
      A.IsAddConvex ∧ A.card = 2 * m ∧ d ∈ A - A ∧ d ≠ 0 ∧
        m ≤ Finset.addDiffCount A A d := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ0 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hδ1 : ((m : ℝ) - 2) * (1 / (m : ℝ)) < 1 := by
    have hne : (m : ℝ) ≠ 0 := hmpos.ne'
    calc
      ((m : ℝ) - 2) * (1 / (m : ℝ)) = 1 - 2 / (m : ℝ) := by field_simp
      _ < 1 := by linarith [show (0 : ℝ) < 2 / (m : ℝ) by positivity]
  obtain ⟨hdmem, hdne, hcount⟩ := addDiffCount_constructionSet_ge hm hδ0 hδ1
  exact ⟨constructionSet m (1 / (m : ℝ)), constructionSeq m (1 / (m : ℝ)) (m + 1),
    isAddConvex_constructionSet hm hδ0 hδ1, card_constructionSet hm hδ0 hδ1,
    hdmem, hdne, hcount⟩

/-! ### Integer Realization -/

/-- Explicit `1`-indexed integer sequence `b_1, ..., b_{2m}` obtained by scaling the rational
construction at `δ = 1 / m` by `2 * m`. For `1 ≤ k ≤ m + 1`,
`b_k = 2 * m * (k - 1) + (k - 2) * (k - 1)`, and for `1 ≤ i ≤ m - 1`,
`b_{m + 1 + i} = b_{1 + 2i} + (3 * m ^ 2 - m)`. -/
def intConstructionSeq (m : ℕ) : ℕ → ℤ
  | k =>
    if _ : k ≤ m + 1 then
      2 * (m : ℤ) * ((k : ℤ) - 1) + ((k : ℤ) - 2) * ((k : ℤ) - 1)
    else if _ : k ≤ 2 * m then
      intConstructionSeq m (1 + 2 * (k - (m + 1))) + (3 * (m : ℤ) ^ 2 - (m : ℤ))
    else 0
termination_by k => k
decreasing_by omega

/-- Evaluation of `intConstructionSeq` on the first half `k ≤ m + 1`. -/
lemma intConstructionSeq_le {m k : ℕ} (hk : k ≤ m + 1) :
    intConstructionSeq m k = 2 * (m : ℤ) * ((k : ℤ) - 1) + ((k : ℤ) - 2) * ((k : ℤ) - 1) := by
  rw [intConstructionSeq]
  split_ifs
  rfl

/-- Initial value `b_1 = 0` of `intConstructionSeq`. -/
@[simp, grind =]
lemma intConstructionSeq_one (m : ℕ) : intConstructionSeq m 1 = 0 := by
  rw [intConstructionSeq_le (by omega)]
  norm_num

/-- Midpoint element `b_{m + 1} = 3 * m ^ 2 - m` of `intConstructionSeq`. -/
lemma intConstructionSeq_succ_self (m : ℕ) :
    intConstructionSeq m (m + 1) = 3 * (m : ℤ) ^ 2 - (m : ℤ) := by
  rw [intConstructionSeq_le le_rfl]
  push_cast
  ring

/-- Recurrence `b_{m + 1 + i} = b_{1 + 2i} + (3 * m ^ 2 - m)` for `0 ≤ i ≤ m - 1`. -/
lemma intConstructionSeq_add_eq {m i : ℕ} (hi : i ≤ m - 1) :
    intConstructionSeq m (m + 1 + i) =
      intConstructionSeq m (1 + 2 * i) + (3 * (m : ℤ) ^ 2 - (m : ℤ)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp [intConstructionSeq_succ_self]
  · have hm : 1 ≤ m := by omega
    rw [intConstructionSeq]
    split_ifs <;> try omega
    rw [show (m + 1 + i) - (m + 1) = i by omega]

/-- The `2m`-element integer finset `{b_1, ..., b_{2m}}`. -/
def intConstructionSet (m : ℕ) : Finset ℤ :=
  (Finset.Icc 1 (2 * m)).image (intConstructionSeq m)

/-- Definitional equality unfolding `intConstructionSet`. -/
lemma intConstructionSet_def (m : ℕ) :
    intConstructionSet m = (Finset.Icc 1 (2 * m)).image (intConstructionSeq m) := rfl

/-- Membership characterization for `intConstructionSet`. -/
@[simp, grind =]
lemma mem_intConstructionSet_iff {m : ℕ} {x : ℤ} :
    x ∈ intConstructionSet m ↔ ∃ k ∈ Finset.Icc 1 (2 * m), intConstructionSeq m k = x := by
  simp [intConstructionSet_def]

/-- Casting `intConstructionSeq m k` to `ℝ` equals `2 * m * constructionSeq m (1 / m) k` on
`k ≤ 2 * m` for `m ≥ 1`. -/
lemma intConstructionSeq_cast_eq {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, k ≤ 2 * m →
      (intConstructionSeq m k : ℝ) = 2 * (m : ℝ) * constructionSeq m (1 / (m : ℝ)) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk2m
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases le_or_gt k (m + 1) with hk1 | hk1
    · rw [intConstructionSeq_le hk1, constructionSeq_le (1 / (m : ℝ)) hk1]
      push_cast
      field_simp
    · obtain ⟨i, hk_eq⟩ : ∃ i : ℕ, k = m + 1 + i := ⟨k - (m + 1), by omega⟩
      have hi_le : i ≤ m - 1 := by omega
      have hlt : 1 + 2 * i < k := by omega
      rw [hk_eq, intConstructionSeq_add_eq hi_le, constructionSeq_add_eq (1 / (m : ℝ)) hi_le]
      push_cast
      rw [ih (1 + 2 * i) hlt (by omega), constructionSeq_succ_self]
      field_simp
      ring

private lemma delta_one_div_conditions {m : ℕ} (hm : 1 ≤ m) :
    (0 : ℝ) < 1 / (m : ℝ) ∧ ((m : ℝ) - 2) * (1 / (m : ℝ)) < 1 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hne : (m : ℝ) ≠ 0 := hmpos.ne'
  refine ⟨by positivity, ?_⟩
  calc
    ((m : ℝ) - 2) * (1 / (m : ℝ)) = 1 - 2 / (m : ℝ) := by field_simp
    _ < 1 := by linarith [show (0 : ℝ) < 2 / (m : ℝ) by positivity]

/-- For `m ≥ 1`, `intConstructionSeq m` is strictly increasing on `Finset.Icc 1 (2 * m)`. -/
theorem strictMonoOn_intConstructionSeq {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (intConstructionSeq m) (Finset.Icc 1 (2 * m)) := by
  obtain ⟨hδ0, hδ1⟩ := delta_one_div_conditions hm
  intro x hx y hy hxy
  have hx' := Finset.mem_Icc.mp (Finset.mem_coe.mp hx)
  have hy' := Finset.mem_Icc.mp (Finset.mem_coe.mp hy)
  rw [← Int.cast_lt (R := ℝ), intConstructionSeq_cast_eq hm x hx'.2,
    intConstructionSeq_cast_eq hm y hy'.2]
  have hmpos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_constructionSeq hm hδ0 hδ1 hx hy hxy) hmpos

/-- The integer finset `intConstructionSet m` has cardinality `2 * m` for `m ≥ 1`. -/
theorem card_intConstructionSet {m : ℕ} (hm : 1 ≤ m) :
    (intConstructionSet m).card = 2 * m := by
  rw [intConstructionSet_def,
    Finset.card_image_of_injOn (strictMonoOn_intConstructionSeq hm).injOn,
    Nat.card_Icc]
  omega

/-- The integer finset `intConstructionSet m` is additively convex for `m ≥ 1`. -/
theorem isAddConvex_intConstructionSet {m : ℕ} (hm : 1 ≤ m) :
    (intConstructionSet m).IsAddConvex := by
  obtain ⟨hδ0, hδ1⟩ := delta_one_div_conditions hm
  have hconv := (constructionSeq_prefix_step_and_convex hm hδ0 hδ1 (2 * m) le_rfl).2
  have hmpos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [intConstructionSet_def, Finset.isAddConvex_image_Icc_nat_iff]
  · intro x hx1 hx2
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    rw [intConstructionSeq_cast_eq hm x (by omega),
      intConstructionSeq_cast_eq hm (x + 1) (by omega),
      intConstructionSeq_cast_eq hm (x + 2) (by omega)]
    have hstep := hconv x hx1 hx2
    nlinarith
  · intro x hx y hy hxy
    exact strictMonoOn_intConstructionSeq hm hx hy hxy

/-- For every integer `m ≥ 1`, there exist an additively convex finite set `A ⊆ ℤ` of size
`2 * m` and a nonzero integer difference `d ∈ A - A` with at least `m` representations in
`A ×ˢ A`. -/
theorem exists_isAddConvex_int_card_two_mul_and_addDiffCount_ge {m : ℕ} (hm : 1 ≤ m) :
    ∃ (A : Finset ℤ) (d : ℤ),
      A.IsAddConvex ∧ A.card = 2 * m ∧ d ∈ A - A ∧ d ≠ 0 ∧
        m ≤ Finset.addDiffCount A A d := by
  let d : ℤ := 3 * (m : ℤ) ^ 2 - (m : ℤ)
  have hdne : d ≠ 0 := by
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    nlinarith
  have hdmem : d ∈ intConstructionSet m - intConstructionSet m := by
    have hmem1 : d ∈ intConstructionSet m :=
      mem_intConstructionSet_iff.mpr
        ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, intConstructionSeq_succ_self m⟩
    have hmem0 : (0 : ℤ) ∈ intConstructionSet m :=
      mem_intConstructionSet_iff.mpr
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, intConstructionSeq_one m⟩
    simpa using Finset.sub_mem_sub hmem1 hmem0
  have hcount : m ≤ Finset.addDiffCount (intConstructionSet m) (intConstructionSet m) d := by
    rw [Finset.addDiffCount_def]
    let f : ℕ → ℤ × ℤ := fun i ↦
      (intConstructionSeq m (m + 1 + i), intConstructionSeq m (1 + 2 * i))
    have hinj : Set.InjOn f (Finset.range m : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have h2 : intConstructionSeq m (1 + 2 * i) = intConstructionSeq m (1 + 2 * j) :=
        (Prod.mk.inj hij).2
      have heq := (strictMonoOn_intConstructionSeq hm).injOn
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h2
      omega
    have hmaps : Set.MapsTo f (Finset.range m : Set ℕ)
        (((intConstructionSet m ×ˢ intConstructionSet m).filter
          fun p ↦ p.1 + -p.2 = d) : Set (ℤ × ℤ)) := by
      intro i hi
      rw [Finset.mem_coe, Finset.mem_range] at hi
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨mem_intConstructionSet_iff.mpr
          ⟨m + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
        mem_intConstructionSet_iff.mpr
          ⟨1 + 2 * i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩, ?_⟩
      dsimp [f]
      rw [intConstructionSeq_add_eq (by omega)]
      ring
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  exact ⟨intConstructionSet m, d, isAddConvex_intConstructionSet hm,
    card_intConstructionSet hm, hdmem, hdne, hcount⟩

end Papers.arxiv_2208_03258
