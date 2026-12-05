module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Shukai Wang, Xiaoxiao Li,
   "$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel", arXiv:2205.13981 (v1),
   https://arxiv.org/abs/2205.13981. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_13981.StandardForm

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank Bounds and Span Structure for $\mathbb{Z}_3\mathbb{Z}_9$-Linear Codes

This module formalizes the rank upper/lower bounds and linear-span structure from Section 3 of
Minjia Shi, Shukai Wang, and Xiaoxiao Li, *$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and
kernel* (`arXiv:2205.13981v1`):

1. **Componentwise product**: `wordMul` and $p = 3$ carry polynomial expansion.
2. **Theorem 5(i) (`\label{th:5}`(i))**: `codeSpan_zpZp2LinearCode_eq_span_three`,
   `three_nsmul_carryP'_mem_closure_three`, and `three_nsmul_carryP'_mem_span_three`.
3. **Theorem 5(ii) (`\label{th:5}`(ii)) and Erratum 1**: general prime bound
   `IsType.codeRank_le_beta_add_delta_add_kappa`, literal disproof `th5_literal_disproof` at
   `(1, 3; 1, 3; 1)`, repaired `IsType.codeRank_bounds`, and `IsType.codeRank_sub_le`.
4. **Theorem 5(iii) (`\label{th:5}`(iii))**: `IsZpZp2LinearCode_codeSpan` and
   `exists_additiveCode_codeSpan`, plus binomial identity `rank_upper_binomial_eq`.

## Main declarations

* `Papers.arxiv_2205_13981.wordMul`, `Papers.arxiv_2205_13981.wordMul_def`,
  `Papers.arxiv_2205_13981.wordMul_fst`, `Papers.arxiv_2205_13981.wordMul_snd`,
  `Papers.arxiv_2205_13981.wordMul_comm`, `Papers.arxiv_2205_13981.wordMul_assoc`,
  `Papers.arxiv_2205_13981.three_nsmul_wordMul`.
* `Papers.arxiv_2205_13981.three_nsmul_carryP'_mem_closure_three`,
  `Papers.arxiv_2205_13981.three_nsmul_carryP'_mem_span_three`,
  `Papers.arxiv_2205_13981.codeSpan_zpZp2LinearCode_eq_span_three` (`\label{th:5}`(i)).
* `Papers.arxiv_2205_13981.IsType.codeRank_le_beta_add_delta_add_kappa`,
  `Papers.arxiv_2205_13981.th5_literal_counterexample`,
  `Papers.arxiv_2205_13981.th5_literal_disproof`,
  `Papers.arxiv_2205_13981.IsType.codeRank_bounds` (`\label{th:5}`(ii) repaired),
  `Papers.arxiv_2205_13981.IsType.codeRank_sub_le`.
* `Papers.arxiv_2205_13981.IsZpZp2LinearCode_codeSpan` (`\label{th:5}`(iii)),
  `Papers.arxiv_2205_13981.exists_additiveCode_codeSpan`,
  `Papers.arxiv_2205_13981.rank_upper_binomial_eq`.

## Source correspondence

* `main.tex` (`arXiv:2205.13981v1`):
  * Componentwise product & `th:5`(i) (lines 372–401): `wordMul`,
    `codeSpan_zpZp2LinearCode_eq_span_three`.
  * `th:5`(ii) (lines 385–386, 403–405): `IsType.codeRank_le_beta_add_delta_add_kappa`,
    `th5_literal_counterexample`, `th5_literal_disproof`, `IsType.codeRank_bounds`,
    `IsType.codeRank_sub_le`.
  * `th:5`(iii) (lines 387, 406–409): `IsZpZp2LinearCode_codeSpan`, `exists_additiveCode_codeSpan`.
  * Binomial rewrite (lines 416–420): `rank_upper_binomial_eq`.

## Formalization Notes

* Line 385 of `main.tex` (`arXiv:2205.13981v1`) writes
  `β + γ + κ` in the upper bound of Theorem 5(ii), which is false (counterexample at
  `(α, β; γ, δ; κ) = (1, 3; 1, 3; 1)` in `th5_literal_disproof`); the true bound matching
  line 386 and Theorem 7 is `β + δ + κ` (`IsType.codeRank_bounds`).
-/

public section

namespace Papers.arxiv_2205_13981

open Finset

/-! ### 1. Componentwise multiplication and $p = 3$ carry expansion -/

/-- Componentwise multiplication $\mathbf{u} * \mathbf{v}$ on
$\mathbb{Z}_p^\alpha \times \mathbb{Z}_{p^2}^\beta$. -/
def wordMul {p α β : ℕ} (u v : ZpZp2Word p α β) : ZpZp2Word p α β :=
  (u.1 * v.1, u.2 * v.2)

theorem wordMul_def {p α β : ℕ} (u v : ZpZp2Word p α β) :
    wordMul u v = (u.1 * v.1, u.2 * v.2) :=
  (rfl)

@[simp]
theorem wordMul_fst {p α β : ℕ} (u v : ZpZp2Word p α β) :
    (wordMul u v).1 = u.1 * v.1 :=
  (rfl)

@[simp]
theorem wordMul_snd {p α β : ℕ} (u v : ZpZp2Word p α β) :
    (wordMul u v).2 = u.2 * v.2 :=
  (rfl)

theorem wordMul_comm {p α β : ℕ} (u v : ZpZp2Word p α β) :
    wordMul u v = wordMul v u := by
  ext i <;> simp [mul_comm]

theorem wordMul_assoc {p α β : ℕ} (u v w : ZpZp2Word p α β) :
    wordMul (wordMul u v) w = wordMul u (wordMul v w) := by
  ext i <;> simp [mul_assoc]

theorem three_nsmul_wordMul {α β : ℕ} (u v : ZpZp2Word 3 α β) :
    3 • wordMul u v = (0, fun i ↦ (3 : ZMod (3 ^ 2)) * (u.2 i * v.2 i)) := by
  ext i
  · change 3 • (u.1 * v.1) i = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · change 3 • (u.2 * v.2) i = _
    rw [nsmul_eq_mul, Pi.mul_apply, Nat.cast_ofNat]

private lemma wordMul_zero_left {p α β : ℕ} (v : ZpZp2Word p α β) :
    wordMul 0 v = 0 := by ext i <;> simp

private lemma wordMul_zero_right {p α β : ℕ} (u : ZpZp2Word p α β) :
    wordMul u 0 = 0 := by ext i <;> simp

private lemma wordMul_add_left {p α β : ℕ} (u₁ u₂ v : ZpZp2Word p α β) :
    wordMul (u₁ + u₂) v = wordMul u₁ v + wordMul u₂ v := by ext i <;> simp [add_mul]

private lemma wordMul_add_right {p α β : ℕ} (u v₁ v₂ : ZpZp2Word p α β) :
    wordMul u (v₁ + v₂) = wordMul u v₁ + wordMul u v₂ := by ext i <;> simp [mul_add]

private lemma wordMul_nsmul_left {p α β : ℕ} (n : ℕ) (u v : ZpZp2Word p α β) :
    wordMul (n • u) v = n • wordMul u v := by
  ext i
  · change (n • u.1) i * v.1 i = (n • (u.1 * v.1)) i; simp [nsmul_eq_mul, mul_assoc]
  · change (n • u.2) i * v.2 i = (n • (u.2 * v.2)) i; simp [nsmul_eq_mul, mul_assoc]

private lemma wordMul_nsmul_right {p α β : ℕ} (n : ℕ) (u v : ZpZp2Word p α β) :
    wordMul u (n • v) = n • wordMul u v := by
  rw [wordMul_comm, wordMul_nsmul_left, wordMul_comm]

private lemma three_nsmul_wordMul_fst {α β : ℕ} (u v : ZpZp2Word 3 α β) :
    (3 • wordMul u v).1 = 0 := by rw [three_nsmul_wordMul]

private lemma three_nsmul_wordMul_snd {α β : ℕ} (u v : ZpZp2Word 3 α β) (i : Fin β) :
    (3 • wordMul u v).2 i = (3 : ZMod (3 ^ 2)) * (u.2 i * v.2 i) := by rw [three_nsmul_wordMul]

private lemma three_nsmul_carryP'_eq_wordMul {α β : ℕ} (u v : ZpZp2Word 3 α β) :
    3 • carryP' 3 α β u v =
      3 • wordMul u v + 3 • wordMul (wordMul u u) v + 3 • wordMul u (wordMul v v) := by
  rw [three_nsmul_carryP'_eq, three_nsmul_wordMul, three_nsmul_wordMul, three_nsmul_wordMul]
  ext i
  · simp
  · simp only [Prod.snd_add, Pi.add_apply, wordMul_snd, Pi.mul_apply]; ring

private lemma three_nsmul_three_nsmul {α β : ℕ} (w : ZpZp2Word 3 α β) :
    3 • (3 • w) = 0 := by
  rw [← mul_nsmul', show 3 * 3 = 3 ^ 2 by rfl]
  exact pow_sq_nsmul_zpZp2Word w

private lemma extGrayMap_three_nsmul_add {α β : ℕ} (x y : ZpZp2Word 3 α β) :
    extGrayMap 3 α β (3 • (x + y)) =
      extGrayMap 3 α β (3 • x) + extGrayMap 3 α β (3 • y) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [smul_add]
  exact extGrayMap_add_of_nsmul_eq_zero_left (three_nsmul_three_nsmul x) (3 • y)

private lemma extGrayMap_three_nsmul_nsmul {α β : ℕ} (n : ℕ) (x : ZpZp2Word 3 α β) :
    extGrayMap 3 α β (3 • (n • x)) = (n : ZMod 3) • extGrayMap 3 α β (3 • x) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [smul_comm]
  exact extGrayMap_nsmul_of_nsmul_eq_zero (three_nsmul_three_nsmul x) n

private lemma zmod3_three_eq_zero : (3 : ZMod 3) = 0 := by decide
private lemma zmod3_two_mul_two : (2 : ZMod 3) * 2 = 1 := by decide
private lemma zmod3_two_add_two : (2 : ZMod 3) + 2 = 1 := by decide
private lemma zmod3_one_add_two : (1 : ZMod 3) + 2 = 0 := by decide
private lemma zmod3_two_add_one : (2 : ZMod 3) + 1 = 0 := by decide

private lemma extGrayMap_three_nsmul_add3 {α β : ℕ} (x y z : ZpZp2Word 3 α β) :
    extGrayMap 3 α β (3 • x + 3 • y + 3 • z) =
      extGrayMap 3 α β (3 • x) + extGrayMap 3 α β (3 • y) + extGrayMap 3 α β (3 • z) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hxy : 3 • (3 • x + 3 • y) = 0 := by
    rw [smul_add, three_nsmul_three_nsmul, three_nsmul_three_nsmul, add_zero]
  rw [extGrayMap_add_of_nsmul_eq_zero_left hxy,
    extGrayMap_add_of_nsmul_eq_zero_left (three_nsmul_three_nsmul x)]

private lemma extGrayMap_three_nsmul_carryP'_nsmul_left {α β : ℕ} (n : ℕ)
    (a b : ZpZp2Word 3 α β) :
    extGrayMap 3 α β (3 • carryP' 3 α β (n • a) b) =
      (n : ZMod 3) • extGrayMap 3 α β (3 • wordMul a b) +
        ((n * n : ℕ) : ZMod 3) • extGrayMap 3 α β (3 • wordMul (wordMul a a) b) +
        (n : ZMod 3) • extGrayMap 3 α β (3 • wordMul a (wordMul b b)) := by
  rw [three_nsmul_carryP'_eq_wordMul, extGrayMap_three_nsmul_add3]
  simp only [wordMul_nsmul_left, wordMul_nsmul_right]
  rw [extGrayMap_three_nsmul_nsmul, extGrayMap_three_nsmul_nsmul, extGrayMap_three_nsmul_nsmul,
    extGrayMap_three_nsmul_nsmul, smul_smul, ← Nat.cast_mul]

private lemma extGrayMap_three_nsmul_carryP'_nsmul_right {α β : ℕ} (n : ℕ)
    (a b : ZpZp2Word 3 α β) :
    extGrayMap 3 α β (3 • carryP' 3 α β a (n • b)) =
      (n : ZMod 3) • extGrayMap 3 α β (3 • wordMul a b) +
        (n : ZMod 3) • extGrayMap 3 α β (3 • wordMul (wordMul a a) b) +
        ((n * n : ℕ) : ZMod 3) • extGrayMap 3 α β (3 • wordMul a (wordMul b b)) := by
  rw [carryP'_comm, extGrayMap_three_nsmul_carryP'_nsmul_left, wordMul_comm b a,
    wordMul_comm (wordMul b b) a, wordMul_comm b (wordMul a a)]
  abel

/-! ### 2. Theorem 5(i): `ZMod 3`-span of `zpZp2LinearCode C` -/

private lemma triple_wordMul_mem_of_sorted {α β δ : ℕ} (v : Fin δ → ZpZp2Word 3 α β)
    (T : AddSubgroup (ZpZp2Word 3 α β))
    (hT : ∀ x y z : Fin δ, x ≤ y → y ≤ z → 3 • wordMul (v x) (wordMul (v y) (v z)) ∈ T)
    (x y z : Fin δ) :
    3 • wordMul (v x) (wordMul (v y) (v z)) ∈ T := by
  have h12 : ∀ a b c : Fin δ,
      wordMul (v a) (wordMul (v b) (v c)) = wordMul (v b) (wordMul (v a) (v c)) := fun a b c ↦ by
    rw [← wordMul_assoc, wordMul_comm (v a) (v b), wordMul_assoc]
  have h23 : ∀ a b c : Fin δ,
      wordMul (v a) (wordMul (v b) (v c)) = wordMul (v a) (wordMul (v c) (v b)) := fun a b c ↦ by
    rw [wordMul_comm (v b) (v c)]
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact hT x y z hxy hyz
    · rcases le_total x z with hxz | hzx
      · rw [h23]; exact hT x z y hxz hzy
      · rw [h23, h12]; exact hT z x y hzx hxy
  · rcases le_total x z with hxz | hzx
    · rw [h12]; exact hT y x z hyx hxz
    · rcases le_total y z with hyz | hzy
      · rw [h12, h23]; exact hT y z x hyz hzx
      · rw [h12, h23, h12]; exact hT z y x hzy hyx

private lemma three_nsmul_carryP'_mem_submonoid {α β δ : ℕ} (v : Fin δ → ZpZp2Word 3 α β)
    (T : AddSubgroup (ZpZp2Word 3 α β))
    (h2 : ∀ k l : Fin δ, l ≤ k → 3 • wordMul (v k) (v l) ∈ T)
    (h3 : ∀ x y z : Fin δ, x ≤ y → y ≤ z → 3 • wordMul (v x) (wordMul (v y) (v z)) ∈ T)
    {a b : ZpZp2Word 3 α β}
    (ha : a ∈ AddSubmonoid.closure (Set.range v))
    (hb : b ∈ AddSubmonoid.closure (Set.range v)) :
    3 • carryP' 3 α β a b ∈ T := by
  have hmul2 : ∀ x ∈ AddSubmonoid.closure (Set.range v),
      ∀ y ∈ AddSubmonoid.closure (Set.range v), 3 • wordMul x y ∈ T := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem _ hx' =>
      obtain ⟨k, rfl⟩ := hx'
      intro y hy
      induction hy using AddSubmonoid.closure_induction with
      | mem _ hy' =>
        obtain ⟨l, rfl⟩ := hy'
        rcases le_total l k with hlk | hkl
        · exact h2 k l hlk
        · rw [wordMul_comm]; exact h2 l k hkl
      | zero => rw [wordMul_zero_right, smul_zero]; exact T.zero_mem
      | add _ _ _ _ ih₁ ih₂ => rw [wordMul_add_right, smul_add]; exact T.add_mem ih₁ ih₂
    | zero => intro _ _; rw [wordMul_zero_left, smul_zero]; exact T.zero_mem
    | add _ _ _ _ ih₁ ih₂ =>
      intro y hy; rw [wordMul_add_left, smul_add]; exact T.add_mem (ih₁ y hy) (ih₂ y hy)
  have hmul3 : ∀ x ∈ AddSubmonoid.closure (Set.range v),
      ∀ y ∈ AddSubmonoid.closure (Set.range v),
      ∀ z ∈ AddSubmonoid.closure (Set.range v), 3 • wordMul x (wordMul y z) ∈ T := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem _ hx' =>
      obtain ⟨ix, rfl⟩ := hx'
      intro y hy
      induction hy using AddSubmonoid.closure_induction with
      | mem _ hy' =>
        obtain ⟨iy, rfl⟩ := hy'
        intro z hz
        induction hz using AddSubmonoid.closure_induction with
        | mem _ hz' => obtain ⟨iz, rfl⟩ := hz'; exact triple_wordMul_mem_of_sorted v T h3 ix iy iz
        | zero => rw [wordMul_zero_right, wordMul_zero_right, smul_zero]; exact T.zero_mem
        | add _ _ _ _ ih₁ ih₂ =>
          rw [wordMul_add_right, wordMul_add_right, smul_add]; exact T.add_mem ih₁ ih₂
      | zero => intro _ _; rw [wordMul_zero_left, wordMul_zero_right, smul_zero]; exact T.zero_mem
      | add _ _ _ _ ih₁ ih₂ =>
        intro z hz; rw [wordMul_add_left, wordMul_add_right, smul_add]
        exact T.add_mem (ih₁ z hz) (ih₂ z hz)
    | zero => intro _ _ _ _; rw [wordMul_zero_left, smul_zero]; exact T.zero_mem
    | add _ _ _ _ ih₁ ih₂ =>
      intro y hy z hz; rw [wordMul_add_left, smul_add]
      exact T.add_mem (ih₁ y hy z hz) (ih₂ y hy z hz)
  rw [three_nsmul_carryP'_eq_wordMul, wordMul_assoc]
  exact T.add_mem (T.add_mem (hmul2 a ha b hb) (hmul3 a ha a ha b hb)) (hmul3 a ha b hb b hb)

private lemma exists_torsion_add_submonoid_of_isGeneratorBasis {α β γ δ : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} {u : Fin γ → ZpZp2Word 3 α β} {v : Fin δ → ZpZp2Word 3 α β}
    (hb : IsGeneratorBasis C u v) {w : ZpZp2Word 3 α β} (hw : w ∈ C) :
    ∃ a ∈ AddSubmonoid.closure (Set.range v),
      ∃ t : ZpZp2Word 3 α β, 3 • t = 0 ∧
        (∃ c₁ : Fin γ → ZMod 3, t = ∑ i, (c₁ i).val • u i) ∧ w = a + t := by
  have hb' := (isGeneratorBasis_def C u v).mp hb
  have hw_range : w ∈ Set.range (evalGen u v) := by rw [hb'.2.2.1]; exact hw
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := hw_range
  rw [evalGen_def]
  have ha : ∑ j : Fin δ, (c₂ j).val • v j ∈ AddSubmonoid.closure (Set.range v) :=
    sum_mem fun j _ ↦ nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self j)) _
  have ht : 3 • ∑ i : Fin γ, (c₁ i).val • u i = 0 := by
    rw [smul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hui : 3 • u i = 0 := by have h := addOrderOf_nsmul_eq_zero (u i); rwa [hb'.1 i] at h
    rw [smul_comm, hui, smul_zero]
  exact ⟨∑ j : Fin δ, (c₂ j).val • v j, ha, ∑ i : Fin γ, (c₁ i).val • u i, ht, ⟨c₁, rfl⟩,
    add_comm _ _⟩

/-- Every $3 P'(\mathbf{a}, \mathbf{b})$ for $\mathbf{a}, \mathbf{b} \in \mathcal{C}$ belongs
to the additive subgroup generated by $\{3\mathbf{v}_k * \mathbf{v}_l \mid l \le k\}$ and
$\{3\mathbf{v}_x * \mathbf{v}_y * \mathbf{v}_z \mid x \le y \le z\}$. -/
theorem three_nsmul_carryP'_mem_closure_three {α β γ δ : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} {u : Fin γ → ZpZp2Word 3 α β} {v : Fin δ → ZpZp2Word 3 α β}
    (hb : IsGeneratorBasis C u v) {a b : ZpZp2Word 3 α β} (ha : a ∈ C) (hb_mem : b ∈ C) :
    3 • carryP' 3 α β a b ∈ AddSubgroup.closure
      ({w | ∃ k l : Fin δ, l ≤ k ∧ w = 3 • wordMul (v k) (v l)} ∪
       {w | ∃ x y z : Fin δ, x ≤ y ∧ y ≤ z ∧
         w = 3 • wordMul (v x) (wordMul (v y) (v z))}) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨av, hav, ta, hta, -, rfl⟩ := exists_torsion_add_submonoid_of_isGeneratorBasis hb ha
  obtain ⟨bv, hbv, tb, htb, -, rfl⟩ := exists_torsion_add_submonoid_of_isGeneratorBasis hb hb_mem
  rw [carryP'_add_nsmul_left hta, carryP'_add_nsmul_right htb]
  refine three_nsmul_carryP'_mem_submonoid v _ (fun k l hlk ↦ ?_) (fun x y z hxy hyz ↦ ?_) hav hbv
  · exact AddSubgroup.subset_closure (Set.mem_union_left _ ⟨k, l, hlk, rfl⟩)
  · exact AddSubgroup.subset_closure (Set.mem_union_right _ ⟨x, y, z, hxy, hyz, rfl⟩)

/-- Every $\Phi(3 P'(\mathbf{a}, \mathbf{b}))$ for $\mathbf{a}, \mathbf{b} \in \mathcal{C}$
lies in the $\mathbb{Z}_3$-linear span of $\{\Phi(3\mathbf{v}_k * \mathbf{v}_l) \mid l \le k\}$
and $\{\Phi(3\mathbf{v}_x * \mathbf{v}_y * \mathbf{v}_z) \mid x \le y \le z\}$. -/
theorem three_nsmul_carryP'_mem_span_three {α β γ δ : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} {u : Fin γ → ZpZp2Word 3 α β} {v : Fin δ → ZpZp2Word 3 α β}
    (hb : IsGeneratorBasis C u v) {a b : ZpZp2Word 3 α β} (ha : a ∈ C) (hb_mem : b ∈ C) :
    extGrayMap 3 α β (3 • carryP' 3 α β a b) ∈ Submodule.span (ZMod 3)
      ({w | ∃ k l : Fin δ, l ≤ k ∧ w = extGrayMap 3 α β (3 • wordMul (v k) (v l))} ∪
       {w | ∃ x y z : Fin δ, x ≤ y ∧ y ≤ z ∧
         w = extGrayMap 3 α β (3 • wordMul (v x) (wordMul (v y) (v z)))}) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set T := AddSubgroup.closure
    ({w | ∃ k l : Fin δ, l ≤ k ∧ w = 3 • wordMul (v k) (v l)} ∪
     {w | ∃ x y z : Fin δ, x ≤ y ∧ y ≤ z ∧ w = 3 • wordMul (v x) (wordMul (v y) (v z))})
  set S := Submodule.span (ZMod 3)
    ({w | ∃ k l : Fin δ, l ≤ k ∧ w = extGrayMap 3 α β (3 • wordMul (v k) (v l))} ∪
     {w | ∃ x y z : Fin δ, x ≤ y ∧ y ≤ z ∧
       w = extGrayMap 3 α β (3 • wordMul (v x) (wordMul (v y) (v z)))})
  have him : ∀ w ∈ T, extGrayMap 3 α β w ∈ S ∧ 3 • w = 0 := fun w hw ↦ by
    induction hw using AddSubgroup.closure_induction with
    | mem _ hw₀ =>
      rcases hw₀ with ⟨k, l, hlk, rfl⟩ | ⟨x, y, z, hxy, hyz, rfl⟩
      · exact ⟨Submodule.subset_span (Set.mem_union_left _ ⟨k, l, hlk, rfl⟩),
          three_nsmul_three_nsmul _⟩
      · exact ⟨Submodule.subset_span (Set.mem_union_right _ ⟨x, y, z, hxy, hyz, rfl⟩),
          three_nsmul_three_nsmul _⟩
    | zero => exact ⟨by rw [extGrayMap_zero]; exact S.zero_mem, smul_zero 3⟩
    | add x y _ _ ihx ihy =>
      refine ⟨?_, by rw [smul_add, ihx.2, ihy.2, add_zero]⟩
      rw [extGrayMap_add_of_nsmul_eq_zero_left ihx.2 y]
      exact S.add_mem ihx.1 ihy.1
    | neg x _ ihx =>
      refine ⟨?_, by rw [smul_neg, ihx.2, neg_zero]⟩
      have h0 : extGrayMap 3 α β (x + -x) = 0 := by simp
      rw [extGrayMap_add_of_nsmul_eq_zero_left ihx.2 (-x)] at h0
      rw [eq_neg_of_add_eq_zero_right h0]
      exact S.neg_mem ihx.1
  exact (him _ (three_nsmul_carryP'_mem_closure_three hb ha hb_mem)).1

private lemma evalGen_single_u {p α β γ δ : ℕ} [Fact p.Prime]
    (u : Fin γ → ZpZp2Word p α β) (v : Fin δ → ZpZp2Word p α β) (i : Fin γ) :
    evalGen u v (Pi.single i 1, 0) = u i := by
  have hp : p.Prime := Fact.out
  rw [evalGen_def]
  simp only [Pi.zero_apply, ZMod.val_zero, zero_smul, sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt]

private lemma evalGen_single_v {p α β γ δ : ℕ} [Fact p.Prime]
    (u : Fin γ → ZpZp2Word p α β) (v : Fin δ → ZpZp2Word p α β) (j : Fin δ) :
    evalGen u v (0, Pi.single j 1) = v j := by
  have hp : p.Prime := Fact.out
  have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  rw [evalGen_def]
  simp only [Pi.zero_apply, ZMod.val_zero, zero_smul, sum_const_zero, zero_add]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp2]

/-- **Theorem 5(i)** (`\label{th:5}`(i)): for a $\mathbb{Z}_3\mathbb{Z}_9$-additive code
$\mathcal{C}$ with generator basis $(\{\mathbf{u}_i\}, \{\mathbf{v}_j\})$, $\langle C\rangle$
is spanned over $\mathbb{Z}_3$ by $\{\Phi(\mathbf{u}_i)\}$, $\{\Phi(\mathbf{v}_j)\}$,
$\{\Phi(3\mathbf{v}_k * \mathbf{v}_l)\}_{l \le k}$, and
$\{\Phi(3\mathbf{v}_x * \mathbf{v}_y * \mathbf{v}_z)\}_{x \le y \le z}$. -/
theorem codeSpan_zpZp2LinearCode_eq_span_three {α β γ δ : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} {u : Fin γ → ZpZp2Word 3 α β} {v : Fin δ → ZpZp2Word 3 α β}
    (hb : IsGeneratorBasis C u v) :
    codeSpan (zpZp2LinearCode C) = Submodule.span (ZMod 3)
      (Set.range (fun i : Fin γ ↦ extGrayMap 3 α β (u i)) ∪
       Set.range (fun j : Fin δ ↦ extGrayMap 3 α β (v j)) ∪
       {w | ∃ k l : Fin δ, l ≤ k ∧ w = extGrayMap 3 α β (3 • wordMul (v k) (v l))} ∪
       {w | ∃ x y z : Fin δ, x ≤ y ∧ y ≤ z ∧
         w = extGrayMap 3 α β (3 • wordMul (v x) (wordMul (v y) (v z)))}) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hb' := (isGeneratorBasis_def C u v).mp hb
  set S := Submodule.span (ZMod 3)
    (Set.range (fun i : Fin γ ↦ extGrayMap 3 α β (u i)) ∪
     Set.range (fun j : Fin δ ↦ extGrayMap 3 α β (v j)) ∪
     {w | ∃ k l : Fin δ, l ≤ k ∧ w = extGrayMap 3 α β (3 • wordMul (v k) (v l))} ∪
     {w | ∃ x y z : Fin δ, x ≤ y ∧ y ≤ z ∧
       w = extGrayMap 3 α β (3 • wordMul (v x) (wordMul (v y) (v z)))})
  have hu_mem : ∀ i : Fin γ, u i ∈ C := fun i ↦ by
    rw [← SetLike.mem_coe, ← hb'.2.2.1]; exact ⟨(Pi.single i 1, 0), evalGen_single_u u v i⟩
  have hv_mem : ∀ j : Fin δ, v j ∈ C := fun j ↦ by
    rw [← SetLike.mem_coe, ← hb'.2.2.1]; exact ⟨(0, Pi.single j 1), evalGen_single_v u v j⟩
  apply le_antisymm
  · have hav_mem_all : ∀ a ∈ AddSubmonoid.closure (Set.range v),
        extGrayMap 3 α β a ∈ S := by
      have hsub_av : ∀ a ∈ AddSubmonoid.closure (Set.range v), a ∈ C := fun a ha ↦ by
        induction ha using AddSubmonoid.closure_induction with
        | mem _ ha₀ => obtain ⟨j, rfl⟩ := ha₀; exact hv_mem j
        | zero => exact C.zero_mem
        | add _ _ _ _ hx hy => exact C.add_mem hx hy
      intro a ha
      induction ha using AddSubmonoid.closure_induction with
      | mem _ ha₀ =>
        obtain ⟨j, rfl⟩ := ha₀
        exact Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_right _ (Set.mem_range_self j))))
      | zero => rw [extGrayMap_zero]; exact S.zero_mem
      | add x y hx hy ihx ihy =>
        rw [extGrayMap_add_carryP']
        refine S.add_mem (S.add_mem ihx ihy) (S.smul_mem _ ?_)
        refine Submodule.span_mono (fun z hz ↦ ?_)
          (three_nsmul_carryP'_mem_span_three hb (hsub_av x hx) (hsub_av y hy))
        rcases hz with hkl | hxyz
        · exact Set.mem_union_left _ (Set.mem_union_right _ hkl)
        · exact Set.mem_union_right _ hxyz
    rw [codeSpan_def, Submodule.span_le]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_zpZp2LinearCode_iff.mp hz
    obtain ⟨av, hav, ta, hta, ⟨c₁, rfl⟩, rfl⟩ :=
      exists_torsion_add_submonoid_of_isGeneratorBasis hb hw
    have hta_mem : extGrayMap 3 α β (∑ i : Fin γ, (c₁ i).val • u i) ∈ S := by
      have hterm : ∀ i : Fin γ, 3 • ((c₁ i).val • u i) = 0 := fun i ↦ by
        have h := addOrderOf_nsmul_eq_zero (u i); rw [hb'.1 i] at h; rw [smul_comm, h, smul_zero]
      have hsum : ∀ s : Finset (Fin γ),
          extGrayMap 3 α β (∑ i ∈ s, (c₁ i).val • u i) ∈ S ∧
            3 • ∑ i ∈ s, (c₁ i).val • u i = 0 := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp [S.zero_mem]
        | @insert a s has ih =>
          rw [Finset.sum_insert has]
          refine ⟨?_, by rw [smul_add, hterm a, ih.2, add_zero]⟩
          rw [extGrayMap_add_of_nsmul_eq_zero_left (hterm a)]
          have hua : 3 • u a = 0 := by have h := addOrderOf_nsmul_eq_zero (u a); rwa [hb'.1 a] at h
          rw [extGrayMap_nsmul_of_nsmul_eq_zero hua]
          exact S.add_mem (S.smul_mem _ (Submodule.subset_span (Set.mem_union_left _
            (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_range_self a)))))) ih.1
      exact (hsum Finset.univ).1
    rw [extGrayMap_add_of_nsmul_eq_zero_right _ hta]
    exact S.add_mem (hav_mem_all av hav) hta_mem
  · set L := codeSpan (zpZp2LinearCode C)
    have hL_word : ∀ w ∈ C, extGrayMap 3 α β w ∈ L := fun w hw ↦ by
      change extGrayMap 3 α β w ∈ codeSpan (zpZp2LinearCode C)
      rw [codeSpan_def]
      exact Submodule.subset_span (mem_zpZp2LinearCode_iff.mpr ⟨w, hw, rfl⟩)
    have hQ : ∀ a ∈ C, ∀ b ∈ C, extGrayMap 3 α β (3 • carryP' 3 α β a b) ∈ L := fun a ha b hb ↦ by
      have hdiff : (2 : ZMod 3) • extGrayMap 3 α β (3 • carryP' 3 α β a b) =
          extGrayMap 3 α β (a + b) - extGrayMap 3 α β a - extGrayMap 3 α β b := by
        have hadd := extGrayMap_add_carryP' a b
        have h31 : ((3 - 1 : ℕ) : ZMod 3) = 2 := rfl
        rw [h31] at hadd; rw [hadd]; abel
      have h2 : extGrayMap 3 α β (3 • carryP' 3 α β a b) =
          (2 : ZMod 3) • (extGrayMap 3 α β (a + b) - extGrayMap 3 α β a - extGrayMap 3 α β b) := by
        rw [← hdiff, smul_smul, zmod3_two_mul_two, one_smul]
      rw [h2]
      exact L.smul_mem _ (L.sub_mem (L.sub_mem (hL_word _ (C.add_mem ha hb)) (hL_word a ha))
        (hL_word b hb))
    have hpair : ∀ a ∈ C, ∀ b ∈ C, extGrayMap 3 α β (3 • wordMul a b) ∈ L := fun a ha b hb ↦ by
      have heq1 := extGrayMap_three_nsmul_carryP'_nsmul_left 2 a b
      have heq2 := extGrayMap_three_nsmul_carryP'_nsmul_right 2 a b
      have h4 : ((2 * 2 : ℕ) : ZMod 3) = 1 := rfl
      have h2 : ((2 : ℕ) : ZMod 3) = 2 := rfl
      rw [h4, h2, one_smul] at heq1 heq2
      have hcomb : extGrayMap 3 α β (3 • wordMul a b) =
          extGrayMap 3 α β (3 • carryP' 3 α β (2 • a) b) +
            extGrayMap 3 α β (3 • carryP' 3 α β a (2 • b)) := by
        rw [heq1, heq2]
        set X := extGrayMap 3 α β (3 • wordMul a b)
        set Y := extGrayMap 3 α β (3 • wordMul (wordMul a a) b)
        set Z := extGrayMap 3 α β (3 • wordMul a (wordMul b b))
        have hXX : (2 : ZMod 3) • X + (2 : ZMod 3) • X = X := by
          rw [← add_smul, zmod3_two_add_two, one_smul]
        have hYY : Y + (2 : ZMod 3) • Y = 0 := by
          have h : (1 : ZMod 3) • Y + (2 : ZMod 3) • Y = 0 := by
            rw [← add_smul, zmod3_one_add_two, zero_smul]
          simpa only [one_smul] using h
        have hZZ : (2 : ZMod 3) • Z + Z = 0 := by
          have h : (2 : ZMod 3) • Z + (1 : ZMod 3) • Z = 0 := by
            rw [← add_smul, zmod3_two_add_one, zero_smul]
          simpa only [one_smul] using h
        calc X = X + 0 + 0 := by rw [add_zero, add_zero]
          _ = ((2 : ZMod 3) • X + (2 : ZMod 3) • X) + (Y + (2 : ZMod 3) • Y) +
              ((2 : ZMod 3) • Z + Z) := by rw [hXX, hYY, hZZ]
          _ = ((2 : ZMod 3) • X + Y + (2 : ZMod 3) • Z) +
              ((2 : ZMod 3) • X + (2 : ZMod 3) • Y + Z) := by abel
      rw [hcomb]
      exact L.add_mem (hQ (2 • a) (C.nsmul_mem ha 2) b hb) (hQ a ha (2 • b) (C.nsmul_mem hb 2))
    have htriple : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C,
        extGrayMap 3 α β (3 • wordMul a (wordMul b c)) ∈ L := fun a ha b hb c hc ↦ by
      have hexp : 3 • carryP' 3 α β (a + b) c =
          3 • carryP' 3 α β a c + 3 • carryP' 3 α β b c +
            2 • (3 • wordMul a (wordMul b c)) := by
        have h2s : ∀ (w : ZpZp2Word 3 α β) (i : Fin β), (2 • (3 • w)).2 i = 2 * (3 • w).2 i :=
          fun w i ↦ by change 2 • (3 • w).2 i = _; rw [nsmul_eq_mul, Nat.cast_ofNat]
        rw [three_nsmul_carryP'_eq_wordMul, three_nsmul_carryP'_eq_wordMul,
          three_nsmul_carryP'_eq_wordMul]
        ext i
        · simp only [Prod.fst_add, Pi.add_apply, three_nsmul_wordMul_fst, Pi.zero_apply, zero_add]
          change 0 = (2 • (3 • wordMul a (wordMul b c)).1) i
          rw [three_nsmul_wordMul_fst, smul_zero, Pi.zero_apply]
        · simp only [Prod.snd_add, Pi.add_apply, h2s, three_nsmul_wordMul_snd, wordMul_snd,
            Pi.mul_apply]
          ring
      have h1 : extGrayMap 3 α β (3 • carryP' 3 α β (a + b) c) =
          extGrayMap 3 α β (3 • carryP' 3 α β a c) +
            extGrayMap 3 α β (3 • carryP' 3 α β b c) +
            (2 : ZMod 3) • extGrayMap 3 α β (3 • wordMul a (wordMul b c)) := by
        have h3a : 3 • (3 • carryP' 3 α β a c) = 0 := nsmul_nsmul_carryP'_eq_zero a c
        have h3ab : 3 • (3 • carryP' 3 α β a c + 3 • carryP' 3 α β b c) = 0 := by
          rw [smul_add, h3a, nsmul_nsmul_carryP'_eq_zero b c, add_zero]
        rw [hexp, extGrayMap_add_of_nsmul_eq_zero_left h3ab,
          extGrayMap_add_of_nsmul_eq_zero_left h3a,
          extGrayMap_nsmul_of_nsmul_eq_zero (three_nsmul_three_nsmul _)]
        simp
      have h2 : (2 : ZMod 3) • extGrayMap 3 α β (3 • wordMul a (wordMul b c)) =
          extGrayMap 3 α β (3 • carryP' 3 α β (a + b) c) -
            extGrayMap 3 α β (3 • carryP' 3 α β a c) -
            extGrayMap 3 α β (3 • carryP' 3 α β b c) := by rw [h1]; abel
      have heq : extGrayMap 3 α β (3 • wordMul a (wordMul b c)) =
          (2 : ZMod 3) • (extGrayMap 3 α β (3 • carryP' 3 α β (a + b) c) -
            extGrayMap 3 α β (3 • carryP' 3 α β a c) -
            extGrayMap 3 α β (3 • carryP' 3 α β b c)) := by
        rw [← h2, smul_smul, zmod3_two_mul_two, one_smul]
      rw [heq]
      exact L.smul_mem _ (L.sub_mem (L.sub_mem (hQ (a + b) (C.add_mem ha hb) c hc)
        (hQ a ha c hc)) (hQ b hb c hc))
    rw [Submodule.span_le]
    rintro w (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, l, _, rfl⟩) | ⟨x, y, z, _, _, rfl⟩)
    · exact hL_word _ (hu_mem i)
    · exact hL_word _ (hv_mem j)
    · exact hpair _ (hv_mem k) _ (hv_mem l)
    · exact htriple _ (hv_mem x) _ (hv_mem y) _ (hv_mem z)

/-! ### 3. Theorem 5(ii), Erratum 1 disproof, and repaired bounds -/

private lemma grayMap_linear_coeff_eq {p : ℕ} [Fact p.Prime] (a : ZMod (p ^ 2)) (m : Fin p) :
    grayMap p a m = ((a.val / p : ℕ) : ZMod p) +
      (m.1 : ZMod p) * ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) a := by
  rw [grayMap_apply, ZMod.castHom_apply, ZMod.cast_eq_val]
  congr 2
  have h := congrArg (Nat.cast (R := ZMod p)) (Nat.div_add_mod a.val p)
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at h
  exact h

private lemma finrank_span_range_le_card {p : ℕ} [Fact p.Prime] {ι α : Type*} [Fintype ι]
    (f : ι → α → ZMod p) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range f)) ≤ Fintype.card ι := by
  rw [← Fintype.range_linearCombination (R := ZMod p) f]
  exact le_trans (LinearMap.finrank_range_le _) (by rw [Module.finrank_fintype_fun_eq_card])

/-- General-prime upper bound $\mathrm{rank}(C) \le \beta + \delta + \kappa$ for any
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code of type $(\alpha, \beta; \gamma, \delta; \kappa)$. -/
theorem IsType.codeRank_le_beta_add_delta_add_kappa {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ) :
    codeRank (zpZp2LinearCode C) ≤ β + δ + κ := by
  have hp : p.Prime := Fact.out
  obtain ⟨hκα, hκγ, hβ, T', T₂, T₁, S', S, R, hperm⟩ := hC.exists_isMixedPermEquiv_standardCode
  rw [hperm.codeRank_eq]
  set u := standardGenU hκα hκγ hβ T' T₂ T₁
  set v := standardGenV hκα hκγ hβ S' S R
  set C' := standardCode hκα hκγ hβ T' T₂ T₁ S' S R
  let U₁ : Fin κ → ZpZp2Image p α β := fun i₁ ↦
    extGrayMap p α β (u (splitRowEquiv hκγ (Sum.inl i₁)))
  let V : Fin δ → ZpZp2Image p α β := fun k ↦ extGrayMap p α β (v k)
  let constY : Fin β → ZpZp2Image p α β := fun j ↦
    Sum.elim 0 (fun jk ↦ if jk.1 = j then 1 else 0)
  let gen : Fin κ ⊕ (Fin δ ⊕ Fin β) → ZpZp2Image p α β := Sum.elim U₁ (Sum.elim V constY)
  let W : Submodule (ZMod p) (ZpZp2Image p α β) := Submodule.span (ZMod p) (Set.range gen)
  have hsub : zpZp2LinearCode C' ⊆ (W : Set (ZpZp2Image p α β)) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_zpZp2LinearCode_iff.mp hz
    rw [mem_standardCode_iff_exists_evalGen] at hw
    obtain ⟨⟨c₁, c₂⟩, rfl⟩ := hw
    let d : ZpZp2Image p α β := extGrayMap p α β (evalGen u v (c₁, c₂)) -
      ∑ i₁ : Fin κ, c₁ (splitRowEquiv hκγ (Sum.inl i₁)) • U₁ i₁ -
      ∑ k : Fin δ, ((c₂ k).val : ZMod p) • V k
    have hd_inl : ∀ x : Fin α, d (Sum.inl x) = 0 := fun x ↦ by
      simp only [d, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        extGrayMap_apply_inl, evalGen_def, Prod.fst_add, Prod.fst_sum, Pi.add_apply, U₁, V]
      have hfst_u : ∀ r : Fin γ, ((c₁ r).val • u r).1 x = (c₁ r) * (u r).1 x := fun r ↦ by
        change ((c₁ r).val • (u r).1) x = _; rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
      have hfst_v : ∀ k : Fin δ, ((c₂ k).val • v k).1 x = ((c₂ k).val : ZMod p) * (v k).1 x :=
        fun k ↦ by change ((c₂ k).val • (v k).1) x = _; rw [Pi.smul_apply, nsmul_eq_mul]
      simp_rw [hfst_u, hfst_v]
      rw [← Equiv.sum_comp (splitRowEquiv hκγ), Fintype.sum_sum_type]
      have hinr0 : ∑ i₂ : Fin (γ - κ),
          c₁ (splitRowEquiv hκγ (Sum.inr i₂)) * (u (splitRowEquiv hκγ (Sum.inr i₂))).1 x = 0 :=
        Finset.sum_eq_zero fun i₂ _ ↦ by simp [u]
      rw [hinr0, add_zero]; ring
    have hu_cast : ∀ (r : Fin γ) (j : Fin β),
        ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) ((u r).2 j) = 0 := fun r j ↦ by
      apply (ZMod.natCast_mul_eq_zero_iff p (sq p).symm hp.ne_zero _).mp
      have h := congrFun (congrArg Prod.snd (standardGenU_nsmul_eq_zero hκα hκγ hβ T' T₂ T₁ r)) j
      change (p • (u r).2) j = 0 at h; simpa [nsmul_eq_mul] using h
    have hd_inr : ∀ (j : Fin β) (m : Fin p),
        d (Sum.inr (j, m)) = d (Sum.inr (j, ⟨0, hp.pos⟩)) := fun j m ↦ by
      let castY : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)
      have hcast_eq : castY ((evalGen u v (c₁, c₂)).2 j) =
          ∑ k : Fin δ, ((c₂ k).val : ZMod p) * castY ((v k).2 j) := by
        rw [evalGen_def, Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
          Finset.sum_apply, map_add, map_sum, map_sum]
        have hu0 : ∑ r : Fin γ, castY (((c₁ r).val • u r).2 j) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            change castY ((c₁ r).val • (u r).2 j) = 0
            rw [nsmul_eq_mul, map_mul, hu_cast r j, mul_zero]
        rw [hu0, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change castY ((c₂ k).val • (v k).2 j) = _; rw [nsmul_eq_mul, map_mul, map_natCast]
      have hd_eval : ∀ m' : Fin p, d (Sum.inr (j, m')) =
          ((((evalGen u v (c₁, c₂)).2 j).val / p : ℕ) : ZMod p) -
            ∑ i₁ : Fin κ, c₁ (splitRowEquiv hκγ (Sum.inl i₁)) *
              ((((u (splitRowEquiv hκγ (Sum.inl i₁))).2 j).val / p : ℕ) : ZMod p) -
            ∑ k : Fin δ, ((c₂ k).val : ZMod p) * (((v k).2 j).val / p : ℕ) := fun m' ↦ by
        simp only [d, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          extGrayMap_apply_inr, U₁, V, grayMap_linear_coeff_eq]
        simp_rw [hu_cast, mul_zero, add_zero, mul_add, Finset.sum_add_distrib]
        have hmul : ∑ k : Fin δ, ((c₂ k).val : ZMod p) * ((m'.1 : ZMod p) * castY ((v k).2 j)) =
            (m'.1 : ZMod p) * castY ((evalGen u v (c₁, c₂)).2 j) := by
          rw [hcast_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        rw [hmul]; ring
      rw [hd_eval m, hd_eval ⟨0, hp.pos⟩]
    have hd_eq : d = ∑ j : Fin β, d (Sum.inr (j, ⟨0, hp.pos⟩)) • constY j := by
      ext x; rcases x with i | ⟨j, m⟩
      · rw [hd_inl i, Finset.sum_apply]; exact (Finset.sum_eq_zero fun j _ ↦ by simp [constY]).symm
      · rw [hd_inr j m, Finset.sum_apply, Finset.sum_eq_single j
          (fun j' _ hj' ↦ by simp [constY, hj'.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [constY]
    have hdW : d ∈ W := by
      rw [hd_eq]
      exact sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨Sum.inr (Sum.inr j), rfl⟩)
    have heq : extGrayMap p α β (evalGen u v (c₁, c₂)) =
        d + ∑ i₁ : Fin κ, c₁ (splitRowEquiv hκγ (Sum.inl i₁)) • U₁ i₁ +
          ∑ k : Fin δ, ((c₂ k).val : ZMod p) • V k := by dsimp only [d]; abel
    rw [SetLike.mem_coe, heq]
    exact W.add_mem (W.add_mem hdW (sum_mem fun i₁ _ ↦ W.smul_mem _
      (Submodule.subset_span ⟨Sum.inl i₁, rfl⟩)))
      (sum_mem fun k _ ↦ W.smul_mem _ (Submodule.subset_span ⟨Sum.inr (Sum.inl k), rfl⟩))
  have hle : codeSpan (zpZp2LinearCode C') ≤ W := by
    rw [codeSpan_def, Submodule.span_le]
    exact hsub
  calc codeRank (zpZp2LinearCode C')
      = Module.finrank (ZMod p) (codeSpan (zpZp2LinearCode C')) := codeRank_def _
    _ ≤ Module.finrank (ZMod p) W := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin κ ⊕ (Fin δ ⊕ Fin β)) := finrank_span_range_le_card gen
    _ = β + δ + κ := by simp; omega

/-- **Erratum 1 counterexample**: at $(\alpha, \beta; \gamma, \delta; \kappa) = (1, 3; 1, 3; 1)$
over $p = 3$, the standard code has `IsType C 1 3 1` and violates the literal Theorem 5(ii)
upper bound $\min(\beta + \gamma + \kappa, \dots) = 5$ since $\mathrm{rank}(C) \ge 7$. -/
theorem th5_literal_counterexample :
    ∃ (C : ZpZp2AdditiveCode 3 1 3),
      0 < 1 ∧ 0 < 3 ∧ 0 < 1 ∧ 0 < 3 ∧ 0 < 1 ∧
      SatisfiesTypeCond 1 3 1 3 1 ∧
      IsType C 1 3 1 ∧
      ¬ (codeRank (zpZp2LinearCode C) ≤
        min (3 + 1 + 1) (1 + 3 + Nat.choose (3 + 1) 2 + Nat.choose (3 + 2) 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let C : ZpZp2AdditiveCode 3 1 3 :=
    standardCode (p := 3) (α := 1) (β := 3) (γ := 1) (δ := 3) (κ := 1)
      (le_refl 1) (le_refl 1) (by omega) 0 0 0 0 0 0
  have hC : IsType C 1 3 1 := standardCode_isType _ _ _ 0 0 0 0 0 0
  refine ⟨C, by decide, by decide, by decide, by decide, by decide, ?_, hC, ?_⟩
  · rw [satisfiesTypeCond_iff]; decide
  · have hge := hC.codeRank_ge; omega

/-- **Erratum 1 disproof**: the literal Theorem 5(ii) upper bound $\beta + \gamma + \kappa$
in `main.tex` (line 385) is false even under
$0 < \alpha, \beta, \gamma, \delta, \kappa$ and condition `(1)`. -/
theorem th5_literal_disproof :
    ¬ ∀ α β γ δ κ (C : ZpZp2AdditiveCode 3 α β),
      0 < α → 0 < β → 0 < γ → 0 < δ → 0 < κ →
      SatisfiesTypeCond α β γ δ κ → IsType C γ δ κ →
      codeRank (zpZp2LinearCode C) ≤
        min (β + γ + κ) (γ + δ + Nat.choose (δ + 1) 2 + Nat.choose (δ + 2) 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro h
  obtain ⟨C, h1, h2, h3, h4, h5, hcond, htype, hnot⟩ := th5_literal_counterexample
  exact hnot (h 1 3 1 3 1 C h1 h2 h3 h4 h5 hcond htype)

private lemma card_pair_le_eq (δ : ℕ) :
    Fintype.card {kl : Fin δ × Fin δ // kl.2 ≤ kl.1} = Nat.choose (δ + 1) 2 := by
  induction δ with
  | zero =>
    have : IsEmpty {kl : Fin 0 × Fin 0 // kl.2 ≤ kl.1} := ⟨fun kl ↦ Fin.elim0 kl.1.1⟩
    simp
  | succ δ ih =>
    let e : {kl : Fin (δ + 1) × Fin (δ + 1) // kl.2 ≤ kl.1} ≃
        Fin (δ + 1) ⊕ {kl : Fin δ × Fin δ // kl.2 ≤ kl.1} :=
      { toFun := fun ⟨⟨k, l⟩, hlk⟩ ↦
          if hk : k = Fin.last δ then Sum.inl l
          else Sum.inr ⟨⟨⟨k.1, Fin.val_lt_last hk⟩,
            ⟨l.1, lt_of_le_of_lt hlk (Fin.val_lt_last hk)⟩⟩, hlk⟩
        invFun := Sum.elim
          (fun l ↦ ⟨⟨Fin.last δ, l⟩, Fin.le_last l⟩)
          (fun ⟨⟨k', l'⟩, hlk'⟩ ↦ ⟨⟨k'.castSucc, l'.castSucc⟩, hlk'⟩)
        left_inv := fun ⟨⟨k, l⟩, hlk⟩ ↦ by
          by_cases hk : k = Fin.last δ
          · subst hk; simp
          · simp [hk]
        right_inv := fun s ↦ by
          rcases s with l | ⟨⟨k', l'⟩, hlk'⟩
          · simp
          · simp [Fin.ne_of_lt (Fin.castSucc_lt_last k')] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, ih,
      Nat.choose_succ_succ (δ + 1) 1, Nat.choose_one_right, Nat.add_comm]

private lemma card_triple_le_eq (δ : ℕ) :
    Fintype.card {xyz : Fin δ × Fin δ × Fin δ // xyz.1 ≤ xyz.2.1 ∧ xyz.2.1 ≤ xyz.2.2} =
      Nat.choose (δ + 2) 3 := by
  induction δ with
  | zero =>
    have : IsEmpty {xyz : Fin 0 × Fin 0 × Fin 0 // xyz.1 ≤ xyz.2.1 ∧ xyz.2.1 ≤ xyz.2.2} :=
      ⟨fun xyz ↦ Fin.elim0 xyz.1.1⟩
    simp
  | succ δ ih =>
    let e : {xyz : Fin (δ + 1) × Fin (δ + 1) × Fin (δ + 1) //
          xyz.1 ≤ xyz.2.1 ∧ xyz.2.1 ≤ xyz.2.2} ≃
        {xy : Fin (δ + 1) × Fin (δ + 1) // xy.2 ≤ xy.1} ⊕
          {xyz : Fin δ × Fin δ × Fin δ // xyz.1 ≤ xyz.2.1 ∧ xyz.2.1 ≤ xyz.2.2} :=
      { toFun := fun ⟨⟨x, y, z⟩, hxy, hyz⟩ ↦
          if hz : z = Fin.last δ then Sum.inl ⟨⟨y, x⟩, hxy⟩
          else Sum.inr ⟨⟨⟨x.1, lt_of_le_of_lt (hxy.trans hyz) (Fin.val_lt_last hz)⟩,
              ⟨y.1, lt_of_le_of_lt hyz (Fin.val_lt_last hz)⟩,
              ⟨z.1, Fin.val_lt_last hz⟩⟩, ⟨hxy, hyz⟩⟩
        invFun := Sum.elim
          (fun ⟨⟨y, x⟩, hxy⟩ ↦ ⟨⟨x, y, Fin.last δ⟩, hxy, Fin.le_last y⟩)
          (fun ⟨⟨x', y', z'⟩, hxy, hyz⟩ ↦
            ⟨⟨x'.castSucc, y'.castSucc, z'.castSucc⟩, hxy, hyz⟩)
        left_inv := fun ⟨⟨x, y, z⟩, hxy, hyz⟩ ↦ by
          by_cases hz : z = Fin.last δ
          · subst hz; simp
          · simp [hz]
        right_inv := fun s ↦ by
          rcases s with ⟨⟨y, x⟩, hxy⟩ | ⟨⟨x', y', z'⟩, hxy, hyz⟩
          · simp
          · simp [Fin.ne_of_lt (Fin.castSucc_lt_last z')] }
    rw [Fintype.card_congr e, Fintype.card_sum, card_pair_le_eq (δ + 1), ih,
      Nat.choose_succ_succ (δ + 2) 2, Nat.add_comm]

/-- **Theorem 5(ii)** (`\label{th:5}`(ii), repaired): for any $\mathbb{Z}_3\mathbb{Z}_9$-additive
code of type $(\alpha, \beta; \gamma, \delta; \kappa)$,
$\gamma + 2\delta \le \mathrm{rank}(C) \le \min\bigl(\beta + \delta + \kappa,\; \gamma + \delta +
\binom{\delta+1}{2} + \binom{\delta+2}{3}\bigr)$. -/
theorem IsType.codeRank_bounds {α β γ δ κ : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} (hC : IsType C γ δ κ) :
    γ + 2 * δ ≤ codeRank (zpZp2LinearCode C) ∧
      codeRank (zpZp2LinearCode C) ≤
        min (β + δ + κ) (γ + δ + Nat.choose (δ + 1) 2 + Nat.choose (δ + 2) 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨hC.codeRank_ge, le_min hC.codeRank_le_beta_add_delta_add_kappa ?_⟩
  obtain ⟨u, v, hb⟩ := hC.exists_isGeneratorBasis
  rw [codeRank_def, codeSpan_zpZp2LinearCode_eq_span_three hb]
  let P2 := {kl : Fin δ × Fin δ // kl.2 ≤ kl.1}
  let P3 := {xyz : Fin δ × Fin δ × Fin δ // xyz.1 ≤ xyz.2.1 ∧ xyz.2.1 ≤ xyz.2.2}
  let f : Fin γ ⊕ Fin δ ⊕ P2 ⊕ P3 → ZpZp2Image 3 α β :=
    Sum.elim (fun i ↦ extGrayMap 3 α β (u i))
      (Sum.elim (fun j ↦ extGrayMap 3 α β (v j))
        (Sum.elim (fun kl ↦ extGrayMap 3 α β (3 • wordMul (v kl.1.1) (v kl.1.2)))
          (fun xyz ↦ extGrayMap 3 α β
            (3 • wordMul (v xyz.1.1) (wordMul (v xyz.1.2.1) (v xyz.1.2.2))))))
  have hrange : Set.range f =
      Set.range (fun i : Fin γ ↦ extGrayMap 3 α β (u i)) ∪
      Set.range (fun j : Fin δ ↦ extGrayMap 3 α β (v j)) ∪
      {w | ∃ k l : Fin δ, l ≤ k ∧ w = extGrayMap 3 α β (3 • wordMul (v k) (v l))} ∪
      {w | ∃ x y z : Fin δ, x ≤ y ∧ y ≤ z ∧
        w = extGrayMap 3 α β (3 • wordMul (v x) (wordMul (v y) (v z)))} := by
    ext w
    constructor
    · rintro ⟨i | j | ⟨⟨k, l⟩, hlk⟩ | ⟨⟨x, y, z⟩, hxy, hyz⟩, rfl⟩
      · exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
      · exact Or.inl (Or.inr ⟨k, l, hlk, rfl⟩)
      · exact Or.inr ⟨x, y, z, hxy, hyz, rfl⟩
    · rintro (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, l, hlk, rfl⟩) | ⟨x, y, z, hxy, hyz, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr (Sum.inl j), rfl⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨⟨k, l⟩, hlk⟩)), rfl⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨⟨x, y, z⟩, hxy, hyz⟩)), rfl⟩
  rw [← hrange]
  calc Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range f))
      ≤ Fintype.card (Fin γ ⊕ Fin δ ⊕ P2 ⊕ P3) := finrank_span_range_le_card f
    _ = γ + δ + Nat.choose (δ + 1) 2 + Nat.choose (δ + 2) 3 := by
      simp only [Fintype.card_sum, Fintype.card_fin, P2, P3, card_pair_le_eq, card_triple_le_eq]
      omega

/-- Corollary of Theorem 5(ii) (`\label{th:5}`(ii)): writing $\mathrm{rank}(C) = \gamma + 2\delta
+ \overline{r}$, one has $0 \le \overline{r} \le \min\bigl(\beta - (\gamma - \kappa) - \delta,\;
\binom{\delta+1}{2} + \binom{\delta+2}{3} - \delta\bigr)$. -/
theorem IsType.codeRank_sub_le {α β γ δ κ : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} (hC : IsType C γ δ κ) :
    codeRank (zpZp2LinearCode C) - (γ + 2 * δ) ≤
      min (β - (γ - κ) - δ) (Nat.choose (δ + 1) 2 + Nat.choose (δ + 2) 3 - δ) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨_, hκγ, hβ⟩ := hC.bounds
  obtain ⟨hge, hle⟩ := hC.codeRank_bounds
  rw [le_min_iff] at hle ⊢
  omega

/-- Binomial identity (lines 416–420):
$\gamma + \delta + \binom{\delta+1}{2} + \binom{\delta+2}{3} =
\gamma + 3\delta + 3\binom{\delta}{2} + \binom{\delta}{3}$. -/
theorem rank_upper_binomial_eq (γ δ : ℕ) :
    γ + δ + Nat.choose (δ + 1) 2 + Nat.choose (δ + 2) 3 =
      γ + 3 * δ + 3 * Nat.choose δ 2 + Nat.choose δ 3 := by
  rw [Nat.choose_succ_succ δ 1, Nat.choose_one_right,
    Nat.choose_succ_succ (δ + 1) 2, Nat.choose_succ_succ δ 2, Nat.choose_succ_succ δ 1,
    Nat.choose_one_right]
  ring

/-! ### 4. Theorem 5(iii): $\langle C \rangle$ is $\mathbb{Z}_3\mathbb{Z}_9$-linear -/

private lemma IsType.natCard_nsmulSubgroup_eq {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ) :
    Nat.card (AddCommGroup.nsmulSubgroup C p) = p ^ δ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmul := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy (↥C) p
  have hiso : ↥(pTorsionSubgroup C) ≃+ ↥(AddSubgroup.torsionBy C (p : ℤ)) := by
    rw [pTorsionSubgroup_def]
    exact (AddSubgroup.equivMapOfInjective (AddSubgroup.torsionBy C (p : ℤ)) C.subtype
      C.subtype_injective).symm
  rw [← Nat.card_congr hiso.toEquiv, hC.natCard_pTorsionSubgroup_eq, hC.natCard_eq] at hmul
  have hpow : p ^ (γ + 2 * δ) = p ^ δ * p ^ (γ + δ) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow] at hmul
  exact Nat.mul_right_cancel (pow_pos hp.pos _) hmul

/-- **Theorem 5(iii)** (`\label{th:5}`(iii), explicit code $\mathcal{S}_\mathcal{C}$): for
any $\mathbb{Z}_3\mathbb{Z}_9$-additive code $\mathcal{C}$ of type
$(\alpha, \beta; \gamma, \delta; \kappa)$, there exists a $\mathbb{Z}_3\mathbb{Z}_9$-additive
code $\mathcal{S}_\mathcal{C}$ of type $(\alpha, \beta; \gamma + \overline{r}, \delta; \kappa)$
with $\Phi(\mathcal{S}_\mathcal{C}) = \langle C \rangle$. -/
theorem exists_additiveCode_codeSpan {α β γ δ κ : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} (hC : IsType C γ δ κ) :
    ∃ S_C : ZpZp2AdditiveCode 3 α β,
      IsType S_C (γ + (codeRank (zpZp2LinearCode C) - (γ + 2 * δ))) δ κ ∧
      zpZp2LinearCode S_C = (codeSpan (zpZp2LinearCode C) : Set (ZpZp2Image 3 α β)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, v, hb⟩ := hC.exists_isGeneratorBasis
  set Gc : Set (ZpZp2Word 3 α β) :=
    {w | ∃ k l : Fin δ, l ≤ k ∧ w = 3 • wordMul (v k) (v l)} ∪
    {w | ∃ x y z : Fin δ, x ≤ y ∧ y ≤ z ∧
      w = 3 • wordMul (v x) (wordMul (v y) (v z))}
  set Tc : ZpZp2AdditiveCode 3 α β := AddSubgroup.closure Gc
  set S_C : ZpZp2AdditiveCode 3 α β := AddSubgroup.closure ((C : Set (ZpZp2Word 3 α β)) ∪ Gc)
  have hGc_prop : ∀ w ∈ Gc, w.1 = 0 ∧ 3 • w = 0 := fun w hw ↦ by
    rcases hw with ⟨k, l, _, rfl⟩ | ⟨x, y, z, _, _, rfl⟩
    · exact ⟨three_nsmul_wordMul_fst _ _, three_nsmul_three_nsmul _⟩
    · exact ⟨three_nsmul_wordMul_fst _ _, three_nsmul_three_nsmul _⟩
  have hTc_prop : ∀ t ∈ Tc, t.1 = 0 ∧ 3 • t = 0 := fun t ht ↦ by
    induction ht using AddSubgroup.closure_induction with
    | mem w hw => exact hGc_prop w hw
    | zero => exact ⟨rfl, smul_zero 3⟩
    | add x y _ _ ihx ihy =>
      exact ⟨by simp [ihx.1, ihy.1], by rw [smul_add, ihx.2, ihy.2, add_zero]⟩
    | neg x _ ihx => exact ⟨by simp [ihx.1], by rw [smul_neg, ihx.2, neg_zero]⟩
  have hC_le : C ≤ S_C := fun w hw ↦ AddSubgroup.subset_closure (Set.mem_union_left _ hw)
  have hTc_le : Tc ≤ S_C := AddSubgroup.closure_mono Set.subset_union_right
  have hS_decomp : ∀ w ∈ S_C, ∃ c ∈ C, ∃ t ∈ Tc, w = c + t := fun w hw ↦ by
    induction hw using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with hxC | hxG
      · exact ⟨x, hxC, 0, Tc.zero_mem, (add_zero x).symm⟩
      · exact ⟨0, C.zero_mem, x, AddSubgroup.subset_closure hxG, (zero_add x).symm⟩
    | zero => exact ⟨0, C.zero_mem, 0, Tc.zero_mem, (add_zero 0).symm⟩
    | add _ _ _ _ ihx ihy =>
      obtain ⟨cx, hcx, tx, htx, rfl⟩ := ihx; obtain ⟨cy, hcy, ty, hty, rfl⟩ := ihy
      refine ⟨cx + cy, C.add_mem hcx hcy, tx + ty, Tc.add_mem htx hty, ?_⟩; abel
    | neg _ _ ihx =>
      obtain ⟨cx, hcx, tx, htx, rfl⟩ := ihx
      refine ⟨-cx, C.neg_mem hcx, -tx, Tc.neg_mem htx, ?_⟩; abel
  have hlin : IsLinearCodeSet (zpZp2LinearCode S_C) := by
    rw [isLinearCodeSet_zpZp2LinearCode_iff]
    intro a ha b hb_mem
    obtain ⟨ca, hca, ta, hta, rfl⟩ := hS_decomp a ha
    obtain ⟨cb, hcb, tb, htb, rfl⟩ := hS_decomp b hb_mem
    rw [carryP'_add_nsmul_left (hTc_prop ta hta).2, carryP'_add_nsmul_right (hTc_prop tb htb).2]
    exact hTc_le (three_nsmul_carryP'_mem_closure_three hb hca hcb)
  have hspan_eq :
      zpZp2LinearCode S_C = (codeSpan (zpZp2LinearCode C) : Set (ZpZp2Image 3 α β)) := by
    obtain ⟨W, hW⟩ := (isLinearCodeSet_def _).mp hlin
    have hsub1 : (codeSpan (zpZp2LinearCode C) : Set (ZpZp2Image 3 α β)) ⊆
        zpZp2LinearCode S_C := by
      rw [← hW, SetLike.coe_subset_coe, codeSpan_def, Submodule.span_le]
      intro z hz; obtain ⟨w, hw, rfl⟩ := mem_zpZp2LinearCode_iff.mp hz
      rw [hW]; exact mem_zpZp2LinearCode_iff.mpr ⟨w, hC_le hw, rfl⟩
    have hsub2 : zpZp2LinearCode S_C ⊆ (codeSpan (zpZp2LinearCode C) : Set (ZpZp2Image 3 α β)) := by
      intro z hz; obtain ⟨w, hw, rfl⟩ := mem_zpZp2LinearCode_iff.mp hz
      obtain ⟨c, hc, t, ht, rfl⟩ := hS_decomp w hw
      rw [extGrayMap_add_of_nsmul_eq_zero_right c (hTc_prop t ht).2, SetLike.mem_coe]
      refine Submodule.add_mem _ (by
        rw [codeSpan_def]; exact Submodule.subset_span (mem_zpZp2LinearCode_iff.mpr ⟨c, hc, rfl⟩))
        ?_
      have ht_span : ∀ z ∈ Tc, extGrayMap 3 α β z ∈ codeSpan (zpZp2LinearCode C) := fun z hz ↦ by
        induction hz using AddSubgroup.closure_induction with
        | mem _ hz₀ =>
          rw [codeSpan_zpZp2LinearCode_eq_span_three hb]
          rcases hz₀ with ⟨k, l, hlk, rfl⟩ | ⟨x, y, z', hxy, hyz, rfl⟩
          · exact Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_right _
              ⟨k, l, hlk, rfl⟩))
          · exact Submodule.subset_span (Set.mem_union_right _ ⟨x, y, z', hxy, hyz, rfl⟩)
        | zero => simp
        | add x y hx _ ihx ihy =>
          rw [extGrayMap_add_of_nsmul_eq_zero_left (hTc_prop x hx).2 y]
          exact Submodule.add_mem _ ihx ihy
        | neg x hx ihx =>
          have h0 : extGrayMap 3 α β (x + -x) = 0 := by simp
          rw [extGrayMap_add_of_nsmul_eq_zero_left (hTc_prop x hx).2 (-x)] at h0
          rw [eq_neg_of_add_eq_zero_right h0]; exact Submodule.neg_mem _ ihx
      exact ht_span t ht
    exact Set.Subset.antisymm hsub2 hsub1
  obtain ⟨γ', δ', κ', hSC⟩ := exists_isType S_C
  have hproj_eq : pTorsionProjX S_C = pTorsionProjX C := by
    ext x; rw [mem_pTorsionProjX_iff, mem_pTorsionProjX_iff]
    constructor
    · rintro ⟨y, hy⟩; rw [mem_pTorsionSubgroup_iff] at hy
      obtain ⟨c, hc, t, ht, hct⟩ := hS_decomp (x, y) hy.1
      have hxt := hTc_prop t ht
      have hc1 : c.1 = x := by have := congrArg Prod.fst hct; simpa [hxt.1] using this.symm
      have hc3 : 3 • c = 0 := by
        have := congrArg (3 • ·) hct; rw [smul_add, hxt.2, add_zero, hy.2] at this; exact this.symm
      exact ⟨c.2, mem_pTorsionSubgroup_iff.mpr ⟨by rwa [← hc1], by rwa [← hc1]⟩⟩
    · rintro ⟨y, hy⟩; rw [mem_pTorsionSubgroup_iff] at hy
      exact ⟨y, mem_pTorsionSubgroup_iff.mpr ⟨hC_le hy.1, hy.2⟩⟩
  have hκ_eq : κ' = κ := by rw [← (isType_iff.mp hSC).2, ← (isType_iff.mp hC).2, hproj_eq]
  have h3mul : ∀ x : ZpZp2Word 3 α β, (∃ y : ↥S_C, 3 • y.1 = x) → ∃ c ∈ C, 3 • c = x := by
    rintro x ⟨⟨y, hy⟩, rfl⟩; obtain ⟨c, hc, t, ht, rfl⟩ := hS_decomp y hy
    exact ⟨c, hc, by rw [smul_add, (hTc_prop t ht).2, add_zero]⟩
  have hnsmul_equiv : AddCommGroup.nsmulSubgroup S_C 3 ≃+ AddCommGroup.nsmulSubgroup C 3 :=
    { toFun := fun ⟨⟨x, _⟩, hx3⟩ ↦
        ⟨⟨x, by
          obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp hx3
          obtain ⟨c, hc, hcx⟩ := h3mul x ⟨y, by simpa using congrArg Subtype.val hy⟩
          exact hcx ▸ C.nsmul_mem hc 3⟩,
         by
          obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp hx3
          obtain ⟨c, hc, hcx⟩ := h3mul x ⟨y, by simpa using congrArg Subtype.val hy⟩
          exact AddCommGroup.mem_nsmulSubgroup_iff.mpr ⟨⟨c, hc⟩, Subtype.ext hcx⟩⟩
      invFun := fun ⟨⟨x, hx⟩, hx3⟩ ↦
        ⟨⟨x, hC_le hx⟩, by
          obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp hx3
          exact AddCommGroup.mem_nsmulSubgroup_iff.mpr
            ⟨⟨y.1, hC_le y.2⟩, Subtype.ext (by simpa using congrArg Subtype.val hy)⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hδ_eq : δ' = δ := by
    have hcard := Nat.card_congr hnsmul_equiv.toEquiv
    rw [hSC.natCard_nsmulSubgroup_eq, hC.natCard_nsmulSubgroup_eq] at hcard
    exact Nat.pow_right_injective (by decide) hcard
  have hγ_eq : γ' = γ + (codeRank (zpZp2LinearCode C) - (γ + 2 * δ)) := by
    let _ : Finite (ZpZp2Image 3 α β) := inferInstance
    let _ : Fintype (codeSpan (zpZp2LinearCode C)) := Fintype.ofFinite _
    let f : ↥S_C → ↥(codeSpan (zpZp2LinearCode C)) := fun w ↦
      ⟨extGrayMap 3 α β w.1, by
        rw [← SetLike.mem_coe, ← hspan_eq]; exact mem_zpZp2LinearCode_iff.mpr ⟨w.1, w.2, rfl⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro a b hab; exact Subtype.ext (extGrayMap_injective (congrArg Subtype.val hab))
      · intro z
        have hz : z.1 ∈ zpZp2LinearCode S_C := by rw [hspan_eq]; exact z.2
        obtain ⟨w, hw, hwz⟩ := mem_zpZp2LinearCode_iff.mp hz
        exact ⟨⟨w, hw⟩, Subtype.ext hwz⟩
    have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
    rw [hSC.natCard_eq, hδ_eq, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 3) (V := codeSpan (zpZp2LinearCode C)),
      ZMod.card 3, ← codeRank_def] at hcard
    have hsum := Nat.pow_right_injective (by decide) hcard
    have hge := hC.codeRank_ge
    omega
  subst hγ_eq hδ_eq hκ_eq
  exact ⟨S_C, hSC, hspan_eq⟩

/-- **Theorem 5(iii)** (`\label{th:5}`(iii)): the $\mathbb{Z}_3$-linear span $\langle C \rangle$
of any $\mathbb{Z}_3\mathbb{Z}_9$-linear code $C = \Phi(\mathcal{C})$ is again
$\mathbb{Z}_3\mathbb{Z}_9$-linear. -/
theorem IsZpZp2LinearCode_codeSpan {α β : ℕ} (C : ZpZp2AdditiveCode 3 α β) :
    IsZpZp2LinearCode (codeSpan (zpZp2LinearCode C) : Set (ZpZp2Image 3 α β)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨γ, δ, κ, hC⟩ := exists_isType C
  obtain ⟨S_C, _, hS_C⟩ := exists_additiveCode_codeSpan hC
  exact (isZpZp2LinearCode_def _).mpr ⟨S_C, hS_C⟩

end Papers.arxiv_2205_13981
