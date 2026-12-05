module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassius Manuel, "An Upper Bound of the
   Information Flow From Children to Parent Node on Trees", arXiv:2204.10618 (v1),
   https://arxiv.org/abs/2204.10618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10618.UnsolvabilityDefs
public import Papers.arxiv_2204_10618.SpectralAndNorms

/-!
# Sufficient Conditions for Unsolvability in Expectation

Formalizes Section 9 of Cassius Manuel's *"An Upper Bound of the Information
Flow From Children to Parent Node on Trees"* (`arXiv:2204.10618v1`): the expected-norm
root-children inequality under the paper's exact `4 * ε / (1 + 2 * ε)` threshold (Proposition 9.1,
both nonstrict and strict forms), and the improved threshold `(8 / 5) * (π_min / √(1 - π_min))`
for depth-`g` expected-norm decay, unsolvability in expectation, and total-variation unsolvability
(Proposition 9.2).

## Main declarations

* `expectedMemDist_node_le_sqrt_one_add_sq`, `expectedMemDist_node_le`, `expectedMemDist_node_lt`:
  sharp `√(1 + B²)` bound and expected-norm root-children inequality (nonstrict and strict forms
  under `4 * ε / (1 + 2 * ε)`, Proposition 9.1).
* `expectedMemDist_le_of_isDaryDepth`, `isUnsolvableInExpectation_of_contraction`,
  `isTVUnsolvable_of_contraction`: depth-`g` expected-norm decay and expectation/TV unsolvability
  under `C * d < min (1 / 3) ((8 / 5) * (π_min / √(1 - π_min)))` (obtained directly at `ε = 2`,
  Proposition 9.2).

## Source correspondence

* `aap-template.tex` (`arXiv:2204.10618v1`), Section 9:
  * Proposition 9.1 (, `aap-template.tex:752-772`):
    `expectedMemDist_node_le_sqrt_one_add_sq`, `expectedMemDist_node_le`,
    `expectedMemDist_node_lt`.
  * Proposition 9.2 (`aap-template.tex:775-787`):
    `expectedMemDist_le_of_isDaryDepth`, `isUnsolvableInExpectation_of_contraction`,
    `isTVUnsolvable_of_contraction`.

## Formalization notes

* In Proposition 9.1, the general inequality is
  nonstrict (`≤`), with strict `<` holding when `1 ≤ deg`, `∀ c, 0 < C c`, and some child subtree
  has an observable informative pattern. Proving Proposition 9.1 directly via the telescoping
  product decomposition and Cauchy–Schwarz preserves the paper's exact `4 * ε / (1 + 2 * ε)`
  threshold, and instantiating at `ε = 2` yields Proposition 9.2 directly.
-/

public section

namespace Papers.arxiv_2204_10618

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

/-! ### 1. Private Analytic Helpers -/

section AnalyticHelpers

private lemma inf'_lt_one_of_isProbDist {S : Type*} [Fintype S] [Nontrivial S] {π : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) : univ.inf' univ_nonempty π < 1 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne S
  have hsum : π i + π j ≤ 1 := by
    classical
    calc π i + π j = ∑ x ∈ ({i, j} : Finset S), π x := (sum_pair hij).symm
      _ ≤ ∑ x : S, π x := sum_le_univ_sum_of_nonneg hπ.nonneg
      _ = 1 := hπ.sum_eq_one
  linarith [inf'_le π (mem_univ i), hπ_pos j]

private lemma weightedL2Norm_pos_of_ne {S : Type*} [Fintype S] {π : S → ℝ}
    (hπ_pos : ∀ i, 0 < π i) {x : S → ℝ} (hx : x ≠ 0) : 0 < weightedL2Norm π x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [weightedL2Norm_def, Real.sqrt_pos]
  exact lt_of_lt_of_le (mul_pos (hπ_pos i₀) (sq_pos_of_ne_zero hi₀))
    (single_le_sum (f := fun i : S ↦ π i * (x i) ^ 2)
      (fun i _ ↦ mul_nonneg (hπ_pos i).le (sq_nonneg _)) (mem_univ i₀))

private lemma prod_one_add_sq_le_one_add_sum_sq {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ c ∈ s, 0 ≤ b c) (hsum : ∑ c ∈ s, b c ≤ 2) :
    ∏ c ∈ s, (1 + (b c) ^ 2) ≤ 1 + (∑ c ∈ s, b c) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [prod_insert hx, sum_insert hx]
    set a : ℝ := b x; set B : ℝ := ∑ c ∈ t, b c
    have ha : 0 ≤ a := hb x (mem_insert_self x t)
    have hB : 0 ≤ B := sum_nonneg fun c hc ↦ hb c (mem_insert_of_mem hc)
    have haB : a + B ≤ 2 := by simpa only [sum_insert hx] using hsum
    have iht := ih (fun c hc ↦ hb c (mem_insert_of_mem hc)) (by linarith)
    have hstep1 : (1 + a ^ 2) * ∏ c ∈ t, (1 + (b c) ^ 2) ≤ (1 + a ^ 2) * (1 + B ^ 2) :=
      mul_le_mul_of_nonneg_left iht (by positivity)
    have hab_le1 : a * B ≤ 1 := by nlinarith [sq_nonneg (a - B), sq_nonneg (a + B)]
    exact hstep1.trans (by nlinarith [mul_nonneg ha hB, sq_nonneg (a * B)])

private lemma one_add_four_div_sq_lt_one_add_sq {ε : ℝ} (hε : 0 < ε) :
    1 + (4 * ε / (1 + 2 * ε)) ^ 2 < (1 + ε) ^ 2 := by
  have hden2 : 0 < (1 + 2 * ε) ^ 2 := by positivity
  rw [div_pow, one_add_div hden2.ne', div_lt_iff₀ hden2]
  have hdiff : (1 + ε) ^ 2 * (1 + 2 * ε) ^ 2 - ((1 + 2 * ε) ^ 2 + (4 * ε) ^ 2) =
      ε * (12 * (ε - 7 / 24) ^ 2 + 47 / 48 + 4 * ε ^ 3) := by ring
  have hpos : 0 < ε * (12 * (ε - 7 / 24) ^ 2 + 47 / 48 + 4 * ε ^ 3) := by
    have : 0 ≤ 12 * (ε - 7 / 24) ^ 2 := by positivity
    nlinarith [pow_pos hε 3]
  linarith

private lemma sqrt_one_add_four_div_sq_lt_one_add {ε : ℝ} (hε : 0 < ε) :
    √(1 + (4 * ε / (1 + 2 * ε)) ^ 2) < 1 + ε :=
  (Real.sqrt_lt' (by linarith)).mpr (one_add_four_div_sq_lt_one_add_sq hε)

private lemma prod_sub_prod_eq_sum_telescope :
    ∀ (deg : ℕ) (x y : Fin deg → ℝ),
      ∏ c : Fin deg, x c - ∏ c : Fin deg, y c =
        ∑ k : Fin deg,
          (∏ c ∈ univ.filter (· < k), x c) * (x k - y k) * (∏ c ∈ univ.filter (k < ·), y c)
  | 0, _, _ => by simp
  | deg + 1, x, y => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast_lt : (univ : Finset (Fin (deg + 1))).filter (· < Fin.last deg) =
        (univ : Finset (Fin deg)).image Fin.castSucc := by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hc ↦ ⟨⟨c.1, hc⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
    have hlast_gt : (univ : Finset (Fin (deg + 1))).filter (Fin.last deg < ·) = ∅ := by
      ext c; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.le_last c
    have hcast_lt : ∀ j : Fin deg,
        (univ : Finset (Fin (deg + 1))).filter (· < j.castSucc) =
          ((univ : Finset (Fin deg)).filter (· < j)).image Fin.castSucc := fun j ↦ by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_image, Fin.lt_def, Fin.val_castSucc]
      exact ⟨fun hc ↦ ⟨⟨c.1, lt_trans hc j.isLt⟩, hc, Fin.ext rfl⟩,
        by rintro ⟨i, hi, rfl⟩; exact hi⟩
    have hcast_gt : ∀ j : Fin deg,
        (univ : Finset (Fin (deg + 1))).filter (j.castSucc < ·) =
          insert (Fin.last deg) (((univ : Finset (Fin deg)).filter (j < ·)).image Fin.castSucc) :=
      fun j ↦ by
        ext c
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, Fin.lt_def,
          Fin.val_castSucc]
        refine ⟨fun hc ↦ ?_, by
          rintro (rfl | ⟨i, hi, rfl⟩)
          · exact j.isLt
          · exact Fin.castSucc_lt_castSucc_iff.mpr hi⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp c.isLt) with hlt | heq
        · right; exact ⟨⟨c.1, hlt⟩, hc, Fin.ext rfl⟩
        · left; exact Fin.ext heq
    have hlast_term :
        (∏ c ∈ univ.filter (· < Fin.last deg), x c) * (x (Fin.last deg) - y (Fin.last deg)) *
            (∏ c ∈ univ.filter (Fin.last deg < ·), y c) =
          (∏ j : Fin deg, x j.castSucc) * (x (Fin.last deg) - y (Fin.last deg)) := by
      rw [hlast_lt, prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective deg h), hlast_gt,
        prod_empty, mul_one]
    have hcast_term : ∀ j : Fin deg,
        (∏ c ∈ univ.filter (· < j.castSucc), x c) * (x j.castSucc - y j.castSucc) *
            (∏ c ∈ univ.filter (j.castSucc < ·), y c) =
          ((∏ i ∈ univ.filter (· < j), x i.castSucc) * (x j.castSucc - y j.castSucc) *
            (∏ i ∈ univ.filter (j < ·), y i.castSucc)) * y (Fin.last deg) := fun j ↦ by
      have hnotmem : Fin.last deg ∉
          ((univ : Finset (Fin deg)).filter (j < ·)).image Fin.castSucc := by
        simp only [mem_image, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        rintro ⟨i, _, hi⟩; omega
      rw [hcast_lt, prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective deg h),
        hcast_gt, prod_insert hnotmem,
        prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective deg h)]
      ring
    rw [hlast_term]
    simp_rw [hcast_term, ← sum_mul,
      ← prod_sub_prod_eq_sum_telescope deg (fun j ↦ x j.castSucc) (fun j ↦ y j.castSucc)]
    ring

end AnalyticHelpers

/-! ### 2. Bounds for Unsolvability in Expectation (Section 9) -/

section ExpectationBounds

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma ch_mulVec_likelihood_eq_patternProb_mul {π : S → ℝ} (hπ_pos : ∀ i, 0 < π i)
    {P : Matrix S S ℝ} {T : ChannelTree S} (hT : T.AllStochastic) (p : Pattern S T) (i : S) :
    (P *ᵥ likelihood T p) i =
      patternProb π T p *
        (if 0 < likelihood T p ⬝ᵥ π then (P *ᵥ normLikelihood π (likelihood T p)) i else 0) := by
  by_cases hpos : 0 < likelihood T p ⬝ᵥ π
  · simp only [hpos, ↓reduceIte, patternProb_eq_dotProduct, dotProduct_comm π,
      normLikelihood_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hpos.ne']
  · simp only [hpos, ↓reduceIte, mul_zero]
    have hnn := likelihood_nonneg hT p
    have hdot0 : likelihood T p ⬝ᵥ π = 0 :=
      le_antisymm (not_lt.mp hpos) (sum_nonneg fun j _ ↦ mul_nonneg (hnn j) (hπ_pos j).le)
    have hzero := (sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hnn j) (hπ_pos j).le).mp hdot0
    have hall0 : ∀ j : S, likelihood T p j = 0 := fun j ↦
      (mul_eq_zero.mp (hzero j (mem_univ j))).resolve_right (hπ_pos j).ne'
    simp [Matrix.mulVec, dotProduct, hall0]

private lemma expectedMemDist_node_summand_le {deg : ℕ} {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    {ch : Fin deg → Matrix S S ℝ} (hch_stoch : ∀ c, IsStochasticMatrix (ch c))
    {child : Fin deg → ChannelTree S} (hchild_stoch : ∀ c, (child c).AllStochastic)
    (sub : ∀ c : Fin deg, Pattern S (child c)) :
    (if 0 < likelihood (.node deg ch child) (.node sub) ⬝ᵥ π then
      patternProb π (.node deg ch child) (.node sub) *
        weightedL2Norm π (normLikelihood π (likelihood (.node deg ch child) (.node sub)) - 1)
    else 0) ≤
      weightedL2Norm π
        (fun i ↦ (∏ c : Fin deg, (ch c *ᵥ likelihood (child c) (sub c)) i) -
          ∏ c : Fin deg, patternProb π (child c) (sub c)) := by
  let X : S → ℝ := fun i ↦ ∏ c : Fin deg, (ch c *ᵥ likelihood (child c) (sub c)) i
  have hX_eq : likelihood (.node deg ch child) (.node sub) = X := funext fun i ↦ likelihood_node ..
  have hX_nn : ∀ i, 0 ≤ X i := fun i ↦
    prod_nonneg fun c _ ↦ sum_nonneg fun j _ ↦
      mul_nonneg ((hch_stoch c).nonneg i j) (likelihood_nonneg (hchild_stoch c) (sub c) j)
  have hinner_X : l2Inner π X 1 = X ⬝ᵥ π := by
    simp only [l2Inner_def, Pi.one_apply, mul_one, dotProduct]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hterm_eq :
      (if 0 < likelihood (.node deg ch child) (.node sub) ⬝ᵥ π then
        patternProb π (.node deg ch child) (.node sub) *
          weightedL2Norm π (normLikelihood π (likelihood (.node deg ch child) (.node sub)) - 1)
      else 0) =
        weightedL2Norm π (X - (l2Inner π X 1) • (1 : S → ℝ)) := by
    rw [hX_eq]
    by_cases hpos : 0 < X ⬝ᵥ π
    · simp only [hpos, ↓reduceIte, patternProb_eq_dotProduct, dotProduct_comm π, hX_eq]
      rw [← abs_of_pos hpos, ← weightedL2Norm_smul]
      congr 1; ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_one,
        normLikelihood_apply, hinner_X, mul_sub, mul_inv_cancel_left₀ hpos.ne']
    · simp only [hpos, ↓reduceIte]
      have hdot0 : X ⬝ᵥ π = 0 :=
        le_antisymm (not_lt.mp hpos) (sum_nonneg fun i _ ↦ mul_nonneg (hX_nn i) (hπ_pos i).le)
      have hzero := (sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hX_nn i) (hπ_pos i).le).mp hdot0
      have hX0 : X = 0 := funext fun i ↦
        (mul_eq_zero.mp (hzero i (mem_univ i))).resolve_right (hπ_pos i).ne'
      rw [hinner_X, hdot0, hX0, zero_smul, sub_zero, weightedL2Norm_zero]
  let K : ℝ := ∏ c : Fin deg, patternProb π (child c) (sub c)
  let Y : S → ℝ := X - K • (1 : S → ℝ)
  have hinner_Y : l2Inner π Y 1 = l2Inner π X 1 - K := by
    simp only [Y, l2Inner_def, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      mul_sub, sum_sub_distrib, ← sum_mul, hπ_prob.sum_eq_one, one_mul]
  have hshift : X - (l2Inner π X 1) • (1 : S → ℝ) = Y - (l2Inner π Y 1) • (1 : S → ℝ) := by
    ext i; simp only [Y, hinner_Y, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    ring
  rw [hterm_eq, hshift]
  exact (weightedL2Norm_sub_l2Inner_one_le hπ_prob Y).trans_eq
    (by congr 1; ext i; simp [Y, X, K])

private lemma weightedL2Norm_prod_sub_prod_le_sum {deg : ℕ} {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    {ch : Fin deg → Matrix S S ℝ}
    {child : Fin deg → ChannelTree S} (hchild_stoch : ∀ c, (child c).AllStochastic)
    (sub : ∀ c : Fin deg, Pattern S (child c)) :
    weightedL2Norm π
        (fun i ↦ (∏ c : Fin deg, (ch c *ᵥ likelihood (child c) (sub c)) i) -
          ∏ c : Fin deg, patternProb π (child c) (sub c)) ≤
      ∑ k : Fin deg,
        (∏ c ∈ univ.filter (· ≠ k), patternProb π (child c) (sub c)) *
          weightedL2Norm π (fun i ↦
            (∏ c ∈ univ.filter (· < k),
              (if 0 < likelihood (child c) (sub c) ⬝ᵥ π then
                (ch c *ᵥ normLikelihood π (likelihood (child c) (sub c))) i
              else 0)) *
            ((ch k *ᵥ likelihood (child k) (sub k)) i - patternProb π (child k) (sub k))) := by
  let Q : (c : Fin deg) → Pattern S (child c) → S → ℝ :=
    fun c p i ↦ (ch c *ᵥ likelihood (child c) p) i
  let Qbar : (c : Fin deg) → Pattern S (child c) → ℝ := fun c p ↦ patternProb π (child c) p
  let g : (c : Fin deg) → Pattern S (child c) → S → ℝ := fun c p i ↦
    if 0 < likelihood (child c) p ⬝ᵥ π then
      (ch c *ᵥ normLikelihood π (likelihood (child c) p)) i
    else 0
  have hdecomp :
      (fun i : S ↦ (∏ c : Fin deg, Q c (sub c) i) - ∏ c : Fin deg, Qbar c (sub c)) =
        ∑ k : Fin deg, fun i : S ↦
          (∏ c ∈ univ.filter (· ≠ k), Qbar c (sub c)) *
            ((∏ c ∈ univ.filter (· < k), g c (sub c) i) * (Q k (sub k) i - Qbar k (sub k))) := by
    ext i
    rw [prod_sub_prod_eq_sum_telescope deg (fun c ↦ Q c (sub c) i) (fun c ↦ Qbar c (sub c)),
      Finset.sum_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    have hlt : ∏ c ∈ univ.filter (· < k), Q c (sub c) i =
        (∏ c ∈ univ.filter (· < k), Qbar c (sub c)) *
          (∏ c ∈ univ.filter (· < k), g c (sub c) i) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun c _ ↦
        ch_mulVec_likelihood_eq_patternProb_mul hπ_pos (hchild_stoch c) (sub c) i
    have hsplit : (univ : Finset (Fin deg)).filter (· ≠ k) =
        univ.filter (· < k) ∪ univ.filter (k < ·) := by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_union]; exact ne_iff_lt_or_gt
    have hdisj : Disjoint
        ((univ : Finset (Fin deg)).filter (· < k))
        ((univ : Finset (Fin deg)).filter (k < ·)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hne : ∏ c ∈ univ.filter (· ≠ k), Qbar c (sub c) =
        (∏ c ∈ univ.filter (· < k), Qbar c (sub c)) *
          (∏ c ∈ univ.filter (k < ·), Qbar c (sub c)) := by rw [hsplit, prod_union hdisj]
    rw [hlt, hne]; ring
  rw [hdecomp]
  refine (weightedL2Norm_sum_le hπ_prob.nonneg univ _).trans (sum_le_sum fun k _ ↦ ?_)
  have hQbar_nn : 0 ≤ ∏ c ∈ univ.filter (· ≠ k), Qbar c (sub c) :=
    prod_nonneg fun c _ ↦ patternProb_nonneg hπ_prob.nonneg (hchild_stoch c) (sub c)
  change weightedL2Norm π ((∏ c ∈ univ.filter (· ≠ k), Qbar c (sub c)) •
    fun i : S ↦ (∏ c ∈ univ.filter (· < k), g c (sub c) i) * (Q k (sub k) i - Qbar k (sub k))) ≤ _
  rw [weightedL2Norm_smul, abs_of_nonneg hQbar_nn]

private lemma sum_Qbar_mul_g_sq_le {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {T : ChannelTree S} (hT : T.AllStochastic) (i : S) {b : ℝ}
    (hb : ∀ p : Pattern S T, 0 < likelihood T p ⬝ᵥ π →
      |(P *ᵥ normLikelihood π (likelihood T p)) i - 1| ≤ b) :
    ∑ p : Pattern S T,
      patternProb π T p *
        (if 0 < likelihood T p ⬝ᵥ π then (P *ᵥ normLikelihood π (likelihood T p)) i else 0) ^ 2 ≤
      1 + b ^ 2 := by
  let Qbar : Pattern S T → ℝ := fun p ↦ patternProb π T p
  let g : Pattern S T → ℝ := fun p ↦
    if 0 < likelihood T p ⬝ᵥ π then (P *ᵥ normLikelihood π (likelihood T p)) i else 0
  have hsum1 : ∑ p : Pattern S T, Qbar p = 1 := sum_patternProb_eq_one hπ_prob hT
  have hsum_g : ∑ p : Pattern S T, Qbar p * g p = 1 := by
    have hterm : ∀ p : Pattern S T, Qbar p * g p = (P *ᵥ likelihood T p) i := fun p ↦
      (ch_mulVec_likelihood_eq_patternProb_mul hπ_pos hT p i).symm
    simp_rw [hterm, Matrix.mulVec, dotProduct]; rw [sum_comm]
    calc ∑ j : S, ∑ p : Pattern S T, P i j * likelihood T p j
        = ∑ j : S, P i j * ∑ p : Pattern S T, likelihood T p j :=
          sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
      _ = ∑ j : S, P i j := sum_congr rfl fun j _ ↦ by rw [sum_likelihood_eq_one hT j, mul_one]
      _ = 1 := hP.row_sum i
  have hsq_le : ∑ p : Pattern S T, Qbar p * (g p - 1) ^ 2 ≤ b ^ 2 := by
    calc ∑ p : Pattern S T, Qbar p * (g p - 1) ^ 2
        ≤ ∑ p : Pattern S T, Qbar p * b ^ 2 := by
          refine sum_le_sum fun p _ ↦ ?_
          by_cases hpos : 0 < likelihood T p ⬝ᵥ π
          · refine mul_le_mul_of_nonneg_left ?_ (patternProb_nonneg hπ_prob.nonneg hT p)
            have hg_eq : g p = (P *ᵥ normLikelihood π (likelihood T p)) i := by simp [g, hpos]
            rw [hg_eq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb p hpos) 2
          · have hdot0 : likelihood T p ⬝ᵥ π = 0 :=
              le_antisymm (not_lt.mp hpos)
                (sum_nonneg fun j _ ↦ mul_nonneg (likelihood_nonneg hT p j) (hπ_pos j).le)
            have hQ0 : Qbar p = 0 := by
              dsimp only [Qbar]; rw [patternProb_eq_dotProduct, dotProduct_comm, hdot0]
            rw [hQ0, zero_mul, zero_mul]
      _ = (∑ p : Pattern S T, Qbar p) * b ^ 2 := (sum_mul ..).symm
      _ = b ^ 2 := by rw [hsum1, one_mul]
  calc ∑ p : Pattern S T, Qbar p * (g p) ^ 2
      = ∑ p : Pattern S T, (Qbar p + 2 * (Qbar p * g p - Qbar p) + Qbar p * (g p - 1) ^ 2) :=
        sum_congr rfl fun _ _ ↦ by ring
    _ = (∑ p : Pattern S T, Qbar p) + 2 * ((∑ p : Pattern S T, Qbar p * g p) -
          ∑ p : Pattern S T, Qbar p) + ∑ p : Pattern S T, Qbar p * (g p - 1) ^ 2 := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    _ ≤ 1 + b ^ 2 := by rw [hsum1, hsum_g]; linarith

private lemma sum_rest_weightedL2Norm_le [Nontrivial S] {deg : ℕ} {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    {ch : Fin deg → Matrix S S ℝ} (hch_stoch : ∀ c, IsStochasticMatrix (ch c))
    {child : Fin deg → ChannelTree S} (hchild_stoch : ∀ c, (child c).AllStochastic)
    {C : Fin deg → ℝ} (hC_nonneg : ∀ c, 0 ≤ C c)
    (hC : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (ch c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    {B : ℝ} (hB_le : B ≤ 2)
    (hsumC : ∑ c : Fin deg, C c ≤
      (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π)) * B)
    (k : Fin deg) (p_k : Pattern S (child k)) :
    ∑ rest : (∀ c : {c : Fin deg // c ≠ k}, Pattern S (child c.1)),
      (∏ c : {c : Fin deg // c ≠ k}, patternProb π (child c.1) (rest c)) *
        weightedL2Norm π (fun i ↦
          (∏ c : {c : Fin deg // c ≠ k},
            if c.1 < k then
              (if 0 < likelihood (child c.1) (rest c) ⬝ᵥ π then
                (ch c.1 *ᵥ normLikelihood π (likelihood (child c.1) (rest c))) i
              else 0)
            else 1) *
          ((ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k)) ≤
      √(1 + B ^ 2) *
        weightedL2Norm π (fun i ↦
          (ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k) := by
  let ι := {c : Fin deg // c ≠ k}
  let P_rest := ∀ c : ι, Pattern S (child c.1)
  let W : P_rest → ℝ := fun rest ↦ ∏ c : ι, patternProb π (child c.1) (rest c)
  let g : (c : Fin deg) → Pattern S (child c) → S → ℝ := fun c p i ↦
    if 0 < likelihood (child c) p ⬝ᵥ π then
      (ch c *ᵥ normLikelihood π (likelihood (child c) p)) i
    else 0
  let A : P_rest → ℝ := fun rest ↦
    weightedL2Norm π (fun i ↦
      (∏ c : ι, if c.1 < k then g c.1 (rest c) i else 1) *
        ((ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k))
  have hW_nn : ∀ rest : P_rest, 0 ≤ W rest := fun rest ↦
    prod_nonneg fun c _ ↦ patternProb_nonneg hπ_prob.nonneg (hchild_stoch c.1) (rest c)
  have hW_sum : ∑ rest : P_rest, W rest = 1 := by
    rw [← Fintype.prod_sum fun (c : ι) (p : Pattern S (child c.1)) ↦ patternProb π (child c.1) p]
    exact prod_eq_one fun c _ ↦ sum_patternProb_eq_one hπ_prob (hchild_stoch c.1)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset P_rest)
    (fun rest ↦ √(W rest)) (fun rest ↦ √(W rest) * A rest)
  have hcs_lhs : ∑ rest : P_rest, √(W rest) * (√(W rest) * A rest) =
      ∑ rest : P_rest, W rest * A rest :=
    sum_congr rfl fun rest _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hW_nn rest)]
  have hcs_r1 : ∑ rest : P_rest, (√(W rest)) ^ 2 = 1 := by
    have hsq : ∀ rest : P_rest, (√(W rest)) ^ 2 = W rest := fun rest ↦ Real.sq_sqrt (hW_nn rest)
    simp_rw [hsq, hW_sum]
  have hcs_r2 : ∑ rest : P_rest, (√(W rest) * A rest) ^ 2 =
      ∑ rest : P_rest, W rest * (A rest) ^ 2 :=
    sum_congr rfl fun rest _ ↦ by rw [mul_pow, Real.sq_sqrt (hW_nn rest)]
  rw [hcs_lhs, hcs_r1, hcs_r2, one_mul] at hcs
  set pmin : ℝ := univ.inf' univ_nonempty π
  have hpmin_pos : 0 < pmin := (lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hπ_pos i
  have hpmin_lt1 : pmin < 1 := inf'_lt_one_of_isProbDist hπ_prob hπ_pos
  have h1pmin_pos : 0 < 1 - pmin := sub_pos.mpr hpmin_lt1
  let b : Fin deg → ℝ := fun c ↦ (√(1 - pmin) / pmin) * C c
  have hb_nn : ∀ c : Fin deg, 0 ≤ b c := fun c ↦ by have := hC_nonneg c; positivity
  have hb_sum_le : ∑ c : Fin deg, b c ≤ B := by
    calc ∑ c : Fin deg, b c = (√(1 - pmin) / pmin) * ∑ c : Fin deg, C c := (mul_sum ..).symm
      _ ≤ (√(1 - pmin) / pmin) * ((pmin / √(1 - pmin)) * B) :=
          mul_le_mul_of_nonneg_left hsumC (by positivity)
      _ = B := by field_simp [hpmin_pos.ne', (Real.sqrt_pos.mpr h1pmin_pos).ne']
  have hb_entry : ∀ (c : Fin deg) (i : S) (p : Pattern S (child c)),
      0 < likelihood (child c) p ⬝ᵥ π →
        |(ch c *ᵥ normLikelihood π (likelihood (child c) p)) i - 1| ≤ b c := by
    intro c i p hpos
    have hv := isNormalizedLikelihood_normLikelihood (likelihood_nonneg (hchild_stoch c) p) hpos
    have hinf := (abs_le_infNorm (ch c *ᵥ normLikelihood π (likelihood (child c) p) - 1) i).trans
      (infNorm_le_weightedL2Norm_div_sqrt_inf' hπ_pos _)
    have h1 : weightedL2Norm π (ch c *ᵥ normLikelihood π (likelihood (child c) p) - 1) / √pmin ≤
        C c * √(pmin⁻¹ - 1) / √pmin :=
      div_le_div_of_nonneg_right
        ((hC c _ hv).trans (mul_le_mul_of_nonneg_left
          (weightedL2Norm_sub_one_le_sqrt_inv_inf'_sub_one hπ_prob hπ_pos hv) (hC_nonneg c)))
        (Real.sqrt_nonneg pmin)
    have hratio : √(pmin⁻¹ - 1) / √pmin = √(1 - pmin) / pmin := by
      have hsub_eq : pmin⁻¹ - 1 = (1 - pmin) / pmin := by field_simp [hpmin_pos.ne']
      rw [hsub_eq, Real.sqrt_div h1pmin_pos.le, div_div, Real.mul_self_sqrt hpmin_pos.le]
    have h2 : C c * √(pmin⁻¹ - 1) / √pmin = b c := by
      calc C c * √(pmin⁻¹ - 1) / √pmin = C c * (√(pmin⁻¹ - 1) / √pmin) := by ring
        _ = (√(1 - pmin) / pmin) * C c := by rw [hratio]; ring
    exact hinf.trans (h1.trans_eq h2)
  have hvar : ∑ rest : P_rest, W rest * (A rest) ^ 2 ≤
      (1 + B ^ 2) *
        (weightedL2Norm π (fun i ↦
          (ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k)) ^ 2 := by
    have hA_sq : ∀ rest : P_rest, W rest * (A rest) ^ 2 =
        ∑ i : S, π i * ((ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k) ^ 2 *
          ∏ c : ι, patternProb π (child c.1) (rest c) *
            (if c.1 < k then (g c.1 (rest c) i) ^ 2 else 1) := fun rest ↦ by
      rw [weightedL2Norm_sq hπ_prob.nonneg, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      have hite_sq : (∏ c : ι, if c.1 < k then g c.1 (rest c) i else 1) ^ 2 =
          ∏ c : ι, (if c.1 < k then (g c.1 (rest c) i) ^ 2 else 1) := by
        rw [← Finset.prod_pow]; exact prod_congr rfl fun c _ ↦ by split_ifs <;> simp
      calc W rest * (π i * ((∏ c : ι, if c.1 < k then g c.1 (rest c) i else 1) *
            ((ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k)) ^ 2)
          = π i * ((ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k) ^ 2 *
              (W rest * (∏ c : ι, if c.1 < k then g c.1 (rest c) i else 1) ^ 2) := by ring
        _ = _ := by rw [hite_sq, ← prod_mul_distrib]
    simp_rw [hA_sq]; rw [sum_comm]
    have hfactor_i : ∀ i : S,
        (∑ rest : P_rest,
          π i * ((ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k) ^ 2 *
            ∏ c : ι, patternProb π (child c.1) (rest c) *
              (if c.1 < k then (g c.1 (rest c) i) ^ 2 else 1)) =
          π i * ((ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k) ^ 2 *
            ∏ c : ι, ∑ p : Pattern S (child c.1),
              patternProb π (child c.1) p * (if c.1 < k then (g c.1 p i) ^ 2 else 1) := fun i ↦ by
      rw [← mul_sum]; congr 1
      exact (Fintype.prod_sum fun (c : ι) (p : Pattern S (child c.1)) ↦
        patternProb π (child c.1) p * (if c.1 < k then (g c.1 p i) ^ 2 else 1)).symm
    simp_rw [hfactor_i]
    have hprod_le : ∀ i : S,
        (∏ c : ι, ∑ p : Pattern S (child c.1),
          patternProb π (child c.1) p * (if c.1 < k then (g c.1 p i) ^ 2 else 1)) ≤ 1 + B ^ 2 := by
      intro i
      have hterm_le : ∀ c : ι,
          (∑ p : Pattern S (child c.1),
            patternProb π (child c.1) p * (if c.1 < k then (g c.1 p i) ^ 2 else 1)) ≤
            if c.1 < k then 1 + (b c.1) ^ 2 else 1 := fun c ↦ by
        by_cases hck : c.1 < k
        · simp only [hck, ↓reduceIte]
          exact sum_Qbar_mul_g_sq_le hπ_prob hπ_pos (hch_stoch c.1) (hchild_stoch c.1) i
            (hb_entry c.1 i)
        · simp only [hck, ↓reduceIte, mul_one]
          exact (sum_patternProb_eq_one hπ_prob (hchild_stoch c.1)).le
      have hprod_le_prod : ∀ (s : Finset ι) (f₁ f₂ : ι → ℝ),
          (∀ c ∈ s, 0 ≤ f₁ c) → (∀ c ∈ s, f₁ c ≤ f₂ c) → ∏ c ∈ s, f₁ c ≤ ∏ c ∈ s, f₂ c := by
        intro s f₁ f₂ hf₁ hfg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [prod_insert ha, prod_insert ha]
          exact mul_le_mul (hfg a (mem_insert_self a t))
            (ih (fun c hc ↦ hf₁ c (mem_insert_of_mem hc))
              (fun c hc ↦ hfg c (mem_insert_of_mem hc)))
            (prod_nonneg fun c hc ↦ hf₁ c (mem_insert_of_mem hc))
            (le_trans (hf₁ a (mem_insert_self a t)) (hfg a (mem_insert_self a t)))
      have hprod1 :
          (∏ c : ι, ∑ p : Pattern S (child c.1),
            patternProb π (child c.1) p * (if c.1 < k then (g c.1 p i) ^ 2 else 1)) ≤
            ∏ c : ι, (if c.1 < k then 1 + (b c.1) ^ 2 else 1) :=
        hprod_le_prod univ _ _
          (fun c _ ↦ sum_nonneg fun p _ ↦ mul_nonneg
            (patternProb_nonneg hπ_prob.nonneg (hchild_stoch c.1) p)
            (by split_ifs <;> positivity))
          fun c _ ↦ hterm_le c
      have hprod_eq : (∏ c : ι, (if c.1 < k then 1 + (b c.1) ^ 2 else 1)) =
          ∏ c ∈ univ.filter (· < k), (1 + (b c) ^ 2) := by
        rw [← Finset.prod_filter]
        refine Finset.prod_bij (fun (c : ι) _ ↦ c.1)
          (fun c hc ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun c hc ↦ ⟨⟨c, ne_of_lt (mem_filter.mp hc).2⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have hsub_sum : ∑ c ∈ univ.filter (· < k), b c ≤ ∑ c : Fin deg, b c :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦ hb_nn c
      have hsub_nn : 0 ≤ ∑ c ∈ univ.filter (· < k), b c := sum_nonneg fun c _ ↦ hb_nn c
      have hsq_mono : (∑ c ∈ univ.filter (· < k), b c) ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ hsub_nn (hsub_sum.trans hb_sum_le) 2
      exact hprod1.trans (hprod_eq ▸ (prod_one_add_sq_le_one_add_sum_sq _ b
        (fun c _ ↦ hb_nn c) ((hsub_sum.trans hb_sum_le).trans hB_le)).trans (by linarith))
    calc _ ≤ ∑ i : S,
            π i * ((ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k) ^ 2 *
              (1 + B ^ 2) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hprod_le i)
            (mul_nonneg (hπ_prob.nonneg i) (sq_nonneg _))
      _ = _ := by rw [weightedL2Norm_sq hπ_prob.nonneg,
        mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hsq_bound : (∑ rest : P_rest, W rest * A rest) ^ 2 ≤
      (√(1 + B ^ 2) *
        weightedL2Norm π (fun i ↦
          (ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hcs.trans hvar
  exact le_of_sq_le_sq hsq_bound (mul_nonneg (Real.sqrt_nonneg _) (weightedL2Norm_nonneg _ _))

private lemma weightedL2Norm_ch_sub_patternProb_le {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    {P : Matrix S S ℝ} {T : ChannelTree S} (hT : T.AllStochastic) {C : ℝ}
    (hC : ∀ v : S → ℝ, IsNormalizedLikelihood π v →
      weightedL2Norm π (P *ᵥ v - 1) ≤ C * weightedL2Norm π (v - 1))
    (p : Pattern S T) :
    weightedL2Norm π (fun i ↦ (P *ᵥ likelihood T p) i - patternProb π T p) ≤
      C * (if 0 < likelihood T p ⬝ᵥ π then
        patternProb π T p * weightedL2Norm π (normLikelihood π (likelihood T p) - 1)
      else 0) := by
  by_cases hpos : 0 < likelihood T p ⬝ᵥ π
  · simp only [hpos, ↓reduceIte]
    have hv := isNormalizedLikelihood_normLikelihood (likelihood_nonneg hT p) hpos
    have hvec : (fun i : S ↦ (P *ᵥ likelihood T p) i - patternProb π T p) =
        patternProb π T p • (P *ᵥ normLikelihood π (likelihood T p) - 1) := by
      ext i; rw [ch_mulVec_likelihood_eq_patternProb_mul hπ_pos hT p i]
      simp only [hpos, ↓reduceIte, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]; ring
    rw [hvec, weightedL2Norm_smul, abs_of_nonneg (patternProb_nonneg hπ_prob.nonneg hT p)]
    calc patternProb π T p * weightedL2Norm π (P *ᵥ normLikelihood π (likelihood T p) - 1)
        ≤ patternProb π T p * (C * weightedL2Norm π (normLikelihood π (likelihood T p) - 1)) :=
          mul_le_mul_of_nonneg_left (hC _ hv) (patternProb_nonneg hπ_prob.nonneg hT p)
      _ = _ := by ring
  · simp only [hpos, ↓reduceIte, mul_zero]
    have hdot0 : likelihood T p ⬝ᵥ π = 0 :=
      le_antisymm (not_lt.mp hpos)
        (sum_nonneg fun j _ ↦ mul_nonneg (likelihood_nonneg hT p j) (hπ_pos j).le)
    have hQ0 : patternProb π T p = 0 := by
      rw [patternProb_eq_dotProduct, dotProduct_comm, hdot0]
    have hvec : (fun i : S ↦ (P *ᵥ likelihood T p) i - patternProb π T p) = 0 := by
      ext i; rw [ch_mulVec_likelihood_eq_patternProb_mul hπ_pos hT p i, hQ0]
      simp only [zero_mul, sub_self, Pi.zero_apply]
    rw [hvec, weightedL2Norm_zero]

/-- Sharp `√(1 + B²)` expected-norm root-children upper bound: if every outgoing channel `ch c` is
row-stochastic with contraction bound `C c ≥ 0`, and
`∑ c, C c ≤ (π_min / √(1 - π_min)) * B` with `B ≤ 2`, then
`𝔼^π[‖\tilde{ρ}_∂ - 1‖_π] ≤ √(1 + B²) * ∑ c, C c * 𝔼^π[‖\tilde{α}_c - 1‖_π]`. -/
theorem expectedMemDist_node_le_sqrt_one_add_sq [Nontrivial S] {deg : ℕ} {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    {ch : Fin deg → Matrix S S ℝ} (hch_stoch : ∀ c, IsStochasticMatrix (ch c))
    {child : Fin deg → ChannelTree S} (hchild_stoch : ∀ c, (child c).AllStochastic)
    {C : Fin deg → ℝ} (hC_nonneg : ∀ c, 0 ≤ C c)
    (hC : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (ch c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    {B : ℝ} (hB_le : B ≤ 2)
    (hsumC : ∑ c : Fin deg, C c ≤
      (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π)) * B) :
    expectedMemDist π π (weightedL2Norm π) (.node deg ch child) ≤
      √(1 + B ^ 2) * ∑ c : Fin deg, C c * expectedMemDist π π (weightedL2Norm π) (child c) := by
  rw [expectedMemDist_def, sum_pattern_node]
  have hstep1 :
      (∑ sub : (∀ c : Fin deg, Pattern S (child c)),
        if 0 < likelihood (.node deg ch child) (.node sub) ⬝ᵥ π then
          patternProb π (.node deg ch child) (.node sub) *
            weightedL2Norm π
              (normLikelihood π (likelihood (.node deg ch child) (.node sub)) - 1)
        else 0) ≤
        ∑ k : Fin deg, ∑ sub : (∀ c : Fin deg, Pattern S (child c)),
          (∏ c ∈ univ.filter (· ≠ k), patternProb π (child c) (sub c)) *
            weightedL2Norm π (fun i ↦
              (∏ c ∈ univ.filter (· < k),
                (if 0 < likelihood (child c) (sub c) ⬝ᵥ π then
                  (ch c *ᵥ normLikelihood π (likelihood (child c) (sub c))) i
                else 0)) *
              ((ch k *ᵥ likelihood (child k) (sub k)) i - patternProb π (child k) (sub k))) := by
    calc _ ≤ ∑ sub : (∀ c : Fin deg, Pattern S (child c)),
            weightedL2Norm π
              (fun i ↦ (∏ c : Fin deg, (ch c *ᵥ likelihood (child c) (sub c)) i) -
                ∏ c : Fin deg, patternProb π (child c) (sub c)) :=
          sum_le_sum fun sub _ ↦
            expectedMemDist_node_summand_le hπ_prob hπ_pos hch_stoch hchild_stoch sub
      _ ≤ _ := sum_le_sum fun sub _ ↦
          weightedL2Norm_prod_sub_prod_le_sum hπ_prob hπ_pos hchild_stoch sub
      _ = _ := sum_comm
  refine hstep1.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  let ι := {c : Fin deg // c ≠ k}
  let splitEquiv :
      (∀ c : Fin deg, Pattern S (child c)) ≃
        Pattern S (child k) × (∀ c : ι, Pattern S (child c.1)) :=
    { toFun := fun sub ↦ ⟨sub k, fun c ↦ sub c.1⟩
      invFun := fun p c ↦ if h : c = k then h ▸ p.1 else p.2 ⟨c, h⟩
      left_inv := fun sub ↦ funext fun c ↦ by
        by_cases h : c = k
        · subst h; simp
        · simp only [h, ↓reduceDIte]
      right_inv := fun p ↦ Prod.ext (by simp)
        (funext fun c ↦ by simp only [c.2, ↓reduceDIte]; rfl) }
  rw [Fintype.sum_equiv splitEquiv _ (fun p ↦
      (∏ c : ι, patternProb π (child c.1) (p.2 c)) *
        weightedL2Norm π (fun i ↦
          (∏ c : ι,
            if c.1 < k then
              (if 0 < likelihood (child c.1) (p.2 c) ⬝ᵥ π then
                (ch c.1 *ᵥ normLikelihood π (likelihood (child c.1) (p.2 c))) i
              else 0)
            else 1) *
          ((ch k *ᵥ likelihood (child k) p.1) i - patternProb π (child k) p.1))) (fun sub ↦ ?_),
    Fintype.sum_prod_type]
  · calc _ ≤ ∑ p_k : Pattern S (child k),
            √(1 + B ^ 2) *
              weightedL2Norm π (fun i ↦
                (ch k *ᵥ likelihood (child k) p_k) i - patternProb π (child k) p_k) :=
          sum_le_sum fun p_k _ ↦ sum_rest_weightedL2Norm_le hπ_prob hπ_pos hch_stoch
            hchild_stoch hC_nonneg hC hB_le hsumC k p_k
      _ ≤ ∑ p_k : Pattern S (child k),
            √(1 + B ^ 2) * (C k *
              (if 0 < likelihood (child k) p_k ⬝ᵥ π then
                patternProb π (child k) p_k *
                  weightedL2Norm π (normLikelihood π (likelihood (child k) p_k) - 1)
              else 0)) :=
          sum_le_sum fun p_k _ ↦ mul_le_mul_of_nonneg_left
            (weightedL2Norm_ch_sub_patternProb_le hπ_prob hπ_pos (hchild_stoch k) (hC k) p_k)
            (Real.sqrt_nonneg _)
      _ = _ := by simp_rw [← mul_assoc]; rw [← mul_sum, expectedMemDist_def]
  · have hprod1 : (∏ c ∈ univ.filter (· ≠ k), patternProb π (child c) (sub c)) =
        ∏ c : ι, patternProb π (child c.1) (sub c.1) :=
      Finset.prod_subtype (univ.filter (· ≠ k)) (fun _ ↦ by simp)
        (fun c ↦ patternProb π (child c) (sub c))
    have hprod2 : ∀ i : S,
        (∏ c ∈ univ.filter (· < k),
          (if 0 < likelihood (child c) (sub c) ⬝ᵥ π then
            (ch c *ᵥ normLikelihood π (likelihood (child c) (sub c))) i
          else 0)) =
        ∏ c : ι,
          if c.1 < k then
            (if 0 < likelihood (child c.1) (sub c.1) ⬝ᵥ π then
              (ch c.1 *ᵥ normLikelihood π (likelihood (child c.1) (sub c.1))) i
            else 0)
          else 1 := fun i ↦ by
      rw [← Finset.prod_filter]
      refine Finset.prod_bij (fun c hc ↦ ⟨c, ne_of_lt (mem_filter.mp hc).2⟩)
        (fun c hc ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
        (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun c hc ↦ ⟨c.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩, Subtype.eta c _⟩)
        (fun _ _ ↦ rfl)
    rw [hprod1]; congr 2; ext i; rw [hprod2 i]; rfl

/-- Expected-norm root-children upper bound: if every outgoing channel `ch c` is row-stochastic
with contraction bound `C c ≥ 0`, and
`∑ c, C c ≤ (π_min / √(1 - π_min)) * (4 * ε / (1 + 2 * ε))` (`0 < ε`), then
`𝔼^π[‖\tilde{ρ}_∂ - 1‖_π] ≤ (1 + ε) * ∑ c, C c * 𝔼^π[‖\tilde{α}_c - 1‖_π]`. -/
theorem expectedMemDist_node_le [Nontrivial S] {deg : ℕ} {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    {ch : Fin deg → Matrix S S ℝ} (hch_stoch : ∀ c, IsStochasticMatrix (ch c))
    {child : Fin deg → ChannelTree S} (hchild_stoch : ∀ c, (child c).AllStochastic)
    {C : Fin deg → ℝ} (hC_nonneg : ∀ c, 0 ≤ C c)
    (hC : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (ch c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    {ε : ℝ} (hε : 0 < ε)
    (hsumC : ∑ c : Fin deg, C c ≤
      (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π)) *
        (4 * ε / (1 + 2 * ε))) :
    expectedMemDist π π (weightedL2Norm π) (.node deg ch child) ≤
      (1 + ε) * ∑ c : Fin deg, C c * expectedMemDist π π (weightedL2Norm π) (child c) := by
  set B : ℝ := 4 * ε / (1 + 2 * ε)
  have hB_le : B ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hmain := expectedMemDist_node_le_sqrt_one_add_sq hπ_prob hπ_pos hch_stoch
    hchild_stoch hC_nonneg hC hB_le hsumC
  have hsum_nn : 0 ≤ ∑ c : Fin deg, C c * expectedMemDist π π (weightedL2Norm π) (child c) :=
    sum_nonneg fun c _ ↦ mul_nonneg (hC_nonneg c)
      (expectedMemDist_nonneg (N := weightedL2Seminorm hπ_prob.nonneg)
        hπ_prob.nonneg (hchild_stoch c))
  exact hmain.trans
    (mul_le_mul_of_nonneg_right (sqrt_one_add_four_div_sq_lt_one_add hε).le hsum_nn)

/-- Strict expected-norm root-children upper bound: for channels `ch c` with `∀ c, 0 < C c`,
the exact threshold `4 * ε / (1 + 2 * ε)` (`0 < ε`), and at least one child subtree possessing an
observable informative pattern, the expected-norm inequality is strict (`<`). -/
theorem expectedMemDist_node_lt [Nontrivial S] {deg : ℕ} {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    {ch : Fin deg → Matrix S S ℝ} (hch_stoch : ∀ c, IsStochasticMatrix (ch c))
    {child : Fin deg → ChannelTree S} (hchild_stoch : ∀ c, (child c).AllStochastic)
    {C : Fin deg → ℝ} (hC_pos : ∀ c, 0 < C c)
    (hC : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (ch c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    {ε : ℝ} (hε : 0 < ε)
    (hsumC : ∑ c : Fin deg, C c ≤
      (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π)) *
        (4 * ε / (1 + 2 * ε)))
    (hinf : ∃ (c : Fin deg) (pat_c : Pattern S (child c)),
      0 < likelihood (child c) pat_c ⬝ᵥ π ∧
        normLikelihood π (likelihood (child c) pat_c) ≠ 1) :
    expectedMemDist π π (weightedL2Norm π) (.node deg ch child) <
      (1 + ε) * ∑ c : Fin deg, C c * expectedMemDist π π (weightedL2Norm π) (child c) := by
  obtain ⟨c₀, pat₀, hpos₀, hne₀⟩ := hinf
  set B : ℝ := 4 * ε / (1 + 2 * ε)
  have hB_le : B ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hmain := expectedMemDist_node_le_sqrt_one_add_sq hπ_prob hπ_pos hch_stoch
    hchild_stoch (fun c ↦ (hC_pos c).le) hC hB_le hsumC
  have hchild_pos : 0 < expectedMemDist π π (weightedL2Norm π) (child c₀) := by
    rw [expectedMemDist_def]
    have hterm_pos :
        0 < (if 0 < likelihood (child c₀) pat₀ ⬝ᵥ π then
          patternProb π (child c₀) pat₀ *
            weightedL2Norm π (normLikelihood π (likelihood (child c₀) pat₀) - 1)
        else 0) := by
      simp only [hpos₀, ↓reduceIte]
      have hp_pos : 0 < patternProb π (child c₀) pat₀ := by
        rw [patternProb_eq_dotProduct, dotProduct_comm]; exact hpos₀
      exact mul_pos hp_pos (weightedL2Norm_pos_of_ne hπ_pos (sub_ne_zero.mpr hne₀))
    exact lt_of_lt_of_le hterm_pos
      (single_le_sum
        (f := fun p : Pattern S (child c₀) ↦
          if 0 < likelihood (child c₀) p ⬝ᵥ π then
            patternProb π (child c₀) p *
              weightedL2Norm π (normLikelihood π (likelihood (child c₀) p) - 1)
          else 0)
        (fun p _ ↦ by
          split_ifs
          · exact mul_nonneg (patternProb_nonneg hπ_prob.nonneg (hchild_stoch c₀) p)
              (weightedL2Norm_nonneg _ _)
          · exact le_rfl) (mem_univ pat₀))
  have hsum_pos : 0 < ∑ c : Fin deg, C c * expectedMemDist π π (weightedL2Norm π) (child c) :=
    lt_of_lt_of_le (mul_pos (hC_pos c₀) hchild_pos)
      (single_le_sum (fun c _ ↦ mul_nonneg (hC_pos c).le
        (expectedMemDist_nonneg (N := weightedL2Seminorm hπ_prob.nonneg)
          hπ_prob.nonneg (hchild_stoch c))) (mem_univ c₀))
  exact hmain.trans_lt
    (mul_lt_mul_of_pos_right (sqrt_one_add_four_div_sq_lt_one_add hε) hsum_pos)

/-- Depth-`g` expected-norm decay bound: for any irreducible row-stochastic
matrix `P` with stationary distribution `π` and contraction factor `C ≥ 0` satisfying
`C * d < min (1 / 3) ((8 / 5) * (π_min / √(1 - π_min)))`, every uniform-depth `d`-ary tree whose
edge channels all equal `P` satisfies
`𝔼^π[‖\tilde{ρ}_∂ - 1‖_π] ≤ (3 * C * d) ^ g * √(π_min⁻¹ - 1)`. -/
theorem expectedMemDist_le_of_isDaryDepth [Nontrivial S] {d : ℕ} {P : Matrix S S ℝ} {π : S → ℝ}
    {C : ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hπ_prob : IsProbDist π) (hstat : IsStationaryMeasure P π) (hC_nonneg : 0 ≤ C)
    (hC : ∀ v : S → ℝ, IsNormalizedLikelihood π v →
      weightedL2Norm π (P *ᵥ v - 1) ≤ C * weightedL2Norm π (v - 1))
    (hCd : C * (d : ℝ) <
      min (1 / 3 : ℝ) ((8 / 5 : ℝ) *
        (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π)))) :
    ∀ (g : ℕ) (T : ChannelTree S), T.IsDaryDepth d g → T.AllEqual P →
      expectedMemDist π π (weightedL2Norm π) T ≤
        (3 * C * (d : ℝ)) ^ g * √((univ.inf' univ_nonempty π)⁻¹ - 1) := by
  have hπ_pos := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  set pmin : ℝ := univ.inf' univ_nonempty π
  have hCd_pi : C * (d : ℝ) < (8 / 5 : ℝ) * (pmin / √(1 - pmin)) :=
    lt_of_lt_of_le hCd (min_le_right _ _)
  intro g; induction g with
  | zero =>
    intro T hT _
    cases T with
    | leaf =>
      rw [pow_zero, one_mul, expectedMemDist_def]
      calc ∑ pat : Pattern S .leaf,
            (if 0 < likelihood .leaf pat ⬝ᵥ π then
              patternProb π .leaf pat *
                weightedL2Norm π (normLikelihood π (likelihood .leaf pat) - 1)
            else 0)
          ≤ ∑ pat : Pattern S .leaf, patternProb π .leaf pat * √(pmin⁻¹ - 1) := by
            refine sum_le_sum fun pat _ ↦ ?_
            split_ifs with hpos
            · exact mul_le_mul_of_nonneg_left
                (weightedL2Norm_sub_one_le_sqrt_inv_inf'_sub_one hπ_prob hπ_pos
                  (isNormalizedLikelihood_normLikelihood (likelihood_nonneg (by simp) pat) hpos))
                (patternProb_nonneg hπ_prob.nonneg (by simp) pat)
            · exact mul_nonneg (patternProb_nonneg hπ_prob.nonneg (by simp) pat)
                (Real.sqrt_nonneg _)
        _ = (∑ pat : Pattern S .leaf, patternProb π .leaf pat) * √(pmin⁻¹ - 1) := (sum_mul ..).symm
        _ = √(pmin⁻¹ - 1) := by rw [sum_patternProb_eq_one hπ_prob (by simp), one_mul]
    | node _ _ _ => simp at hT
  | succ g ih =>
    intro T hT hEq
    cases T with
    | leaf => simp at hT
    | node deg ch child =>
      rw [ChannelTree.isDaryDepth_succ_node] at hT; rw [ChannelTree.allEqual_node] at hEq
      have hchild_stoch : ∀ c : Fin deg, (child c).AllStochastic :=
        fun c ↦ (hEq.2 c).allChannels hP
      have hP_ch : ∀ c : Fin deg, IsStochasticMatrix (ch c) := fun c ↦ (hEq.1 c) ▸ hP
      have hC_ch : ∀ (c : Fin deg) (v : S → ℝ), IsNormalizedLikelihood π v →
          weightedL2Norm π (ch c *ᵥ v - 1) ≤ C * weightedL2Norm π (v - 1) :=
        fun c v hv ↦ by rw [hEq.1 c]; exact hC v hv
      have hsumC : ∑ _c : Fin deg, C ≤
          (pmin / √(1 - pmin)) * (4 * (2 : ℝ) / (1 + 2 * 2)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          show (4 * (2 : ℝ) / (1 + 2 * 2)) = 8 / 5 by norm_num]
        have h1 : (deg : ℝ) * C ≤ C * (d : ℝ) := by
          rw [mul_comm C (d : ℝ)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT.2.1) hC_nonneg
        linarith
      have hstep := expectedMemDist_node_le hπ_prob hπ_pos hP_ch hchild_stoch
        (fun _ ↦ hC_nonneg) hC_ch (by norm_num : (0 : ℝ) < 2) hsumC
      have hbase_nn : 0 ≤ 3 * C * (d : ℝ) := by positivity
      have hchild_sum :
          ∑ c : Fin deg, C * expectedMemDist π π (weightedL2Norm π) (child c) ≤
            C * (d : ℝ) * ((3 * C * (d : ℝ)) ^ g * √(pmin⁻¹ - 1)) := by
        calc _ ≤ ∑ _c : Fin deg, C * ((3 * C * (d : ℝ)) ^ g * √(pmin⁻¹ - 1)) :=
              sum_le_sum fun c _ ↦
                mul_le_mul_of_nonneg_left (ih (child c) (hT.2.2 c) (hEq.2 c)) hC_nonneg
          _ = (deg : ℝ) * (C * ((3 * C * (d : ℝ)) ^ g * √(pmin⁻¹ - 1))) := by simp
          _ ≤ (d : ℝ) * (C * ((3 * C * (d : ℝ)) ^ g * √(pmin⁻¹ - 1))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hT.2.1)
                (mul_nonneg hC_nonneg (mul_nonneg (pow_nonneg hbase_nn g) (Real.sqrt_nonneg _)))
          _ = _ := by ring
      calc _ ≤ (1 + (2 : ℝ)) * ∑ c : Fin deg,
              C * expectedMemDist π π (weightedL2Norm π) (child c) := hstep
        _ ≤ (1 + (2 : ℝ)) * (C * (d : ℝ) * ((3 * C * (d : ℝ)) ^ g * √(pmin⁻¹ - 1))) :=
            mul_le_mul_of_nonneg_left hchild_sum (by norm_num)
        _ = (3 * C * (d : ℝ)) ^ (g + 1) * √(pmin⁻¹ - 1) := by rw [pow_succ']; ring

/-- Sufficient condition for unsolvability in expectation: for any irreducible row-stochastic
matrix `P` with stationary distribution `π` and contraction constant `C ≥ 0`, if
`C * d < min (1 / 3) ((8 / 5) * (π_min / √(1 - π_min)))` (`1 ≤ d`), then reconstruction on
`d`-ary trees with channel `P` is unsolvable in expectation for every strictly positive prior
`μ`. -/
theorem isUnsolvableInExpectation_of_contraction [Nontrivial S] {d : ℕ} (hd : 1 ≤ d)
    {P : Matrix S S ℝ} {μ π : S → ℝ} {C : ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hμ_prob : IsProbDist μ) (hμ_pos : ∀ i, 0 < μ i)
    (hπ_prob : IsProbDist π) (hstat : IsStationaryMeasure P π) (hC_nonneg : 0 ≤ C)
    (hC : ∀ v : S → ℝ, IsNormalizedLikelihood π v →
      weightedL2Norm π (P *ᵥ v - 1) ≤ C * weightedL2Norm π (v - 1))
    (hCd : C * (d : ℝ) <
      min (1 / 3 : ℝ) ((8 / 5 : ℝ) *
        (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π)))) :
    IsUnsolvableInExpectation d P μ π := by
  have hπ_pos := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  rw [isUnsolvableInExpectation_iff_stationary hμ_prob hμ_pos hπ_prob hπ_pos]
  set r : ℝ := 3 * C * (d : ℝ)
  set B : ℝ := √((univ.inf' univ_nonempty π)⁻¹ - 1)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 := by
    have hCd3 : C * (d : ℝ) < 1 / 3 := lt_of_lt_of_le hCd (min_le_left _ _)
    dsimp only [r]; linarith
  have hlim : Tendsto (fun g : ℕ ↦ r ^ g * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1).mul_const B
  intro T hTEq
  exact ⟨weightedL2Seminorm hπ_prob.nonneg, weightedL2Seminorm_posDef hπ_pos,
    squeeze_zero
      (fun g ↦ expectedMemDist_nonneg (N := weightedL2Seminorm hπ_prob.nonneg)
        hπ_prob.nonneg (T g).2.2.1)
      (fun g ↦ expectedMemDist_le_of_isDaryDepth hP hIrr hπ_prob hstat hC_nonneg hC hCd
        g (T g).1 (T g).2.1 (hTEq g)) hlim⟩

/-- Sufficient condition for total-variation unsolvability under the `8 / 5` improved threshold
(`1 ≤ d`). -/
theorem isTVUnsolvable_of_contraction [Nontrivial S] {d : ℕ} (hd : 1 ≤ d)
    {P : Matrix S S ℝ} {π : S → ℝ} {C : ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hπ_prob : IsProbDist π) (hstat : IsStationaryMeasure P π) (hC_nonneg : 0 ≤ C)
    (hC : ∀ v : S → ℝ, IsNormalizedLikelihood π v →
      weightedL2Norm π (P *ᵥ v - 1) ≤ C * weightedL2Norm π (v - 1))
    (hCd : C * (d : ℝ) <
      min (1 / 3 : ℝ) ((8 / 5 : ℝ) *
        (univ.inf' univ_nonempty π / √(1 - univ.inf' univ_nonempty π)))) :
    IsTVUnsolvable d P π := by
  have hπ_pos := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  exact (isUnsolvableInExpectation_iff_isTVUnsolvable hπ_prob hπ_pos hπ_prob hπ_pos).mp
    (isUnsolvableInExpectation_of_contraction hd hP hIrr hπ_prob hπ_pos hπ_prob hstat
      hC_nonneg hC hCd)

end ExpectationBounds

end Papers.arxiv_2204_10618
