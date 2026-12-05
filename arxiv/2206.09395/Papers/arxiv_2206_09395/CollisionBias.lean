module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "On The Memory Complexity of Uniformity Testing", arXiv:2206.09395 (v1),
   https://arxiv.org/abs/2206.09395. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09395.Defs

/-!
# Collision Estimation Equivalence, Paninski Prior, and Pairwise Bias Lemma

This module formalizes Section 3.2, Section 4.1 (Lemma 3), and Appendix A of
`uniformity.tex` (`arXiv:2206.09395v1`) under standard Lean axioms:
the Cauchy–Schwarz lower bound on collision probability in terms of total variation distance from
uniform, the Paninski prior family $q^{\mathrm{Pan}}(z)$ and its total variation, collision, and
pairwise conditional bias properties, and the pairwise conditional bias lemma (`lem_biased`).

## Main declarations

- `Papers.«arxiv-2206.09395».collisionProb_eq_one_div_add_sum_sq_sub`,
  `Papers.«arxiv-2206.09395».one_add_four_mul_sq_tvDistVec_div_le_collisionProb`,
  `Papers.«arxiv-2206.09395».one_add_sq_tvDistVec_div_le_collisionProb`,
  `Papers.«arxiv-2206.09395».collisionProb_gt_of_tvDistVec_gt`: Cauchy–Schwarz lower bounds on
  collision probability.
- `Papers.«arxiv-2206.09395».paninskiDist`, `Papers.«arxiv-2206.09395».isProbDist_paninskiDist`,
  `Papers.«arxiv-2206.09395».sum_abs_paninskiDist_sub_uniformDist`,
  `Papers.«arxiv-2206.09395».tvDistVec_paninskiDist_uniformDist`,
  `Papers.«arxiv-2206.09395».paninskiDist_tvDistVec_ne_eps_counterexample`,
  `Papers.«arxiv-2206.09395».collisionProb_paninskiDist`,
  `Papers.«arxiv-2206.09395».condPairProb_paninskiDist_pair`: the Paninski prior family on
  $\mathrm{Fin}\,(2m)$.
- `Papers.«arxiv-2206.09395».tildeEps`, `Papers.«arxiv-2206.09395».eight_mul_tildeEps_div_sq_le`,
  `Papers.«arxiv-2206.09395».le_mul_of_condPairProb_le`,
  `Papers.«arxiv-2206.09395».tvDistVec_le_of_forall_condPairProb_le`,
  `Papers.«arxiv-2206.09395».exists_condPairProb_gt_half_add_tildeEps`,
  `Papers.«arxiv-2206.09395».lem_biased`: the scaled bias threshold
  $\tilde{\varepsilon} = \varepsilon / (8 + 4\varepsilon)$ and Lemma 3 (Appendix A).

## Source correspondence

Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Section 3.2 (lines 130–145, eqs. `\label{eq:coll_lower}`, `\label{eq:panin}`) & Section 5.2
  (line 302): `collisionProb_eq_one_div_add_sum_sq_sub`,
  `one_add_four_mul_sq_tvDistVec_div_le_collisionProb`,
  `one_add_sq_tvDistVec_div_le_collisionProb`, `collisionProb_gt_of_tvDistVec_gt`, `paninskiDist`,
  `isProbDist_paninskiDist`, `sum_abs_paninskiDist_sub_uniformDist`,
  `tvDistVec_paninskiDist_uniformDist`, `collisionProb_paninskiDist`,
  `condPairProb_paninskiDist_pair`.
- Section 4.1 (lines 228, 281–286, Lemma 3 `\label{lem:biased}`) & Appendix A (lines 398–424,
  eqs. `\label{eq:p1_bound}`–`\label{eq:lowerb}`): `tildeEps`, `eight_mul_tildeEps_div_sq_le`,
  `le_mul_of_condPairProb_le`, `tvDistVec_le_of_forall_condPairProb_le`,
  `exists_condPairProb_gt_half_add_tildeEps`, `lem_biased`.
-/

public section

open Finset ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2206_09395

/-! ### 1. Equivalence to collision estimation and the Paninski prior -/

/-- Decomposition of the collision probability of a probability distribution $p$ on
$\mathrm{Fin}\,n$:
$\mathrm{C}_{\mathrm{oll}}(p) = \frac{1}{n} + \sum_{i=1}^n (p_i - \frac{1}{n})^2$. -/
theorem collisionProb_eq_one_div_add_sum_sq_sub {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : IsProbDist p) :
    collisionProb p = 1 / (n : ℝ) + ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [collisionProb_def]
  have hexpand :
      ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2 =
        (∑ i : Fin n, (p i) ^ 2) - (2 / (n : ℝ)) * (∑ i : Fin n, p i) +
          ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand, hp.sum_eq_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

/-- Exact Cauchy–Schwarz lower bound on collision probability:
$(1 + 4\,d_{\mathrm{TV}}(p, u)^2) / n \le \mathrm{C}_{\mathrm{oll}}(p)$. -/
theorem one_add_four_mul_sq_tvDistVec_div_le_collisionProb {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : IsProbDist p) :
    (1 + 4 * (tvDistVec p (uniformDist n)) ^ 2) / (n : ℝ) ≤ collisionProb p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [collisionProb_eq_one_div_add_sum_sq_sub hp]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |p i - 1 / (n : ℝ)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have htv : 4 * (tvDistVec p (uniformDist n)) ^ 2 =
      (∑ i : Fin n, |p i - 1 / (n : ℝ)|) ^ 2 := by
    rw [tvDistVec_apply]; simp only [uniformDist_apply]; ring
  rw [add_div, htv]
  have hdiv : (∑ i : Fin n, |p i - 1 / (n : ℝ)|) ^ 2 / (n : ℝ) ≤
      ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2 := by rw [div_le_iff₀ hn_pos]; linarith
  linarith

/-- Lower bound matching eq. `\label{eq:coll_lower}`:
$(1 + d_{\mathrm{TV}}(p, u)^2) / n \le \mathrm{C}_{\mathrm{oll}}(p)$. -/
theorem one_add_sq_tvDistVec_div_le_collisionProb {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : IsProbDist p) :
    (1 + (tvDistVec p (uniformDist n)) ^ 2) / (n : ℝ) ≤ collisionProb p := by
  have h1 : (1 + (tvDistVec p (uniformDist n)) ^ 2) / (n : ℝ) ≤
      (1 + 4 * (tvDistVec p (uniformDist n)) ^ 2) / (n : ℝ) := by
    gcongr; linarith [sq_nonneg (tvDistVec p (uniformDist n))]
  exact h1.trans (one_add_four_mul_sq_tvDistVec_div_le_collisionProb hp)

/-- If $0 \le \varepsilon < d_{\mathrm{TV}}(p, u)$, then
$\mathrm{C}_{\mathrm{oll}}(p) > (1 + 4\varepsilon^2) / n$. -/
theorem collisionProb_gt_four_mul_of_tvDistVec_gt {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : IsProbDist p) {ε : ℝ} (hε : 0 ≤ ε) (htv : ε < tvDistVec p (uniformDist n)) :
    (1 + 4 * ε ^ 2) / (n : ℝ) < collisionProb p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsq : ε ^ 2 < (tvDistVec p (uniformDist n)) ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hε, abs_of_nonneg (tvDistVec_nonneg _ _)]; exact htv)
  exact (div_lt_div_of_pos_right (by linarith) hn_pos).trans_le
    (one_add_four_mul_sq_tvDistVec_div_le_collisionProb hp)

/-- If $0 \le \varepsilon < d_{\mathrm{TV}}(p, u)$, then
$\mathrm{C}_{\mathrm{oll}}(p) > (1 + \varepsilon^2) / n$. -/
theorem collisionProb_gt_of_tvDistVec_gt {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : IsProbDist p) {ε : ℝ} (hε : 0 ≤ ε) (htv : ε < tvDistVec p (uniformDist n)) :
    (1 + ε ^ 2) / (n : ℝ) < collisionProb p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  exact (div_le_div_of_nonneg_right (by linarith [sq_nonneg ε]) hn_pos.le).trans_lt
    (collisionProb_gt_four_mul_of_tvDistVec_gt hp hε htv)

/-- The Paninski distribution $q^{\mathrm{Pan}}(z)$ on $\mathrm{Fin}\,(2m)$ parameterized by
$\varepsilon \in \mathbb{R}$ and $z : \mathrm{Fin}\,m \to \mathbb{R}$, assigning
$(1 - \varepsilon z_k) / (2m)$ at $2k$ and $(1 + \varepsilon z_k) / (2m)$ at $2k + 1$. -/
noncomputable def paninskiDist (m : ℕ) (ε : ℝ) (z : Fin m → ℝ) : Fin (2 * m) → ℝ :=
  fun i ↦
    if i.1 % 2 = 0 then (1 - ε * z ⟨i.1 / 2, by omega⟩) / (2 * m : ℝ)
    else (1 + ε * z ⟨i.1 / 2, by omega⟩) / (2 * m : ℝ)

/-- Unfolding formula for `paninskiDist`. -/
theorem paninskiDist_def (m : ℕ) (ε : ℝ) (z : Fin m → ℝ) :
    paninskiDist m ε z = fun i : Fin (2 * m) ↦
      if i.1 % 2 = 0 then (1 - ε * z ⟨i.1 / 2, by omega⟩) / (2 * m : ℝ)
      else (1 + ε * z ⟨i.1 / 2, by omega⟩) / (2 * m : ℝ) := by rfl

/-- Pointwise evaluation of `paninskiDist`. -/
theorem paninskiDist_apply (m : ℕ) (ε : ℝ) (z : Fin m → ℝ) (i : Fin (2 * m)) :
    paninskiDist m ε z i =
      if i.1 % 2 = 0 then (1 - ε * z ⟨i.1 / 2, by omega⟩) / (2 * m : ℝ)
      else (1 + ε * z ⟨i.1 / 2, by omega⟩) / (2 * m : ℝ) := by rfl

/-- Value of `paninskiDist` at even coordinate $2k$. -/
@[simp, grind =]
theorem paninskiDist_two_mul {m : ℕ} (ε : ℝ) (z : Fin m → ℝ) (k : Fin m) :
    paninskiDist m ε z ⟨2 * k.1, by omega⟩ = (1 - ε * z k) / (2 * m : ℝ) := by
  have hmod : (2 * k.1) % 2 = 0 := by omega
  simp [paninskiDist_apply, hmod]

/-- Value of `paninskiDist` at odd coordinate $2k + 1$. -/
@[simp, grind =]
theorem paninskiDist_two_mul_add_one {m : ℕ} (ε : ℝ) (z : Fin m → ℝ) (k : Fin m) :
    paninskiDist m ε z ⟨2 * k.1 + 1, by omega⟩ = (1 + ε * z k) / (2 * m : ℝ) := by
  have hdiv : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin m) = k := by ext; dsimp; omega
  simp [paninskiDist_apply, hdiv]

private def finProdBoolEquivFinTwoMul (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.1.1 + if p.2 then 1 else 0, by cases p.2 <;> dsimp <;> omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
  left_inv p := by
    rcases p with ⟨k, b⟩; cases b
    · exact Prod.ext (by ext; dsimp; omega) (decide_eq_false_iff_not.mpr (by dsimp; omega))
    · exact Prod.ext (by ext; dsimp; omega) (decide_eq_true_eq.mpr (by dsimp; omega))
  right_inv i := by ext; dsimp; by_cases h : i.1 % 2 = 1 <;> simp [h] <;> omega

private lemma sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ℝ) :
    ∑ i : Fin (2 * m), f i =
      ∑ k : Fin m, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩) := by
  rw [← Equiv.sum_comp (finProdBoolEquivFinTwoMul m) f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fintype.sum_bool, add_comm]; rfl

/-- Nonnegativity of `paninskiDist m ε z` when $|\varepsilon| \le 1$ and $z \in \{-1, 1\}^m$. -/
theorem paninskiDist_nonneg {m : ℕ} {ε : ℝ} {z : Fin m → ℝ} (hε : |ε| ≤ 1)
    (hz : ∀ k : Fin m, z k = 1 ∨ z k = -1) (i : Fin (2 * m)) :
    0 ≤ paninskiDist m ε z i := by
  rw [paninskiDist_apply]
  have hzk := hz ⟨i.1 / 2, by omega⟩
  have habs := abs_le.mp hε
  have h1 : 0 ≤ 1 - ε * z ⟨i.1 / 2, by omega⟩ := by rcases hzk with h | h <;> rw [h] <;> linarith
  have h2 : 0 ≤ 1 + ε * z ⟨i.1 / 2, by omega⟩ := by rcases hzk with h | h <;> rw [h] <;> linarith
  split_ifs <;> positivity

/-- For $m \neq 0$, the coordinates of `paninskiDist m ε z` sum to $1$. -/
@[simp, grind =]
theorem sum_paninskiDist (m : ℕ) [NeZero m] (ε : ℝ) (z : Fin m → ℝ) :
    ∑ i : Fin (2 * m), paninskiDist m ε z i = 1 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [sum_fin_two_mul]
  have hpair (k : Fin m) :
      paninskiDist m ε z ⟨2 * k.1, by omega⟩ + paninskiDist m ε z ⟨2 * k.1 + 1, by omega⟩ =
        1 / (m : ℝ) := by
    rw [paninskiDist_two_mul, paninskiDist_two_mul_add_one]; field_simp; ring
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel hm]

/-- When $m \neq 0$, $|\varepsilon| \le 1$, and $z \in \{-1, 1\}^m$, `paninskiDist m ε z` is a
probability distribution on $\mathrm{Fin}\,(2m)$. -/
theorem isProbDist_paninskiDist (m : ℕ) [NeZero m] {ε : ℝ} {z : Fin m → ℝ}
    (hε : |ε| ≤ 1) (hz : ∀ k : Fin m, z k = 1 ∨ z k = -1) :
    IsProbDist (paninskiDist m ε z) :=
  isProbDist_iff.mpr ⟨paninskiDist_nonneg hε hz, sum_paninskiDist m ε z⟩

/-- The $\ell^1$ distance between `paninskiDist m ε z` and `uniformDist (2 * m)` is $\varepsilon$
whenever $m \neq 0$, $\varepsilon \ge 0$, and $z \in \{-1, 1\}^m$. -/
theorem sum_abs_paninskiDist_sub_uniformDist (m : ℕ) [NeZero m] {ε : ℝ} {z : Fin m → ℝ}
    (hε : 0 ≤ ε) (hz : ∀ k : Fin m, z k = 1 ∨ z k = -1) :
    ∑ i : Fin (2 * m), |paninskiDist m ε z i - uniformDist (2 * m) i| = ε := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [sum_fin_two_mul]
  have hpair (k : Fin m) :
      |paninskiDist m ε z ⟨2 * k.1, by omega⟩ - uniformDist (2 * m) ⟨2 * k.1, by omega⟩| +
        |paninskiDist m ε z ⟨2 * k.1 + 1, by omega⟩ -
          uniformDist (2 * m) ⟨2 * k.1 + 1, by omega⟩| = ε / (m : ℝ) := by
    rw [paninskiDist_two_mul, paninskiDist_two_mul_add_one, uniformDist_apply, uniformDist_apply]
    push_cast
    have h1 : (1 - ε * z k) / (2 * (m : ℝ)) - 1 / (2 * (m : ℝ)) =
        -(ε * z k / (2 * (m : ℝ))) := by ring
    have h2 : (1 + ε * z k) / (2 * (m : ℝ)) - 1 / (2 * (m : ℝ)) =
        ε * z k / (2 * (m : ℝ)) := by ring
    rw [h1, h2, abs_neg]
    have habs_z : |z k| = 1 := by rcases hz k with h | h <;> simp [h]
    have habs_term : |ε * z k / (2 * (m : ℝ))| = ε / (2 * (m : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_nonneg hε, habs_z, mul_one,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    rw [habs_term]; ring
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hm]

/-- The total variation distance `tvDistVec (paninskiDist m ε z) (uniformDist (2 * m))` equals
$\varepsilon / 2$ whenever $m \neq 0$, $\varepsilon \ge 0$, and $z \in \{-1, 1\}^m$. -/
theorem tvDistVec_paninskiDist_uniformDist (m : ℕ) [NeZero m] {ε : ℝ} {z : Fin m → ℝ}
    (hε : 0 ≤ ε) (hz : ∀ k : Fin m, z k = 1 ∨ z k = -1) :
    tvDistVec (paninskiDist m ε z) (uniformDist (2 * m)) = ε / 2 := by
  rw [tvDistVec_apply, sum_abs_paninskiDist_sub_uniformDist m hε hz]; ring

/-- Concrete counterexample for `README.md#formalization-notes` (lines 143 and 298 of
`arXiv:2206.09395v1`): at $m = 1$
($n = 2$), $\varepsilon = 1 / 2 \in (0, 1)$, and $z = (1)$, `paninskiDist 1 (1 / 2) (fun _ ↦ 1)` is
a valid probability distribution whose total variation distance from `uniformDist 2` under the
Section 3.1 definition $d_{\mathrm{TV}}(p, q) = \frac{1}{2}\|p - q\|_1$ equals $1 / 4 \neq 1 / 2$
(so it does not belong to `altHypothesisSet 2 (1 / 2)` or `altHypothesisSetGe 2 (1 / 2)`). -/
theorem paninskiDist_tvDistVec_ne_eps_counterexample :
    let q := paninskiDist 1 (1 / 2) (fun _ ↦ 1)
    IsProbDist q ∧ tvDistVec q (uniformDist 2) = 1 / 4 ∧
      tvDistVec q (uniformDist 2) ≠ (1 / 2 : ℝ) ∧
      q ∉ altHypothesisSetGe 2 (1 / 2) := by
  intro q
  have hz : ∀ k : Fin 1, (fun _ : Fin 1 ↦ (1 : ℝ)) k = 1 ∨ (fun _ : Fin 1 ↦ (1 : ℝ)) k = -1 :=
    fun _ ↦ Or.inl rfl
  have hprob : IsProbDist q := isProbDist_paninskiDist 1 (by norm_num) hz
  have htv : tvDistVec q (uniformDist 2) = 1 / 4 := by
    have h := tvDistVec_paninskiDist_uniformDist 1 (ε := 1 / 2) (by norm_num) hz
    norm_num at h; exact h
  refine ⟨hprob, htv, by rw [htv]; norm_num, ?_⟩
  rw [mem_altHypothesisSetGe_iff, htv]; norm_num

/-- Collision probability of `paninskiDist m ε z` is $(1 + \varepsilon^2) / (2m)$ for all
$z \in \{-1, 1\}^m$ when $m \neq 0$. -/
theorem collisionProb_paninskiDist (m : ℕ) [NeZero m] (ε : ℝ) {z : Fin m → ℝ}
    (hz : ∀ k : Fin m, z k = 1 ∨ z k = -1) :
    collisionProb (paninskiDist m ε z) = (1 + ε ^ 2) / (2 * m : ℝ) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [collisionProb_def, sum_fin_two_mul]
  have hpair (k : Fin m) :
      (paninskiDist m ε z ⟨2 * k.1, by omega⟩) ^ 2 +
        (paninskiDist m ε z ⟨2 * k.1 + 1, by omega⟩) ^ 2 = (1 + ε ^ 2) / (2 * (m : ℝ) ^ 2) := by
    rw [paninskiDist_two_mul, paninskiDist_two_mul_add_one]
    have hzk : (z k) ^ 2 = 1 := by rcases hz k with h | h <;> simp [h]
    field_simp; linear_combination (2 * ε ^ 2) * hzk
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Larger pairwise conditional probability on $(2k, 2k + 1)$ under `paninskiDist m ε z` equals
$(1 + |\varepsilon|) / 2$. -/
theorem condPairProb_paninskiDist_pair (m : ℕ) [NeZero m] (ε : ℝ) {z : Fin m → ℝ}
    (hz : ∀ k : Fin m, z k = 1 ∨ z k = -1) (k : Fin m) :
    max (condPairProb (paninskiDist m ε z) ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩)
        (condPairProb (paninskiDist m ε z) ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩) =
      (1 + |ε|) / 2 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hc1 : condPairProb (paninskiDist m ε z) ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ =
      (1 - ε * z k) / 2 := by
    rw [condPairProb_apply, paninskiDist_two_mul, paninskiDist_two_mul_add_one]; field_simp; ring
  have hc2 : condPairProb (paninskiDist m ε z) ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩ =
      (1 + ε * z k) / 2 := by
    rw [condPairProb_apply, paninskiDist_two_mul, paninskiDist_two_mul_add_one]; field_simp; ring
  rw [hc1, hc2]
  rcases hz k with h | h <;> rw [h]
  · rcases le_total 0 ε with hε | hε
    · rw [abs_of_nonneg hε, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hε, max_eq_left (by linarith)]; ring
  · rcases le_total 0 ε with hε | hε
    · rw [abs_of_nonneg hε, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos hε, max_eq_right (by linarith)]; ring

/-- For $\varepsilon \ge 0$, the larger pairwise conditional probability on $(2k, 2k + 1)$ under
`paninskiDist m ε z` equals $(1 + \varepsilon) / 2$. -/
theorem condPairProb_paninskiDist_pair_of_nonneg (m : ℕ) [NeZero m] {ε : ℝ} (hε : 0 ≤ ε)
    {z : Fin m → ℝ} (hz : ∀ k : Fin m, z k = 1 ∨ z k = -1) (k : Fin m) :
    max (condPairProb (paninskiDist m ε z) ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩)
        (condPairProb (paninskiDist m ε z) ⟨2 * k.1 + 1, by omega⟩ ⟨2 * k.1, by omega⟩) =
      (1 + ε) / 2 := by
  rw [condPairProb_paninskiDist_pair m ε hz k, abs_of_nonneg hε]

/-! ### 2. Scaled bias parameter $\tilde{\varepsilon}$ and proof of Lemma 3 (`lem_biased`) -/

/-- The scaled pairwise bias threshold $\tilde{\varepsilon} = \varepsilon / (8 + 4\varepsilon)$. -/
noncomputable def tildeEps (ε : ℝ) : ℝ :=
  ε / (8 + 4 * ε)

/-- Unfolding formula for `tildeEps`. -/
theorem tildeEps_def (ε : ℝ) : tildeEps ε = ε / (8 + 4 * ε) := by rfl

/-- At $\varepsilon = 0$, `tildeEps 0 = 0`. -/
@[simp, grind =]
theorem tildeEps_zero : tildeEps 0 = 0 := by simp [tildeEps_def]

/-- For $\varepsilon > 0$, $\tilde{\varepsilon} > 0$. -/
theorem tildeEps_pos {ε : ℝ} (hε : 0 < ε) : 0 < tildeEps ε := by rw [tildeEps_def]; positivity

/-- For $\varepsilon \ge 0$, $\tilde{\varepsilon} \ge 0$. -/
theorem tildeEps_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ tildeEps ε := by rw [tildeEps_def]; positivity

/-- For $\varepsilon \ge 0$, $\tilde{\varepsilon} < 1 / 4$. -/
theorem tildeEps_lt_quarter {ε : ℝ} (hε : 0 ≤ ε) : tildeEps ε < 1 / 4 := by
  rw [tildeEps_def, div_lt_iff₀ (by linarith)]; linarith

/-- For $0 \le \varepsilon \le 1$, $\tilde{\varepsilon} \le 1 / 12$. -/
theorem tildeEps_le_twelfth {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : tildeEps ε ≤ 1 / 12 := by
  rw [tildeEps_def, div_le_iff₀ (by linarith)]; linarith

/-- For all $\varepsilon \ge 0$,
$8\tilde{\varepsilon} / (1 - 2\tilde{\varepsilon})^2 \le \varepsilon$. -/
theorem eight_mul_tildeEps_div_sq_le {ε : ℝ} (hε : 0 ≤ ε) :
    8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2 ≤ ε := by
  have hdenom : (0 : ℝ) < 8 + 4 * ε := by linarith
  have h2_pos : (0 : ℝ) < 8 + 2 * ε := by linarith
  have hsub : 1 - 2 * tildeEps ε = (8 + 2 * ε) / (8 + 4 * ε) := by
    rw [tildeEps_def]; field_simp; ring
  have heq : 8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2 =
      8 * ε * (8 + 4 * ε) / (8 + 2 * ε) ^ 2 := by rw [hsub, tildeEps_def]; field_simp
  rw [heq, div_le_iff₀ (sq_pos_of_pos h2_pos)]; nlinarith [sq_nonneg ε]

/-- Pairwise conditional ratio bound: $p_i^{(i, j)} \le 1 / 2 + \delta \implies
p_i \le \frac{1 + 2\delta}{1 - 2\delta}\,p_j$. -/
theorem le_mul_of_condPairProb_le {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}
    (hi : 0 ≤ p i) (hj : 0 ≤ p j) {δ : ℝ} (hδ_lt : δ < 1 / 2)
    (hcond : condPairProb p i j ≤ 1 / 2 + δ) :
    p i ≤ ((1 + 2 * δ) / (1 - 2 * δ)) * p j := by
  have h1m : 0 < 1 - 2 * δ := by linarith
  rcases eq_or_lt_of_le (add_nonneg hi hj) with hzero | hpos
  · have hi0 : p i = 0 := by linarith
    have hj0 : p j = 0 := by linarith
    simp [hi0, hj0]
  · rw [condPairProb_apply, div_le_iff₀ hpos] at hcond
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith

/-- Pointwise coordinate bound
$|p_i - 1 / n| \le \frac{8\tilde{\varepsilon}}{(1 - 2\tilde{\varepsilon})^2} \cdot \frac{1}{n}$
when all pairwise conditionals with $0$ are at most $1 / 2 + \tilde{\varepsilon}$. -/
theorem abs_sub_uniformDist_le_of_forall_condPairProb_le {n : ℕ} [NeZero n]
    {p : Fin n → ℝ} (hp : IsProbDist p) {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : ∀ i : Fin n, max (condPairProb p 0 i) (condPairProb p i 0) ≤ 1 / 2 + tildeEps ε)
    (i : Fin n) :
    |p i - uniformDist n i| ≤
      (8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2) * (1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have ht_nonneg : 0 ≤ tildeEps ε := tildeEps_nonneg hε
  have ht_lt : tildeEps ε < 1 / 2 := (tildeEps_lt_quarter hε).trans (by norm_num)
  have h1m_pos : 0 < 1 - 2 * tildeEps ε := by linarith
  have h1p_pos : 0 < 1 + 2 * tildeEps ε := by linarith
  set α : ℝ := (1 + 2 * tildeEps ε) / (1 - 2 * tildeEps ε)
  have hα_pos : 0 < α := div_pos h1p_pos h1m_pos
  have h0_le (j : Fin n) : p 0 ≤ α * p j :=
    le_mul_of_condPairProb_le (hp.nonneg 0) (hp.nonneg j) ht_lt ((le_max_left _ _).trans (hcond j))
  have hi_le (j : Fin n) : p j ≤ α * p 0 :=
    le_mul_of_condPairProb_le (hp.nonneg j) (hp.nonneg 0) ht_lt ((le_max_right _ _).trans (hcond j))
  have hsum_le : (1 : ℝ) ≤ (n : ℝ) * (α * p 0) := by
    rw [← hp.sum_eq_one]
    calc ∑ j : Fin n, p j ≤ ∑ _j : Fin n, (α * p 0) := Finset.sum_le_sum fun j _ ↦ hi_le j
      _ = (n : ℝ) * (α * p 0) := by simp [nsmul_eq_mul]
  have hsum_ge : (n : ℝ) * p 0 ≤ α * 1 := by
    rw [← hp.sum_eq_one, Finset.mul_sum]
    calc (n : ℝ) * p 0 = ∑ _j : Fin n, p 0 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j : Fin n, α * p j := Finset.sum_le_sum fun j _ ↦ h0_le j
  have hcoord_upper :
      p i - 1 / (n : ℝ) ≤ (8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2) * (1 / (n : ℝ)) := by
    have hp0_le : p 0 ≤ α * (1 / (n : ℝ)) := by rw [mul_one_div, le_div_iff₀ hn_pos]; linarith
    have hpi_le : p i ≤ α ^ 2 * (1 / (n : ℝ)) := by
      calc p i ≤ α * p 0 := hi_le i
        _ ≤ α * (α * (1 / (n : ℝ))) := mul_le_mul_of_nonneg_left hp0_le hα_pos.le
        _ = α ^ 2 * (1 / (n : ℝ)) := by ring
    have hα2 : α ^ 2 - 1 = 8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2 := by
      dsimp [α]; rw [div_pow, div_sub_one (sq_pos_of_pos h1m_pos).ne']; congr 1; ring
    calc p i - 1 / (n : ℝ) ≤ α ^ 2 * (1 / (n : ℝ)) - 1 / (n : ℝ) := by linarith
      _ = (α ^ 2 - 1) * (1 / (n : ℝ)) := by ring
      _ = (8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2) * (1 / (n : ℝ)) := by rw [hα2]
  have hcoord_lower :
      1 / (n : ℝ) - p i ≤ (8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2) * (1 / (n : ℝ)) := by
    have h1_le_α2_pi : 1 / (n : ℝ) ≤ α ^ 2 * p i := by
      rw [div_le_iff₀ hn_pos]
      calc (1 : ℝ) ≤ (n : ℝ) * (α * p 0) := hsum_le
        _ ≤ (n : ℝ) * (α * (α * p i)) := by gcongr; exact h0_le i
        _ = α ^ 2 * p i * (n : ℝ) := by ring
    have hpi_ge : (1 / α ^ 2) * (1 / (n : ℝ)) ≤ p i := by
      rwa [one_div_mul_eq_div, div_le_iff₀' (sq_pos_of_pos hα_pos)]
    have h1_sub : 1 - 1 / α ^ 2 ≤ 8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2 := by
      dsimp [α]
      have hinv : 1 / ((1 + 2 * tildeEps ε) / (1 - 2 * tildeEps ε)) ^ 2 =
          (1 - 2 * tildeEps ε) ^ 2 / (1 + 2 * tildeEps ε) ^ 2 := by rw [div_pow, one_div_div]
      rw [hinv, one_sub_div (sq_pos_of_pos h1p_pos).ne',
        show (1 + 2 * tildeEps ε) ^ 2 - (1 - 2 * tildeEps ε) ^ 2 = 8 * tildeEps ε by ring]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1m_pos)
        (sq_le_sq.mpr (by rw [abs_of_pos h1m_pos, abs_of_pos h1p_pos]; linarith))
    calc 1 / (n : ℝ) - p i ≤ 1 / (n : ℝ) - (1 / α ^ 2) * (1 / (n : ℝ)) := by linarith
      _ = (1 - 1 / α ^ 2) * (1 / (n : ℝ)) := by ring
      _ ≤ (8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1_sub (by positivity)
  rw [uniformDist_apply, abs_sub_le_iff]; exact ⟨hcoord_upper, hcoord_lower⟩

/-- Bound on $\sum_{i=1}^n |p_i - 1/n|$ when all pairwise conditionals with $0$ are at most
$1 / 2 + \tilde{\varepsilon}$. -/
theorem sum_abs_sub_uniformDist_le_of_forall_condPairProb_le {n : ℕ} [NeZero n]
    {p : Fin n → ℝ} (hp : IsProbDist p) {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : ∀ i : Fin n, max (condPairProb p 0 i) (condPairProb p i 0) ≤ 1 / 2 + tildeEps ε) :
    ∑ i : Fin n, |p i - uniformDist n i| ≤ 8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  calc ∑ i : Fin n, |p i - uniformDist n i|
      ≤ ∑ _i : Fin n, (8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2) * (1 / (n : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ abs_sub_uniformDist_le_of_forall_condPairProb_le hp hε hcond i
    _ = 8 * tildeEps ε / (1 - 2 * tildeEps ε) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- If all pairwise conditionals with $0$ are $\le 1 / 2 + \tilde{\varepsilon}$, then
$d_{\mathrm{TV}}(p, u) \le \varepsilon$. -/
theorem tvDistVec_le_of_forall_condPairProb_le {n : ℕ} [NeZero n]
    {p : Fin n → ℝ} (hp : IsProbDist p) {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : ∀ i : Fin n, max (condPairProb p 0 i) (condPairProb p i 0) ≤ 1 / 2 + tildeEps ε) :
    tvDistVec p (uniformDist n) ≤ ε := by
  rw [tvDistVec_apply]
  have hsum := (sum_abs_sub_uniformDist_le_of_forall_condPairProb_le hp hε hcond).trans
    (eight_mul_tildeEps_div_sq_le hε)
  linarith

/-- If all pairwise conditionals with $0$ are $\le 1 / 2 + \tilde{\varepsilon}$, then
$\mathrm{C}_{\mathrm{oll}}(p) \le (1 + \varepsilon^2) / n$. -/
theorem collisionProb_le_of_forall_condPairProb_le {n : ℕ} [NeZero n]
    {p : Fin n → ℝ} (hp : IsProbDist p) {ε : ℝ} (hε : 0 ≤ ε)
    (hcond : ∀ i : Fin n, max (condPairProb p 0 i) (condPairProb p i 0) ≤ 1 / 2 + tildeEps ε) :
    collisionProb p ≤ (1 + ε ^ 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq (i : Fin n) : (p i - 1 / (n : ℝ)) ^ 2 ≤ (ε / (n : ℝ)) ^ 2 := by
    have hpt := (abs_sub_uniformDist_le_of_forall_condPairProb_le hp hε hcond i).trans
      (mul_le_mul_of_nonneg_right (eight_mul_tildeEps_div_sq_le hε) (by positivity))
    rw [uniformDist_apply, mul_one_div] at hpt
    rw [← sq_abs (p i - 1 / (n : ℝ))]
    exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
  rw [collisionProb_eq_one_div_add_sum_sq_sub hp]
  calc 1 / (n : ℝ) + ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2
      ≤ 1 / (n : ℝ) + ∑ _i : Fin n, (ε / (n : ℝ)) ^ 2 :=
        add_le_add_right (Finset.sum_le_sum fun i _ ↦ hsq i) _
    _ = (1 + ε ^ 2) / (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

/-- **Pairwise Conditional Bias Lemma (Lemma 3, `\label{lem:biased}`)**: if $p$ is a probability
distribution on $\mathrm{Fin}\,n$ with $d_{\mathrm{TV}}(p, u) > \varepsilon \ge 0$, then there
exists $i \in \mathrm{Fin}\,n$ with $i \neq 0$ and $p_0 + p_i > 0$ such that
$\max(p_0^{(0, i)}, p_i^{(i, 0)}) > 1 / 2 + \tilde{\varepsilon}$. -/
theorem exists_condPairProb_gt_half_add_tildeEps {n : ℕ} [NeZero n]
    {p : Fin n → ℝ} (hp : IsProbDist p) {ε : ℝ} (hε : 0 ≤ ε)
    (htv : ε < tvDistVec p (uniformDist n)) :
    ∃ i : Fin n, i ≠ 0 ∧ 0 < p 0 + p i ∧
      1 / 2 + tildeEps ε < max (condPairProb p 0 i) (condPairProb p i 0) := by
  have hnot : ¬ ∀ i : Fin n,
      max (condPairProb p 0 i) (condPairProb p i 0) ≤ 1 / 2 + tildeEps ε :=
    fun hall ↦ not_le_of_gt htv (tvDistVec_le_of_forall_condPairProb_le hp hε hall)
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have ht_nonneg : 0 ≤ tildeEps ε := tildeEps_nonneg hε
  have hsum_pos : 0 < p 0 + p i := by
    rcases eq_or_lt_of_le (add_nonneg (hp.nonneg 0) (hp.nonneg i)) with hzero | hpos
    · exfalso
      have h0 : condPairProb p 0 i = 0 := by rw [condPairProb_apply, ← hzero, div_zero]
      have hi0 : condPairProb p i 0 = 0 := by rw [condPairProb_apply, add_comm, ← hzero, div_zero]
      rw [h0, hi0, max_self] at hi; linarith
    · exact hpos
  have hne : i ≠ 0 := by
    rintro rfl
    have hp0_ne : p 0 ≠ 0 := by linarith
    rw [condPairProb_self hp0_ne, max_self] at hi; linarith
  exact ⟨i, hne, hsum_pos, hi⟩

/-- Alias for `exists_condPairProb_gt_half_add_tildeEps` matching Lemma 3 (`\label{lem:biased}`). -/
theorem lem_biased {n : ℕ} [NeZero n]
    {p : Fin n → ℝ} (hp : IsProbDist p) {ε : ℝ} (hε : 0 ≤ ε)
    (htv : ε < tvDistVec p (uniformDist n)) :
    ∃ i : Fin n, i ≠ 0 ∧ 0 < p 0 + p i ∧
      1 / 2 + tildeEps ε < max (condPairProb p 0 i) (condPairProb p i 0) :=
  exists_condPairProb_gt_half_add_tildeEps hp hε htv

/-- **Collision-Probability Variant of Lemma 3 (`lem_biased_collision`)**: if $p$ is a probability
distribution on $\mathrm{Fin}\,n$ with $\mathrm{C}_{\mathrm{oll}}(p) > (1 + \varepsilon^2) / n$
($\varepsilon \ge 0$), then there exists $i \in \mathrm{Fin}\,n$ with $i \neq 0$ and $p_0 + p_i > 0$
such that $\max(p_0^{(0, i)}, p_i^{(i, 0)}) > 1 / 2 + \tilde{\varepsilon}$. -/
theorem lem_biased_collision {n : ℕ} [NeZero n]
    {p : Fin n → ℝ} (hp : IsProbDist p) {ε : ℝ} (hε : 0 ≤ ε)
    (hcoll : (1 + ε ^ 2) / (n : ℝ) < collisionProb p) :
    ∃ i : Fin n, i ≠ 0 ∧ 0 < p 0 + p i ∧
      1 / 2 + tildeEps ε < max (condPairProb p 0 i) (condPairProb p i 0) := by
  have hnot : ¬ ∀ i : Fin n,
      max (condPairProb p 0 i) (condPairProb p i 0) ≤ 1 / 2 + tildeEps ε :=
    fun hall ↦ not_le_of_gt hcoll (collisionProb_le_of_forall_condPairProb_le hp hε hall)
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have ht_nonneg : 0 ≤ tildeEps ε := tildeEps_nonneg hε
  have hsum_pos : 0 < p 0 + p i := by
    rcases eq_or_lt_of_le (add_nonneg (hp.nonneg 0) (hp.nonneg i)) with hzero | hpos
    · exfalso
      have h0 : condPairProb p 0 i = 0 := by rw [condPairProb_apply, ← hzero, div_zero]
      have hi0 : condPairProb p i 0 = 0 := by rw [condPairProb_apply, add_comm, ← hzero, div_zero]
      rw [h0, hi0, max_self] at hi; linarith
    · exact hpos
  have hne : i ≠ 0 := by
    rintro rfl
    have hp0_ne : p 0 ≠ 0 := by linarith
    rw [condPairProb_self hp0_ne, max_self] at hi; linarith
  exact ⟨i, hne, hsum_pos, hi⟩

end Papers.arxiv_2206_09395
