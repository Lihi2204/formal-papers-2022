module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai,
"Stochastic optimization: Glauber dynamics versus stochastic cellular automata",
arXiv:2211.06809 (v1), https://arxiv.org/abs/2211.06809v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied. See
README.md. -/

public import Papers.arxiv_2211_06809.Dynamics

/-!
# Rapid Mixing Time Bounds for Pinned SCA and $\varepsilon$-SCA via Path Coupling

Path-coupling rapid mixing bounds for the pinned stochastic cellular automaton
$P^{\mathrm{SCA}}_{\beta, \boldsymbol{q}}$ and the attenuated $\varepsilon$-SCA transition matrix
$P_{\beta, \varepsilon}$ in the high-temperature Dobrushin regime, formalizing Theorem 2.1 and
Theorem 2.2 of Fukushima-Kimura, Kamijima,
Kawamura, and Sakai (`arXiv:2211.06809v1`).

## Main declarations

- **Hyperbolic tangent inequalities**: `abs_tanh_add_sub_tanh_sub_le`, `tanh_add_le_tanh_add_tanh`.
- **Product-Bernoulli monotone coupling**: `bernoulliPairProb`, `bernoulliPairProb_def`,
  `prodBernoulliCoupling`, `prodBernoulliCoupling_def`, `prodBernoulliCoupling_apply`,
  `prodBernoulliCoupling_nonneg`, `sum_snd_prodBernoulliCoupling`, `sum_fst_prodBernoulliCoupling`,
  `sum_prodBernoulliCoupling_eq_one`, `sum_prodBernoulliCoupling_mul_hammingDist`.
- **One-step Hamming contraction & TV decay**: `sum_abs_isingSCALocalProb_sub_isingFlipSite_le`,
  `sum_abs_isingEpsSCALocalProb_sub_isingFlipSite_le`, `tvDistVec_vecMul_pow_isingSCAMatrix_le`,
  `tvDistVec_vecMul_pow_isingEpsSCAMatrix_le`.
- **Mixing time upper bounds (Theorems 2.1 and 2.2)**: `mixingTime_isingSCAMatrix_le`,
  `mixingTime_isingSCAMatrix_le_one_of_eq_zero`, `mixingTime_isingEpsSCAMatrix_le`,
  `mixingTime_isingEpsSCAMatrix_le_one_of_eq_zero`.

## Source correspondence

In `ISCIE.tex` (`\label{sec:MT}`, lines 195–271):
- Theorem 2.1 (`\label{thm:mixing}`, lines 195–207): `mixingTime_isingSCAMatrix_le` and
  `mixingTime_isingSCAMatrix_le_one_of_eq_zero`.
- Theorem 2.2 (`\label{thm:emixing}`, lines 209–271): `mixingTime_isingEpsSCAMatrix_le` and
  `mixingTime_isingEpsSCAMatrix_le_one_of_eq_zero`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2211_06809

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Hyperbolic tangent contraction inequalities -/

section TanhBounds

private lemma one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]

private lemma sinh_nonpos_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.sinh x ≤ 0 := by
  rw [Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr (show x ≤ -x by linarith)]

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_of_nonneg hx) (Real.cosh_pos x).le

private lemma tanh_mono : Monotone Real.tanh := by
  intro x y hxy
  rw [← sub_nonneg]
  have hid : Real.tanh y - Real.tanh x =
      Real.sinh (y - x) / (Real.cosh y * Real.cosh x) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos y).ne', (Real.cosh_pos x).ne']
    simp only [Real.sinh_eq, Real.cosh_eq]
    ring_nf
    simp only [← Real.exp_add]
    ring_nf
  rw [hid]
  exact div_nonneg (sinh_nonneg_of_nonneg (sub_nonneg.mpr hxy))
    (mul_pos (Real.cosh_pos y) (Real.cosh_pos x)).le

/-- Subadditivity of `Real.tanh` on $[0, \infty)$:
$\tanh(u + v) \le \tanh(u) + \tanh(v)$ for $u, v \ge 0$. -/
theorem tanh_add_le_tanh_add_tanh {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.tanh (u + v) ≤ Real.tanh u + Real.tanh v := by
  have hid : Real.tanh u + Real.tanh v - Real.tanh (u + v) =
      Real.tanh u * Real.tanh v * Real.tanh (u + v) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos u).ne', (Real.cosh_pos v).ne', (Real.cosh_pos (u + v)).ne']
    simp only [Real.sinh_eq, Real.cosh_eq]
    ring_nf
    simp only [← Real.exp_add]
    ring_nf
  have hnonneg : 0 ≤ Real.tanh u * Real.tanh v * Real.tanh (u + v) :=
    mul_nonneg (mul_nonneg (tanh_nonneg_of_nonneg hu) (tanh_nonneg_of_nonneg hv))
      (tanh_nonneg_of_nonneg (add_nonneg hu hv))
  linarith

/-- Symmetric `Real.tanh` increment bound:
$|\tanh(a + b) - \tanh(a - b)| \le 2 \tanh |b|$ for all $a, b \in \mathbb{R}$. -/
theorem abs_tanh_add_sub_tanh_sub_le (a b : ℝ) :
    |Real.tanh (a + b) - Real.tanh (a - b)| ≤ 2 * Real.tanh |b| := by
  have hid : Real.tanh (a + b) - Real.tanh (a - b) =
      Real.sinh (2 * b) / (Real.cosh (a + b) * Real.cosh (a - b)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos (a + b)).ne', (Real.cosh_pos (a - b)).ne']
    simp only [Real.sinh_eq, Real.cosh_eq]
    ring_nf
    simp only [← Real.exp_add]
    ring_nf
  have habs_sinh : |Real.sinh (2 * b)| = Real.sinh (2 * |b|) := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb, abs_of_nonneg (sinh_nonneg_of_nonneg (by linarith))]
    · rw [abs_of_nonpos hb, abs_of_nonpos (sinh_nonpos_of_nonpos (by linarith)),
        ← Real.sinh_neg, show -(2 * b) = 2 * -b by ring]
  have hden : Real.cosh |b| ^ 2 ≤ Real.cosh (a + b) * Real.cosh (a - b) := by
    rw [Real.cosh_abs, ← sub_nonneg]
    have hsub : Real.cosh (a + b) * Real.cosh (a - b) - Real.cosh b ^ 2 =
        (Real.cosh (2 * a) - 1) / 2 := by
      simp only [Real.cosh_eq]
      ring_nf
      simp only [sq, ← Real.exp_add]
      ring_nf
      simp only [Real.exp_zero]
      ring_nf
    rw [hsub]
    linarith [one_le_cosh (2 * a)]
  have hratio : Real.sinh (2 * |b|) / Real.cosh |b| ^ 2 = 2 * Real.tanh |b| := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos |b|).ne']
    simp only [Real.sinh_eq, Real.cosh_eq]
    ring_nf
    simp only [sq, ← Real.exp_add]
    ring_nf
  rw [hid, abs_div, abs_of_pos (mul_pos (Real.cosh_pos (a + b)) (Real.cosh_pos (a - b))),
    habs_sinh, ← hratio]
  exact div_le_div_of_nonneg_left (sinh_nonneg_of_nonneg (by positivity))
    (sq_pos_of_pos (Real.cosh_pos |b|)) hden

end TanhBounds

/-! ### 2. Product-Bernoulli monotone coupling -/

section ProductBernoulliCoupling

/-- Single-site monotone coupling weight on `Bool × Bool` between Bernoulli laws with
success probabilities `a` and `b`. -/
@[expose] def bernoulliPairProb (a b : ℝ) (s t : Bool) : ℝ :=
  match s, t with
  | true, true => min a b
  | false, false => min (1 - a) (1 - b)
  | true, false => max (a - b) 0
  | false, true => max (b - a) 0

/-- Definitional unfolding of `bernoulliPairProb`. -/
theorem bernoulliPairProb_def (a b : ℝ) (s t : Bool) :
    bernoulliPairProb a b s t =
      match s, t with
      | true, true => min a b
      | false, false => min (1 - a) (1 - b)
      | true, false => max (a - b) 0
      | false, true => max (b - a) 0 := rfl

private lemma bernoulliPairProb_nonneg {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (s t : Bool) : 0 ≤ bernoulliPairProb a b s t := by
  cases s <;> cases t <;>
    simp [bernoulliPairProb_def, ha.1, hb.1, sub_nonneg.mpr ha.2, sub_nonneg.mpr hb.2]

private lemma bernoulliPairProb_symm (a b : ℝ) (s t : Bool) :
    bernoulliPairProb a b s t = bernoulliPairProb b a t s := by
  cases s <;> cases t <;> simp [bernoulliPairProb_def, min_comm]

private lemma sum_snd_bernoulliPairProb (a b : ℝ) (s : Bool) :
    ∑ t : Bool, bernoulliPairProb a b s t = if s then a else 1 - a := by
  rw [Fintype.sum_bool]
  cases s <;> simp only [bernoulliPairProb_def, Bool.false_eq_true, ↓reduceIte]
  · rcases le_total a b with hab | hba
    · rw [max_eq_left (sub_nonneg.mpr hab), min_eq_right (sub_le_sub_left hab 1)]; ring
    · rw [max_eq_right (sub_nonpos.mpr hba), min_eq_left (sub_le_sub_left hba 1), zero_add]
  · rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right (sub_nonpos.mpr hab), add_zero]
    · rw [min_eq_right hba, max_eq_left (sub_nonneg.mpr hba), add_sub_cancel]

private lemma sum_fst_bernoulliPairProb (a b : ℝ) (t : Bool) :
    ∑ s : Bool, bernoulliPairProb a b s t = if t then b else 1 - b := by
  simp_rw [bernoulliPairProb_symm a b]; exact sum_snd_bernoulliPairProb b a t

private lemma sum_bernoulliPairProb_mul_ne (a b : ℝ) :
    ∑ s : Bool, ∑ t : Bool, bernoulliPairProb a b s t * (if s ≠ t then (1 : ℝ) else 0) =
      |a - b| := by
  simp only [Fintype.sum_bool, bernoulliPairProb_def, ne_eq, not_true_eq_false, ↓reduceIte,
    mul_zero, zero_add, add_zero, Bool.true_eq_false, not_false_eq_true, mul_one,
    Bool.false_eq_true]
  rcases le_total a b with hab | hba
  · rw [max_eq_right (sub_nonpos.mpr hab), max_eq_left (sub_nonneg.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hab)]; ring
  · rw [max_eq_left (sub_nonneg.mpr hba), max_eq_right (sub_nonpos.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr hba), add_zero]

/-- Coordinatewise monotone coupling on `(V → Bool) × (V → Bool)` between product Bernoulli
distributions with success probabilities `p` and `q`. -/
@[expose] def prodBernoulliCoupling {V : Type*} [Fintype V] (p q : V → ℝ)
    (pair : (V → Bool) × (V → Bool)) : ℝ :=
  ∏ y : V, bernoulliPairProb (p y) (q y) (pair.1 y) (pair.2 y)

/-- Definitional unfolding of `prodBernoulliCoupling`. -/
theorem prodBernoulliCoupling_def {V : Type*} [Fintype V] (p q : V → ℝ) :
    prodBernoulliCoupling p q = fun pair ↦
      ∏ y : V, bernoulliPairProb (p y) (q y) (pair.1 y) (pair.2 y) := rfl

/-- Pointwise evaluation of `prodBernoulliCoupling`. -/
@[simp] theorem prodBernoulliCoupling_apply {V : Type*} [Fintype V] (p q : V → ℝ)
    (σ τ : V → Bool) :
    prodBernoulliCoupling p q (σ, τ) =
      ∏ y : V, bernoulliPairProb (p y) (q y) (σ y) (τ y) := rfl

/-- Every entry of `prodBernoulliCoupling p q` is nonnegative when `p, q ∈ [0, 1]^V`. -/
theorem prodBernoulliCoupling_nonneg {V : Type*} [Fintype V] {p q : V → ℝ}
    (hp : ∀ y, p y ∈ Set.Icc 0 1) (hq : ∀ y, q y ∈ Set.Icc 0 1)
    (pair : (V → Bool) × (V → Bool)) : 0 ≤ prodBernoulliCoupling p q pair :=
  Finset.prod_nonneg fun y _ ↦ bernoulliPairProb_nonneg (hp y) (hq y) (pair.1 y) (pair.2 y)

/-- First marginal of `prodBernoulliCoupling p q`. -/
theorem sum_snd_prodBernoulliCoupling {V : Type*} [Fintype V] [DecidableEq V]
    (p q : V → ℝ) (σ : V → Bool) :
    ∑ τ : V → Bool, prodBernoulliCoupling p q (σ, τ) =
      ∏ y : V, (if σ y then p y else 1 - p y) := by
  simp only [prodBernoulliCoupling_apply, ← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun y _ ↦ sum_snd_bernoulliPairProb (p y) (q y) (σ y)

/-- Second marginal of `prodBernoulliCoupling p q`. -/
theorem sum_fst_prodBernoulliCoupling {V : Type*} [Fintype V] [DecidableEq V]
    (p q : V → ℝ) (τ : V → Bool) :
    ∑ σ : V → Bool, prodBernoulliCoupling p q (σ, τ) =
      ∏ y : V, (if τ y then q y else 1 - q y) := by
  simp only [prodBernoulliCoupling_apply]
  rw [← Fintype.prod_sum (f := fun (y : V) (b : Bool) ↦ bernoulliPairProb (p y) (q y) b (τ y))]
  exact Finset.prod_congr rfl fun y _ ↦ sum_fst_bernoulliPairProb (p y) (q y) (τ y)

/-- Total probability mass of `prodBernoulliCoupling p q` equals $1$. -/
theorem sum_prodBernoulliCoupling_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (p q : V → ℝ) :
    ∑ pair : (V → Bool) × (V → Bool), prodBernoulliCoupling p q pair = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_snd_prodBernoulliCoupling]
  rw [← Fintype.prod_sum (f := fun (y : V) (b : Bool) ↦ if b = true then p y else 1 - p y)]
  exact Finset.prod_eq_one fun y _ ↦ by rw [Fintype.sum_bool]; simp

private def piSplitSite {V : Type*} [DecidableEq V] (y : V) :
    (V → Bool) ≃ Bool × ({z : V // z ≠ y} → Bool) where
  toFun σ := (σ y, fun z ↦ σ z.1)
  invFun pr z := if h : z = y then pr.1 else pr.2 ⟨z, h⟩
  left_inv σ := funext fun z ↦ by
    dsimp only; split_ifs with h
    · subst h; rfl
    · rfl
  right_inv pr := Prod.ext (by simp) (funext fun z ↦ by simp [z.2])

/-- Expected Hamming distance under `prodBernoulliCoupling p q` equals $\sum_{y \in V} |p_y - q_y|$.
-/
theorem sum_prodBernoulliCoupling_mul_hammingDist {V : Type*} [Fintype V] [DecidableEq V]
    (p q : V → ℝ) :
    ∑ pair : (V → Bool) × (V → Bool),
      prodBernoulliCoupling p q pair * (hammingDist pair.1 pair.2 : ℝ) =
        ∑ y : V, |p y - q y| := by
  have hham (σ τ : V → Bool) :
      (hammingDist σ τ : ℝ) = ∑ y : V, (if σ y ≠ τ y then (1 : ℝ) else 0) := by
    dsimp only [hammingDist]
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  simp_rw [hham, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hreidx :
      ∑ σ : V → Bool, ∑ τ : V → Bool,
        prodBernoulliCoupling p q (σ, τ) * (if σ y ≠ τ y then (1 : ℝ) else 0) =
      ∑ s : Bool, ∑ t : Bool,
        (bernoulliPairProb (p y) (q y) s t * (if s ≠ t then (1 : ℝ) else 0)) *
          ∑ pr : ({z : V // z ≠ y} → Bool) × ({z : V // z ≠ y} → Bool),
            prodBernoulliCoupling (fun z : {z : V // z ≠ y} ↦ p z.1)
              (fun z : {z : V // z ≠ y} ↦ q z.1) pr := by
    rw [← (piSplitSite y).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hinner (σ' : {z : V // z ≠ y} → Bool) :
        (∑ τ : V → Bool, prodBernoulliCoupling p q ((piSplitSite y).symm (s, σ'), τ) *
          if (piSplitSite y).symm (s, σ') y ≠ τ y then (1 : ℝ) else 0) =
        ∑ t : Bool, ∑ τ' : {z : V // z ≠ y} → Bool,
          prodBernoulliCoupling p q ((piSplitSite y).symm (s, σ'),
            (piSplitSite y).symm (t, τ')) *
          if (piSplitSite y).symm (s, σ') y ≠ (piSplitSite y).symm (t, τ') y
            then (1 : ℝ) else 0 := by
      rw [← (piSplitSite y).symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [hinner]
    rw [Finset.sum_comm (f := fun (σ' : {z : V // z ≠ y} → Bool) (t : Bool) ↦
      ∑ τ' : {z : V // z ≠ y} → Bool,
        prodBernoulliCoupling p q ((piSplitSite y).symm (s, σ'),
          (piSplitSite y).symm (t, τ')) *
        if (piSplitSite y).symm (s, σ') y ≠ (piSplitSite y).symm (t, τ') y
          then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    have hsplit : prodBernoulliCoupling p q ((piSplitSite y).symm (s, σ'),
        (piSplitSite y).symm (t, τ')) =
        bernoulliPairProb (p y) (q y) s t *
          prodBernoulliCoupling (fun z : {z : V // z ≠ y} ↦ p z.1)
            (fun z : {z : V // z ≠ y} ↦ q z.1) (σ', τ') := by
      simp only [prodBernoulliCoupling_apply, piSplitSite, Equiv.coe_fn_symm_mk]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y)]
      simp only [↓reduceDIte]
      congr 1
      refine (Finset.prod_bij (fun (z : {z : V // z ≠ y}) _ ↦ z.1)
        (fun z _ ↦ Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩)
        (fun z _ ↦ by simp [z.2])).symm
    have hsite : ((piSplitSite y).symm (s, σ') y ≠ (piSplitSite y).symm (t, τ') y) ↔ s ≠ t := by
      simp [piSplitSite]
    simp only [hsplit, hsite]; ring
  rw [hreidx, sum_prodBernoulliCoupling_eq_one]
  simp only [mul_one]
  exact sum_bernoulliPairProb_mul_ne (p y) (q y)

end ProductBernoulliCoupling

/-! ### 3. One-step adjacent-site contraction for pinned SCA and $\varepsilon$-SCA -/

section OneStepContraction

private lemma abs_isingSpin (s : Bool) : |isingSpin s| = 1 := by
  cases s <;> simp

/-- Adjacent-site local success-probability contraction for `isingSCAMatrix β J h q`
(including diagonal self-couplings $J_{x, x}$). -/
theorem sum_abs_isingSCALocalProb_sub_isingFlipSite_le {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} {J : Matrix V V ℝ} (h q : V → ℝ) (hβ : 0 ≤ β) (hq : ∀ x, 0 ≤ q x)
    (hJ : J.IsSymm) (σ : V → Bool) (x : V) :
    ∑ y : V, |isingSCALocalProb β J h (q y) σ y true -
        isingSCALocalProb β J h (q y) (isingFlipSite σ x) y true| ≤
      Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2) := by
  have hne {y : V} (hyx : y ≠ x) :
      |isingSCALocalProb β J h (q y) σ y true -
        isingSCALocalProb β J h (q y) (isingFlipSite σ x) y true| ≤
      Real.tanh (β * |J x y| / 2) := by
    rw [isingSCALocalProb_true_eq_tanh, isingSCALocalProb_true_eq_tanh,
      isingCavityField_eq_sum_erase_add J h σ x y, isingCavityField_isingFlipSite_of_ne J h σ x y,
      isingFlipSite_ne σ hyx]
    set a := (β / 2) * ((∑ v ∈ Finset.univ.erase x, J y v * isingSpin (σ v) + h y) +
      q y * isingSpin (σ y))
    set b := (β / 2) * (J y x * isingSpin (σ x))
    have harg1 : (β / 2) * (((∑ v ∈ Finset.univ.erase x, J y v * isingSpin (σ v) + h y) +
        J y x * isingSpin (σ x)) + q y * isingSpin (σ y)) = a + b := by dsimp [a, b]; ring
    have harg2 : (β / 2) * (((∑ v ∈ Finset.univ.erase x, J y v * isingSpin (σ v) + h y) -
        J y x * isingSpin (σ x)) + q y * isingSpin (σ y)) = a - b := by dsimp [a, b]; ring
    have hbabs : |b| = β * |J x y| / 2 := by
      dsimp [b]
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hβ zero_le_two), abs_isingSpin, mul_one,
        hJ.apply x y]
      ring
    rw [harg1, harg2, ← sub_div, add_sub_add_left_eq_sub, abs_div,
      abs_of_pos (zero_lt_two (α := ℝ)), ← hbabs]
    linarith [abs_tanh_add_sub_tanh_sub_le a b]
  have hsame :
      |isingSCALocalProb β J h (q x) σ x true -
        isingSCALocalProb β J h (q x) (isingFlipSite σ x) x true| ≤
      Real.tanh (β * q x / 2) + Real.tanh (β * |J x x| / 2) := by
    rw [isingSCALocalProb_true_eq_tanh, isingSCALocalProb_true_eq_tanh,
      isingCavityField_eq_sum_erase_add J h σ x x, isingCavityField_isingFlipSite_of_ne J h σ x x,
      isingFlipSite_same, isingSpin_not]
    set a := (β / 2) * (∑ v ∈ Finset.univ.erase x, J x v * isingSpin (σ v) + h x)
    set b := (β / 2) * ((J x x + q x) * isingSpin (σ x))
    have harg1 : (β / 2) * (((∑ v ∈ Finset.univ.erase x, J x v * isingSpin (σ v) + h x) +
        J x x * isingSpin (σ x)) + q x * isingSpin (σ x)) = a + b := by dsimp [a, b]; ring
    have harg2 : (β / 2) * (((∑ v ∈ Finset.univ.erase x, J x v * isingSpin (σ v) + h x) -
        J x x * isingSpin (σ x)) + q x * -isingSpin (σ x)) = a - b := by dsimp [a, b]; ring
    have hb_le : |b| ≤ β * q x / 2 + β * |J x x| / 2 := by
      dsimp [b]
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hβ zero_le_two), abs_isingSpin, mul_one]
      have htri : |J x x + q x| ≤ |J x x| + q x := by
        simpa [abs_of_nonneg (hq x)] using abs_add_le (J x x) (q x)
      nlinarith
    rw [harg1, harg2, ← sub_div, add_sub_add_left_eq_sub, abs_div,
      abs_of_pos (zero_lt_two (α := ℝ))]
    calc |Real.tanh (a + b) - Real.tanh (a - b)| / 2
        ≤ (2 * Real.tanh |b|) / 2 := div_le_div_of_nonneg_right
          (abs_tanh_add_sub_tanh_sub_le a b) zero_le_two
      _ = Real.tanh |b| := by ring
      _ ≤ Real.tanh (β * q x / 2 + β * |J x x| / 2) := tanh_mono hb_le
      _ ≤ Real.tanh (β * q x / 2) + Real.tanh (β * |J x x| / 2) :=
          tanh_add_le_tanh_add_tanh
            (div_nonneg (mul_nonneg hβ (hq x)) zero_le_two)
            (div_nonneg (mul_nonneg hβ (abs_nonneg _)) zero_le_two)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), ← add_assoc]
  exact add_le_add hsame (Finset.sum_le_sum fun y hy ↦ hne (Finset.ne_of_mem_erase hy))

/-- Adjacent-site local success-probability contraction for `isingEpsSCAMatrix β ε J h`
(including diagonal self-couplings $J_{x, x}$). -/
theorem sum_abs_isingEpsSCALocalProb_sub_isingFlipSite_le {V : Type*} [Fintype V] [DecidableEq V]
    {β ε : ℝ} {J : Matrix V V ℝ} (h : V → ℝ) (hβ : 0 ≤ β) (hε : ε ∈ Set.Ioc 0 1)
    (hJ : J.IsSymm) (σ : V → Bool) (x : V) :
    ∑ y : V, |isingEpsSCALocalProb β ε J h σ y true -
        isingEpsSCALocalProb β ε J h (isingFlipSite σ x) y true| ≤
      (1 - ε) + ε * ∑ y : V, Real.tanh (β * |J x y| / 2) := by
  have hsca := sum_abs_isingSCALocalProb_sub_isingFlipSite_le h 0 hβ (fun _ ↦ le_rfl) hJ σ x
  simp only [Pi.zero_apply, mul_zero, zero_div, Real.tanh_zero, zero_add] at hsca
  have hterm (y : V) :
      |isingEpsSCALocalProb β ε J h σ y true -
        isingEpsSCALocalProb β ε J h (isingFlipSite σ x) y true| ≤
      (if y = x then 1 - ε else 0) +
        ε * |isingSCALocalProb β J h 0 σ y true -
          isingSCALocalProb β J h 0 (isingFlipSite σ x) y true| := by
    rw [isingEpsSCALocalProb_def, isingEpsSCALocalProb_def]
    by_cases hyx : y = x
    · subst hyx
      rw [isingFlipSite_same]
      cases hσy : σ y
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, Bool.not_false, mul_one]
        have hid : ε * isingSCALocalProb β J h 0 σ y true -
            (1 - ε + ε * isingSCALocalProb β J h 0 (isingFlipSite σ y) y true) =
            -(1 - ε) + ε * (isingSCALocalProb β J h 0 σ y true -
              isingSCALocalProb β J h 0 (isingFlipSite σ y) y true) := by ring
        rw [hid]
        calc |_ + _|
            ≤ |-(1 - ε)| + |ε * (isingSCALocalProb β J h 0 σ y true -
                isingSCALocalProb β J h 0 (isingFlipSite σ y) y true)| := abs_add_le _ _
          _ = (1 - ε) + ε * |isingSCALocalProb β J h 0 σ y true -
                isingSCALocalProb β J h 0 (isingFlipSite σ y) y true| := by
              rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr hε.2), abs_mul, abs_of_pos hε.1]
      · simp only [↓reduceIte, mul_one, Bool.not_true, Bool.false_eq_true, mul_zero, zero_add]
        have hid : (1 - ε + ε * isingSCALocalProb β J h 0 σ y true) -
            ε * isingSCALocalProb β J h 0 (isingFlipSite σ y) y true =
            (1 - ε) + ε * (isingSCALocalProb β J h 0 σ y true -
              isingSCALocalProb β J h 0 (isingFlipSite σ y) y true) := by ring
        rw [hid]
        calc |_ + _|
            ≤ |1 - ε| + |ε * (isingSCALocalProb β J h 0 σ y true -
                isingSCALocalProb β J h 0 (isingFlipSite σ y) y true)| := abs_add_le _ _
          _ = (1 - ε) + ε * |isingSCALocalProb β J h 0 σ y true -
                isingSCALocalProb β J h 0 (isingFlipSite σ y) y true| := by
              rw [abs_of_nonneg (sub_nonneg.mpr hε.2), abs_mul, abs_of_pos hε.1]
    · rw [isingFlipSite_ne σ hyx, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hyx, zero_add]
      have hdiff_id :
          ((1 - ε) * (if σ y = true then (1 : ℝ) else 0) +
              ε * isingSCALocalProb β J h 0 σ y true) -
            ((1 - ε) * (if σ y = true then (1 : ℝ) else 0) +
              ε * isingSCALocalProb β J h 0 (isingFlipSite σ x) y true) =
          ε * (isingSCALocalProb β J h 0 σ y true -
              isingSCALocalProb β J h 0 (isingFlipSite σ x) y true) := by ring
      rw [hdiff_id, abs_mul, abs_of_pos hε.1]
  calc ∑ y : V, |isingEpsSCALocalProb β ε J h σ y true -
        isingEpsSCALocalProb β ε J h (isingFlipSite σ x) y true|
      ≤ ∑ y : V, ((if y = x then 1 - ε else 0) +
          ε * |isingSCALocalProb β J h 0 σ y true -
            isingSCALocalProb β J h 0 (isingFlipSite σ x) y true|) :=
        Finset.sum_le_sum fun y _ ↦ hterm y
    _ = (1 - ε) + ε * ∑ y : V, |isingSCALocalProb β J h 0 σ y true -
          isingSCALocalProb β J h 0 (isingFlipSite σ x) y true| := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (1 - ε) + ε * ∑ y : V, Real.tanh (β * |J x y| / 2) := by
        gcongr
        exact hε.1.le

end OneStepContraction

/-! ### 4. Path-coupling iteration and total-variation decay -/

section PathCouplingIteration

private def IsHammingLip1 {V : Type*} [Fintype V] (f : (V → Bool) → ℝ) : Prop :=
  ∀ σ τ : V → Bool, |f σ - f τ| ≤ (hammingDist σ τ : ℝ)

private lemma isHammingLip1_indicator {V : Type*} [Fintype V] (A : Finset (V → Bool)) :
    IsHammingLip1 (fun ω : V → Bool ↦ if ω ∈ A then (1 : ℝ) else 0) := by
  intro σ τ
  by_cases hst : σ = τ
  · subst hst; simp
  · have h1 : |(if σ ∈ A then (1 : ℝ) else 0) - (if τ ∈ A then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have h2 : 1 ≤ hammingDist σ τ :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hst (eq_of_hammingDist_eq_zero h0)
    exact h1.trans (Nat.one_le_cast.mpr h2)

private lemma abs_mulVec_sub_le_of_isHammingLip1
    {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix (V → Bool) (V → Bool) ℝ}
    (p : (V → Bool) → V → ℝ)
    (hp : ∀ σ y, p σ y ∈ Set.Icc 0 1)
    (hP : ∀ σ τ, P σ τ = ∏ y : V, (if τ y then p σ y else 1 - p σ y))
    {r : ℝ} (hadj : ∀ σ x, ∑ y : V, |p σ y - p (isingFlipSite σ x) y| ≤ r)
    {f : (V → Bool) → ℝ} (hf : IsHammingLip1 f) (σ τ : V → Bool) :
    |(P *ᵥ f) σ - (P *ᵥ f) τ| ≤ r * (hammingDist σ τ : ℝ) := by
  have hadj_step (ω : V → Bool) (x : V) :
      |(P *ᵥ f) ω - (P *ᵥ f) (isingFlipSite ω x)| ≤ r := by
    let K := prodBernoulliCoupling (p ω) (p (isingFlipSite ω x))
    have hm1 (σ' : V → Bool) : ∑ τ', K (σ', τ') = P ω σ' := by
      rw [sum_snd_prodBernoulliCoupling, hP]
    have hm2 (τ' : V → Bool) : ∑ σ', K (σ', τ') = P (isingFlipSite ω x) τ' := by
      rw [sum_fst_prodBernoulliCoupling, hP]
    have hdiff : (P *ᵥ f) ω - (P *ᵥ f) (isingFlipSite ω x) =
        ∑ pair : (V → Bool) × (V → Bool), K pair * (f pair.1 - f pair.2) := by
      simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Fintype.sum_prod_type]
      congr 1
      · refine Finset.sum_congr rfl fun σ' _ ↦ ?_
        rw [← Finset.sum_mul, hm1 σ', mul_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ' _ ↦ ?_
        rw [← Finset.sum_mul, hm2 τ', mul_comm]
    rw [hdiff]
    calc |∑ pair : (V → Bool) × (V → Bool), K pair * (f pair.1 - f pair.2)|
        ≤ ∑ pair : (V → Bool) × (V → Bool), |K pair * (f pair.1 - f pair.2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ pair : (V → Bool) × (V → Bool), K pair * (hammingDist pair.1 pair.2 : ℝ) := by
          refine Finset.sum_le_sum fun pair _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (prodBernoulliCoupling_nonneg (hp ω) (hp _) pair)]
          exact mul_le_mul_of_nonneg_left (hf pair.1 pair.2)
            (prodBernoulliCoupling_nonneg (hp ω) (hp _) pair)
      _ = ∑ y : V, |p ω y - p (isingFlipSite ω x) y| :=
          sum_prodBernoulliCoupling_mul_hammingDist _ _
      _ ≤ r := hadj ω x
  have hfold : ∀ (l : List V) (ω : V → Bool),
      |(P *ᵥ f) ω - (P *ᵥ f) (l.foldl isingFlipSite ω)| ≤ r * (l.length : ℝ) := by
    intro l
    induction l with
    | nil => intro ω; simp
    | cons x xs ih =>
      intro ω
      rw [List.foldl_cons, List.length_cons, Nat.cast_succ]
      calc |(P *ᵥ f) ω - (P *ᵥ f) (xs.foldl isingFlipSite (isingFlipSite ω x))|
          ≤ |(P *ᵥ f) ω - (P *ᵥ f) (isingFlipSite ω x)| +
            |(P *ᵥ f) (isingFlipSite ω x) -
              (P *ᵥ f) (xs.foldl isingFlipSite (isingFlipSite ω x))| :=
            abs_sub_le _ _ _
        _ ≤ r + r * (xs.length : ℝ) := add_le_add (hadj_step ω x) (ih (isingFlipSite ω x))
        _ = r * ((xs.length : ℝ) + 1) := by ring
  obtain ⟨path, hpath⟩ := exists_isingFlipSite_path σ τ
  have hlen : (List.ofFn path).length = hammingDist σ τ := List.length_ofFn
  simpa [hpath, hlen] using hfold (List.ofFn path) σ

private lemma abs_pow_mulVec_sub_le_of_isHammingLip1
    {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix (V → Bool) (V → Bool) ℝ}
    (hP_stoch : IsStochasticMatrix P)
    (p : (V → Bool) → V → ℝ)
    (hp : ∀ σ y, p σ y ∈ Set.Icc 0 1)
    (hP : ∀ σ τ, P σ τ = ∏ y : V, (if τ y then p σ y else 1 - p σ y))
    {r : ℝ} (hr : 0 ≤ r)
    (hadj : ∀ σ x, ∑ y : V, |p σ y - p (isingFlipSite σ x) y| ≤ r) :
    ∀ (t : ℕ) {f : (V → Bool) → ℝ}, IsHammingLip1 f →
      ∀ σ τ : V → Bool, |((P ^ t) *ᵥ f) σ - ((P ^ t) *ᵥ f) τ| ≤ r ^ t * (hammingDist σ τ : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro f hf σ τ
    simpa using hf σ τ
  | succ t ih =>
    intro f hf σ τ
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · have hconst (ω₁ ω₂ : V → Bool) : (P *ᵥ f) ω₁ = (P *ᵥ f) ω₂ := by
        have h0 := abs_mulVec_sub_le_of_isHammingLip1 p hp hP hadj hf ω₁ ω₂
        simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
        exact h0
      have hpow_const (k : ℕ) : ∀ ω₁ ω₂ : V → Bool,
          ((P ^ k) *ᵥ (P *ᵥ f)) ω₁ = ((P ^ k) *ᵥ (P *ᵥ f)) ω₂ := by
        induction k with
        | zero => intro ω₁ ω₂; simpa using hconst ω₁ ω₂
        | succ k ihk =>
          intro ω₁ ω₂
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          have h1 : (P *ᵥ ((P ^ k) *ᵥ (P *ᵥ f))) ω₁ = ((P ^ k) *ᵥ (P *ᵥ f)) ω₁ := by
            change ∑ x, P ω₁ x * ((P ^ k) *ᵥ (P *ᵥ f)) x = _
            simp_rw [fun x ↦ ihk x ω₁, ← Finset.sum_mul, hP_stoch.2 ω₁, one_mul]
          have h2 : (P *ᵥ ((P ^ k) *ᵥ (P *ᵥ f))) ω₂ = ((P ^ k) *ᵥ (P *ᵥ f)) ω₂ := by
            change ∑ x, P ω₂ x * ((P ^ k) *ᵥ (P *ᵥ f)) x = _
            simp_rw [fun x ↦ ihk x ω₂, ← Finset.sum_mul, hP_stoch.2 ω₂, one_mul]
          rw [h1, h2, ihk ω₁ ω₂]
      rw [hpow_const t σ τ, sub_self, abs_zero, zero_pow (Nat.succ_ne_zero t), zero_mul]
    · let g : (V → Bool) → ℝ := fun ω ↦ r⁻¹ * (P *ᵥ f) ω
      have hg : IsHammingLip1 g := by
        intro ω₁ ω₂
        dsimp only [g]
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hrpos)]
        calc r⁻¹ * |(P *ᵥ f) ω₁ - (P *ᵥ f) ω₂|
            ≤ r⁻¹ * (r * (hammingDist ω₁ ω₂ : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (abs_mulVec_sub_le_of_isHammingLip1 p hp hP hadj hf ω₁ ω₂)
                (inv_nonneg.mpr hrpos.le)
          _ = (hammingDist ω₁ ω₂ : ℝ) := inv_mul_cancel_left₀ hrpos.ne' _
      have hmul : (P ^ t) *ᵥ (P *ᵥ f) = fun ω ↦ r * ((P ^ t) *ᵥ g) ω := by
        ext ω
        dsimp only [g, mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hrpos.ne'
        linear_combination -(((P ^ t) ω x * ∑ x_1, P x x_1 * f x_1) * hrr)
      rw [hmul, ← mul_sub, abs_mul, abs_of_pos hrpos, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih hg σ τ) hrpos.le

private lemma tvDistVec_vecMul_pow_le_of_prodBernoulli
    {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix (V → Bool) (V → Bool) ℝ}
    (hP_stoch : IsStochasticMatrix P)
    (p : (V → Bool) → V → ℝ)
    (hp : ∀ σ y, p σ y ∈ Set.Icc 0 1)
    (hP : ∀ σ τ, P σ τ = ∏ y : V, (if τ y then p σ y else 1 - p σ y))
    {r : ℝ} (hr : 0 ≤ r)
    (hadj : ∀ σ x, ∑ y : V, |p σ y - p (isingFlipSite σ x) y| ≤ r)
    {μ ν : (V → Bool) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) (t : ℕ) :
    tvDistVec (μ ᵥ* P ^ t) (ν ᵥ* P ^ t) ≤ r ^ t * (Fintype.card V : ℝ) := by
  have hPt : IsStochasticMatrix (P ^ t) := hP_stoch.pow t
  have hsum_eq : ∑ ω : V → Bool, (μ ᵥ* P ^ t) ω = ∑ ω : V → Bool, (ν ᵥ* P ^ t) ω := by
    rw [(hPt.vecMul_isProbDist hμ).sum_eq_one, (hPt.vecMul_isProbDist hν).sum_eq_one]
  rw [tvDistVec_eq_sup' hsum_eq]
  refine Finset.sup'_le _ _ fun A _ ↦ ?_
  let fA : (V → Bool) → ℝ := fun ω ↦ if ω ∈ A then 1 else 0
  have hev (ρ : (V → Bool) → ℝ) :
      ∑ ω ∈ A, (ρ ᵥ* P ^ t) ω = ∑ σ : V → Bool, ρ σ * ((P ^ t) *ᵥ fA) σ := by
    have h1 : ∑ ω ∈ A, (ρ ᵥ* P ^ t) ω = ∑ ω : V → Bool, (ρ ᵥ* P ^ t) ω * fA ω := by
      simp only [fA, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [h1]
    simp only [vecMul, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [Finset.sum_sub_distrib, hev μ, hev ν]
  have hpair :
      ∑ σ : V → Bool, μ σ * ((P ^ t) *ᵥ fA) σ - ∑ τ : V → Bool, ν τ * ((P ^ t) *ᵥ fA) τ =
      ∑ σ : V → Bool, ∑ τ : V → Bool,
        μ σ * ν τ * (((P ^ t) *ᵥ fA) σ - ((P ^ t) *ᵥ fA) τ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hν.sum_eq_one, mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  rw [hpair]
  calc |∑ σ : V → Bool, ∑ τ : V → Bool,
        μ σ * ν τ * (((P ^ t) *ᵥ fA) σ - ((P ^ t) *ᵥ fA) τ)|
      ≤ ∑ σ : V → Bool, |∑ τ : V → Bool,
          μ σ * ν τ * (((P ^ t) *ᵥ fA) σ - ((P ^ t) *ᵥ fA) τ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : V → Bool, ∑ τ : V → Bool,
          |μ σ * ν τ * (((P ^ t) *ᵥ fA) σ - ((P ^ t) *ᵥ fA) τ)| :=
        Finset.sum_le_sum fun σ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : V → Bool, ∑ τ : V → Bool, μ σ * ν τ * (r ^ t * (Fintype.card V : ℝ)) := by
        refine Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hμ.nonneg σ) (hν.nonneg τ))]
        have hlip := abs_pow_mulVec_sub_le_of_isHammingLip1 hP_stoch p hp hP hr hadj t
          (isHammingLip1_indicator A) σ τ
        have hcard : (hammingDist σ τ : ℝ) ≤ (Fintype.card V : ℝ) :=
          Nat.cast_le.mpr (Finset.card_filter_le _ _)
        exact mul_le_mul_of_nonneg_left
          (hlip.trans (mul_le_mul_of_nonneg_left hcard (pow_nonneg hr t)))
          (mul_nonneg (hμ.nonneg σ) (hν.nonneg τ))
    _ = r ^ t * (Fintype.card V : ℝ) := by
        simp_rw [mul_assoc (μ _), ← Finset.mul_sum, ← Finset.sum_mul, hν.sum_eq_one,
          one_mul, hμ.sum_eq_one]
        rw [one_mul]

/-- Quantitative $t$-step total-variation decay for `isingSCAMatrix β J h q` under the
Dobrushin path-coupling contraction rate. -/
theorem tvDistVec_vecMul_pow_isingSCAMatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {β : ℝ} {J : Matrix V V ℝ} (h q : V → ℝ) (hβ : 0 ≤ β) (hq : ∀ x, 0 ≤ q x)
    (hJ : J.IsSymm) {μ ν : (V → Bool) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) (t : ℕ) :
    tvDistVec (μ ᵥ* isingSCAMatrix β J h q ^ t) (ν ᵥ* isingSCAMatrix β J h q ^ t) ≤
      (Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2))) ^ t *
        (Fintype.card V : ℝ) := by
  let f := fun x : V ↦ Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2)
  have hr : 0 ≤ Finset.univ.sup' Finset.univ_nonempty f := by
    let x₀ := Classical.arbitrary V
    have hx₀ : 0 ≤ f x₀ :=
      add_nonneg (tanh_nonneg_of_nonneg (div_nonneg (mul_nonneg hβ (hq x₀)) zero_le_two))
        (Finset.sum_nonneg fun y _ ↦
          tanh_nonneg_of_nonneg (div_nonneg (mul_nonneg hβ (abs_nonneg _)) zero_le_two))
    exact hx₀.trans (Finset.le_sup' (f := f) (Finset.mem_univ x₀))
  refine tvDistVec_vecMul_pow_le_of_prodBernoulli
    (isStochasticMatrix_isingSCAMatrix β J h q)
    (fun σ y ↦ isingSCALocalProb β J h (q y) σ y true)
    (fun σ y ↦ ⟨isingSCALocalProb_nonneg β J h (q y) σ y true,
      isingSCALocalProb_le_one β J h (q y) σ y true⟩)
    (fun σ τ ↦ by
      rw [isingSCAMatrix_apply]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      have hsum := isingSCALocalProb_true_add_false β J h (q y) σ y
      cases hτ : τ y
      · simp only [Bool.false_eq_true, ite_false]; linarith
      · rfl)
    hr
    (fun σ x ↦ (sum_abs_isingSCALocalProb_sub_isingFlipSite_le h q hβ hq hJ σ x).trans
      (Finset.le_sup' (f := f) (Finset.mem_univ x)))
    hμ hν t

/-- Quantitative $t$-step total-variation decay for `isingEpsSCAMatrix β ε J h` under the
Dobrushin path-coupling contraction rate. -/
theorem tvDistVec_vecMul_pow_isingEpsSCAMatrix_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {β ε : ℝ} {J : Matrix V V ℝ} (h : V → ℝ) (hβ : 0 ≤ β)
    (hε : ε ∈ Set.Ioc 0 1) (hJ : J.IsSymm)
    {μ ν : (V → Bool) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) (t : ℕ) :
    tvDistVec (μ ᵥ* isingEpsSCAMatrix β ε J h ^ t) (ν ᵥ* isingEpsSCAMatrix β ε J h ^ t) ≤
      ((1 - ε) + ε * Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ ∑ y : V, Real.tanh (β * |J x y| / 2))) ^ t *
        (Fintype.card V : ℝ) := by
  let f := fun x : V ↦ ∑ y : V, Real.tanh (β * |J x y| / 2)
  have hr : 0 ≤ (1 - ε) + ε * Finset.univ.sup' Finset.univ_nonempty f := by
    let x₀ := Classical.arbitrary V
    have hx₀ : 0 ≤ f x₀ := Finset.sum_nonneg fun y _ ↦
      tanh_nonneg_of_nonneg (div_nonneg (mul_nonneg hβ (abs_nonneg _)) zero_le_two)
    exact add_nonneg (sub_nonneg.mpr hε.2)
      (mul_nonneg hε.1.le (hx₀.trans (Finset.le_sup' (f := f) (Finset.mem_univ x₀))))
  refine tvDistVec_vecMul_pow_le_of_prodBernoulli
    (isStochasticMatrix_isingEpsSCAMatrix β J h ⟨hε.1.le, hε.2⟩)
    (fun σ y ↦ isingEpsSCALocalProb β ε J h σ y true)
    (fun σ y ↦ ⟨isingEpsSCALocalProb_nonneg β J h σ y true ⟨hε.1.le, hε.2⟩, by
      have hsum := isingEpsSCALocalProb_true_add_false β ε J h σ y
      linarith [isingEpsSCALocalProb_nonneg β J h σ y false ⟨hε.1.le, hε.2⟩]⟩)
    (fun σ τ ↦ by
      rw [isingEpsSCAMatrix_eq_prod_local]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      have hsum := isingEpsSCALocalProb_true_add_false β ε J h σ y
      cases hτ : τ y
      · simp only [Bool.false_eq_true, ite_false]; linarith
      · rfl)
    hr
    (fun σ x ↦ (sum_abs_isingEpsSCALocalProb_sub_isingFlipSite_le h hβ hε hJ σ x).trans
      (by
        gcongr
        · exact hε.1.le
        · exact Finset.le_sup' (f := f) (Finset.mem_univ x)))
    hμ hν t

end PathCouplingIteration

/-! ### 5. Mixing time upper bounds (Theorems 2.1 and 2.2) -/

section MixingTimeTheorems

private lemma mixingTime_le_of_tvDistVec_vecMul_pow_le
    {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    {C r δ : ℝ} (hC : 1 ≤ C) (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ)
    (hbound : ∀ (ν : S → ℝ) (t : ℕ), IsProbDist ν →
      tvDistVec (ν ᵥ* P ^ t) π ≤ r ^ t * C) :
    P.mixingTime π δ ≤ Nat.ceil ((Real.log C - Real.log δ) / Real.log (1 / r)) := by
  let t := Nat.ceil ((Real.log C - Real.log δ) / Real.log (1 / r))
  have hlogr_pos : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr0 hr1)
  have ht_ge : (Real.log C - Real.log δ) / Real.log (1 / r) ≤ (t : ℝ) := Nat.le_ceil _
  have hmul : Real.log C - Real.log δ ≤ (t : ℝ) * Real.log (1 / r) :=
    (div_le_iff₀ hlogr_pos).mp ht_ge
  have hlog_eq : Real.log (r ^ t * C) = Real.log C + (t : ℝ) * Real.log r := by
    rw [Real.log_mul (pow_ne_zero t hr0.ne') (by linarith), Real.log_pow, add_comm]
  have hlog_le : Real.log (r ^ t * C) ≤ Real.log δ := by
    rw [hlog_eq, one_div, Real.log_inv] at *
    linarith
  have hrtC_le : r ^ t * C ≤ δ := by
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (mul_pos (pow_pos hr0 t) (by linarith)), Real.exp_log hδ0] at hexp
  refine mixingTime_le_of_le (maxTvDist_le_of_forall hδ0.le fun ν hν ↦ ?_)
  exact (hbound ν t hν).trans hrtC_le

/-- **Theorem 2.1**: In the Dobrushin high-temperature regime
$0 < r_{\mathrm{SCA}} < 1$, the total-variation mixing time of the pinned SCA Markov chain
$P^{\mathrm{SCA}}_{\beta, \boldsymbol{q}}$ with respect to
$\pi^{\mathrm{SCA}}_{\beta, \boldsymbol{q}}$ is bounded above by
$\lceil (\log |V| - \log \delta) / \log(1 / r_{\mathrm{SCA}}) \rceil$. -/
theorem mixingTime_isingSCAMatrix_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {β : ℝ} {J : Matrix V V ℝ} (h q : V → ℝ) (hβ : 0 ≤ β) (hq : ∀ x, 0 ≤ q x)
    (hJ : J.IsSymm)
    (hr0 : 0 < Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2)))
    (hr1 : Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2)) < 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    (isingSCAMatrix β J h q).mixingTime (isingSCAGibbsVec β J h q) δ ≤
      Nat.ceil ((Real.log (Fintype.card V : ℝ) - Real.log δ) /
        Real.log (1 / Finset.univ.sup' Finset.univ_nonempty
          (fun x ↦ Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2)))) := by
  have hπ_prob := isProbDist_isingSCAGibbsVec β J h q
  have hπ_stat := isStationaryMeasure_isingSCAMatrix β h q hJ
  refine mixingTime_le_of_tvDistVec_vecMul_pow_le
    (Nat.one_le_cast.mpr Fintype.card_pos) hr0 hr1 hδ0 fun ν t hν ↦ ?_
  have hst := hπ_stat.pow t
  rw [← hst]
  exact tvDistVec_vecMul_pow_isingSCAMatrix_le h q hβ hq hJ hν hπ_prob t

/-- Boundary case $r_{\mathrm{SCA}} = 0$ of Theorem 2.1: when the Dobrushin contraction rate
vanishes, the pinned SCA chain reaches stationarity in a single step. -/
theorem mixingTime_isingSCAMatrix_le_one_of_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {β : ℝ} {J : Matrix V V ℝ} (h q : V → ℝ) (hβ : 0 ≤ β) (hq : ∀ x, 0 ≤ q x)
    (hJ : J.IsSymm)
    (hr : Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ Real.tanh (β * q x / 2) + ∑ y : V, Real.tanh (β * |J x y| / 2)) = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (isingSCAMatrix β J h q).mixingTime (isingSCAGibbsVec β J h q) δ ≤ 1 := by
  have hπ_prob := isProbDist_isingSCAGibbsVec β J h q
  have hπ_stat := isStationaryMeasure_isingSCAMatrix β h q hJ
  refine mixingTime_le_of_le (maxTvDist_le_of_forall hδ fun ν hν ↦ ?_)
  have h1 := tvDistVec_vecMul_pow_isingSCAMatrix_le h q hβ hq hJ hν hπ_prob 1
  simp only [pow_one] at h1 ⊢
  rw [hπ_stat, hr, zero_mul] at h1
  exact h1.trans hδ

/-- **Theorem 2.2**: In the Dobrushin high-temperature regime
$0 < r_{\varepsilon} < 1$, the total-variation mixing time of the $\varepsilon$-SCA Markov chain
$P_{\beta, \varepsilon}$ with respect to its stationary distribution is bounded above by
$\lceil (\log |V| - \log \delta) / \log(1 / r_{\varepsilon}) \rceil$. -/
theorem mixingTime_isingEpsSCAMatrix_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {β ε : ℝ} {J : Matrix V V ℝ} (h : V → ℝ) (hβ : 0 ≤ β) (hε : ε ∈ Set.Ioc 0 1)
    (hJ : J.IsSymm)
    (hr0 : 0 < (1 - ε) + ε * Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ ∑ y : V, Real.tanh (β * |J x y| / 2)))
    (hr1 : (1 - ε) + ε * Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ ∑ y : V, Real.tanh (β * |J x y| / 2)) < 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    (isingEpsSCAMatrix β ε J h).mixingTime (isingEpsSCAStationaryVec β ε J h) δ ≤
      Nat.ceil ((Real.log (Fintype.card V : ℝ) - Real.log δ) /
        Real.log (1 / ((1 - ε) + ε * Finset.univ.sup' Finset.univ_nonempty
          (fun x ↦ ∑ y : V, Real.tanh (β * |J x y| / 2))))) := by
  have hπ_prob := isProbDist_isingEpsSCAStationaryVec β J h hε
  have hπ_stat := isStationaryMeasure_isingEpsSCAStationaryVec β J h hε
  refine mixingTime_le_of_tvDistVec_vecMul_pow_le
    (Nat.one_le_cast.mpr Fintype.card_pos) hr0 hr1 hδ0 fun ν t hν ↦ ?_
  have hst := hπ_stat.pow t
  rw [← hst]
  exact tvDistVec_vecMul_pow_isingEpsSCAMatrix_le h hβ hε hJ hν hπ_prob t

/-- Boundary case $r_{\varepsilon} = 0$ of Theorem 2.2: when $\varepsilon = 1$ and the Dobrushin
contraction rate vanishes, the $\varepsilon$-SCA chain reaches stationarity in a single step. -/
theorem mixingTime_isingEpsSCAMatrix_le_one_of_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {β ε : ℝ} {J : Matrix V V ℝ} (h : V → ℝ) (hβ : 0 ≤ β) (hε : ε ∈ Set.Ioc 0 1)
    (hJ : J.IsSymm)
    (hr : (1 - ε) + ε * Finset.univ.sup' Finset.univ_nonempty
      (fun x ↦ ∑ y : V, Real.tanh (β * |J x y| / 2)) = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (isingEpsSCAMatrix β ε J h).mixingTime (isingEpsSCAStationaryVec β ε J h) δ ≤ 1 := by
  have hπ_prob := isProbDist_isingEpsSCAStationaryVec β J h hε
  have hπ_stat := isStationaryMeasure_isingEpsSCAStationaryVec β J h hε
  refine mixingTime_le_of_le (maxTvDist_le_of_forall hδ fun ν hν ↦ ?_)
  have h1 := tvDistVec_vecMul_pow_isingEpsSCAMatrix_le h hβ hε hJ hν hπ_prob 1
  simp only [pow_one] at h1 ⊢
  rw [hπ_stat, hr, zero_mul] at h1
  exact h1.trans hδ

end MixingTimeTheorems

end Papers.arxiv_2211_06809
