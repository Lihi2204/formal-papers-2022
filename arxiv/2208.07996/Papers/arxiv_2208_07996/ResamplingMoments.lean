module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.Assumptions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Conditional Bootstrap Resampling Moments and Variance Identities

This module formalizes conditional bootstrap expectation identities and moment bounds for centered
resampled averages $\tilde{\mathbf{x}} - \bar{\mathbf{x}}$, quadratic forms, trilinear third-order
forms, fourth- and third-order Euclidean norm moments, nonpositivity of the expected shifting
quantity $\bar{c}$ for convex functions, and conditional $K$-resample bootstrap variance bounds
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.sum_sub_sampleAvg_coord_eq_zero`,
  `Papers.arxiv_2208_07996.bootstrapMean_sub_sampleAvg_eq`,
  `Papers.arxiv_2208_07996.bootstrapSingleExpect_sub_sampleAvg_coord`,
  `Papers.arxiv_2208_07996.bootstrapSingleExpect_inner_sub_sampleAvg`:
  centering decompositions and vanishing first conditional bootstrap moments of
  $\tilde{\mathbf{x}} - \bar{\mathbf{x}}$.
- `Papers.arxiv_2208_07996.expectedShiftC_nonpos`:
  nonpositivity $\bar{c} \le 0$ of the conditional expected bootstrap shift for convex functions.
- `Papers.arxiv_2208_07996.bootstrapSingleExpect_sub_sampleAvg_mul`,
  `Papers.arxiv_2208_07996.bootstrapSingleExpect_quadForm`:
  exact conditional bootstrap expectation of centered coordinate products and quadratic forms
  $\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|_A^2$.
- `Papers.arxiv_2208_07996.bootstrapSingleExpect_sub_sampleAvg_mul_three`,
  `Papers.arxiv_2208_07996.bootstrapSingleExpect_thirdForm`:
  exact conditional bootstrap expectation of centered triple products and trilinear forms
  $T[\tilde{\mathbf{x}} - \bar{\mathbf{x}}, \tilde{\mathbf{x}} - \bar{\mathbf{x}},
  \tilde{\mathbf{x}} - \bar{\mathbf{x}}]$.
- `Papers.arxiv_2208_07996.bootstrapSingleExpect_norm_sub_sq`,
  `Papers.arxiv_2208_07996.bootstrapSingleExpect_norm_sub_pow_four_le`,
  `Papers.arxiv_2208_07996.bootstrapSingleExpect_norm_sub_pow_three_le_prod`,
  `Papers.arxiv_2208_07996.bootstrapSingleExpect_norm_sub_pow_three_le`:
  centered second-moment identity and fourth- and third-order Euclidean norm bootstrap bounds.
- `Papers.arxiv_2208_07996.bootstrapMultiExpect_mean_sub_expect_sq_eq`,
  `Papers.arxiv_2208_07996.bootstrapSingleExpect_sub_expect_sq_le`,
  `Papers.arxiv_2208_07996.bootstrapMultiExpect_shiftDelta_sq_le`:
  conditional $K$-resample variance identity and second-moment optimality bound.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{sec:general}` (§2.2), `\label{sssec:cbar_Fdiff_shift}` (§6.2.3):
  `expectedShiftC_nonpos`.
- `\label{lm:quadratic_form}` (§6.3, Lemma 2): `bootstrapSingleExpect_sub_sampleAvg_mul`,
  `bootstrapSingleExpect_quadForm`.
- `\label{lm:3rd_form}` (§6.3, Lemma 3): `bootstrapSingleExpect_sub_sampleAvg_mul_three`,
  `bootstrapSingleExpect_thirdForm`.
- `\label{lm:3rd_order_term}`,
  `\label{eqn:lm:3rd:pf:3}` (§6.3, Lemma 4): `bootstrapSingleExpect_norm_sub_sq`,
  `bootstrapSingleExpect_norm_sub_pow_four_le`,
  `bootstrapSingleExpect_norm_sub_pow_three_le_prod`,
  `bootstrapSingleExpect_norm_sub_pow_three_le`.
- `\label{sssec:delta_square}` (`\label{eqn:delta_est}`, §6.2.2) and `\label{eqn:alpha_1}`
  (§7.2.4): `bootstrapMultiExpect_mean_sub_expect_sq_eq`,
  `bootstrapSingleExpect_sub_expect_sq_le`, `bootstrapMultiExpect_shiftDelta_sq_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Centered First Moments and Nonpositivity of the Expected Shift -/

private lemma bootstrapSingleExpect_mul_eq_zero_of_sum_eq_zero {n m : ℕ} (hn : 1 ≤ n)
    (j₀ : Fin m) {g : Fin n → ℝ} (hg : ∑ i : Fin n, g i = 0) (H : (Fin m → Fin n) → ℝ)
    (hH : ∀ (k : Fin m → Fin n) (i : Fin n), H (Function.update k j₀ i) = H k) :
    bootstrapSingleExpect (fun k : Fin m → Fin n ↦ g (k j₀) * H k) = 0 := by
  classical
  rw [bootstrapSingleExpect_def]
  let i₀ : Fin n := ⟨0, hn⟩
  let Rest := {j : Fin m // j ≠ j₀} → Fin n
  let e : (Fin m → Fin n) ≃ Fin n × Rest := Equiv.piSplitAt j₀ (fun _ : Fin m ↦ Fin n)
  have hval : ∀ p : Fin n × Rest,
      g (e.symm p j₀) * H (e.symm p) = g p.1 * H (e.symm (i₀, p.2)) := fun p ↦ by
    have h1 : e.symm p j₀ = (e (e.symm p)).1 := rfl
    rw [h1, Equiv.apply_symm_apply]
    have hupd : e.symm p = Function.update (e.symm (i₀, p.2)) j₀ p.1 := by
      ext j
      by_cases hj : j = j₀
      · subst hj
        rw [Function.update_self]
        have h1' : e.symm p j = (e (e.symm p)).1 := rfl
        rw [h1', Equiv.apply_symm_apply]
      · rw [Function.update_of_ne hj]
        have h2a : e.symm p j = (e (e.symm p)).2 ⟨j, hj⟩ := rfl
        have h2b : e.symm (i₀, p.2) j = (e (e.symm (i₀, p.2))).2 ⟨j, hj⟩ := rfl
        rw [h2a, h2b, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hupd, hH]
  have hsum : (∑ k : Fin m → Fin n, g (k j₀) * H k) = 0 := by
    rw [← Equiv.sum_comp e.symm]
    simp_rw [hval]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hg, zero_mul]
  rw [hsum, mul_zero]

/-- Coordinatewise centering identity $\sum_{i=1}^n (x_i^a - \bar{x}^a) = 0$ for $n \ge 1$. -/
theorem sum_sub_sampleAvg_coord_eq_zero {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    (∑ i : Fin n, (x i a - sampleAvg x a)) = 0 := by
  have h := congr_arg (EuclideanSpace.proj a) (sum_sub_sampleAvg_eq_zero hn x)
  simpa [map_sum] using h

/-- Representation of the centered bootstrap mean as the average of centered sample vectors:
$\tilde{\mathbf{x}} - \bar{\mathbf{x}} =
\frac{1}{m} \sum_{j=1}^m (\mathbf{x}_{k_j} - \bar{\mathbf{x}})$. -/
theorem bootstrapMean_sub_sampleAvg_eq {d n m : ℕ} (hm : 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin m → Fin n) :
    bootstrapMean x k - sampleAvg x = (m : ℝ)⁻¹ • ∑ j : Fin m, (x (k j) - sampleAvg x) := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [bootstrapMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hm_ne,
    one_smul]

/-- Coordinatewise representation of the centered bootstrap mean. -/
theorem bootstrapMean_sub_sampleAvg_coord_eq {d n m : ℕ} (hm : 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin m → Fin n) (a : Fin d) :
    bootstrapMean x k a - sampleAvg x a =
      (m : ℝ)⁻¹ * ∑ j : Fin m, (x (k j) a - sampleAvg x a) := by
  have h := congr_arg (EuclideanSpace.proj a) (bootstrapMean_sub_sampleAvg_eq hm x k)
  simpa [map_sum] using h

/-- The conditional bootstrap expectation of each coordinate of
$\tilde{\mathbf{x}} - \bar{\mathbf{x}}$ vanishes. -/
theorem bootstrapSingleExpect_sub_sampleAvg_coord {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    bootstrapSingleExpect (fun k : Fin m → Fin n ↦ bootstrapMean x k a - sampleAvg x a) = 0 := by
  simp_rw [bootstrapMean_sub_sampleAvg_coord_eq hm x _ a]
  rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_sum]
  simp_rw [bootstrapSingleExpect_eval hn _ (fun i ↦ x i a - sampleAvg x a),
    sum_sub_sampleAvg_coord_eq_zero hn x a, mul_zero, Finset.sum_const_zero, mul_zero]

/-- The conditional bootstrap expectation of the inner product
$\langle \mathbf{v}, \tilde{\mathbf{x}} - \bar{\mathbf{x}} \rangle$ vanishes for any deterministic
vector $\mathbf{v} \in \mathbb{R}^d$. -/
theorem bootstrapSingleExpect_inner_sub_sampleAvg {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect (fun k : Fin m → Fin n ↦ ⟪v, bootstrapMean x k - sampleAvg x⟫_ℝ) =
      0 := by
  have hinner : ∀ k : Fin m → Fin n,
      ⟪v, bootstrapMean x k - sampleAvg x⟫_ℝ =
        ∑ a : Fin d, v a * (bootstrapMean x k a - sampleAvg x a) := fun k ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hinner]
  rw [bootstrapSingleExpect_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [bootstrapSingleExpect_const_mul,
    bootstrapSingleExpect_sub_sampleAvg_coord hn hm x a, mul_zero]

/-- Nonpositivity of the expected bootstrap shift
$\bar{c} = F(\bar{\mathbf{x}}) - \mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})] \le 0$ for
any convex function $F$ satisfying `IsConvexWithBoundedFourthDeriv`. -/
theorem expectedShiftC_nonpos {d n : ℕ} (hn : 1 ≤ n) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsConvexWithBoundedFourthDeriv F) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    expectedShiftC F x ≤ 0 := by
  have hconv : ConvexOn ℝ Set.univ F := ((isConvexWithBoundedFourthDeriv_iff F).mp hF).1
  rw [expectedShiftC_def, sub_nonpos]
  let N := Fintype.card (Fin n → Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin n → Fin n)), 0 ≤ (N : ℝ)⁻¹ :=
    fun _ _ ↦ by positivity
  have hw_sum : (∑ _k ∈ (Finset.univ : Finset (Fin n → Fin n)), (N : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
  have hjensen := hconv.map_sum_le hw_nonneg hw_sum
    (fun k _ ↦ Set.mem_univ (bootstrapMean x k))
  have hmean : (∑ k : Fin n → Fin n, (N : ℝ)⁻¹ • bootstrapMean x k) = sampleAvg x := by
    ext a
    have hcoord : (∑ k : Fin n → Fin n, (N : ℝ)⁻¹ • bootstrapMean x k) a =
        bootstrapSingleExpect (fun k : Fin n → Fin n ↦ bootstrapMean x k a) := by
      change (EuclideanSpace.proj a) (∑ k : Fin n → Fin n, (N : ℝ)⁻¹ • bootstrapMean x k) = _
      rw [map_sum]
      simp [bootstrapSingleExpect_def, N, Finset.mul_sum]
    rw [hcoord, bootstrapSingleExpect_bootstrapMean_eq_sampleAvg hn hn x a]
  rw [hmean] at hjensen
  simpa [bootstrapSingleExpect_def, N, Finset.mul_sum] using hjensen

/-! ### Section 2: Centered Quadratic Form Bootstrap Expectation -/

/-- Coordinatewise centered second-moment identity under bootstrap resampling. -/
theorem bootstrapSingleExpect_sub_sampleAvg_mul {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    bootstrapSingleExpect
        (fun k : Fin m → Fin n ↦
          (bootstrapMean x k a - sampleAvg x a) *
            (bootstrapMean x k b - sampleAvg x b)) =
      ((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b) := by
  classical
  have hexp : ∀ k : Fin m → Fin n,
      (bootstrapMean x k a - sampleAvg x a) * (bootstrapMean x k b - sampleAvg x b) =
        ((m : ℝ)⁻¹) ^ 2 * ∑ j₁ : Fin m, ∑ j₂ : Fin m,
          (x (k j₁) a - sampleAvg x a) * (x (k j₂) b - sampleAvg x b) := fun k ↦ by
    rw [bootstrapMean_sub_sampleAvg_coord_eq hm x k a,
      bootstrapMean_sub_sampleAvg_coord_eq hm x k b, sq]
    calc ((m : ℝ)⁻¹ * ∑ j₁ : Fin m, (x (k j₁) a - sampleAvg x a)) *
          ((m : ℝ)⁻¹ * ∑ j₂ : Fin m, (x (k j₂) b - sampleAvg x b))
        = ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) *
          ((∑ j₁ : Fin m, (x (k j₁) a - sampleAvg x a)) *
            ∑ j₂ : Fin m, (x (k j₂) b - sampleAvg x b)) := by ring
      _ = ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) * ∑ j₁ : Fin m, ∑ j₂ : Fin m,
          (x (k j₁) a - sampleAvg x a) * (x (k j₂) b - sampleAvg x b) := by
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum _ _ _
  have hterm : ∀ j₁ j₂ : Fin m,
      bootstrapSingleExpect
        (fun k : Fin m → Fin n ↦
          (x (k j₁) a - sampleAvg x a) * (x (k j₂) b - sampleAvg x b)) =
        if j₁ = j₂ then
          (n : ℝ)⁻¹ * ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)
        else 0 := by
    intro j₁ j₂
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte]
      exact bootstrapSingleExpect_eval hn j₁
        (fun i ↦ (x i a - sampleAvg x a) * (x i b - sampleAvg x b))
    · simp only [hj, ↓reduceIte]
      exact bootstrapSingleExpect_mul_eq_zero_of_sum_eq_zero hn j₁
        (sum_sub_sampleAvg_coord_eq_zero hn x a)
        (fun k ↦ x (k j₂) b - sampleAvg x b) fun k i ↦ by
        simp [Function.update_of_ne (Ne.symm hj)]
  simp_rw [hexp]
  rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_sum]
  simp_rw [bootstrapSingleExpect_sum, hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  calc ((m : ℝ)⁻¹) ^ 2 *
        ((m : ℝ) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)))
      = ((m : ℝ) * (m : ℝ)⁻¹) *
        (((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)) := by
        rw [mul_inv]; ring
    _ = ((n : ℝ) * (m : ℝ))⁻¹ *
        ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b) := by
      rw [mul_inv_cancel₀ hm_ne, one_mul]

private lemma sum_comm_two_one {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ i : γ, f a b i) = ∑ i : γ, ∑ a : α, ∑ b : β, f a b i := by
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b i ↦ f _ b i)]
  exact Finset.sum_comm

private lemma sum_comm_three_one {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ i : δ, f a b c i) =
      ∑ i : δ, ∑ a : α, ∑ b : β, ∑ c : γ, f a b c i := by
  simp_rw [sum_comm_two_one (fun b c i ↦ f _ b c i)]
  exact Finset.sum_comm

/-- Conditional bootstrap expectation identity for centered quadratic forms: for a sample of size
$n \ge 1$, a bootstrap resample of size $m \ge 1$, and any matrix $A \in \mathbb{R}^{d \times d}$,
$\mathbb{E}_{\tilde{\mathbf{x}}}[\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|_A^2] =
\frac{1}{nm} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_A^2$. -/
theorem bootstrapSingleExpect_quadForm {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    bootstrapSingleExpect
        (fun k : Fin m → Fin n ↦ quadForm A (bootstrapMean x k - sampleAvg x)) =
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, quadForm A (x i - sampleAvg x) := by
  have hpull : (fun k : Fin m → Fin n ↦ quadForm A (bootstrapMean x k - sampleAvg x)) =
      (fun k : Fin m → Fin n ↦ ∑ a : Fin d, ∑ b : Fin d,
        A a b * ((bootstrapMean x k a - sampleAvg x a) *
          (bootstrapMean x k b - sampleAvg x b))) := by
    ext k
    rw [quadForm_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [PiLp.sub_apply]
    ring
  have hrhs : ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, quadForm A (x i - sampleAvg x) =
      ∑ a : Fin d, ∑ b : Fin d, A a b *
        (((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)) := by
    simp_rw [quadForm_def]
    rw [← sum_comm_two_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.sub_apply]
    ring
  rw [hrhs, hpull, bootstrapSingleExpect_sum]
  simp_rw [bootstrapSingleExpect_sum, bootstrapSingleExpect_const_mul,
    bootstrapSingleExpect_sub_sampleAvg_mul hn hm x]

/-! ### Section 3: Centered Trilinear Third-Order Form Bootstrap Expectation -/

/-- Coordinatewise centered third-moment identity under bootstrap resampling. -/
theorem bootstrapSingleExpect_sub_sampleAvg_mul_three {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (a b c : Fin d) :
    bootstrapSingleExpect
        (fun k : Fin m → Fin n ↦
          (bootstrapMean x k a - sampleAvg x a) *
            (bootstrapMean x k b - sampleAvg x b) *
            (bootstrapMean x k c - sampleAvg x c)) =
      ((m : ℝ) ^ 2 * (n : ℝ))⁻¹ *
        ∑ i : Fin n,
          (x i a - sampleAvg x a) * (x i b - sampleAvg x b) * (x i c - sampleAvg x c) := by
  classical
  have hexp : ∀ k : Fin m → Fin n,
      (bootstrapMean x k a - sampleAvg x a) *
        (bootstrapMean x k b - sampleAvg x b) *
        (bootstrapMean x k c - sampleAvg x c) =
        ((m : ℝ)⁻¹) ^ 3 * ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m,
          (x (k j₁) a - sampleAvg x a) *
            (x (k j₂) b - sampleAvg x b) *
            (x (k j₃) c - sampleAvg x c) := fun k ↦ by
    rw [bootstrapMean_sub_sampleAvg_coord_eq hm x k a,
      bootstrapMean_sub_sampleAvg_coord_eq hm x k b,
      bootstrapMean_sub_sampleAvg_coord_eq hm x k c]
    calc ((m : ℝ)⁻¹ * ∑ j₁ : Fin m, (x (k j₁) a - sampleAvg x a)) *
          ((m : ℝ)⁻¹ * ∑ j₂ : Fin m, (x (k j₂) b - sampleAvg x b)) *
          ((m : ℝ)⁻¹ * ∑ j₃ : Fin m, (x (k j₃) c - sampleAvg x c))
        = ((m : ℝ)⁻¹) ^ 3 *
          ((∑ j₁ : Fin m, (x (k j₁) a - sampleAvg x a)) *
            (∑ j₂ : Fin m, (x (k j₂) b - sampleAvg x b)) *
            ∑ j₃ : Fin m, (x (k j₃) c - sampleAvg x c)) := by ring
      _ = ((m : ℝ)⁻¹) ^ 3 * ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ j₃ : Fin m,
          (x (k j₁) a - sampleAvg x a) *
            (x (k j₂) b - sampleAvg x b) *
            (x (k j₃) c - sampleAvg x c) := by
        congr 1
        rw [mul_assoc, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j₁ _
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j₂ _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j₃ _
        ring
  have hterm : ∀ j₁ j₂ j₃ : Fin m,
      bootstrapSingleExpect
        (fun k : Fin m → Fin n ↦
          (x (k j₁) a - sampleAvg x a) *
            (x (k j₂) b - sampleAvg x b) *
            (x (k j₃) c - sampleAvg x c)) =
        if j₂ = j₃ then
          if j₁ = j₂ then
            (n : ℝ)⁻¹ * ∑ i : Fin n,
              (x i a - sampleAvg x a) * (x i b - sampleAvg x b) * (x i c - sampleAvg x c)
          else 0
        else 0 := by
    intro j₁ j₂ j₃
    by_cases h23 : j₂ = j₃
    · subst h23
      simp only [↓reduceIte]
      by_cases h12 : j₁ = j₂
      · subst h12
        simp only [↓reduceIte]
        exact bootstrapSingleExpect_eval hn j₁
          (fun i ↦ (x i a - sampleAvg x a) * (x i b - sampleAvg x b) * (x i c - sampleAvg x c))
      · simp only [h12, ↓reduceIte]
        have hassoc : (fun k : Fin m → Fin n ↦
            (x (k j₁) a - sampleAvg x a) *
              (x (k j₂) b - sampleAvg x b) *
              (x (k j₂) c - sampleAvg x c)) =
            (fun k : Fin m → Fin n ↦
              (x (k j₁) a - sampleAvg x a) *
                ((x (k j₂) b - sampleAvg x b) * (x (k j₂) c - sampleAvg x c))) := by
          ext k; ring
        rw [hassoc]
        exact bootstrapSingleExpect_mul_eq_zero_of_sum_eq_zero hn j₁
          (sum_sub_sampleAvg_coord_eq_zero hn x a)
          (fun k ↦ (x (k j₂) b - sampleAvg x b) * (x (k j₂) c - sampleAvg x c)) fun k i ↦ by
          simp [Function.update_of_ne (Ne.symm h12)]
    · simp only [h23, ↓reduceIte]
      by_cases h13 : j₁ = j₃
      · subst h13
        have hcomm : (fun k : Fin m → Fin n ↦
            (x (k j₁) a - sampleAvg x a) *
              (x (k j₂) b - sampleAvg x b) *
              (x (k j₁) c - sampleAvg x c)) =
            (fun k : Fin m → Fin n ↦
              (x (k j₂) b - sampleAvg x b) *
                ((x (k j₁) a - sampleAvg x a) * (x (k j₁) c - sampleAvg x c))) := by
          ext k; ring
        rw [hcomm]
        exact bootstrapSingleExpect_mul_eq_zero_of_sum_eq_zero hn j₂
          (sum_sub_sampleAvg_coord_eq_zero hn x b)
          (fun k ↦ (x (k j₁) a - sampleAvg x a) * (x (k j₁) c - sampleAvg x c)) fun k i ↦ by
          simp [Function.update_of_ne (Ne.symm h23)]
      · have hcomm : (fun k : Fin m → Fin n ↦
            (x (k j₁) a - sampleAvg x a) *
              (x (k j₂) b - sampleAvg x b) *
              (x (k j₃) c - sampleAvg x c)) =
            (fun k : Fin m → Fin n ↦
              (x (k j₃) c - sampleAvg x c) *
                ((x (k j₁) a - sampleAvg x a) * (x (k j₂) b - sampleAvg x b))) := by
          ext k; ring
        rw [hcomm]
        exact bootstrapSingleExpect_mul_eq_zero_of_sum_eq_zero hn j₃
          (sum_sub_sampleAvg_coord_eq_zero hn x c)
          (fun k ↦ (x (k j₁) a - sampleAvg x a) * (x (k j₂) b - sampleAvg x b)) fun k i ↦ by
          simp [Function.update_of_ne h13, Function.update_of_ne h23]
  simp_rw [hexp]
  rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_sum]
  simp_rw [bootstrapSingleExpect_sum, hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  calc ((m : ℝ)⁻¹) ^ 3 *
        ((m : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (x i a - sampleAvg x a) * (x i b - sampleAvg x b) * (x i c - sampleAvg x c)))
      = ((m : ℝ) * (m : ℝ)⁻¹) *
        ((((m : ℝ) ^ 2)⁻¹ * (n : ℝ)⁻¹) * ∑ i : Fin n,
          (x i a - sampleAvg x a) * (x i b - sampleAvg x b) * (x i c - sampleAvg x c)) := by
        rw [inv_pow]
        ring
    _ = ((m : ℝ) ^ 2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
        (x i a - sampleAvg x a) * (x i b - sampleAvg x b) * (x i c - sampleAvg x c) := by
      rw [mul_inv_cancel₀ hm_ne, one_mul, mul_inv]

/-- Conditional bootstrap expectation identity for centered trilinear third-order forms: for a
sample of size $n \ge 1$, a bootstrap resample of size $m \ge 1$, and any third-order tensor
$T \in \mathbb{R}^{d \times d \times d}$,
$\mathbb{E}_{\tilde{\mathbf{x}}}[T[\tilde{\mathbf{x}} - \bar{\mathbf{x}},
\tilde{\mathbf{x}} - \bar{\mathbf{x}}, \tilde{\mathbf{x}} - \bar{\mathbf{x}}]] =
\frac{1}{m^2 n} \sum_{i=1}^n T[\mathbf{x}_i - \bar{\mathbf{x}}, \mathbf{x}_i - \bar{\mathbf{x}},
\mathbf{x}_i - \bar{\mathbf{x}}]$. -/
theorem bootstrapSingleExpect_thirdForm {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (T : Fin d → Fin d → Fin d → ℝ) :
    bootstrapSingleExpect
        (fun k : Fin m → Fin n ↦
          thirdForm T (bootstrapMean x k - sampleAvg x)
            (bootstrapMean x k - sampleAvg x)
            (bootstrapMean x k - sampleAvg x)) =
      ((m : ℝ) ^ 2 * (n : ℝ))⁻¹ *
        ∑ i : Fin n,
          thirdForm T (x i - sampleAvg x) (x i - sampleAvg x) (x i - sampleAvg x) := by
  have hpull : (fun k : Fin m → Fin n ↦
      thirdForm T (bootstrapMean x k - sampleAvg x)
        (bootstrapMean x k - sampleAvg x)
        (bootstrapMean x k - sampleAvg x)) =
      (fun k : Fin m → Fin n ↦ ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        T a b c * ((bootstrapMean x k a - sampleAvg x a) *
          (bootstrapMean x k b - sampleAvg x b) *
          (bootstrapMean x k c - sampleAvg x c))) := by
    ext k
    rw [thirdForm_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [PiLp.sub_apply]
    ring
  have hrhs : ((m : ℝ) ^ 2 * (n : ℝ))⁻¹ *
      ∑ i : Fin n, thirdForm T (x i - sampleAvg x) (x i - sampleAvg x) (x i - sampleAvg x) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, T a b c *
        (((m : ℝ) ^ 2 * (n : ℝ))⁻¹ *
          ∑ i : Fin n,
            (x i a - sampleAvg x a) * (x i b - sampleAvg x b) * (x i c - sampleAvg x c)) := by
    simp_rw [thirdForm_def]
    rw [← sum_comm_three_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [PiLp.sub_apply]
    ring
  rw [hrhs, hpull, bootstrapSingleExpect_sum]
  simp_rw [bootstrapSingleExpect_sum, bootstrapSingleExpect_const_mul,
    bootstrapSingleExpect_sub_sampleAvg_mul_three hn hm x]

/-! ### Section 4: Centered Euclidean Norm Fourth-Order and Third-Order Moment Bounds -/

/-- Exact conditional bootstrap expectation identity for the squared Euclidean norm:
$\mathbb{E}_{\tilde{\mathbf{x}}}[\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|^2] =
\frac{1}{n^2} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|^2$. -/
theorem bootstrapSingleExpect_norm_sub_sq {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect
        (fun k : Fin n → Fin n ↦ ‖bootstrapMean x k - sampleAvg x‖ ^ 2) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2 := by
  have hone : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖v‖ ^ 2 = quadForm (1 : Matrix (Fin d) (Fin d) ℝ) v := fun v ↦ by
    rw [quadForm_def, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Matrix.one_apply, sq]
  simp_rw [hone]
  rw [bootstrapSingleExpect_quadForm hn hn x 1, sq]

private lemma bootstrapSingleExpect_inner_mul_eq_zero_of_singleton {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {j₁ j₂ j₃ j₄ : Fin n}
    (h : j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₁ ≠ j₄) :
    bootstrapSingleExpect
      (fun k : Fin n → Fin n ↦
        ⟪x (k j₁) - sampleAvg x, x (k j₂) - sampleAvg x⟫_ℝ *
          ⟪x (k j₃) - sampleAvg x, x (k j₄) - sampleAvg x⟫_ℝ) = 0 := by
  have hexp : (fun k : Fin n → Fin n ↦
      ⟪x (k j₁) - sampleAvg x, x (k j₂) - sampleAvg x⟫_ℝ *
        ⟪x (k j₃) - sampleAvg x, x (k j₄) - sampleAvg x⟫_ℝ) =
      (fun k : Fin n → Fin n ↦ ∑ a : Fin d,
        (x (k j₁) a - sampleAvg x a) *
          ((x (k j₂) a - sampleAvg x a) *
            ⟪x (k j₃) - sampleAvg x, x (k j₄) - sampleAvg x⟫_ℝ)) := by
    ext k
    rw [PiLp.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [hexp, bootstrapSingleExpect_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  exact bootstrapSingleExpect_mul_eq_zero_of_sum_eq_zero hn j₁
    (sum_sub_sampleAvg_coord_eq_zero hn x a)
    (fun k ↦ (x (k j₂) a - sampleAvg x a) *
      ⟪x (k j₃) - sampleAvg x, x (k j₄) - sampleAvg x⟫_ℝ)
    fun k i ↦ by
      simp [Function.update_of_ne h.1.symm, Function.update_of_ne h.2.1.symm,
        Function.update_of_ne h.2.2.symm]

private lemma inner_self_mul_le_norm_sq_mul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ * ⟪u, v⟫_ℝ ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg ⟪u, v⟫_ℝ) (abs_real_inner_le_norm u v) 2
  rwa [sq_abs, sq ⟪u, v⟫_ℝ, mul_pow] at h

/-- Fourth-order centered Euclidean norm moment bound under bootstrap resampling of size
$m = n \ge 1$:
$\mathbb{E}_{\tilde{\mathbf{x}}}[\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|^4] \le
\frac{3}{n^2} \left(\frac{1}{n} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|^2\right)^2 +
\frac{1}{n^3} \left(\frac{1}{n} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|^4\right)$. -/
theorem bootstrapSingleExpect_norm_sub_pow_four_le {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect
        (fun k : Fin n → Fin n ↦ ‖bootstrapMean x k - sampleAvg x‖ ^ 4) ≤
      3 * ((n : ℝ) ^ 2)⁻¹ *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) ^ 2 +
      ((n : ℝ) ^ 3)⁻¹ *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) := by
  classical
  let z : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ x i - sampleAvg x
  let S₂ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i‖ ^ 2
  let S₄ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i‖ ^ 4
  have hS₂_sq : 0 ≤ S₂ ^ 2 := sq_nonneg S₂
  have hnorm_sq : ∀ k : Fin n → Fin n,
      ‖bootstrapMean x k - sampleAvg x‖ ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 * ∑ j₁ : Fin n, ∑ j₂ : Fin n, ⟪z (k j₁), z (k j₂)⟫_ℝ := fun k ↦ by
    rw [← real_inner_self_eq_norm_sq, bootstrapMean_sub_sampleAvg_eq hn x k,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, sum_inner]
    simp_rw [inner_sum]
    rw [sq, mul_assoc]
  have hnorm_four : ∀ k : Fin n → Fin n,
      ‖bootstrapMean x k - sampleAvg x‖ ^ 4 =
        ((n : ℝ) ^ 4)⁻¹ * ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
          ⟪z (k j₁), z (k j₂)⟫_ℝ * ⟪z (k j₃), z (k j₄)⟫_ℝ := fun k ↦ by
    have h4 : ‖bootstrapMean x k - sampleAvg x‖ ^ 4 =
        (‖bootstrapMean x k - sampleAvg x‖ ^ 2) ^ 2 := by ring
    rw [h4, hnorm_sq k, mul_pow, ← inv_pow, ← pow_mul]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₃ _ ↦ Finset.mul_sum _ _ _
  have hterm : ∀ j₁ j₂ j₃ j₄ : Fin n,
      bootstrapSingleExpect
        (fun k : Fin n → Fin n ↦ ⟪z (k j₁), z (k j₂)⟫_ℝ * ⟪z (k j₃), z (k j₄)⟫_ℝ) ≤
        (if j₃ = j₄ then if j₂ = j₃ then if j₁ = j₂ then S₄ else 0 else 0 else 0) +
        (if j₃ = j₄ then if j₁ = j₂ then (1 : ℝ) else 0 else 0) * S₂ ^ 2 +
        (if j₂ = j₄ then if j₁ = j₃ then (1 : ℝ) else 0 else 0) * S₂ ^ 2 +
        (if j₁ = j₄ then if j₂ = j₃ then (1 : ℝ) else 0 else 0) * S₂ ^ 2 := by
    intro j₁ j₂ j₃ j₄
    by_cases h12 : j₁ = j₂
    · subst h12
      by_cases h34 : j₃ = j₄
      · subst h34
        by_cases h13 : j₁ = j₃
        · subst h13
          simp only [↓reduceIte]
          have hself : (fun k : Fin n → Fin n ↦
              ⟪z (k j₁), z (k j₁)⟫_ℝ * ⟪z (k j₁), z (k j₁)⟫_ℝ) =
              (fun k : Fin n → Fin n ↦ ‖z (k j₁)‖ ^ 4) := by
            ext k
            rw [real_inner_self_eq_norm_sq]
            ring
          rw [hself, bootstrapSingleExpect_eval hn j₁ (fun i ↦ ‖z i‖ ^ 4)]
          change S₄ ≤ S₄ + 1 * S₂ ^ 2 + 1 * S₂ ^ 2 + 1 * S₂ ^ 2
          linarith only [hS₂_sq]
        · simp only [h13, ↓reduceIte]
          have hpair : (fun k : Fin n → Fin n ↦
              ⟪z (k j₁), z (k j₁)⟫_ℝ * ⟪z (k j₃), z (k j₃)⟫_ℝ) =
              (fun k : Fin n → Fin n ↦ ‖z (k j₁)‖ ^ 2 * ‖z (k j₃)‖ ^ 2) := by
            ext k
            rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          rw [hpair, bootstrapSingleExpect_eval_mul_of_ne hn h13
            (fun i ↦ ‖z i‖ ^ 2) (fun i ↦ ‖z i‖ ^ 2)]
          change S₂ * S₂ ≤ 0 + 1 * S₂ ^ 2 + 0 * S₂ ^ 2 + 0 * S₂ ^ 2
          linarith only [hS₂_sq]
      · simp only [h34, ↓reduceIte]
        by_cases h13 : j₁ = j₃
        · subst h13
          simp only [↓reduceIte, h34]
          have hcomm : (fun k : Fin n → Fin n ↦
              ⟪z (k j₁), z (k j₁)⟫_ℝ * ⟪z (k j₁), z (k j₄)⟫_ℝ) =
              (fun k : Fin n → Fin n ↦
                ⟪z (k j₄), z (k j₁)⟫_ℝ * ⟪z (k j₁), z (k j₁)⟫_ℝ) := by
            ext k
            rw [real_inner_comm (z (k j₄)), mul_comm]
          rw [hcomm, bootstrapSingleExpect_inner_mul_eq_zero_of_singleton hn x
            ⟨Ne.symm h34, Ne.symm h34, Ne.symm h34⟩]
          positivity
        · have hcomm : (fun k : Fin n → Fin n ↦
              ⟪z (k j₁), z (k j₁)⟫_ℝ * ⟪z (k j₃), z (k j₄)⟫_ℝ) =
              (fun k : Fin n → Fin n ↦
                ⟪z (k j₃), z (k j₄)⟫_ℝ * ⟪z (k j₁), z (k j₁)⟫_ℝ) := by
            ext k; ring
          rw [hcomm, bootstrapSingleExpect_inner_mul_eq_zero_of_singleton hn x
            ⟨h34, Ne.symm h13, Ne.symm h13⟩]
          positivity
    · by_cases h13 : j₁ = j₃
      · subst h13
        by_cases h24 : j₂ = j₄
        · subst h24
          simp only [h12, ↓reduceIte]
          have hle : bootstrapSingleExpect
              (fun k : Fin n → Fin n ↦ ⟪z (k j₁), z (k j₂)⟫_ℝ * ⟪z (k j₁), z (k j₂)⟫_ℝ) ≤
              bootstrapSingleExpect
                (fun k : Fin n → Fin n ↦ ‖z (k j₁)‖ ^ 2 * ‖z (k j₂)‖ ^ 2) :=
            bootstrapSingleExpect_mono fun k ↦ inner_self_mul_le_norm_sq_mul _ _
          rw [bootstrapSingleExpect_eval_mul_of_ne hn h12
            (fun i ↦ ‖z i‖ ^ 2) (fun i ↦ ‖z i‖ ^ 2)] at hle
          change bootstrapSingleExpect _ ≤ S₂ * S₂ at hle
          linarith only [hle]
        · simp only [h12, h24, ↓reduceIte, ite_self]
          have hcomm : (fun k : Fin n → Fin n ↦
              ⟪z (k j₁), z (k j₂)⟫_ℝ * ⟪z (k j₁), z (k j₄)⟫_ℝ) =
              (fun k : Fin n → Fin n ↦
                ⟪z (k j₂), z (k j₁)⟫_ℝ * ⟪z (k j₁), z (k j₄)⟫_ℝ) := by
            ext k
            rw [real_inner_comm (z (k j₂))]
          rw [hcomm, bootstrapSingleExpect_inner_mul_eq_zero_of_singleton hn x
            ⟨Ne.symm h12, Ne.symm h12, h24⟩]
          positivity
      · by_cases h14 : j₁ = j₄
        · subst h14
          by_cases h23 : j₂ = j₃
          · subst h23
            simp only [h12, ↓reduceIte, ite_self]
            have hle : bootstrapSingleExpect
                (fun k : Fin n → Fin n ↦ ⟪z (k j₁), z (k j₂)⟫_ℝ * ⟪z (k j₂), z (k j₁)⟫_ℝ) ≤
                bootstrapSingleExpect
                  (fun k : Fin n → Fin n ↦ ‖z (k j₁)‖ ^ 2 * ‖z (k j₂)‖ ^ 2) :=
              bootstrapSingleExpect_mono fun k ↦ by
                rw [real_inner_comm (z (k j₁)) (z (k j₂))]
                exact inner_self_mul_le_norm_sq_mul _ _
            rw [bootstrapSingleExpect_eval_mul_of_ne hn h12
              (fun i ↦ ‖z i‖ ^ 2) (fun i ↦ ‖z i‖ ^ 2)] at hle
            change bootstrapSingleExpect _ ≤ S₂ * S₂ at hle
            linarith only [hle]
          · simp only [h12, h23, ↓reduceIte, ite_self]
            have hcomm : (fun k : Fin n → Fin n ↦
                ⟪z (k j₁), z (k j₂)⟫_ℝ * ⟪z (k j₃), z (k j₁)⟫_ℝ) =
                (fun k : Fin n → Fin n ↦
                  ⟪z (k j₂), z (k j₁)⟫_ℝ * ⟪z (k j₃), z (k j₁)⟫_ℝ) := by
              ext k
              rw [real_inner_comm (z (k j₂))]
            rw [hcomm, bootstrapSingleExpect_inner_mul_eq_zero_of_singleton hn x
              ⟨Ne.symm h12, h23, Ne.symm h12⟩]
            positivity
        · simp only [h12, h13, h14, ↓reduceIte, ite_self]
          rw [bootstrapSingleExpect_inner_mul_eq_zero_of_singleton hn x ⟨h12, h13, h14⟩]
          positivity
  simp_rw [hnorm_four]
  rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_sum]
  simp_rw [bootstrapSingleExpect_sum]
  have hsum_le :
      (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
        bootstrapSingleExpect
          (fun k : Fin n → Fin n ↦ ⟪z (k j₁), z (k j₂)⟫_ℝ * ⟪z (k j₃), z (k j₄)⟫_ℝ)) ≤
      (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
        ((if j₃ = j₄ then if j₂ = j₃ then if j₁ = j₂ then S₄ else 0 else 0 else 0) +
         (if j₃ = j₄ then if j₁ = j₂ then (1 : ℝ) else 0 else 0) * S₂ ^ 2 +
         (if j₂ = j₄ then if j₁ = j₃ then (1 : ℝ) else 0 else 0) * S₂ ^ 2 +
         (if j₁ = j₄ then if j₂ = j₃ then (1 : ℝ) else 0 else 0) * S₂ ^ 2)) :=
    Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦
      Finset.sum_le_sum fun j₃ _ ↦ Finset.sum_le_sum fun j₄ _ ↦ hterm j₁ j₂ j₃ j₄
  have hsum_eval :
      (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
        ((if j₃ = j₄ then if j₂ = j₃ then if j₁ = j₂ then S₄ else 0 else 0 else 0) +
         (if j₃ = j₄ then if j₁ = j₂ then (1 : ℝ) else 0 else 0) * S₂ ^ 2 +
         (if j₂ = j₄ then if j₁ = j₃ then (1 : ℝ) else 0 else 0) * S₂ ^ 2 +
         (if j₁ = j₄ then if j₂ = j₃ then (1 : ℝ) else 0 else 0) * S₂ ^ 2)) =
      (n : ℝ) * S₄ + 3 * (n : ℝ) ^ 2 * S₂ ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_eval] at hsum_le
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ ((n : ℝ) ^ 4)⁻¹)
  calc ((n : ℝ) ^ 4)⁻¹ *
        (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n, ∑ j₄ : Fin n,
          bootstrapSingleExpect
            (fun k : Fin n → Fin n ↦ ⟪z (k j₁), z (k j₂)⟫_ℝ * ⟪z (k j₃), z (k j₄)⟫_ℝ))
      ≤ ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ) * S₄ + 3 * (n : ℝ) ^ 2 * S₂ ^ 2) := hmul
    _ = ((n : ℝ) * (n : ℝ)⁻¹) * ((n : ℝ) * (n : ℝ)⁻¹) * (3 * ((n : ℝ) ^ 2)⁻¹ * S₂ ^ 2) +
        ((n : ℝ) * (n : ℝ)⁻¹) * (((n : ℝ) ^ 3)⁻¹ * S₄) := by
      simp only [← inv_pow]
      ring
    _ = 3 * ((n : ℝ) ^ 2)⁻¹ * S₂ ^ 2 + ((n : ℝ) ^ 3)⁻¹ * S₄ := by
      rw [mul_inv_cancel₀ hn_ne, one_mul, one_mul, one_mul]

private lemma bootstrapSingleExpect_norm_pow_three_sq_le {d n : ℕ}
    (v : (Fin n → Fin n) → EuclideanSpace ℝ (Fin d)) :
    (bootstrapSingleExpect (fun k ↦ ‖v k‖ ^ 3)) ^ 2 ≤
      bootstrapSingleExpect (fun k ↦ ‖v k‖ ^ 2) *
        bootstrapSingleExpect (fun k ↦ ‖v k‖ ^ 4) := by
  simp only [bootstrapSingleExpect_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Fin n))
    (fun k ↦ ‖v k‖) (fun k ↦ ‖v k‖ ^ 2)
  have h1 : (∑ k : Fin n → Fin n, ‖v k‖ * ‖v k‖ ^ 2) = ∑ k : Fin n → Fin n, ‖v k‖ ^ 3 :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (∑ k : Fin n → Fin n, (‖v k‖ ^ 2) ^ 2) = ∑ k : Fin n → Fin n, ‖v k‖ ^ 4 :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2] at hcs
  have hm := mul_le_mul_of_nonneg_left hcs
    (sq_nonneg ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹))
  linarith [hm,
    show ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ k : Fin n → Fin n, ‖v k‖ ^ 3) ^ 2 =
      ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹) ^ 2 * (∑ k : Fin n → Fin n, ‖v k‖ ^ 3) ^ 2 by ring,
    show ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹) ^ 2 *
        ((∑ k : Fin n → Fin n, ‖v k‖ ^ 2) * ∑ k : Fin n → Fin n, ‖v k‖ ^ 4) =
      ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ k : Fin n → Fin n, ‖v k‖ ^ 2) *
      ((Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ k : Fin n → Fin n, ‖v k‖ ^ 4) by ring]

/-- Third-order centered Euclidean norm moment bound in mixed empirical sum form under bootstrap
resampling of size $m = n \ge 1$:
$\mathbb{E}_{\tilde{\mathbf{x}}}[\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|^3] \le
\frac{1}{n^3} \left(\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|^2
\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|^4\right)^{1/2} +
\frac{\sqrt{3}}{n^3} \left(\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|^2\right)^{3/2}$. -/
theorem bootstrapSingleExpect_norm_sub_pow_three_le_prod {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect
        (fun k : Fin n → Fin n ↦ ‖bootstrapMean x k - sampleAvg x‖ ^ 3) ≤
      ((n : ℝ) ^ 3)⁻¹ *
        ((∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) ^ ((1 : ℝ) / 2) +
      Real.sqrt 3 * ((n : ℝ) ^ 3)⁻¹ *
        (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) ^ ((3 : ℝ) / 2) := by
  let T₂ : ℝ := ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2
  let T₄ : ℝ := ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4
  have hT₂0 : 0 ≤ T₂ := by positivity
  have hT₄0 : 0 ≤ T₄ := by positivity
  have hprod0 : 0 ≤ T₂ * T₄ := mul_nonneg hT₂0 hT₄0
  let U : ℝ := ((n : ℝ) ^ 3)⁻¹ * (T₂ * T₄) ^ ((1 : ℝ) / 2)
  let V : ℝ := Real.sqrt 3 * ((n : ℝ) ^ 3)⁻¹ * T₂ ^ ((3 : ℝ) / 2)
  have hU0 : 0 ≤ U := by positivity
  have hV0 : 0 ≤ V := by positivity
  have hU2 : U ^ 2 = ((n : ℝ) ^ 6)⁻¹ * (T₂ * T₄) := by
    dsimp [U]
    rw [mul_pow, ← inv_pow, ← pow_mul, ← Real.rpow_natCast ((T₂ * T₄) ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul hprod0]
    norm_num
  have hV2 : V ^ 2 = 3 * ((n : ℝ) ^ 6)⁻¹ * T₂ ^ 3 := by
    dsimp [V]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← inv_pow, ← pow_mul,
      ← Real.rpow_natCast (T₂ ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hT₂0]
    norm_num
  have hcs := bootstrapSingleExpect_norm_pow_three_sq_le
    (fun k : Fin n → Fin n ↦ bootstrapMean x k - sampleAvg x)
  have h2 := bootstrapSingleExpect_norm_sub_sq hn x
  have h4 := bootstrapSingleExpect_norm_sub_pow_four_le hn x
  change _ = ((n : ℝ) ^ 2)⁻¹ * T₂ at h2
  change _ ≤ 3 * ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ)⁻¹ * T₂) ^ 2 +
    ((n : ℝ) ^ 3)⁻¹ * ((n : ℝ)⁻¹ * T₄) at h4
  have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹ * T₂)
  rw [h2] at hcs
  have halg : (((n : ℝ) ^ 2)⁻¹ * T₂) *
      (3 * ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ)⁻¹ * T₂) ^ 2 +
        ((n : ℝ) ^ 3)⁻¹ * ((n : ℝ)⁻¹ * T₄)) = U ^ 2 + V ^ 2 := by
    rw [hU2, hV2]
    simp only [← inv_pow]
    ring
  have hsq_le : (bootstrapSingleExpect
      (fun k : Fin n → Fin n ↦ ‖bootstrapMean x k - sampleAvg x‖ ^ 3)) ^ 2 ≤ (U + V) ^ 2 := by
    calc (bootstrapSingleExpect
          (fun k : Fin n → Fin n ↦ ‖bootstrapMean x k - sampleAvg x‖ ^ 3)) ^ 2
        ≤ (((n : ℝ) ^ 2)⁻¹ * T₂) *
            bootstrapSingleExpect
              (fun k : Fin n → Fin n ↦ ‖bootstrapMean x k - sampleAvg x‖ ^ 4) := hcs
      _ ≤ (((n : ℝ) ^ 2)⁻¹ * T₂) *
            (3 * ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ)⁻¹ * T₂) ^ 2 +
              ((n : ℝ) ^ 3)⁻¹ * ((n : ℝ)⁻¹ * T₄)) := hmul
      _ = U ^ 2 + V ^ 2 := halg
      _ ≤ (U + V) ^ 2 := by nlinarith only [hU0, hV0]
  exact (abs_le_of_sq_le_sq' hsq_le (add_nonneg hU0 hV0)).2

private lemma poly_three_four_bound {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ 2 * (3 * A ^ 4 + B ^ 4) ≤ (Real.sqrt 3 * A ^ 3 + B ^ 3) ^ 2 := by
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hdiff : (Real.sqrt 3 * A ^ 3 + B ^ 3) ^ 2 - A ^ 2 * (3 * A ^ 4 + B ^ 4) =
      (Real.sqrt 3 ^ 2 - 3) * A ^ 6 +
      (2 * Real.sqrt 3 - 1) * A ^ 3 * B ^ 3 +
      B ^ 3 * ((A - B) ^ 2 * (A + B) + A * B ^ 2) := by ring
  have hnonneg : 0 ≤ (Real.sqrt 3 * A ^ 3 + B ^ 3) ^ 2 - A ^ 2 * (3 * A ^ 4 + B ^ 4) := by
    rw [hdiff, hsqrt3, sub_self, zero_mul, zero_add]
    have h2 : 0 ≤ 2 * Real.sqrt 3 - 1 := by linarith only [h1]
    positivity
  linarith only [hnonneg]

/-- Decoupled third-order centered Euclidean norm moment bound under bootstrap resampling of size
$m = n \ge 1$:
$\mathbb{E}_{\tilde{\mathbf{x}}}[\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|^3] \le
\sqrt{3} n^{-3/2}
\left(\frac{1}{n} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|^2\right)^{3/2} +
n^{-9/4} \left(\frac{1}{n} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|^4\right)^{3/4}$. -/
theorem bootstrapSingleExpect_norm_sub_pow_three_le {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect
        (fun k : Fin n → Fin n ↦ ‖bootstrapMean x k - sampleAvg x‖ ^ 3) ≤
      Real.sqrt 3 * (n : ℝ)⁻¹ ^ ((3 : ℝ) / 2) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) ^ ((3 : ℝ) / 2) +
      (n : ℝ)⁻¹ ^ ((9 : ℝ) / 4) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) ^ ((3 : ℝ) / 4) := by
  let S₂ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2
  let S₄ : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4
  have hn_pos : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hS₂_0 : 0 ≤ S₂ := by positivity
  have hS₄_0 : 0 ≤ S₄ := by positivity
  let A : ℝ := (n : ℝ)⁻¹ ^ ((1 : ℝ) / 2) * S₂ ^ ((1 : ℝ) / 2)
  let B : ℝ := (n : ℝ)⁻¹ ^ ((3 : ℝ) / 4) * S₄ ^ ((1 : ℝ) / 4)
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hA2_S₂ : A ^ 2 = (n : ℝ)⁻¹ * S₂ := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ)⁻¹ ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_natCast (S₂ ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul hn_pos, ← Real.rpow_mul hS₂_0]
    norm_num
  have hA2 : A ^ 2 = ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2 := by
    rw [hA2_S₂]
    dsimp [S₂]
    rw [sq, mul_inv, mul_assoc]
  have hA4 : 3 * A ^ 4 = 3 * ((n : ℝ) ^ 2)⁻¹ * S₂ ^ 2 := by
    have h4 : A ^ 4 = (A ^ 2) ^ 2 := by ring
    rw [h4, hA2_S₂, ← inv_pow]
    ring
  have hB4 : B ^ 4 = ((n : ℝ) ^ 3)⁻¹ * S₄ := by
    dsimp [B]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ)⁻¹ ^ ((3 : ℝ) / 4)) 4,
      ← Real.rpow_natCast (S₄ ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul hn_pos, ← Real.rpow_mul hS₄_0]
    norm_num
  have hA3 : A ^ 3 = (n : ℝ)⁻¹ ^ ((3 : ℝ) / 2) * S₂ ^ ((3 : ℝ) / 2) := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ)⁻¹ ^ ((1 : ℝ) / 2)) 3,
      ← Real.rpow_natCast (S₂ ^ ((1 : ℝ) / 2)) 3,
      ← Real.rpow_mul hn_pos, ← Real.rpow_mul hS₂_0]
    norm_num
  have hB3 : B ^ 3 = (n : ℝ)⁻¹ ^ ((9 : ℝ) / 4) * S₄ ^ ((3 : ℝ) / 4) := by
    dsimp [B]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ)⁻¹ ^ ((3 : ℝ) / 4)) 3,
      ← Real.rpow_natCast (S₄ ^ ((1 : ℝ) / 4)) 3,
      ← Real.rpow_mul hn_pos, ← Real.rpow_mul hS₄_0]
    norm_num
  have hcs := bootstrapSingleExpect_norm_pow_three_sq_le
    (fun k : Fin n → Fin n ↦ bootstrapMean x k - sampleAvg x)
  have h2 := bootstrapSingleExpect_norm_sub_sq hn x
  have h4 := bootstrapSingleExpect_norm_sub_pow_four_le hn x
  rw [h2, ← hA2] at hcs
  rw [← hA4, ← hB4] at h4
  have hsq_le : (bootstrapSingleExpect
      (fun k : Fin n → Fin n ↦ ‖bootstrapMean x k - sampleAvg x‖ ^ 3)) ^ 2 ≤
      (Real.sqrt 3 * A ^ 3 + B ^ 3) ^ 2 := by
    calc (bootstrapSingleExpect
          (fun k : Fin n → Fin n ↦ ‖bootstrapMean x k - sampleAvg x‖ ^ 3)) ^ 2
        ≤ A ^ 2 * bootstrapSingleExpect
            (fun k : Fin n → Fin n ↦ ‖bootstrapMean x k - sampleAvg x‖ ^ 4) := hcs
      _ ≤ A ^ 2 * (3 * A ^ 4 + B ^ 4) := mul_le_mul_of_nonneg_left h4 (sq_nonneg A)
      _ ≤ (Real.sqrt 3 * A ^ 3 + B ^ 3) ^ 2 := poly_three_four_bound hA0 hB0
  have hrhs_0 : 0 ≤ Real.sqrt 3 * A ^ 3 + B ^ 3 := by positivity
  have hle := (abs_le_of_sq_le_sq' hsq_le hrhs_0).2
  rw [hA3, hB3, ← mul_assoc] at hle
  exact hle

/-! ### Section 5: Conditional K-Resample Bootstrap Variance Identities -/

/-- Exact conditional variance identity for the empirical mean of $K \ge 1$ independent bootstrap
resamples of size $n \ge 1$:
$\mathbb{E}_{\tilde{\mathbf{x}}}\left[\left(\frac{1}{K} \sum_{r=1}^K g(k_r) -
\mathbb{E}_{\tilde{\mathbf{x}}}[g]\right)^2\right] =
\frac{1}{K}\,\mathbb{E}_{\tilde{\mathbf{x}}}\left[(g(k_0) -
\mathbb{E}_{\tilde{\mathbf{x}}}[g])^2\right]$. -/
theorem bootstrapMultiExpect_mean_sub_expect_sq_eq {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (g : (Fin n → Fin n) → ℝ) :
    bootstrapMultiExpect
        (fun k : Fin K → Fin n → Fin n ↦
          ((K : ℝ)⁻¹ * ∑ r : Fin K, g (k r) - bootstrapSingleExpect g) ^ 2) =
      (K : ℝ)⁻¹ *
        bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ (g k₀ - bootstrapSingleExpect g) ^ 2) := by
  classical
  have hK_ne : (K : ℝ) ≠ 0 := by positivity
  let h : (Fin n → Fin n) → ℝ := fun k₀ ↦ g k₀ - bootstrapSingleExpect g
  have hh0 : bootstrapSingleExpect h = 0 := by
    dsimp [h]
    rw [bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn, sub_self]
  have hexp : ∀ k : Fin K → Fin n → Fin n,
      ((K : ℝ)⁻¹ * ∑ r : Fin K, g (k r) - bootstrapSingleExpect g) ^ 2 =
        ((K : ℝ)⁻¹) ^ 2 * ∑ r₁ : Fin K, ∑ r₂ : Fin K, h (k r₁) * h (k r₂) := fun k ↦ by
    have hmean : (K : ℝ)⁻¹ * ∑ r : Fin K, g (k r) - bootstrapSingleExpect g =
        (K : ℝ)⁻¹ * ∑ r : Fin K, h (k r) := by
      dsimp [h]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hK_ne]
    rw [hmean, mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.mul_sum _ _ _
  have hterm : ∀ r₁ r₂ : Fin K,
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ h (k r₁) * h (k r₂)) =
        if r₁ = r₂ then bootstrapSingleExpect (fun k₀ ↦ (h k₀) ^ 2) else 0 := by
    intro r₁ r₂
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [↓reduceIte, ← sq]
      exact bootstrapMultiExpect_eval r₁ (fun k₀ ↦ (h k₀) ^ 2)
    · simp only [hr, ↓reduceIte]
      rw [bootstrapMultiExpect_eval_mul_of_ne hr h h, hh0, mul_zero]
  simp_rw [hexp]
  rw [bootstrapMultiExpect_const_mul, bootstrapMultiExpect_sum]
  simp_rw [bootstrapMultiExpect_sum, hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * bootstrapSingleExpect (fun k₀ ↦ (h k₀) ^ 2))
      = ((K : ℝ) * (K : ℝ)⁻¹) * ((K : ℝ)⁻¹ * bootstrapSingleExpect (fun k₀ ↦ (h k₀) ^ 2)) := by
        ring
    _ = (K : ℝ)⁻¹ * bootstrapSingleExpect (fun k₀ ↦ (h k₀) ^ 2) := by
        rw [mul_inv_cancel₀ hK_ne, one_mul]

/-- The single-resample bootstrap variance $\mathbb{E}[(g - \mathbb{E}g)^2]$ is bounded above by
the second moment $\mathbb{E}[(g - c)^2]$ around any deterministic scalar $c \in \mathbb{R}$. -/
theorem bootstrapSingleExpect_sub_expect_sq_le {n m : ℕ} (hn : 1 ≤ n)
    (g : (Fin m → Fin n) → ℝ) (c : ℝ) :
    bootstrapSingleExpect (fun k₀ ↦ (g k₀ - bootstrapSingleExpect g) ^ 2) ≤
      bootstrapSingleExpect (fun k₀ ↦ (g k₀ - c) ^ 2) := by
  let μg := bootstrapSingleExpect g
  have hdiff : (fun k₀ : Fin m → Fin n ↦ (g k₀ - c) ^ 2) =
      fun k₀ ↦ ((g k₀ - μg) ^ 2 + 2 * (μg - c) * (g k₀ - μg)) + (μg - c) ^ 2 := by
    ext k₀
    ring
  have hzero : bootstrapSingleExpect (fun k₀ : Fin m → Fin n ↦ g k₀ - μg) = 0 := by
    rw [bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn, sub_self]
  have heq : bootstrapSingleExpect (fun k₀ ↦ (g k₀ - c) ^ 2) =
      bootstrapSingleExpect (fun k₀ ↦ (g k₀ - μg) ^ 2) + (μg - c) ^ 2 := by
    rw [hdiff, bootstrapSingleExpect_add, bootstrapSingleExpect_add,
      bootstrapSingleExpect_const_mul, hzero, mul_zero, add_zero,
      bootstrapSingleExpect_const hn]
  linarith [heq, sq_nonneg (μg - c)]

/-- Conditional second-moment bound for the shifting bootstrap fluctuation $\delta$:
for $n \ge 1$ and $K \ge 1$,
$\mathbb{E}_{\tilde{\mathbf{x}}}[\delta^2] \le \frac{1}{K}\,
\mathbb{E}_{\tilde{\mathbf{x}}}[(F(\tilde{\mathbf{x}}) - F(\bar{\mathbf{x}}))^2]$. -/
theorem bootstrapMultiExpect_shiftDelta_sq_le {d n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (shiftDelta F x k) ^ 2) ≤
      (K : ℝ)⁻¹ * bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀) - F (sampleAvg x)) ^ 2) := by
  have hsymm : (fun k : Fin K → Fin n → Fin n ↦ (shiftDelta F x k) ^ 2) =
      fun k ↦ ((K : ℝ)⁻¹ * ∑ r : Fin K, F (bootstrapMean x (k r)) -
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2 := by
    ext k
    rw [shiftDelta_def]
    ring
  rw [hsymm,
    bootstrapMultiExpect_mean_sub_expect_sq_eq hn hK
      (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))]
  exact mul_le_mul_of_nonneg_left
    (bootstrapSingleExpect_sub_expect_sq_le hn
      (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀)) (F (sampleAvg x)))
    (by positivity)

end Papers.arxiv_2208_07996
