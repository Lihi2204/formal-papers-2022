module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam stability for differential systems with $2\times 2$ constant coefficient matrix",
   arXiv:2203.13065, https://arxiv.org/abs/2203.13065. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2203_13065.InstabilityAndMain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Application to Second-Order Linear Differential Equations and Concrete Examples

Formalization of Section 5 of `arXiv:2203.13065`:
- Remark 5.1 (`\ref{rem1}`): reduction of
  $x''(t) - (\lambda_1 + \lambda_2)x'(t) + \lambda_1\lambda_2 x(t) = 0$ via $(x, x')$,
  instability when an eigenvalue has zero real part, and explicit HUS constants in all four
  stable spectral regimes.
- Remark 5.2 (`\ref{2nd-order-eq-2}`): triangular reduction via $(x, x' - \lambda_1 x)$, yielding
  distinct, sharper best HUS constants $\|A^{-1}\|_\infty$.
- Example 5.3: four concrete $2 \times 2$ systems with exact best HUS constants $1$, $2$, $5/2$,
  and $5$.

## Main declarations

- `Papers.«arxiv-2203.13065».IsSecondOrderSolution`: exact solution of
  $x''(t) - T x'(t) + D x(t) = 0$.
- `Papers.«arxiv-2203.13065».IsSecondOrderPerturbedSolution`: $\varepsilon$-approximate solution of
  $x''(t) - T x'(t) + D x(t) = 0$.
- `Papers.«arxiv-2203.13065».IsSecondOrderHUSWithConstant`: Hyers-Ulam stability with constant $K$
  for the second-order equation on $\mathbb{R}$.
- `Papers.«arxiv-2203.13065».IsSecondOrderHyersUlamStable`: existence of a second-order HUS
  constant on $\mathbb{R}$.
- `Papers.«arxiv-2203.13065».secondOrder_isHUSWithConstant_of_companion`: companion-matrix
  transfer of HUS constants (Remark 5.1).
- `Papers.«arxiv-2203.13065».secondOrder_not_isHyersUlamStable_zero_real_part`: instability of
  the second-order equation when the characteristic polynomial has a root with zero real part
  (Remark 5.1).
- `Papers.«arxiv-2203.13065».secondOrder_husConstant_complex`,
  `Papers.«arxiv-2203.13065».secondOrder_husConstant_repeated_pos`,
  `Papers.«arxiv-2203.13065».secondOrder_husConstant_distinct_opposite_sign`,
  `Papers.«arxiv-2203.13065».secondOrder_husConstant_distinct_pos`: explicit HUS constants for
  second-order equations via the companion system (Remark 5.1).
- `Papers.«arxiv-2203.13065».secondOrder_isHUSWithConstant_of_triangular`,
  `Papers.«arxiv-2203.13065».secondOrder_triangular_repeated_pos`,
  `Papers.«arxiv-2203.13065».secondOrder_triangular_distinct_same_sign`,
  `Papers.«arxiv-2203.13065».secondOrder_triangular_distinct_opposite_sign`: triangular-system
  HUS constants (Remark 5.2).
- `Papers.«arxiv-2203.13065».example_matrix_1`, `Papers.«arxiv-2203.13065».example_matrix_2`,
  `Papers.«arxiv-2203.13065».example_matrix_3`, `Papers.«arxiv-2203.13065».example_matrix_4`:
  the four concrete best-constant matrices in Example 5.3.

## Source correspondence

- `main.tex` (`arXiv:2203.13065`): Remark `\ref{rem1}`,
  Remark `\ref{2nd-order-eq-2}`, Example 5.3.
-/

public section

namespace Papers.arxiv_2203_13065

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private def pairToVec2 : (ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp
  cont := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa using continuous_fst
    · simpa using continuous_snd

private lemma hasDerivAt_vec2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun u : ℝ ↦ ![f₀ u, f₁ u]) ![d₀, d₁] t := by
  simpa [pairToVec2, Function.comp_def] using
    (pairToVec2.hasFDerivAt.comp t (h0.hasFDerivAt.prodMk h1.hasFDerivAt)).hasDerivAt

/-- Exact twice-differentiable solution of the second-order linear homogeneous ODE
$x''(t) - T x'(t) + D x(t) = 0$ on $\mathbb{R}$. -/
def IsSecondOrderSolution (T D : ℝ) (x : ℝ → ℝ) : Prop :=
  Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
    ∀ t : ℝ, deriv (deriv x) t - T * deriv x t + D * x t = 0

/-- Approximate ($\varepsilon$-perturbed) solution of $x''(t) - T x'(t) + D x(t) = 0$ on
$\mathbb{R}$: $|\varphi''(t) - T \varphi'(t) + D \varphi(t)| \le \varepsilon$ for all
$t \in \mathbb{R}$. -/
def IsSecondOrderPerturbedSolution (T D ε : ℝ) (φ : ℝ → ℝ) : Prop :=
  Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
    ∀ t : ℝ, |deriv (deriv φ) t - T * deriv φ t + D * φ t| ≤ ε

/-- Hyers-Ulam stability with constant $K$ on $\mathbb{R}$ for $x''(t) - T x'(t) + D x(t) = 0$. -/
def IsSecondOrderHUSWithConstant (T D K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ φ : ℝ → ℝ, IsSecondOrderPerturbedSolution T D ε φ →
    ∃ x : ℝ → ℝ, IsSecondOrderSolution T D x ∧ ∀ t : ℝ, |φ t - x t| ≤ K * ε

/-- Hyers-Ulam stability on $\mathbb{R}$ for $x''(t) - T x'(t) + D x(t) = 0$. -/
def IsSecondOrderHyersUlamStable (T D : ℝ) : Prop :=
  ∃ K : ℝ, IsSecondOrderHUSWithConstant T D K

/-- Remark 5.1 (companion-matrix transfer): if the first-order companion system with
$A = \begin{bmatrix} 0 & 1 \\ -D & T \end{bmatrix}$ has Hyers-Ulam stability constant $K$,
then $x''(t) - T x'(t) + D x(t) = 0$ is Hyers-Ulam stable on $\mathbb{R}$ with constant $K$. -/
theorem secondOrder_isHUSWithConstant_of_companion {T D K : ℝ}
    (hK : IsHUSWithConstant !![0, 1; -D, T] K) :
    IsSecondOrderHUSWithConstant T D K := by
  rw [isHUSWithConstant_def] at hK
  intro ε hε φ ⟨hφ1, hφ2, hbound⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -D, T]
  let Φ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![φ t, deriv φ t]
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ ![deriv φ t, deriv (deriv φ) t] t := fun t ↦
    hasDerivAt_vec2 (hφ1 t).hasDerivAt (hφ2 t).hasDerivAt
  have hΦ_pert : IsPerturbedSolution A ε Φ := by
    rw [isPerturbedSolution_def]
    refine ⟨fun t ↦ (hΦ_deriv t).differentiableAt, fun t ↦ ?_⟩
    rw [(hΦ_deriv t).deriv]
    have hres : ![deriv φ t, deriv (deriv φ) t] - A.mulVec (Φ t) =
        ![0, deriv (deriv φ) t - T * deriv φ t + D * φ t] := by
      ext i
      fin_cases i
      · simp [A, Φ]
      · simp [A, Φ]; ring
    rw [hres, norm_vec2_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero]
    exact max_le hε.le (hbound t)
  obtain ⟨X, hXsol, hXbound⟩ := hK ε hε Φ hΦ_pert
  rw [isSystemSolution_def] at hXsol
  let x : ℝ → ℝ := fun t ↦ X t 0
  have hx0_deriv : ∀ t : ℝ, HasDerivAt x (X t 1) t := by
    intro t
    have hd : HasDerivAt (fun s ↦ X s 0) (A.mulVec (X t) 0) t :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
        (φ := fun _ ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t (hXsol t)
    convert hd using 1
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx_deriv_eq : deriv x = fun t ↦ X t 1 := by
    funext t; exact (hx0_deriv t).deriv
  have hx1_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ X s 1) (-D * X t 0 + T * X t 1) t := by
    intro t
    have hd : HasDerivAt (fun s ↦ X s 1) (A.mulVec (X t) 1) t :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
        (φ := fun _ ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t (hXsol t)
    convert hd using 1
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨x, ⟨fun t ↦ (hx0_deriv t).differentiableAt, ?_, fun t ↦ ?_⟩, fun t ↦ ?_⟩
  · rw [hx_deriv_eq]; exact fun t ↦ (hx1_deriv t).differentiableAt
  · rw [hx_deriv_eq, (hx1_deriv t).deriv]
    dsimp [x]
    ring
  · have hb := hXbound t
    rw [norm_vec2_eq] at hb
    exact le_trans (le_max_left _ _) hb

/-- Remark 5.1 (instability equivalence): if the companion matrix
$A = \begin{bmatrix} 0 & 1 \\ -D & T \end{bmatrix}$ fails to have all eigenvalues with nonzero
real part, then $x''(t) - T x'(t) + D x(t) = 0$ is not Hyers-Ulam stable on $\mathbb{R}$. -/
theorem secondOrder_not_isHyersUlamStable_zero_real_part {T D : ℝ}
    (hspec : ¬ HasNonzeroRealPartEigenvalues !![0, 1; -D, T]) :
    ¬ IsSecondOrderHyersUlamStable T D := by
  rintro ⟨K, hK⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -D, T]
  have hdet_eq : A.det = D := by simp [A, Matrix.det_fin_two]
  have htr_eq : A 0 0 + A 1 1 = T := by simp [A]
  by_cases hD0 : D = 0
  · subst hD0
    by_cases hT0 : T = 0
    · subst hT0
      let φ : ℝ → ℝ := fun t ↦ t ^ 2 / 2
      have hφ1 : Differentiable ℝ φ := by fun_prop
      have hφ_d1 : deriv φ = fun t ↦ t := by
        funext t
        have hd : HasDerivAt φ t t := by
          convert ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2 using 1
          · ext u; simp [φ, sq]
          · simp only [id_eq]; ring
        exact hd.deriv
      have hφ_pert : IsSecondOrderPerturbedSolution 0 0 1 φ := by
        refine ⟨hφ1, ?_, fun t ↦ ?_⟩
        · rw [hφ_d1]; exact differentiable_id
        · rw [hφ_d1, deriv_id'']
          simp
      obtain ⟨x, ⟨hx1, hx2, hxeq⟩, hxbound⟩ := hK 1 zero_lt_one φ hφ_pert
      have hx2_zero : ∀ t : ℝ, deriv (deriv x) t = 0 := fun t ↦ by
        have := hxeq t; linarith
      have hx1_const : ∀ t : ℝ, deriv x t = deriv x 0 := fun t ↦
        is_const_of_deriv_eq_zero hx2 hx2_zero t 0
      have hx_aff : ∀ t : ℝ, x t = x 0 + deriv x 0 * t := by
        let g : ℝ → ℝ := fun s ↦ x s - deriv x 0 * s
        have hd : ∀ s : ℝ, HasDerivAt g 0 s := by
          intro s
          have hlin : HasDerivAt (fun u : ℝ ↦ deriv x 0 * u) (deriv x 0) s := by
            simpa using (hasDerivAt_id s).const_mul (deriv x 0)
          convert (hx1 s).hasDerivAt.sub hlin using 1
          rw [hx1_const s, sub_self]
        intro t
        have hc : g t = g 0 :=
          is_const_of_deriv_eq_zero (f := g) (fun s ↦ (hd s).differentiableAt)
            (fun s ↦ (hd s).deriv) t 0
        dsimp [g] at hc
        simp only [mul_zero, sub_zero] at hc
        linarith
      obtain ⟨R, hR⟩ := exists_nat_gt (max (2 * (|deriv x 0| + |x 0| + max K 0 + 1)) 1)
      have hR1 : 1 < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hR
      have hRL : 2 * (|deriv x 0| + |x 0| + max K 0 + 1) < (R : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hR
      have hquad : |deriv x 0| * (R : ℝ) + |x 0| + max K 0 < (R : ℝ) ^ 2 / 2 := by
        have h1 : (|deriv x 0| + |x 0| + max K 0 + 1) * (R : ℝ) < (R : ℝ) ^ 2 / 2 := by
          nlinarith [zero_lt_one.trans hR1]
        have h2 : |x 0| + max K 0 ≤ (|x 0| + max K 0) * (R : ℝ) := by
          nlinarith [abs_nonneg (x 0), le_max_right K 0]
        nlinarith [zero_lt_one.trans hR1]
      have hcomp : φ (R : ℝ) - x (R : ℝ) = (R : ℝ) ^ 2 / 2 - deriv x 0 * (R : ℝ) - x 0 := by
        dsimp [φ]; rw [hx_aff]; ring
      have hlin : |deriv x 0 * (R : ℝ)| = |deriv x 0| * (R : ℝ) := by
        rw [abs_mul, abs_of_pos (zero_lt_one.trans hR1)]
      have htri := abs_add_le (φ (R : ℝ) - x (R : ℝ)) (deriv x 0 * (R : ℝ) + x 0)
      have hcancel : (φ (R : ℝ) - x (R : ℝ)) + (deriv x 0 * (R : ℝ) + x 0) = (R : ℝ) ^ 2 / 2 := by
        rw [hcomp]; ring
      rw [hcancel, abs_of_nonneg (by positivity)] at htri
      have hsub := abs_add_le (deriv x 0 * (R : ℝ)) (x 0)
      have hb := hxbound (R : ℝ)
      rw [mul_one] at hb
      linarith [le_max_left K 0]
    · let φ : ℝ → ℝ := fun t ↦ -t / T
      have hφ1 : Differentiable ℝ φ := by fun_prop
      have hφ_d1 : deriv φ = fun _ ↦ -1 / T := by
        funext t
        have hd : HasDerivAt φ (-1 / T) t := by
          have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id t).neg
          exact h1.div_const T
        exact hd.deriv
      have hφ_pert : IsSecondOrderPerturbedSolution T 0 1 φ := by
        refine ⟨hφ1, ?_, fun t ↦ ?_⟩
        · rw [hφ_d1]; exact differentiable_const _
        · rw [hφ_d1, deriv_const]
          simp [mul_div_cancel₀ _ hT0]
      obtain ⟨x, ⟨hx1, hx2, hxeq⟩, hxbound⟩ := hK 1 zero_lt_one φ hφ_pert
      let I : ℝ → ℝ := fun s ↦ T * x s - deriv x s
      have hI_deriv : ∀ s : ℝ, HasDerivAt I 0 s := by
        intro s
        convert ((hx1 s).hasDerivAt.const_mul T).sub (hx2 s).hasDerivAt using 1
        have := hxeq s
        linarith
      have hI_const : ∀ t : ℝ, I t = I 0 := fun t ↦
        is_const_of_deriv_eq_zero (fun s ↦ (hI_deriv s).differentiableAt)
          (fun s ↦ (hI_deriv s).deriv) t 0
      have hT_pos : 0 < |T| := abs_pos.mpr hT0
      let c : ℝ := I 0 / T
      let y : ℝ → ℝ := fun s ↦ Real.exp (-T * s) * (x s - c)
      have hy_deriv : ∀ s : ℝ, HasDerivAt y 0 s := by
        intro s
        have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-T * u)) (Real.exp (-T * s) * (-T)) s := by
          have hlin : HasDerivAt (fun u : ℝ ↦ -T * u) (-T) s := by
            simpa using (hasDerivAt_id s).const_mul (-T)
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-T * s)).comp s hlin
        convert hexp.mul ((hx1 s).hasDerivAt.sub_const c) using 1
        have hI : T * x s - deriv x s = I 0 := hI_const s
        have hTc : T * c = I 0 := mul_div_cancel₀ _ hT0
        have hzero : Real.exp (-T * s) * (-T) * (x s - c) + Real.exp (-T * s) * deriv x s =
            -Real.exp (-T * s) * (T * x s - deriv x s - T * c) := by ring
        rw [hzero, hI, hTc, sub_self, mul_zero]
      have hy_const : ∀ t : ℝ, y t = y 0 := fun t ↦
        is_const_of_deriv_eq_zero (fun s ↦ (hy_deriv s).differentiableAt)
          (fun s ↦ (hy_deriv s).deriv) t 0
      have hx_formula : ∀ t : ℝ, x t - c = (x 0 - c) * Real.exp (T * t) := by
        intro t
        have h0 := hy_const t
        dsimp [y] at h0
        simp only [mul_zero, Real.exp_zero, one_mul] at h0
        calc
          x t - c = Real.exp (T * t) * (Real.exp (-T * t) * (x t - c)) := by
            rw [← mul_assoc, ← Real.exp_add]
            have : T * t + -T * t = 0 := by ring
            rw [this, Real.exp_zero, one_mul]
          _ = Real.exp (T * t) * (x 0 - c) := by rw [h0]
          _ = (x 0 - c) * Real.exp (T * t) := mul_comm _ _
      obtain ⟨R, hR⟩ := exists_nat_gt ((|c| + |x 0 - c| + max K 0 + 1) * |T|)
      let t : ℝ := if 0 < T then -(R : ℝ) else (R : ℝ)
      have hTt_nonpos : T * t ≤ 0 := by
        dsimp [t]
        split_ifs with hTpos
        · nlinarith [Nat.cast_nonneg (α := ℝ) R]
        · have hTneg : T < 0 := lt_of_le_of_ne (not_lt.mp hTpos) hT0
          nlinarith [Nat.cast_nonneg (α := ℝ) R]
      have hexp_le : Real.exp (T * t) ≤ 1 := Real.exp_le_one_iff.mpr hTt_nonpos
      have hx_le : |x t| ≤ |c| + |x 0 - c| := by
        have hsub : |x t - c| ≤ |x 0 - c| := by
          rw [hx_formula t, abs_mul, abs_of_pos (Real.exp_pos _)]
          nlinarith [abs_nonneg (x 0 - c)]
        have htri := abs_add_le (x t - c) c
        rw [sub_add_cancel] at htri
        linarith
      have habs_t : |t| = (R : ℝ) := by
        dsimp [t]
        split_ifs
        · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg R)]
        · exact abs_of_nonneg (Nat.cast_nonneg R)
      have hφ_gt : |c| + |x 0 - c| + max K 0 + 1 < |φ t| := by
        dsimp [φ]
        rw [show |-t / T| = |t| / |T| by rw [abs_div, abs_neg], habs_t]
        exact (lt_div_iff₀ hT_pos).mpr hR
      have hb : |φ t - x t| ≤ max K 0 := by
        have := hxbound t; rw [mul_one] at this; exact le_trans this (le_max_left _ _)
      have htri := abs_add_le (φ t - x t) (x t)
      rw [sub_add_cancel] at htri
      linarith
  · have hT0 : T = 0 := by
      by_contra hTne
      apply hspec
      rw [hasNonzeroRealPartEigenvalues_iff]
      let Δ : ℝ := T ^ 2 - 4 * D
      rcases lt_trichotomy Δ 0 with hneg | hzero | hpos
      · right; right
        refine ⟨T / 2, Real.sqrt (-Δ) / 2, div_ne_zero hTne two_ne_zero,
          div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hneg)) two_pos, ?_, ?_⟩
        · simp; ring
        · have hsq : Real.sqrt (-Δ) ^ 2 = -Δ := Real.sq_sqrt (neg_nonneg.mpr hneg.le)
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one]
          have h1 : (T / 2 - 0) ^ 2 + 1 * -D + (Real.sqrt (-Δ) / 2) ^ 2 =
              (Δ + Real.sqrt (-Δ) ^ 2) / 4 := by dsimp [Δ]; ring
          rw [h1, hsq]; ring
      · right; left
        refine ⟨T / 2, T / 2, div_ne_zero hTne two_ne_zero, ?_, ?_, ?_⟩
        · simp
        · simp
        · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one]
          have h1 : (1 : ℝ) * -D + (T / 2) ^ 2 = Δ / 4 := by dsimp [Δ]; ring
          rw [h1, hzero]; ring
      · left
        let δ : ℝ := Real.sqrt Δ
        have hδ : 0 < δ := Real.sqrt_pos.mpr hpos
        have hδ2 : δ ^ 2 = Δ := Real.sq_sqrt hpos.le
        refine ⟨(T + δ) / 2, (T - δ) / 2, by linarith, ?_, ?_, ?_, ?_⟩
        · intro h1
          have hprod : ((T + δ) / 2) * ((T - δ) / 2) = D := by
            have : ((T + δ) / 2) * ((T - δ) / 2) = (T ^ 2 - δ ^ 2) / 4 := by ring
            rw [this, hδ2]; dsimp [Δ]; ring
          rw [h1, zero_mul] at hprod
          exact hD0 hprod.symm
        · intro h2
          have hprod : ((T + δ) / 2) * ((T - δ) / 2) = D := by
            have : ((T + δ) / 2) * ((T - δ) / 2) = (T ^ 2 - δ ^ 2) / 4 := by ring
            rw [this, hδ2]; dsimp [Δ]; ring
          rw [h2, mul_zero] at hprod
          exact hD0 hprod.symm
        · simp; ring
        · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one]
          have h1 : ((T + δ) / 2 - 0) * (0 - (T - δ) / 2) = -(T ^ 2 - δ ^ 2) / 4 := by ring
          rw [h1, hδ2]; dsimp [Δ]; ring
    have hD_pos : 0 < D := by
      by_contra hDle
      apply hspec
      have hD_neg : D < 0 := lt_of_le_of_ne (not_lt.mp hDle) hD0
      rw [hasNonzeroRealPartEigenvalues_iff, hT0]
      left
      let r : ℝ := Real.sqrt (-D)
      have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hD_neg)
      have hr2 : r ^ 2 = -D := Real.sq_sqrt (neg_nonneg.mpr hD_neg.le)
      refine ⟨r, -r, by linarith, hr.ne', neg_ne_zero.mpr hr.ne', by simp, ?_⟩
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hr2
    subst hT0
    let β : ℝ := Real.sqrt D
    have hβ : 0 < β := Real.sqrt_pos.mpr hD_pos
    have hβ2 : β ^ 2 = D := Real.sq_sqrt hD_pos.le
    let φ : ℝ → ℝ := fun t ↦ (t / (2 * β)) * Real.sin (β * t)
    have hφ_d1_pt : ∀ t : ℝ, HasDerivAt φ
        (Real.sin (β * t) / (2 * β) + (t / 2) * Real.cos (β * t)) t := by
      intro t
      have hlin : HasDerivAt (fun u : ℝ ↦ u / (2 * β)) (1 / (2 * β)) t := by
        simpa using (hasDerivAt_id t).div_const (2 * β)
      have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (β * u)) (Real.cos (β * t) * β) t := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_sin (β * t)).comp t ((hasDerivAt_id t).const_mul β)
      convert hlin.mul hsin using 1
      field_simp [hβ.ne']
    have hφ_d1 : deriv φ = fun t ↦ Real.sin (β * t) / (2 * β) + (t / 2) * Real.cos (β * t) := by
      funext t; exact (hφ_d1_pt t).deriv
    have hφ_d2_pt : ∀ t : ℝ, HasDerivAt (deriv φ)
        (Real.cos (β * t) - β * (t / 2) * Real.sin (β * t)) t := by
      intro t
      rw [hφ_d1]
      have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (β * u)) (Real.cos (β * t) * β) t := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_sin (β * t)).comp t ((hasDerivAt_id t).const_mul β)
      have hlin : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (β * u)) (-Real.sin (β * t) * β) t := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_cos (β * t)).comp t ((hasDerivAt_id t).const_mul β)
      convert (hsin.div_const (2 * β)).add (hlin.mul hcos) using 1
      field_simp [hβ.ne']
      ring
    have hφ_pert : IsSecondOrderPerturbedSolution 0 D 1 φ := by
      refine ⟨fun t ↦ (hφ_d1_pt t).differentiableAt, fun t ↦ (hφ_d2_pt t).differentiableAt,
        fun t ↦ ?_⟩
      rw [(hφ_d2_pt t).deriv, ← hβ2]
      have heq : Real.cos (β * t) - β * (t / 2) * Real.sin (β * t) - 0 * deriv φ t +
          β ^ 2 * φ t = Real.cos (β * t) := by
        dsimp [φ]
        field_simp [hβ.ne']
        ring
      rw [heq]
      exact Real.abs_cos_le_one _
    obtain ⟨x, ⟨hx1, hx2, hxeq⟩, hxbound⟩ := hK 1 zero_lt_one φ hφ_pert
    let E : ℝ → ℝ := fun s ↦ β ^ 2 * x s ^ 2 + deriv x s ^ 2
    have hE_deriv : ∀ s : ℝ, HasDerivAt E 0 s := by
      intro s
      have hd1 : HasDerivAt (fun u ↦ x u ^ 2) (2 * x s * deriv x s) s := by
        convert (hx1 s).hasDerivAt.mul (hx1 s).hasDerivAt using 1
        · ext u; simp [sq]
        · ring
      have hd2 : HasDerivAt (fun u ↦ deriv x u ^ 2) (2 * deriv x s * deriv (deriv x) s) s := by
        convert (hx2 s).hasDerivAt.mul (hx2 s).hasDerivAt using 1
        · ext u; simp [sq]
        · ring
      convert (hd1.const_mul (β ^ 2)).add hd2 using 1
      have hlin : β ^ 2 * (2 * x s * deriv x s) + 2 * deriv x s * deriv (deriv x) s =
          2 * deriv x s * (deriv (deriv x) s - 0 * deriv x s + β ^ 2 * x s) := by ring
      rw [hlin, hβ2, hxeq s, mul_zero]
    have hE_const : ∀ t : ℝ, E t = E 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
        (fun s ↦ (hE_deriv s).deriv) t 0
    have hx_bound : ∀ t : ℝ, |x t| ≤ Real.sqrt (E 0) / β := by
      intro t
      have hsq : (β * |x t|) ^ 2 ≤ E 0 := by
        rw [← hE_const t]
        dsimp [E]
        have : (β * |x t|) ^ 2 = β ^ 2 * x t ^ 2 := by
          rw [mul_pow, sq_abs]
        linarith [sq_nonneg (deriv x t)]
      have hE0_nn : 0 ≤ E 0 := by
        dsimp [E]; positivity
      have hle : β * |x t| ≤ Real.sqrt (E 0) := by
        rw [← Real.sqrt_sq (mul_nonneg hβ.le (abs_nonneg _))]
        exact Real.sqrt_le_sqrt hsq
      exact (le_div_iff₀' hβ).mpr hle
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((max K 0 + Real.sqrt (E 0) / β + 1) * (2 * β) ^ 2 / Real.pi)
    let t : ℝ := ((4 * n + 1 : ℕ) : ℝ) * Real.pi / (2 * β)
    have hβt : β * t = ((2 * n : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      dsimp [t]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hβ.ne']
      ring
    have hsin1 : Real.sin (β * t) = 1 := by
      rw [hβt, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, Even.neg_one_pow (even_two_mul n)]
    have hφt : φ t = t / (2 * β) := by
      dsimp [φ]; rw [hsin1, mul_one]
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_gt : max K 0 + Real.sqrt (E 0) / β + 1 < t / (2 * β) := by
      have hmul : (max K 0 + Real.sqrt (E 0) / β + 1) * (2 * β) ^ 2 < (n : ℝ) * Real.pi :=
        (div_lt_iff₀ Real.pi_pos).mp hn
      have hlt : (n : ℝ) * Real.pi < t * (2 * β) := by
        dsimp [t]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp [hβ.ne']
        nlinarith [Real.pi_pos]
      have hmul2 : (max K 0 + Real.sqrt (E 0) / β + 1) * (2 * β) * (2 * β) < t * (2 * β) := by
        linarith [show (max K 0 + Real.sqrt (E 0) / β + 1) * (2 * β) * (2 * β) =
          (max K 0 + Real.sqrt (E 0) / β + 1) * (2 * β) ^ 2 by ring]
      have ht_big : (max K 0 + Real.sqrt (E 0) / β + 1) * (2 * β) < t :=
        lt_of_mul_lt_mul_right hmul2 (mul_pos two_pos hβ).le
      exact (lt_div_iff₀ (mul_pos two_pos hβ)).mpr ht_big
    have hb : |t / (2 * β) - x t| ≤ max K 0 := by
      have := hxbound t; rw [mul_one, hφt] at this; exact le_trans this (le_max_left _ _)
    have htri := abs_add_le (t / (2 * β) - x t) (x t)
    rw [sub_add_cancel, abs_of_pos (div_pos ht_pos (mul_pos two_pos hβ))] at htri
    linarith [hx_bound t, hb, htri, ht_gt]

/-- Remark 5.1 (complex conjugate roots $\alpha \pm i\beta$ with $\alpha \ne 0$, $\beta > 0$):
$x''(t) - 2\alpha x'(t) + (\alpha^2 + \beta^2) x(t) = 0$ is Hyers-Ulam stable on $\mathbb{R}$ with
constant
$K = \frac{\sqrt{\beta^2 + (|\alpha| + \max\{1, \alpha^2 + \beta^2\})^2}}{|\alpha|\beta}$. -/
theorem secondOrder_husConstant_complex {α β : ℝ} (hα : α ≠ 0) (hβ : 0 < β) :
    IsSecondOrderHUSWithConstant (2 * α) (α ^ 2 + β ^ 2)
      (Real.sqrt (β ^ 2 + (|α| + max 1 (α ^ 2 + β ^ 2)) ^ 2) / (|α| * β)) := by
  have hbc : (α - 0) ^ 2 + 1 * (-(α ^ 2 + β ^ 2)) + β ^ 2 = 0 := by ring
  have h := isHUSWithConstant_complex (a := 0) (b := 1) (c := -(α ^ 2 + β ^ 2)) hα hβ hbc
  have hmat : !![(0 : ℝ), 1; -(α ^ 2 + β ^ 2), 2 * α - 0] =
      (!![0, 1; -(α ^ 2 + β ^ 2), 2 * α] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hab_pos : 0 < α ^ 2 + β ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg α) (sq_pos_of_pos hβ)
  have hnorm : |0 - α| + max |(1 : ℝ)| |-(α ^ 2 + β ^ 2)| =
      |α| + max 1 (α ^ 2 + β ^ 2) := by
    rw [zero_sub, abs_neg, abs_one, abs_neg, abs_of_pos hab_pos]
  rw [hmat, hnorm] at h
  exact secondOrder_isHUSWithConstant_of_companion h

/-- Remark 5.1 (repeated positive root $\lambda_1 = \lambda_2 = \lambda > 0$):
$x''(t) - 2\lambda x'(t) + \lambda^2 x(t) = 0$ is Hyers-Ulam stable on $\mathbb{R}$ with constant
$K = \max\left\{\frac{2\lambda + 1}{\lambda^2},\; \frac{\lambda + 2e^{-1}}{\lambda}\right\}$. -/
theorem secondOrder_husConstant_repeated_pos {lam : ℝ} (hlam : 0 < lam) :
    IsSecondOrderHUSWithConstant (2 * lam) (lam ^ 2)
      (max ((2 * lam + 1) / lam ^ 2) ((lam + 2 * Real.exp (-1)) / lam)) := by
  have hbc : (1 : ℝ) * (-lam ^ 2) + lam ^ 2 = 0 := by ring
  have h := isHUSWithConstant_repeated_pos (η := lam) (b := 1) (c := -lam ^ 2) (lam := lam)
    hlam hbc
  simp only [hlam.ne', hlam, ↓reduceIte] at h
  have hmat : !![lam - lam, (1 : ℝ); -lam ^ 2, lam + lam] =
      (!![0, 1; -lam ^ 2, 2 * lam] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  have hc1 : (lam + lam + |(1 : ℝ)|) / lam ^ 2 = (2 * lam + 1) / lam ^ 2 := by
    rw [abs_one]; ring
  have hc2 : (lam + |-lam ^ 2| + lam * (-1 + 2 * Real.exp (-lam / lam))) / lam ^ 2 =
      (lam + 2 * Real.exp (-1)) / lam := by
    rw [abs_neg, abs_of_pos (sq_pos_of_pos hlam)]
    have hexp : -lam / lam = -1 := by field_simp [hlam.ne']
    rw [hexp]
    field_simp [hlam.ne']
    ring
  rw [hmat, hc1, hc2] at h
  exact secondOrder_isHUSWithConstant_of_companion h

/-- Remark 5.1 (distinct opposite-sign roots $\lambda_1 > 0 > \lambda_2$):
$x''(t) - (\lambda_1 + \lambda_2) x'(t) + \lambda_1 \lambda_2 x(t) = 0$ is Hyers-Ulam stable on
$\mathbb{R}$ with constant
$K = \frac{|\lambda_2|(|\lambda_2| + 1)\max\{1, |\lambda_1|\} +
|\lambda_1|(|\lambda_1| + 1)\max\{|\lambda_2|, 1\}}
{|\lambda_1 \lambda_2|(\lambda_1 - \lambda_2)}$. -/
theorem secondOrder_husConstant_distinct_opposite_sign {l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : l₂ < 0) :
    IsSecondOrderHUSWithConstant (l₁ + l₂) (l₁ * l₂)
      ((|l₂| * (|l₂| + 1) * max 1 |l₁| + |l₁| * (|l₁| + 1) * max |l₂| 1) /
        (|l₁ * l₂| * (l₁ - l₂))) := by
  have hbc : (1 : ℝ) * (-(l₁ * l₂)) = (l₁ - 0) * (0 - l₂) := by ring
  have h := isHUSWithConstant_distinct_opposite_sign (a := 0) (b := 1) (c := -(l₁ * l₂))
    hl₁ hl₂ hbc
  have hmat : !![(0 : ℝ), 1; -(l₁ * l₂), l₁ + l₂ - 0] =
      (!![0, 1; -(l₁ * l₂), l₁ + l₂] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat] at h
  have hle : (1 / (l₁ - l₂)) *
      max ((|0 - l₂| + |(1 : ℝ)|) / l₁ + (|l₁ - 0| + |(1 : ℝ)|) / (-l₂))
        ((|-(l₁ * l₂)| + |l₁ - 0|) / l₁ + (|-(l₁ * l₂)| + |0 - l₂|) / (-l₂)) ≤
      (|l₂| * (|l₂| + 1) * max 1 |l₁| + |l₁| * (|l₁| + 1) * max |l₂| 1) /
        (|l₁ * l₂| * (l₁ - l₂)) := by
    have hsub : l₁ - l₂ ≠ 0 := (sub_pos.mpr (hl₂.trans hl₁)).ne'
    have hnl₂_pos : 0 < -l₂ := neg_pos.mpr hl₂
    have hnl₂ : -l₂ ≠ 0 := hnl₂_pos.ne'
    have hden_pos : 0 < l₁ * -l₂ := mul_pos hl₁ hnl₂_pos
    rw [zero_sub, sub_zero, abs_neg, abs_one, abs_neg, abs_mul, abs_of_pos hl₁, abs_of_neg hl₂]
    have h1 : (-l₂ + 1) / l₁ + (l₁ + 1) / (-l₂) =
        (-l₂ * (-l₂ + 1) * 1 + l₁ * (l₁ + 1) * 1) / (l₁ * -l₂) := by
      rw [div_add_div _ _ hl₁.ne' hnl₂]; congr 1; ring
    have h2 : (l₁ * -l₂ + l₁) / l₁ + (l₁ * -l₂ + -l₂) / (-l₂) =
        (-l₂ * (-l₂ + 1) * l₁ + l₁ * (l₁ + 1) * -l₂) / (l₁ * -l₂) := by
      rw [div_add_div _ _ hl₁.ne' hnl₂]; congr 1; ring
    rw [h1, h2, max_div_div_right hden_pos.le]
    have hpos1 : 0 < -l₂ * (-l₂ + 1) := mul_pos hnl₂_pos (by linarith)
    have hpos2 : 0 < l₁ * (l₁ + 1) := mul_pos hl₁ (by linarith)
    have hmax_le : max (-l₂ * (-l₂ + 1) * 1 + l₁ * (l₁ + 1) * 1)
        (-l₂ * (-l₂ + 1) * l₁ + l₁ * (l₁ + 1) * -l₂) ≤
        -l₂ * (-l₂ + 1) * max 1 l₁ + l₁ * (l₁ + 1) * max (-l₂) 1 := by
      refine max_le ?_ ?_
      · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left 1 l₁) hpos1.le)
          (mul_le_mul_of_nonneg_left (le_max_right (-l₂) 1) hpos2.le)
      · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 1 l₁) hpos1.le)
          (mul_le_mul_of_nonneg_left (le_max_left (-l₂) 1) hpos2.le)
    have hstep1 : 1 / (l₁ - l₂) *
        (max (-l₂ * (-l₂ + 1) * 1 + l₁ * (l₁ + 1) * 1)
          (-l₂ * (-l₂ + 1) * l₁ + l₁ * (l₁ + 1) * -l₂) / (l₁ * -l₂)) ≤
        1 / (l₁ - l₂) *
          ((-l₂ * (-l₂ + 1) * max 1 l₁ + l₁ * (l₁ + 1) * max (-l₂) 1) / (l₁ * -l₂)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hmax_le hden_pos.le)
        (one_div_nonneg.mpr (sub_pos.mpr (hl₂.trans hl₁)).le)
    have heq_rhs : 1 / (l₁ - l₂) *
        ((-l₂ * (-l₂ + 1) * max 1 l₁ + l₁ * (l₁ + 1) * max (-l₂) 1) / (l₁ * -l₂)) =
        (-l₂ * (-l₂ + 1) * max 1 l₁ + l₁ * (l₁ + 1) * max (-l₂) 1) /
          (l₁ * -l₂ * (l₁ - l₂)) := by
      field_simp [hsub, hl₁.ne', hnl₂]
    exact hstep1.trans_eq heq_rhs
  exact secondOrder_isHUSWithConstant_of_companion (h.mono hle)

/-- Remark 5.1 (distinct positive roots $\lambda_1 > \lambda_2 > 0$):
$x''(t) - (\lambda_1 + \lambda_2) x'(t) + \lambda_1 \lambda_2 x(t) = 0$ is Hyers-Ulam stable on
$\mathbb{R}$ with constant $K = \max\left\{\frac{\lambda_1 + \lambda_2 + 1}{\lambda_1 \lambda_2},
\;\frac{\lambda_1 \lambda_2 + 2\lambda_2 (\lambda_1 / \lambda_2)^{-\lambda_2 /
(\lambda_1 - \lambda_2)}}{\lambda_1 \lambda_2}\right\}$. -/
theorem secondOrder_husConstant_distinct_pos {l₁ l₂ : ℝ}
    (h12 : l₂ < l₁) (h2 : 0 < l₂) :
    IsSecondOrderHUSWithConstant (l₁ + l₂) (l₁ * l₂)
      (max ((l₁ + l₂ + 1) / (l₁ * l₂))
        ((l₁ * l₂ + 2 * l₂ * (l₁ / l₂) ^ (-l₂ / (l₁ - l₂))) / (l₁ * l₂))) := by
  have hbc : (1 : ℝ) * (-(l₁ * l₂)) = (l₁ - 0) * (0 - l₂) := by ring
  have h := isHUSWithConstant_distinct_pos_lt (a := 0) (b := 1) (c := -(l₁ * l₂)) h12 h2 h2 hbc
  have h1 : 0 < l₁ := h2.trans h12
  have hmat : !![(0 : ℝ), 1; -(l₁ * l₂), l₁ + l₂ - 0] =
      (!![0, 1; -(l₁ * l₂), l₁ + l₂] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hconst : max ((l₁ + l₂ + |(1 : ℝ)| - 0) / (l₁ * l₂))
      ((0 + |-(l₁ * l₂)| + 2 * (l₂ - 0) * ((l₁ - 0) / (l₂ - 0)) ^ (-l₂ / (l₁ - l₂))) /
        (l₁ * l₂)) =
      max ((l₁ + l₂ + 1) / (l₁ * l₂))
        ((l₁ * l₂ + 2 * l₂ * (l₁ / l₂) ^ (-l₂ / (l₁ - l₂))) / (l₁ * l₂)) := by
    rw [abs_one, abs_neg, abs_of_pos (mul_pos h1 h2)]
    simp only [sub_zero, zero_add]
  rw [hmat, hconst] at h
  exact secondOrder_isHUSWithConstant_of_companion h

/-- Remark 5.2 (triangular-matrix transfer via $u = x' - \lambda_1 x$): if the upper-triangular
system with $A = \begin{bmatrix} \lambda_1 & 1 \\ 0 & \lambda_2 \end{bmatrix}$ has Hyers-Ulam
stability constant $K$, then $x''(t) - (\lambda_1 + \lambda_2)x'(t) + \lambda_1\lambda_2 x(t) = 0$
is Hyers-Ulam stable on $\mathbb{R}$ with constant $K$. -/
theorem secondOrder_isHUSWithConstant_of_triangular {l₁ l₂ K : ℝ}
    (hK : IsHUSWithConstant !![l₁, 1; 0, l₂] K) :
    IsSecondOrderHUSWithConstant (l₁ + l₂) (l₁ * l₂) K := by
  rw [isHUSWithConstant_def] at hK
  intro ε hε φ ⟨hφ1, hφ2, hbound⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![l₁, 1; 0, l₂]
  let Φ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![φ t, deriv φ t - l₁ * φ t]
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ
      ![deriv φ t, deriv (deriv φ) t - l₁ * deriv φ t] t := fun t ↦
    hasDerivAt_vec2 (hφ1 t).hasDerivAt
      ((hφ2 t).hasDerivAt.sub ((hφ1 t).hasDerivAt.const_mul l₁))
  have hΦ_pert : IsPerturbedSolution A ε Φ := by
    rw [isPerturbedSolution_def]
    refine ⟨fun t ↦ (hΦ_deriv t).differentiableAt, fun t ↦ ?_⟩
    rw [(hΦ_deriv t).deriv]
    have hres : ![deriv φ t, deriv (deriv φ) t - l₁ * deriv φ t] - A.mulVec (Φ t) =
        ![0, deriv (deriv φ) t - (l₁ + l₂) * deriv φ t + (l₁ * l₂) * φ t] := by
      ext i
      fin_cases i
      · simp [A, Φ]; ring
      · simp [A, Φ]; ring
    rw [hres, norm_vec2_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero]
    exact max_le hε.le (hbound t)
  obtain ⟨X, hXsol, hXbound⟩ := hK ε hε Φ hΦ_pert
  rw [isSystemSolution_def] at hXsol
  let x : ℝ → ℝ := fun t ↦ X t 0
  have hx0_deriv : ∀ t : ℝ, HasDerivAt x (l₁ * X t 0 + X t 1) t := by
    intro t
    have hd : HasDerivAt (fun s ↦ X s 0) (A.mulVec (X t) 0) t :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
        (φ := fun _ ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t (hXsol t)
    convert hd using 1
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx_deriv_eq : deriv x = fun t ↦ l₁ * X t 0 + X t 1 := by
    funext t; exact (hx0_deriv t).deriv
  have hx1_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ X s 1) (l₂ * X t 1) t := by
    intro t
    have hd : HasDerivAt (fun s ↦ X s 1) (A.mulVec (X t) 1) t :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2)
        (φ := fun _ ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t (hXsol t)
    convert hd using 1
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨x, ⟨fun t ↦ (hx0_deriv t).differentiableAt, ?_, fun t ↦ ?_⟩, fun t ↦ ?_⟩
  · rw [hx_deriv_eq]
    exact fun t ↦ ((hx0_deriv t).differentiableAt.const_mul l₁).add (hx1_deriv t).differentiableAt
  · rw [hx_deriv_eq]
    have hd2 : HasDerivAt (fun s ↦ l₁ * X s 0 + X s 1)
        (l₁ * (l₁ * X t 0 + X t 1) + l₂ * X t 1) t :=
      ((hx0_deriv t).const_mul l₁).add (hx1_deriv t)
    rw [hd2.deriv]
    dsimp [x]
    ring
  · have hb := hXbound t
    rw [norm_vec2_eq] at hb
    exact le_trans (le_max_left _ _) hb

/-- Remark 5.2 (repeated positive root $\lambda > 0$ via triangular matrix):
$K = (1 + \lambda)/\lambda^2 = \|A^{-1}\|_\infty$ is the best HUS constant for
$A = \begin{bmatrix} \lambda & 1 \\ 0 & \lambda \end{bmatrix}$ and an HUS constant for
$x''(t) - 2\lambda x'(t) + \lambda^2 x(t) = 0$. -/
theorem secondOrder_triangular_repeated_pos {lam : ℝ} (hlam : 0 < lam) :
    IsBestHUSConstant !![lam, 1; 0, lam] ((1 + lam) / lam ^ 2) ∧
      IsSecondOrderHUSWithConstant (2 * lam) (lam ^ 2) ((1 + lam) / lam ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![lam, 1; 0, lam]
  have hdet : A.det = lam ^ 2 := by simp [A, Matrix.det_fin_two]; ring
  have hnorm : ‖A⁻¹‖ = (1 + lam) / lam ^ 2 := by
    rw [linfty_norm_inv_mat2_eq A, hdet]
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_of_pos hlam, abs_one, abs_zero, abs_of_pos (sq_pos_of_pos hlam)]
    rw [max_eq_left (by nlinarith)]
    ring
  have hbest := isBestHUSConstant_repeated_diagonal (b := 1) (c := 0) hlam.ne' (mul_zero 1)
  rw [hnorm] at hbest
  refine ⟨hbest, ?_⟩
  rw [isBestHUSConstant_def] at hbest
  have h2 := secondOrder_isHUSWithConstant_of_triangular hbest.1
  have hsum : lam + lam = 2 * lam := by ring
  have hprod : lam * lam = lam ^ 2 := by ring
  rwa [hsum, hprod] at h2

/-- Remark 5.2 (distinct same-sign roots via triangular matrix): if $\lambda_1 > \lambda_2 > 0$
or $0 > \lambda_1 > \lambda_2$, then $\|A^{-1}\|_\infty$ is the best HUS constant for
$A = \begin{bmatrix} \lambda_1 & 1 \\ 0 & \lambda_2 \end{bmatrix}$ and an HUS constant for
$x''(t) - (\lambda_1 + \lambda_2)x'(t) + \lambda_1\lambda_2 x(t) = 0$. -/
theorem secondOrder_triangular_distinct_same_sign {l₁ l₂ : ℝ}
    (hgt : l₂ < l₁) (hprod : 0 < l₁ * l₂) :
    IsBestHUSConstant !![l₁, 1; 0, l₂] ‖(!![l₁, 1; 0, l₂])⁻¹‖ ∧
      IsSecondOrderHUSWithConstant (l₁ + l₂) (l₁ * l₂) ‖(!![l₁, 1; 0, l₂])⁻¹‖ := by
  have hbc : (1 : ℝ) * 0 = (l₁ - l₁) * (l₁ - l₂) := by ring
  have hbest := isBestHUSConstant_distinct_same_sign_between (a := l₁) (b := 1) (c := 0)
    hgt hprod le_rfl hgt.le hbc
  have hmat : !![l₁, (1 : ℝ); 0, l₁ + l₂ - l₁] =
      (!![l₁, 1; 0, l₂] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat] at hbest
  refine ⟨hbest, ?_⟩
  rw [isBestHUSConstant_def] at hbest
  exact secondOrder_isHUSWithConstant_of_triangular hbest.1

/-- Remark 5.2 (distinct opposite-sign roots $\lambda_1 > 0 > \lambda_2$ via triangular matrix):
$x''(t) - (\lambda_1 + \lambda_2)x'(t) + \lambda_1\lambda_2 x(t) = 0$ is Hyers-Ulam stable on
$\mathbb{R}$ with constant $K = \frac{|\lambda_2|(\lambda_1 - \lambda_2 + 1) +
|\lambda_1|\max\{1, \lambda_1 - \lambda_2\}}{|\lambda_1 \lambda_2|(\lambda_1 - \lambda_2)}$. -/
theorem secondOrder_triangular_distinct_opposite_sign {l₁ l₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : l₂ < 0) :
    IsSecondOrderHUSWithConstant (l₁ + l₂) (l₁ * l₂)
      ((|l₂| * (l₁ - l₂ + 1) + |l₁| * max 1 (l₁ - l₂)) / (|l₁ * l₂| * (l₁ - l₂))) := by
  have hbc : (1 : ℝ) * 0 = (l₁ - l₁) * (l₁ - l₂) := by ring
  have h := isHUSWithConstant_distinct_opposite_sign (a := l₁) (b := 1) (c := 0) hl₁ hl₂ hbc
  have hmat : !![l₁, (1 : ℝ); 0, l₁ + l₂ - l₁] =
      (!![l₁, 1; 0, l₂] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat] at h
  have hle : (1 / (l₁ - l₂)) *
      max ((|l₁ - l₂| + |(1 : ℝ)|) / l₁ + (|l₁ - l₁| + |(1 : ℝ)|) / (-l₂))
        ((|(0 : ℝ)| + |l₁ - l₁|) / l₁ + (|(0 : ℝ)| + |l₁ - l₂|) / (-l₂)) ≤
      (|l₂| * (l₁ - l₂ + 1) + |l₁| * max 1 (l₁ - l₂)) / (|l₁ * l₂| * (l₁ - l₂)) := by
    have hsub_pos : 0 < l₁ - l₂ := sub_pos.mpr (hl₂.trans hl₁)
    have hnl₂_pos : 0 < -l₂ := neg_pos.mpr hl₂
    have hnl₂ : -l₂ ≠ 0 := hnl₂_pos.ne'
    have hden_pos : 0 < l₁ * -l₂ := mul_pos hl₁ hnl₂_pos
    rw [sub_self, abs_zero, abs_one, abs_of_pos hsub_pos, abs_mul, abs_of_pos hl₁, abs_of_neg hl₂]
    have h1 : (l₁ - l₂ + 1) / l₁ + (0 + 1) / (-l₂) =
        (-l₂ * (l₁ - l₂ + 1) + l₁ * 1) / (l₁ * -l₂) := by
      rw [div_add_div _ _ hl₁.ne' hnl₂]; congr 1; ring
    have h2 : (0 + 0) / l₁ + (0 + (l₁ - l₂)) / (-l₂) =
        (l₁ * (l₁ - l₂)) / (l₁ * -l₂) := by
      rw [div_add_div _ _ hl₁.ne' hnl₂]; congr 1; ring
    rw [h1, h2, max_div_div_right hden_pos.le]
    have hmax_le : max (-l₂ * (l₁ - l₂ + 1) + l₁ * 1) (l₁ * (l₁ - l₂)) ≤
        -l₂ * (l₁ - l₂ + 1) + l₁ * max 1 (l₁ - l₂) := by
      refine max_le ?_ ?_
      · have := mul_le_mul_of_nonneg_left (le_max_left 1 (l₁ - l₂)) hl₁.le
        linarith
      · have h1m := mul_le_mul_of_nonneg_left (le_max_right 1 (l₁ - l₂)) hl₁.le
        have hpos : 0 ≤ -l₂ * (l₁ - l₂ + 1) := mul_nonneg hnl₂_pos.le (by linarith)
        linarith
    have hstep1 : 1 / (l₁ - l₂) *
        (max (-l₂ * (l₁ - l₂ + 1) + l₁ * 1) (l₁ * (l₁ - l₂)) / (l₁ * -l₂)) ≤
        1 / (l₁ - l₂) * ((-l₂ * (l₁ - l₂ + 1) + l₁ * max 1 (l₁ - l₂)) / (l₁ * -l₂)) := by
      gcongr
    have heq_rhs : 1 / (l₁ - l₂) *
        ((-l₂ * (l₁ - l₂ + 1) + l₁ * max 1 (l₁ - l₂)) / (l₁ * -l₂)) =
        (-l₂ * (l₁ - l₂ + 1) + l₁ * max 1 (l₁ - l₂)) / (l₁ * -l₂ * (l₁ - l₂)) := by
      field_simp [hsub_pos.ne', hl₁.ne', hnl₂]
    exact hstep1.trans_eq heq_rhs
  exact secondOrder_isHUSWithConstant_of_triangular (h.mono hle)

/-- Example 5.3, system 1: $A = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$
($\lambda_1 = 3 > a = 2 > \lambda_2 = 1$) has best HUS constant $K = \|A^{-1}\|_\infty = 1$. -/
theorem example_matrix_1 :
    ‖(!![(2 : ℝ), 1; 1, 2])⁻¹‖ = 1 ∧ IsBestHUSConstant !![(2 : ℝ), 1; 1, 2] 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
  have hdet : A.det = 3 := by simp [A, Matrix.det_fin_two]; norm_num
  have hnorm : ‖A⁻¹‖ = 1 := by
    rw [linfty_norm_inv_mat2_eq A, hdet]
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hbest := isBestHUSConstant_distinct_same_sign_between (a := 2) (b := 1) (c := 1)
    (l₁ := 3) (l₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmat : !![(2 : ℝ), 1; 1, 3 + 1 - 2] = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  rw [hmat, hnorm] at hbest
  exact ⟨hnorm, hbest⟩

/-- Example 5.3, system 2: $A = \begin{bmatrix} 0 & 1 \\ -2 & 3 \end{bmatrix}$
($\lambda_1 = 2 > \lambda_2 = 1 > a = 0$) has best HUS constant $K = \|A^{-1}\|_\infty = 2$. -/
theorem example_matrix_2 :
    ‖(!![(0 : ℝ), 1; -2, 3])⁻¹‖ = 2 ∧ IsBestHUSConstant !![(0 : ℝ), 1; -2, 3] 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; -2, 3]
  have hdet : A.det = 2 := by simp [A, Matrix.det_fin_two]
  have hnorm : ‖A⁻¹‖ = 2 := by
    rw [linfty_norm_inv_mat2_eq A, hdet]
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [isBestHUSConstant_def]
  refine ⟨hnorm, ?_, fun K' hK' ↦ hnorm ▸ husConstant_ge_norm_inv hK'⟩
  have h := isHUSWithConstant_distinct_pos_lt (a := 0) (b := 1) (c := -2) (l₁ := 2) (l₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmat : !![(0 : ℝ), 1; -2, 2 + 1 - 0] = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  have hval : max ((2 + 1 + |(1 : ℝ)| - 0) / (2 * 1))
      ((0 + |(-2 : ℝ)| + 2 * (1 - 0) * ((2 - 0) / (1 - 0)) ^ ((-1 : ℝ) / (2 - 1))) /
        (2 * 1)) = 2 := by
    norm_num [Real.rpow_neg_one]
  rwa [hmat, hval] at h

/-- Example 5.3, system 3: $A = \begin{bmatrix} 3 & 1 \\ -2 & 0 \end{bmatrix}$
($a = 3 > \lambda_1 = 2 > \lambda_2 = 1$) has best HUS constant $K = \|A^{-1}\|_\infty = 5/2$. -/
theorem example_matrix_3 :
    ‖(!![(3 : ℝ), 1; -2, 0])⁻¹‖ = 5 / 2 ∧ IsBestHUSConstant !![(3 : ℝ), 1; -2, 0] (5 / 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(3 : ℝ), 1; -2, 0]
  have hdet : A.det = 2 := by simp [A, Matrix.det_fin_two]
  have hnorm : ‖A⁻¹‖ = 5 / 2 := by
    rw [linfty_norm_inv_mat2_eq A, hdet]
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [isBestHUSConstant_def]
  refine ⟨hnorm, ?_, fun K' hK' ↦ hnorm ▸ husConstant_ge_norm_inv hK'⟩
  have h := isHUSWithConstant_distinct_pos_gt (a := 3) (b := 1) (c := -2) (l₁ := 2) (l₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmat : !![(3 : ℝ), 1; -2, 2 + 1 - 3] = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  have hval : max ((2 + 1 + |(1 : ℝ)| - 3 +
        2 * (3 - 2) * ((3 - 1) / (3 - 2)) ^ ((-1 : ℝ) / (2 - 1))) / (2 * 1))
      ((3 + |(-2 : ℝ)|) / (2 * 1)) = 5 / 2 := by
    norm_num [Real.rpow_neg_one]
  rwa [hmat, hval] at h

/-- Example 5.3, system 4: $A = \begin{bmatrix} 2 & -1 \\ 3 & -2 \end{bmatrix}$
($\lambda_1 = 1 > 0 > \lambda_2 = -1$) has best HUS constant $K = \|A^{-1}\|_\infty = 5$. -/
theorem example_matrix_4 :
    ‖(!![(2 : ℝ), -1; 3, -2])⁻¹‖ = 5 ∧ IsBestHUSConstant !![(2 : ℝ), -1; 3, -2] 5 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), -1; 3, -2]
  have hdet : A.det = -1 := by simp [A, Matrix.det_fin_two]; norm_num
  have hnorm : ‖A⁻¹‖ = 5 := by
    rw [linfty_norm_inv_mat2_eq A, hdet]
    simp only [A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [isBestHUSConstant_def]
  refine ⟨hnorm, ?_, fun K' hK' ↦ hnorm ▸ husConstant_ge_norm_inv hK'⟩
  have h := isHUSWithConstant_distinct_opposite_sign (a := 2) (b := -1) (c := 3)
    (l₁ := 1) (l₂ := -1) (by norm_num) (by norm_num) (by norm_num)
  have hmat : !![(2 : ℝ), -1; 3, 1 + -1 - 2] = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hval : (1 / (1 - (-1 : ℝ))) *
      max ((|2 - (-1 : ℝ)| + |(-1 : ℝ)|) / 1 + (|1 - (2 : ℝ)| + |(-1 : ℝ)|) / (-(-1 : ℝ)))
        ((|(3 : ℝ)| + |1 - (2 : ℝ)|) / 1 + (|(3 : ℝ)| + |2 - (-1 : ℝ)|) / (-(-1 : ℝ))) = 5 := by
    norm_num
  rwa [hmat, hval] at h

end Papers.arxiv_2203_13065

end
