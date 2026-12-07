module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Jeffers, Jeffery W. Lyons,
   "Solutions of the Variational Equation for an nth Order Boundary Value Problem with an
   Integral Boundary Condition", arXiv:2209.08164, https://arxiv.org/abs/2209.08164. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08164.PeanoIVP
public import Papers.arxiv_2209_08164.ContinuousDependence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Genuine-Carrier Counterexamples for Compiled TeX Errata (`arXiv:2209.08164`)

Constructive counterexamples on genuine ODE and BVP instances demonstrating the four
mathematical discrepancies in `main.tex` logged in
`README.md#formalization-notes`:
1. `erratum1_overdetermined_false` (`main.tex:72, 90-91`): using upper derivative index `m_j`
   instead of `m_j - 1` imposes `n + k > n` conditions and yields an inconsistent BVP even for
   `n = 2, k = 2, m = (1, 1), y'' = 0` on `(0, 5)` with `0 < 1 < 2 < 3 < 4 < 5`.
2. `erratum2_peano_shift_counterexample` (`main.tex:147, 149`, Theorem 2.1 parts `(b)` and `(c)`):
   `main.tex` prints `-y^{(i)}(x_0)` instead of `-y^{(i+1)}(x_0)`, which fails for
   `n = 2, y'' = 0, c = (1, 0)` where `y(x) = 1` and `β(x) = 0 ≠ -1 = -y^{(0)}(x_0)`.
3. `erratum3_contdep_fixed_iv_nonunique` (`main.tex:186`, Theorem 2.2): Condition `(iv)` stated
   only at a fixed tuple `(x_1, …, x_k, c, d, p)` (without local `(iv)` or `(v)`) does not imply
   uniqueness of `y_δ` at arbitrarily close perturbed boundary data `(t_1, …, t_k, ξ, Δ, ρ)`.
4. `erratum4_integral_limit_sign_counterexample` (`main.tex:234, 240`, Theorem 3.1 parts `(c)` and
   `(d)`): differentiating `∫_c^d p u(x) dx` wrt `c` and `d` yields `+p u(c)` and `-p u(d)` on the
   right-hand side, opposite to `-p u(c)` and `+p u(d)` in `main.tex`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2209_08164

/-! ### 1. Erratum 1: Upper Derivative Index `m_j` vs `m_j - 1` (`main.tex:72, 90-91`) -/

/-- For `n = 2`, `k = 2`, `m = (1, 1)`, `y'' = 0` on `(0, 5)`, `x = (1, 2)`, `c = 3`, `d = 4`,
`p = 1` (satisfying `2 ≤ k ≤ n` and `0 < x₁ < x₂ < c < d < 5`), imposing the boundary conditions
for `0 ≤ i ≤ m_j` (`y(1) = 0, y'(1) = 0, y(2) + ∫_3^4 y = 1, y'(2) + ∫_3^4 y = 1`) has no
solution on `(0, 5)`. -/
theorem erratum1_overdetermined_false :
    let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    let x : Fin 2 → ℝ := ![1, 2]
    ((0 : ℝ) < x 0 ∧ x 0 < x 1 ∧ x 1 < 3 ∧ (3 : ℝ) < 4 ∧ (4 : ℝ) < 5) ∧
    ¬ ∃ y : ℝ → ℝ,
      IsNthOrderODESol 2 f 0 5 y ∧
      (iteratedDeriv 0 y (x 0) = 0 ∧ iteratedDeriv 1 y (x 0) = 0) ∧
      (iteratedDeriv 0 y (x 1) + ∫ s in (3 : ℝ)..4, 1 * y s = 1 ∧
        iteratedDeriv 1 y (x 1) + ∫ s in (3 : ℝ)..4, 1 * y s = 1) := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  rintro ⟨y, hy, ⟨hy0, hy1⟩, ⟨hy2, _⟩⟩
  have hI : SatisfiesCondI 2 (fun _ _ ↦ (0 : ℝ)) 0 5 := continuousOn_const
  have hII : SatisfiesCondII 2 (fun _ _ ↦ (0 : ℝ)) 0 5 :=
    ⟨fun _ _ _ ↦ 0, fun _ ↦ continuousOn_const, fun _ _ _ v ↦ hasDerivAt_const (v _) 0⟩
  have hzero : IsNthOrderODESol 2 (fun _ _ ↦ (0 : ℝ)) 0 5 0 := by
    rw [isNthOrderODESol_iff]
    exact ⟨contDiffOn_const, fun s _ ↦ by simp⟩
  have hjet : jetVec 2 y ((![1, 2] : Fin 2 → ℝ) 0) = jetVec 2 0 ((![1, 2] : Fin 2 → ℝ) 0) := by
    ext i
    fin_cases i
    · simpa [jetVec_apply] using hy0
    · simpa [jetVec_apply] using hy1
  have heq : EqOn y 0 (Ioo 0 5) :=
    ivp_unique_on_Ioo hI hII (by norm_num : (![1, 2] : Fin 2 → ℝ) 0 ∈ Ioo 0 5) hy hzero hjet
  have hy_x1 : y ((![1, 2] : Fin 2 → ℝ) 1) = 0 := heq (by norm_num)
  have hint0 : ∫ s in (3 : ℝ)..4, 1 * y s = 0 := by
    have hcongr : ∫ s in (3 : ℝ)..4, 1 * y s = ∫ _ in (3 : ℝ)..4, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at hs
      have hs_mem : s ∈ Ioo (0 : ℝ) 5 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp [heq hs_mem]
    rw [hcongr, intervalIntegral.integral_zero]
  simp only [iteratedDeriv_zero] at hy2
  linarith

/-! ### 2. Erratum 2: Missing `+1` Shift in Theorem 2.1 `(b)`–`(c)` (`main.tex:147, 149`) -/

/-- For `n = 2`, `f(x, v) = 0` on `(0, 4)`, `x₀ = 1`, `c = (1, 0)`, Conditions `(i)–(iii)` hold
and the IVP solution is identically `1`, so `β(x) = ∂y/∂x₀(x) = 0`, `α₀(x) = ∂y/∂c₀(x) = 1`, and
`α₁(x) = ∂y/∂c₁(x) = x - 1`, refuting the printed formulas `β^{(0)}(x₀) = -y^{(0)}(x₀) = -1` and
`β(x) = -∑_{i=0}^1 y^{(i)}(x₀) α_i(x) = -1`. -/
theorem erratum2_peano_shift_counterexample :
    let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    let c : Fin 2 → ℝ := ![1, 0]
    SatisfiesCondI 2 f 0 4 ∧
    SatisfiesCondII 2 f 0 4 ∧
    SatisfiesCondIII 2 f 0 4 ∧
    betaSol 2 f 0 4 1 c 1 ≠ -iteratedDeriv 0 (ivpSol 2 f 0 4 1 c) 1 ∧
      betaSol 2 f 0 4 1 c 1 ≠
        -∑ i : Fin 2,
          iteratedDeriv (i : ℕ) (ivpSol 2 f 0 4 1 c) 1 * alphaSol 2 f 0 4 1 c i 1 := by
  dsimp only
  have hI : SatisfiesCondI 2 (fun _ _ ↦ (0 : ℝ)) 0 4 := continuousOn_const
  have hII : SatisfiesCondII 2 (fun _ _ ↦ (0 : ℝ)) 0 4 :=
    ⟨fun _ _ _ ↦ 0, fun _ ↦ continuousOn_const, fun _ _ _ v ↦ hasDerivAt_const (v _) 0⟩
  have hIII : SatisfiesCondIII 2 (fun _ _ ↦ (0 : ℝ)) 0 4 := by
    intro t₀ _ γ
    let sol : ℝ → ℝ := fun s ↦ γ 0 + γ 1 * (s - t₀)
    have hd1 : deriv sol = fun _ ↦ γ 1 := by
      ext s
      have h := ((hasDerivAt_id' s).sub_const t₀ |>.const_mul (γ 1)).const_add (γ 0)
      simp [sol]
    refine ⟨sol, ?_, ?_⟩
    · rw [isNthOrderODESol_iff]
      refine ⟨contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)),
        fun s _ ↦ ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
    · ext i
      fin_cases i
      · simp [jetVec_apply, sol]
      · simp [jetVec_apply, iteratedDeriv_one, hd1]
  have hlin_sol : ∀ (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 4) (γ : Fin 2 → ℝ),
      EqOn (ivpSol 2 (fun _ _ ↦ 0) 0 4 t₀ γ) (fun s ↦ γ 0 + γ 1 * (s - t₀)) (Ioo 0 4) := by
    intro t₀ ht₀ γ
    let sol : ℝ → ℝ := fun s ↦ γ 0 + γ 1 * (s - t₀)
    have hd1 : deriv sol = fun _ ↦ γ 1 := by
      ext s
      have h := ((hasDerivAt_id' s).sub_const t₀ |>.const_mul (γ 1)).const_add (γ 0)
      simp [sol]
    have h1 : IsNthOrderODESol 2 (fun _ _ ↦ (0 : ℝ)) 0 4 sol := by
      rw [isNthOrderODESol_iff]
      refine ⟨contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)),
        fun s _ ↦ ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
    have heq := eqOn_ivpSol_of_isNthOrderODESol hI hII hIII ht₀ h1
    have hjet : jetVec 2 sol t₀ = γ := by
      ext i
      fin_cases i
      · simp [jetVec_apply, sol]
      · simp [jetVec_apply, iteratedDeriv_one, hd1]
    rw [hjet] at heq
    intro s hs
    exact (heq hs).symm
  have hβ : betaSol 2 (fun _ _ ↦ 0) 0 4 1 ![1, 0] 1 = 0 := by
    have hev : (fun t₀ : ℝ ↦ ivpSol 2 (fun _ _ ↦ 0) 0 4 t₀ ![1, 0] 1) =ᶠ[𝓝 (1 : ℝ)]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 4)]
        with t₀ ht₀
      simpa using hlin_sol t₀ ht₀ ![1, 0] (by norm_num)
    have hd_beta := (peano_part_b (by norm_num) hI hII hIII (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
      ![1, 0]).1 1 (by norm_num)
    have hd_zero := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev
    exact hd_beta.unique hd_zero
  have hα0 : alphaSol 2 (fun _ _ ↦ 0) 0 4 1 ![1, 0] 0 1 = 1 := by
    have heq : (fun s : ℝ ↦ ivpSol 2 (fun _ _ ↦ 0) 0 4 1
        (Function.update (![1, 0] : Fin 2 → ℝ) 0 s) 1) = id := by
      ext s
      have h := hlin_sol 1 (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
        (Function.update (![1, 0] : Fin 2 → ℝ) 0 s) (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
      simpa using h
    have hd_alpha := (peano_part_a (by norm_num) hI hII hIII (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
      ![1, 0] 0).1 1 (by norm_num)
    rw [heq] at hd_alpha
    exact hd_alpha.unique (hasDerivAt_id' 1)
  have hα1 : alphaSol 2 (fun _ _ ↦ 0) 0 4 1 ![1, 0] 1 1 = 0 := by
    have heq : (fun s : ℝ ↦ ivpSol 2 (fun _ _ ↦ 0) 0 4 1
        (Function.update (![1, 0] : Fin 2 → ℝ) 1 s) 1) = fun _ ↦ 1 := by
      ext s
      have h := hlin_sol 1 (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
        (Function.update (![1, 0] : Fin 2 → ℝ) 1 s) (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
      simpa using h
    have hd_alpha := (peano_part_a (by norm_num) hI hII hIII (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
      ![1, 0] 1).1 1 (by norm_num)
    rw [heq] at hd_alpha
    exact hd_alpha.unique (hasDerivAt_const ((![1, 0] : Fin 2 → ℝ) 1) (1 : ℝ))
  have hy0 : iteratedDeriv 0 (ivpSol 2 (fun _ _ ↦ 0) 0 4 1 ![1, 0]) 1 = 1 := by
    simpa using hlin_sol 1 (by norm_num : (1 : ℝ) ∈ Ioo 0 4) ![1, 0]
      (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
  have hy1 : iteratedDeriv 1 (ivpSol 2 (fun _ _ ↦ 0) 0 4 1 ![1, 0]) 1 = 0 := by
    have hev : ivpSol 2 (fun _ _ ↦ 0) 0 4 1 ![1, 0] =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 4)]
        with s hs
      simpa using hlin_sol 1 (by norm_num : (1 : ℝ) ∈ Ioo 0 4) ![1, 0] hs
    rw [iteratedDeriv_one, hev.deriv_eq, deriv_const]
  refine ⟨hI, hII, hIII, ?_, ?_⟩
  · rw [hβ, hy0]; norm_num
  · rw [hβ, Fin.sum_univ_two]
    simp [hy0, hy1, hα0, hα1]

/-! ### 3. Erratum 3: Fixed-Tuple `(iv)` vs Perturbed Uniqueness (`main.tex:186`) -/

private lemma cubic_depressed_unique {s : ℝ} (hs : 0 < s) {b₁ b₂ : ℝ}
    (h : b₁ + 2 * s * b₁ ^ 3 = b₂ + 2 * s * b₂ ^ 3) : b₁ = b₂ := by
  by_contra hne
  have hdiff : (b₁ - b₂) * (1 + 2 * s * (b₁ ^ 2 + b₁ * b₂ + b₂ ^ 2)) = 0 := by
    linear_combination h
  have hsq_pos : 0 < b₁ ^ 2 + b₁ * b₂ + b₂ ^ 2 := by
    have : 4 * (b₁ ^ 2 + b₁ * b₂ + b₂ ^ 2) = (2 * b₁ + b₂) ^ 2 + 3 * b₂ ^ 2 := by ring
    by_cases hb2 : b₂ = 0
    · rw [hb2] at hne ⊢; nlinarith [sq_pos_of_ne_zero hne]
    · nlinarith [sq_nonneg (2 * b₁ + b₂), sq_pos_of_ne_zero hb2]
  have hfac_pos : 0 < 1 + 2 * s * (b₁ ^ 2 + b₁ * b₂ + b₂ ^ 2) := by positivity
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact hne (sub_eq_zero.mp h0)
  · linarith

private lemma cubic_depressed_exists {s : ℝ} (hs : 0 < s) (v₁ : ℝ) :
    ∃ b : ℝ, b + 2 * s * b ^ 3 = v₁ := by
  let R := |v₁| + 1
  have hR_pos : 0 < R := by positivity
  have hle : (-R) + 2 * s * (-R) ^ 3 ≤ v₁ := by
    have h1 : 2 * s * (-R) ^ 3 ≤ 0 := by
      have : (-R) ^ 3 = -(R ^ 3) := by ring
      nlinarith [pow_pos hR_pos 3]
    linarith [neg_abs_le v₁]
  have hge : v₁ ≤ R + 2 * s * R ^ 3 := by
    have h1 : 0 ≤ 2 * s * R ^ 3 := by positivity
    linarith [le_abs_self v₁]
  have hcont : Continuous (fun b : ℝ ↦ b + 2 * s * b ^ 3) := by fun_prop
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hle, hge⟩
  exact ⟨b, hb⟩

/-- For `n = 2`, `y'' = 2 b(x, y')^3` on `(0, 4)` (where `b + 2 x b^3 = y'`), with
`(x₁, x₂) = (1/2, 1)` and `(c, d, p) = (2, 3, -1/4)` (strictly satisfying
`0 < x₁ < x₂ < c < d < 4`), Conditions `(i)–(iii)` hold on `(0, 4)`, Condition `(iv)` holds
at `(x, c, d, p)` (since `(y(1) - (1/4) ∫_2^3 y(s) ds) - (3/4) y(1/2) = -(37/48) b^3` uniquely
determines `(a, b)`), and `y ≡ 0` solves the ODE and boundary conditions `(0, 0)` at
`(x, c, d, p)`, yet for every `δ > 0`, choosing `b > 0` small and
`ρ = -((1/2) b + (3/4) b^3) / (2 b + (73/12) b^3)` within `δ` of `-1/4` yields two distinct
solutions (`0` and `a + b s + b^3 s^2`) with identical boundary values `0`. -/
theorem erratum3_contdep_fixed_iv_nonunique :
    ∃ f : ℝ → (Fin 2 → ℝ) → ℝ,
      let m : Fin 2 → ℕ := fun _ ↦ 1
      let x : Fin 2 → ℝ := ![1 / 2, 1]
      ((0 : ℝ) < x 0 ∧ x 0 < x 1 ∧ x 1 < 2 ∧ (2 : ℝ) < 3 ∧ (3 : ℝ) < 4) ∧
      SatisfiesCondI 2 f 0 4 ∧
      SatisfiesCondII 2 f 0 4 ∧
      SatisfiesCondIII 2 f 0 4 ∧
      SatisfiesCondIV 2 f 0 4 2 le_rfl m x 2 3 (-1 / 4) ∧
      IsNthOrderODESol 2 f 0 4 0 ∧
      SatisfiesBoundaryConds 2 le_rfl m x 2 3 (-1 / 4) 0 0 ∧
        ∀ δ > 0, ∃ (t : Fin 2 → ℝ) (ξ Δ ρ : ℝ) (y₁ y₂ : ℝ → ℝ),
          dist t x < δ ∧ dist ξ 2 < δ ∧ dist Δ 3 < δ ∧ dist ρ (-1 / 4) < δ ∧
          IsNthOrderODESol 2 f 0 4 y₁ ∧ IsNthOrderODESol 2 f 0 4 y₂ ∧
          SatisfiesBoundaryConds 2 le_rfl m t ξ Δ ρ 0 y₁ ∧
          SatisfiesBoundaryConds 2 le_rfl m t ξ Δ ρ 0 y₂ ∧
          ¬ EqOn y₁ y₂ (Ioo 0 4) := by
  let bFn : ℝ × ℝ → ℝ := fun q ↦
    if hq : 0 < q.1 then Classical.choose (cubic_depressed_exists hq q.2) else 0
  have hbFn_spec : ∀ {s : ℝ} (hs : 0 < s) (v₁ : ℝ),
      bFn (s, v₁) + 2 * s * (bFn (s, v₁)) ^ 3 = v₁ := by
    intro s hs v₁
    simp only [bFn, hs, ↓reduceDIte]
    exact Classical.choose_spec (cubic_depressed_exists hs v₁)
  have hbFn_eq : ∀ {s : ℝ} (hs : 0 < s) (b : ℝ), bFn (s, b + 2 * s * b ^ 3) = b := by
    intro s hs b
    exact cubic_depressed_unique hs (hbFn_spec hs (b + 2 * s * b ^ 3))
  have hbFn_diff_id : ∀ {s₀ : ℝ} (hs₀ : 0 < s₀) (v₀ : ℝ) {s : ℝ} (hs : 0 < s) (v₁ : ℝ),
      (bFn (s, v₁) - bFn (s₀, v₀)) *
        (1 + 2 * s * ((bFn (s, v₁)) ^ 2 + bFn (s, v₁) * bFn (s₀, v₀) + (bFn (s₀, v₀)) ^ 2)) =
        (v₁ - v₀) - 2 * (s - s₀) * (bFn (s₀, v₀)) ^ 3 := by
    intro s₀ hs₀ v₀ s hs v₁
    have h1 := hbFn_spec hs v₁
    have h0 := hbFn_spec hs₀ v₀
    linear_combination h1 - h0
  have hbFn_den_ge_one : ∀ {s : ℝ} (hs : 0 < s) (b a : ℝ),
      1 ≤ 1 + 2 * s * (b ^ 2 + b * a + a ^ 2) := by
    intro s hs b a
    have hsq : 0 ≤ b ^ 2 + b * a + a ^ 2 := by
      have : 4 * (b ^ 2 + b * a + a ^ 2) = (2 * b + a) ^ 2 + 3 * a ^ 2 := by ring
      nlinarith [sq_nonneg (2 * b + a), sq_nonneg a]
    nlinarith
  have hbFn_contAt : ∀ {s₀ : ℝ} (hs₀ : 0 < s₀) (v₀ : ℝ), ContinuousAt bFn (s₀, v₀) := by
    intro s₀ hs₀ v₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let C := 1 + 2 * |(bFn (s₀, v₀)) ^ 3|
    have hC_pos : 0 < C := by positivity
    refine ⟨min s₀ (ε / C), lt_min hs₀ (div_pos hε hC_pos), ?_⟩
    rintro ⟨s, v₁⟩ hdist
    have hs_dist : |s - s₀| < min s₀ (ε / C) := by
      have h1 : |s - s₀| ≤ dist (s, v₁) (s₀, v₀) := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact norm_fst_le ((s, v₁) - (s₀, v₀))
      exact lt_of_le_of_lt h1 hdist
    have hv_dist : |v₁ - v₀| < min s₀ (ε / C) := by
      have h1 : |v₁ - v₀| ≤ dist (s, v₁) (s₀, v₀) := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact norm_snd_le ((s, v₁) - (s₀, v₀))
      exact lt_of_le_of_lt h1 hdist
    have hs : 0 < s := by
      have := (abs_lt.mp (lt_of_lt_of_le hs_dist (min_le_left _ _))).1
      linarith
    have hden : 1 ≤ 1 + 2 * s *
        ((bFn (s, v₁)) ^ 2 + bFn (s, v₁) * bFn (s₀, v₀) + (bFn (s₀, v₀)) ^ 2) :=
      hbFn_den_ge_one hs _ _
    have hid := hbFn_diff_id hs₀ v₀ hs v₁
    have habs_mul : |bFn (s, v₁) - bFn (s₀, v₀)| *
        (1 + 2 * s * ((bFn (s, v₁)) ^ 2 + bFn (s, v₁) * bFn (s₀, v₀) + (bFn (s₀, v₀)) ^ 2)) =
        |(v₁ - v₀) - 2 * (s - s₀) * (bFn (s₀, v₀)) ^ 3| := by
      rw [← abs_of_pos (by linarith : 0 < 1 + 2 * s *
        ((bFn (s, v₁)) ^ 2 + bFn (s, v₁) * bFn (s₀, v₀) + (bFn (s₀, v₀)) ^ 2)),
        ← abs_mul, hid]
    have hle1 : |bFn (s, v₁) - bFn (s₀, v₀)| ≤
        |(v₁ - v₀) - 2 * (s - s₀) * (bFn (s₀, v₀)) ^ 3| := by
      nlinarith [abs_nonneg (bFn (s, v₁) - bFn (s₀, v₀))]
    have hle2 : |(v₁ - v₀) - 2 * (s - s₀) * (bFn (s₀, v₀)) ^ 3| ≤
        |v₁ - v₀| + 2 * |(bFn (s₀, v₀)) ^ 3| * |s - s₀| := by
      calc |(v₁ - v₀) - 2 * (s - s₀) * (bFn (s₀, v₀)) ^ 3|
          ≤ |v₁ - v₀| + |2 * (s - s₀) * (bFn (s₀, v₀)) ^ 3| := abs_sub _ _
        _ = |v₁ - v₀| + 2 * |(bFn (s₀, v₀)) ^ 3| * |s - s₀| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    have hlt_eps : |v₁ - v₀| + 2 * |(bFn (s₀, v₀)) ^ 3| * |s - s₀| < ε := by
      have hs_lt : |s - s₀| < ε / C := lt_of_lt_of_le hs_dist (min_le_right _ _)
      have hv_lt : |v₁ - v₀| < ε / C := lt_of_lt_of_le hv_dist (min_le_right _ _)
      have hmul : (ε / C) * C = ε := div_mul_cancel₀ ε hC_pos.ne'
      dsimp only [C] at hmul
      nlinarith [abs_nonneg ((bFn (s₀, v₀)) ^ 3)]
    rw [Real.dist_eq]
    linarith
  have hbFn_fderiv : ∀ {s₀ : ℝ} (hs₀ : 0 < s₀) (v₀ : ℝ),
      HasFDerivAt bFn
        ((ContinuousLinearMap.toSpanSingleton ℝ
            (-2 * (bFn (s₀, v₀)) ^ 3 / (1 + 6 * s₀ * (bFn (s₀, v₀)) ^ 2))).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ
            (1 / (1 + 6 * s₀ * (bFn (s₀, v₀)) ^ 2)))) (s₀, v₀) := by
    intro s₀ hs₀ v₀
    let b₀ := bFn (s₀, v₀)
    let D₀ := 1 + 6 * s₀ * b₀ ^ 2
    have hD₀_pos : 0 < D₀ := by positivity
    let L : ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.toSpanSingleton ℝ (-2 * b₀ ^ 3 / D₀)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (1 / D₀))
    change HasFDerivAt bFn L (s₀, v₀)
    rw [hasFDerivAt_iff_tendsto]
    let Dfn : ℝ × ℝ → ℝ := fun q ↦ 1 + 2 * q.1 * ((bFn q) ^ 2 + bFn q * b₀ + b₀ ^ 2)
    have hDfn_tendsto : Tendsto Dfn (𝓝 (s₀, v₀)) (𝓝 D₀) := by
      have h1 : Tendsto (fun q : ℝ × ℝ ↦ q.1) (𝓝 (s₀, v₀)) (𝓝 s₀) :=
        continuous_fst.continuousAt
      have h2 : Tendsto bFn (𝓝 (s₀, v₀)) (𝓝 b₀) := hbFn_contAt hs₀ v₀
      have h3 : Tendsto Dfn (𝓝 (s₀, v₀)) (𝓝 (1 + 2 * s₀ * (b₀ ^ 2 + b₀ * b₀ + b₀ ^ 2))) :=
        tendsto_const_nhds.add ((tendsto_const_nhds.mul h1).mul
          (((h2.pow 2).add (h2.mul tendsto_const_nhds)).add tendsto_const_nhds))
      convert h3 using 2
      dsimp only [D₀]; ring
    have hbound_tendsto : Tendsto
        (fun q : ℝ × ℝ ↦ ((1 + 2 * |b₀ ^ 3|) / D₀) * |D₀ - Dfn q|)
        (𝓝 (s₀, v₀)) (𝓝 0) := by
      have h0 : Tendsto (fun q : ℝ × ℝ ↦ |D₀ - Dfn q|) (𝓝 (s₀, v₀)) (𝓝 0) := by
        convert (tendsto_const_nhds.sub hDfn_tendsto).abs using 2
        simp
      convert h0.const_mul ((1 + 2 * |b₀ ^ 3|) / D₀) using 2
      simp
    refine squeeze_zero_norm' ?_ hbound_tendsto
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hs₀)] with q hq
    rcases q with ⟨s, v₁⟩
    have hs : 0 < s := hq
    have hD_ge : 1 ≤ Dfn (s, v₁) := hbFn_den_ge_one hs _ _
    have hD_pos : 0 < Dfn (s, v₁) := by linarith
    have hid := hbFn_diff_id hs₀ v₀ hs v₁
    have hL_val : L ((s, v₁) - (s₀, v₀)) =
        ((v₁ - v₀) - 2 * (s - s₀) * b₀ ^ 3) / D₀ := by
      simp only [L, Prod.mk_sub_mk, ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    have hb_val : bFn (s, v₁) - b₀ = ((v₁ - v₀) - 2 * (s - s₀) * b₀ ^ 3) / Dfn (s, v₁) := by
      rw [eq_div_iff hD_pos.ne']
      exact hid
    have hdiff_eq : bFn (s, v₁) - b₀ - L ((s, v₁) - (s₀, v₀)) =
        ((v₁ - v₀) - 2 * (s - s₀) * b₀ ^ 3) * (D₀ - Dfn (s, v₁)) / (Dfn (s, v₁) * D₀) := by
      rw [hb_val, hL_val, div_sub_div _ _ hD_pos.ne' hD₀_pos.ne']
      ring
    rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), abs_div, abs_mul,
      abs_of_pos (mul_pos hD_pos hD₀_pos)]
    have hnum_le : |(v₁ - v₀) - 2 * (s - s₀) * b₀ ^ 3| ≤
        (1 + 2 * |b₀ ^ 3|) * ‖(s, v₁) - (s₀, v₀)‖ := by
      have hs_le : |s - s₀| ≤ ‖(s, v₁) - (s₀, v₀)‖ := by
        rw [← Real.norm_eq_abs]; exact norm_fst_le ((s, v₁) - (s₀, v₀))
      have hv_le : |v₁ - v₀| ≤ ‖(s, v₁) - (s₀, v₀)‖ := by
        rw [← Real.norm_eq_abs]; exact norm_snd_le ((s, v₁) - (s₀, v₀))
      calc |(v₁ - v₀) - 2 * (s - s₀) * b₀ ^ 3|
          ≤ |v₁ - v₀| + |2 * (s - s₀) * b₀ ^ 3| := abs_sub _ _
        _ = |v₁ - v₀| + 2 * |b₀ ^ 3| * |s - s₀| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        _ ≤ ‖(s, v₁) - (s₀, v₀)‖ + 2 * |b₀ ^ 3| * ‖(s, v₁) - (s₀, v₀)‖ := by
            nlinarith [abs_nonneg (b₀ ^ 3)]
        _ = (1 + 2 * |b₀ ^ 3|) * ‖(s, v₁) - (s₀, v₀)‖ := by ring
    by_cases hq0 : ‖(s, v₁) - (s₀, v₀)‖ = 0
    · rw [hq0]; simp only [inv_zero, zero_mul]; positivity
    · have hq_pos : 0 < ‖(s, v₁) - (s₀, v₀)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0)
      have hdiv_le : |(v₁ - v₀) - 2 * (s - s₀) * b₀ ^ 3| * |D₀ - Dfn (s, v₁)| /
          (Dfn (s, v₁) * D₀) ≤
          ((1 + 2 * |b₀ ^ 3|) * ‖(s, v₁) - (s₀, v₀)‖) * |D₀ - Dfn (s, v₁)| / D₀ := by
        have h1 : |(v₁ - v₀) - 2 * (s - s₀) * b₀ ^ 3| * |D₀ - Dfn (s, v₁)| ≤
            ((1 + 2 * |b₀ ^ 3|) * ‖(s, v₁) - (s₀, v₀)‖) * |D₀ - Dfn (s, v₁)| :=
          mul_le_mul_of_nonneg_right hnum_le (abs_nonneg _)
        exact div_le_div_of_nonneg_right h1 hD₀_pos.le |>.trans'
          (div_le_div_of_nonneg_left
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hD₀_pos (by nlinarith))
      have hcancel : ‖(s, v₁) - (s₀, v₀)‖⁻¹ *
          (((1 + 2 * |b₀ ^ 3|) * ‖(s, v₁) - (s₀, v₀)‖) * |D₀ - Dfn (s, v₁)| / D₀) =
          ((1 + 2 * |b₀ ^ 3|) / D₀) * |D₀ - Dfn (s, v₁)| := by
        field_simp [hq0, hD₀_pos.ne']
      nlinarith [inv_pos.mpr hq_pos]
  let f : ℝ → (Fin 2 → ℝ) → ℝ := fun s v ↦ 2 * (bFn (s, v 1)) ^ 3
  refine ⟨f, ?_⟩
  dsimp only
  have hord : (0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      (2 : ℝ) < 3 ∧ (3 : ℝ) < 4 := by norm_num
  have hb_comp_cont : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) ↦ bFn (p.1, p.2 1))
      (Ioo (0 : ℝ) 4 ×ˢ (univ : Set (Fin 2 → ℝ))) := by
    have hb_on : ContinuousOn bFn (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      continuousOn_of_forall_continuousAt fun q hq ↦ hbFn_contAt hq.1 q.2
    have hmap : Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ (p.1, p.2 1)) :=
      continuous_fst.prodMk ((continuous_apply (1 : Fin 2)).comp continuous_snd)
    exact hb_on.comp hmap.continuousOn fun p hp ↦ ⟨hp.1.1, trivial⟩
  have hI : SatisfiesCondI 2 f 0 4 :=
    continuousOn_const.mul (hb_comp_cont.pow 3)
  have hII : SatisfiesCondII 2 f 0 4 := by
    refine ⟨fun i s v ↦ if i = 0 then 0 else
        6 * (bFn (s, v 1)) ^ 2 / (1 + 6 * s * (bFn (s, v 1)) ^ 2),
      fun i ↦ ?_, fun i s hs v ↦ ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, ↓reduceIte]
        exact continuousOn_const
      · dsimp only
        simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
        exact (continuousOn_const.mul (hb_comp_cont.pow 2)).div
          (continuousOn_const.add
            ((continuousOn_const.mul continuous_fst.continuousOn).mul (hb_comp_cont.pow 2)))
          fun p hp ↦ by have := hp.1.1; positivity
    · fin_cases i
      · simp [f, hasDerivAt_const]
      · dsimp only
        simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
        have hfd := hbFn_fderiv hs.1 (v 1)
        have harg : HasDerivAt (fun t : ℝ ↦ (s, Function.update v 1 t 1)) (0, 1) (v 1) := by
          have h1 : (fun t : ℝ ↦ (s, Function.update v 1 t 1)) = fun t ↦ (s, t) := by
            ext t <;> simp
          rw [h1]
          exact (hasDerivAt_const (v 1) s).prodMk (hasDerivAt_id' (v 1))
        have hcomp := ((hfd.comp_hasDerivAt (v 1) harg).pow 3).const_mul 2
        convert hcomp using 1
        · ext t; simp [f]
        · simp only [Function.comp_apply, ContinuousLinearMap.coprod_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Nat.cast_ofNat,
            Nat.add_one_sub_one]
          ring
  have hpoly_sol : ∀ a b : ℝ, IsNthOrderODESol 2 f 0 4 (fun s ↦ a + b * s + b ^ 3 * s ^ 2) := by
    intro a b
    rw [isNthOrderODESol_iff]
    refine ⟨((contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (contDiff_id.pow 2))).contDiffOn, fun s hs ↦ ?_⟩
    have hd1 : deriv (fun t : ℝ ↦ a + b * t + b ^ 3 * t ^ 2) = fun t ↦ b + 2 * t * b ^ 3 := by
      ext t
      have h1 := ((hasDerivAt_id' t).const_mul b).const_add a
      have h2 := (hasDerivAt_pow 2 t).const_mul (b ^ 3)
      convert (h1.add h2).deriv using 1
      simp; ring
    have hd2 : deriv (fun t : ℝ ↦ b + 2 * t * b ^ 3) = fun _ ↦ 2 * b ^ 3 := by
      ext t
      have h1 := (((hasDerivAt_id' t).const_mul 2).mul_const (b ^ 3)).const_add b
      convert h1.deriv using 1
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
    simp only [f, jetVec_apply, Fin.val_one, iteratedDeriv_one, hd1, hbFn_eq hs.1 b]
  have hIII : SatisfiesCondIII 2 f 0 4 := by
    intro t₀ ht₀ γ
    let b := bFn (t₀, γ 1)
    let a := γ 0 - b * t₀ - b ^ 3 * t₀ ^ 2
    refine ⟨fun s ↦ a + b * s + b ^ 3 * s ^ 2, hpoly_sol a b, ?_⟩
    ext i
    fin_cases i
    · simp [jetVec_apply, a]; ring
    · have hd1 : deriv (fun s : ℝ ↦ a + b * s + b ^ 3 * s ^ 2) t₀ =
          b + 2 * t₀ * b ^ 3 := by
        have h1 := ((hasDerivAt_id' t₀).const_mul b).const_add a
        have h2 := (hasDerivAt_pow 2 t₀).const_mul (b ^ 3)
        convert (h1.add h2).deriv using 1
        simp; ring
      have hb_id : b + 2 * t₀ * b ^ 3 = γ 1 := hbFn_spec ht₀.1 (γ 1)
      simp only [jetVec_apply, iteratedDeriv_one]
      rw [hd1, hb_id]
      rfl
  have hclassify : ∀ {y : ℝ → ℝ}, IsNthOrderODESol 2 f 0 4 y →
      ∃ a b : ℝ, EqOn y (fun s ↦ a + b * s + b ^ 3 * s ^ 2) (Ioo 0 4) := by
    intro y hy
    let b := bFn (1 / 2, deriv y (1 / 2))
    let a := y (1 / 2) - b * (1 / 2) - b ^ 3 * (1 / 2) ^ 2
    refine ⟨a, b, ?_⟩
    have hjet_eq : jetVec 2 y (1 / 2) = jetVec 2 (fun s ↦ a + b * s + b ^ 3 * s ^ 2) (1 / 2) := by
      ext i
      fin_cases i
      · simp [jetVec_apply, a]; ring
      · have hd1 : deriv (fun s : ℝ ↦ a + b * s + b ^ 3 * s ^ 2) (1 / 2) =
            b + 2 * (1 / 2) * b ^ 3 := by
          have h1 := ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul b).const_add a
          have h2 := (hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul (b ^ 3)
          convert (h1.add h2).deriv using 1
          simp
        have hb_id : b + 2 * (1 / 2) * b ^ 3 = deriv y (1 / 2) :=
          hbFn_spec (by norm_num) (deriv y (1 / 2))
        simp only [jetVec_apply, iteratedDeriv_one]
        rw [hd1, hb_id]
    exact ivp_unique_on_Ioo hI hII (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 4) hy
      (hpoly_sol a b) hjet_eq
  refine ⟨hord, hI, hII, hIII, ?_, ?_, ?_, ?_⟩
  · intro y z hy hz h0 h1
    dsimp only at h0 h1
    obtain ⟨ay, by_, hy_eq⟩ := hclassify hy
    obtain ⟨az, bz, hz_eq⟩ := hclassify hz
    have hhalf : y (1 / 2) = z (1 / 2) := by simpa using h0 0 (by decide) 0
    have hone : y 1 + ∫ s in (2 : ℝ)..3, (-1 / 4) * y s =
        z 1 + ∫ s in (2 : ℝ)..3, (-1 / 4) * z s := by
      simpa using h1 0
    have hy_half : y (1 / 2) = ay + by_ * (1 / 2) + by_ ^ 3 * (1 / 2) ^ 2 :=
      hy_eq (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 4)
    have hz_half : z (1 / 2) = az + bz * (1 / 2) + bz ^ 3 * (1 / 2) ^ 2 :=
      hz_eq (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 4)
    have hy_one : y 1 = ay + by_ + by_ ^ 3 := by
      simpa using hy_eq (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
    have hz_one : z 1 = az + bz + bz ^ 3 := by
      simpa using hz_eq (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
    have hint_poly : ∀ a b : ℝ,
        ∫ s in (2 : ℝ)..3, (-1 / 4) * (a + b * s + b ^ 3 * s ^ 2) =
          -(1 / 4) * a - (5 / 8) * b - (19 / 12) * b ^ 3 := by
      intro a b
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ (-1 / 4) * (a * s + b * (s ^ 2 / 2) + b ^ 3 * (s ^ 3 / 3)))
        (f' := fun s : ℝ ↦ (-1 / 4) * (a + b * s + b ^ 3 * s ^ 2))
        (a := 2) (b := 3)
        (fun s _ ↦ by
          have hd1 := (hasDerivAt_id' s).const_mul a
          have hd2 := ((hasDerivAt_pow 2 s).div_const 2).const_mul b
          have hd3 := ((hasDerivAt_pow 3 s).div_const 3).const_mul (b ^ 3)
          convert ((hd1.add hd2).add hd3).const_mul (-1 / 4) using 1
          simp)
        (Continuous.intervalIntegrable (by fun_prop) 2 3)
      rw [hftc]
      ring
    have hint_y : ∫ s in (2 : ℝ)..3, (-1 / 4) * y s =
        -(1 / 4) * ay - (5 / 8) * by_ - (19 / 12) * by_ ^ 3 := by
      have hcongr : ∫ s in (2 : ℝ)..3, (-1 / 4) * y s =
          ∫ s in (2 : ℝ)..3, (-1 / 4) * (ay + by_ * s + by_ ^ 3 * s ^ 2) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hs
        have hs_mem : s ∈ Ioo (0 : ℝ) 4 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [hy_eq hs_mem]
      rw [hcongr, hint_poly]
    have hint_z : ∫ s in (2 : ℝ)..3, (-1 / 4) * z s =
        -(1 / 4) * az - (5 / 8) * bz - (19 / 12) * bz ^ 3 := by
      have hcongr : ∫ s in (2 : ℝ)..3, (-1 / 4) * z s =
          ∫ s in (2 : ℝ)..3, (-1 / 4) * (az + bz * s + bz ^ 3 * s ^ 2) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hs
        have hs_mem : s ∈ Ioo (0 : ℝ) 4 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [hz_eq hs_mem]
      rw [hcongr, hint_poly]
    rw [hy_one, hz_one, hint_y, hint_z] at hone
    rw [hy_half, hz_half] at hhalf
    have hcub : 37 * ((by_ - bz) * (by_ ^ 2 + by_ * bz + bz ^ 2)) = 0 := by
      linear_combination 36 * hhalf - 48 * hone
    have hb_eq : by_ = bz := by
      by_contra hne
      have hsq_pos : 0 < by_ ^ 2 + by_ * bz + bz ^ 2 := by
        have : 4 * (by_ ^ 2 + by_ * bz + bz ^ 2) = (2 * by_ + bz) ^ 2 + 3 * bz ^ 2 := by ring
        by_cases hbz : bz = 0
        · rw [hbz] at hne ⊢; nlinarith [sq_pos_of_ne_zero hne]
        · nlinarith [sq_nonneg (2 * by_ + bz), sq_pos_of_ne_zero hbz]
      have hcub0 : (by_ - bz) * (by_ ^ 2 + by_ * bz + bz ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hcub0 with h0 | h0
      · exact hne (sub_eq_zero.mp h0)
      · linarith
    have ha_eq : ay = az := by
      rw [hb_eq] at hhalf
      linarith
    intro s hs
    rw [hy_eq hs, hz_eq hs, ha_eq, hb_eq]
  · convert hpoly_sol 0 0 using 1
    ext s
    simp
  · rw [satisfiesBoundaryConds_iff]
    refine ⟨fun j hlt i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j
      · fin_cases i; simp
      · exfalso; simp at hlt
    · fin_cases i; simp
  · intro δ hδ
    set b := min (1 : ℝ) (Real.sqrt (δ / 2))
    have hb_pos : 0 < b := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
    set a := -(1 / 2 : ℝ) * b - (1 / 4 : ℝ) * b ^ 3
    set ρ := -((1 / 2 : ℝ) * b + (3 / 4 : ℝ) * b ^ 3) / (2 * b + (73 / 12 : ℝ) * b ^ 3)
    have hden_pos : 0 < 2 * b + (73 / 12 : ℝ) * b ^ 3 := by positivity
    refine ⟨![1 / 2, 1], 2, 3, ρ,
      fun s ↦ 0 + 0 * s + 0 ^ 3 * s ^ 2,
      fun s ↦ a + b * s + b ^ 3 * s ^ 2,
      by simpa, by simpa, by simpa, ?_, hpoly_sol 0 0, hpoly_sol a b, ?_, ?_, ?_⟩
    · have hb2_le : b ^ 2 ≤ δ / 2 := by
        calc b ^ 2 ≤ (Real.sqrt (δ / 2)) ^ 2 := pow_le_pow_left₀ hb_pos.le (min_le_right _ _) 2
          _ = δ / 2 := Real.sq_sqrt (by positivity)
      have hdiff : ρ - (-1 / 4) = (37 * b ^ 2) / (96 + 292 * b ^ 2) := by
        have hmul_den : (ρ - (-1 / 4)) * (2 * b + (73 / 12 : ℝ) * b ^ 3) =
            (37 / 48 : ℝ) * b ^ 3 := by
          rw [sub_mul]
          have h1 : ρ * (2 * b + (73 / 12 : ℝ) * b ^ 3) =
              -((1 / 2 : ℝ) * b + (3 / 4 : ℝ) * b ^ 3) :=
            div_mul_cancel₀ _ hden_pos.ne'
          linarith
        have hfac : (2 * b + (73 / 12 : ℝ) * b ^ 3) = b * (96 + 292 * b ^ 2) / 48 := by ring
        rw [hfac] at hmul_den
        have hb3 : (96 + 292 * b ^ 2) ≠ 0 := by positivity
        have hclear : (ρ - (-1 / 4)) * (96 + 292 * b ^ 2) = 37 * b ^ 2 := by
          have h2 : (ρ - (-1 / 4)) * (96 + 292 * b ^ 2) * b = (37 * b ^ 2) * b := by
            linear_combination 48 * hmul_den
          exact mul_right_cancel₀ hb_pos.ne' h2
        rw [eq_div_iff hb3]
        exact hclear
      rw [Real.dist_eq, hdiff, abs_div, abs_of_pos (by positivity),
        abs_of_pos (by positivity)]
      have hlt : (37 * b ^ 2) / (96 + 292 * b ^ 2) < 2 * b ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [sq_pos_of_pos hb_pos]
      linarith
    · rw [satisfiesBoundaryConds_iff]
      refine ⟨fun j hlt i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j
        · fin_cases i; simp
        · exfalso; simp at hlt
      · fin_cases i; simp
    · rw [satisfiesBoundaryConds_iff]
      refine ⟨fun j hlt i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j
        · fin_cases i
          simp [a]
          ring
        · exfalso; simp at hlt
      · fin_cases i
        simp only [iteratedDeriv_zero]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ ρ * (a * s + b * (s ^ 2 / 2) + b ^ 3 * (s ^ 3 / 3)))
          (f' := fun s : ℝ ↦ ρ * (a + b * s + b ^ 3 * s ^ 2))
          (a := 2) (b := 3)
          (fun s _ ↦ by
            have hd1 := (hasDerivAt_id' s).const_mul a
            have hd2 := ((hasDerivAt_pow 2 s).div_const 2).const_mul b
            have hd3 := ((hasDerivAt_pow 3 s).div_const 3).const_mul (b ^ 3)
            convert ((hd1.add hd2).add hd3).const_mul ρ using 1
            simp)
          (Continuous.intervalIntegrable (by fun_prop) 2 3)
        rw [hftc]
        simp only [Nat.add_one_sub_one, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.zero_apply]
        have hlin : (a + b * 1 + b ^ 3 * 1 ^ 2) +
            (ρ * (a * 3 + b * (3 ^ 2 / 2) + b ^ 3 * (3 ^ 3 / 3)) -
              ρ * (a * 2 + b * (2 ^ 2 / 2) + b ^ 3 * (2 ^ 3 / 3))) =
            ((1 / 2 : ℝ) * b + (3 / 4 : ℝ) * b ^ 3) +
              ρ * (2 * b + (73 / 12 : ℝ) * b ^ 3) := by
          dsimp only [a]; ring
        rw [hlin]
        have hmul : ρ * (2 * b + (73 / 12 : ℝ) * b ^ 3) =
            -((1 / 2 : ℝ) * b + (3 / 4 : ℝ) * b ^ 3) :=
          div_mul_cancel₀ _ hden_pos.ne'
        linarith
    · intro heq
      have h1 := heq (by norm_num : (1 : ℝ) ∈ Ioo 0 4)
      dsimp only [a] at h1
      linarith [pow_pos hb_pos 3]

/-! ### 4. Erratum 4: Sign of Integral-Limit Derivatives (`main.tex:234, 240`) -/

/-- For `n = 2, k = 2, m = (1, 1)`, `y'' = 0` on `(-1, 5)`, `(x₁, x₂) = (0, 1)`, `(c, d) = (2, 3)`,
`p = 1` (strictly satisfying `-1 < x₁ < x₂ < c < d < 5`), and boundary values `(y₀₁, y₀₂) = (1, 2)`,
the unique BVP solution for `(c', d')` near `(2, 3)` is
`u_fam (c', d') s = 1 + ((1 - (d' - c')) / (1 + (d'^2 - c'^2) / 2)) * s`. At `(c, d) = (2, 3)`,
`u(s) = 1`, `C(s) = ∂u/∂c(s) = (2/7) s`, and `D(s) = ∂u/∂d(s) = -(2/7) s`, so
`C(1) + ∫_2^3 C(s) ds = 1 ≠ -1 = -p u(c)` and `D(1) + ∫_2^3 D(s) ds = -1 ≠ +1 = +p u(d)`,
refuting the printed right-hand-side signs in `main.tex:234, 240`. -/
theorem erratum4_integral_limit_sign_counterexample :
    let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    let m : Fin 2 → ℕ := fun _ ↦ 1
    let x : Fin 2 → ℝ := ![0, 1]
    let u_fam : ℝ × ℝ → ℝ → ℝ := fun q s ↦
      1 + ((1 - (q.2 - q.1)) / (1 + (q.2 ^ 2 - q.1 ^ 2) / 2)) * s
    let C : ℝ → ℝ := fun s ↦ deriv (fun c' ↦ u_fam (c', 3) s) 2
    let D : ℝ → ℝ := fun s ↦ deriv (fun d' ↦ u_fam (2, d') s) 3
    let y_bc : BoundaryVec 2 m := fun j _ ↦ if (j : ℕ) = 0 then 1 else 2
    ((-1 : ℝ) < x 0 ∧ x 0 < x 1 ∧ x 1 < 2 ∧ (2 : ℝ) < 3 ∧ (3 : ℝ) < 5) ∧
    SatisfiesCondI 2 f (-1) 5 ∧
    SatisfiesCondII 2 f (-1) 5 ∧
    SatisfiesCondIII 2 f (-1) 5 ∧
    (∀ᶠ q : (Fin 2 → ℝ) × ℝ × ℝ × ℝ in 𝓝 (x, 2, 3, 1),
      SatisfiesCondIV 2 f (-1) 5 2 le_rfl m q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
    SatisfiesCondV 2 f (-1) 5 2 le_rfl m x 2 3 1 ∧
    (∀ᶠ q : ℝ × ℝ in 𝓝 ((2 : ℝ), 3),
      IsNthOrderODESol 2 f (-1) 5 (u_fam q) ∧
      SatisfiesBoundaryConds 2 le_rfl m x q.1 q.2 1 y_bc (u_fam q)) ∧
    (C 1 + ∫ s in (2 : ℝ)..3, 1 * C s ≠ -(1 * u_fam (2, 3) 2)) ∧
    (D 1 + ∫ s in (2 : ℝ)..3, 1 * D s ≠ 1 * u_fam (2, 3) 3) := by
  dsimp only
  let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
  let m : Fin 2 → ℕ := fun _ ↦ 1
  let x : Fin 2 → ℝ := ![0, 1]
  have hord : (-1 : ℝ) < x 0 ∧ x 0 < x 1 ∧ x 1 < 2 ∧ (2 : ℝ) < 3 ∧ (3 : ℝ) < 5 := by
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hI : SatisfiesCondI 2 f (-1) 5 := continuousOn_const
  have hII : SatisfiesCondII 2 f (-1) 5 :=
    ⟨fun _ _ _ ↦ 0, fun _ ↦ continuousOn_const, fun _ _ _ v ↦ hasDerivAt_const (v _) 0⟩
  have hIII : SatisfiesCondIII 2 f (-1) 5 := by
    intro t₀ _ γ
    let sol : ℝ → ℝ := fun s ↦ γ 0 + γ 1 * (s - t₀)
    have hd1 : deriv sol = fun _ ↦ γ 1 := by
      ext s
      have h := ((hasDerivAt_id' s).sub_const t₀ |>.const_mul (γ 1)).const_add (γ 0)
      simp [sol]
    refine ⟨sol, ?_, ?_⟩
    · rw [isNthOrderODESol_iff]
      refine ⟨contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)),
        fun s _ ↦ ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
    · ext i
      fin_cases i
      · simp [jetVec_apply, sol]
      · simp [jetVec_apply, iteratedDeriv_one, hd1]
  have hlin_sol : ∀ {w : ℝ → ℝ}, IsNthOrderODESol 2 f (-1) 5 w → ∀ t₀ ∈ Ioo (-1 : ℝ) 5,
      EqOn w (fun s ↦ w t₀ + deriv w t₀ * (s - t₀)) (Ioo (-1) 5) := by
    intro w hw t₀ ht₀
    let w_lin : ℝ → ℝ := fun s ↦ w t₀ + deriv w t₀ * (s - t₀)
    have hd_lin : deriv w_lin = fun _ ↦ deriv w t₀ := by
      ext s
      simp [w_lin]
    have hw_lin_ode : IsNthOrderODESol 2 f (-1) 5 w_lin := by
      rw [isNthOrderODESol_iff]
      refine ⟨contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)),
        fun s _ ↦ ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd_lin, deriv_const]
    have hjet_eq : jetVec 2 w_lin t₀ = jetVec 2 w t₀ := by
      ext i
      fin_cases i
      · simp [jetVec_apply, w_lin]
      · simp [jetVec_apply, iteratedDeriv_one, hd_lin]
    intro s hs
    change w s = w_lin s
    rw [eqOn_ivpSol_of_isNthOrderODESol hI hII hIII ht₀ hw hs,
      eqOn_ivpSol_of_isNthOrderODESol hI hII hIII ht₀ hw_lin_ode hs, hjet_eq]
  let detFn : (Fin 2 → ℝ) × ℝ × ℝ × ℝ → ℝ := fun q ↦
    (q.1 1 - q.1 0) + q.2.2.2 * (((q.2.2.1 - q.1 0) ^ 2 - (q.2.1 - q.1 0) ^ 2) / 2)
  have hdet_cont : Continuous detFn := by
    dsimp only [detFn]
    fun_prop
  have hdet_at : detFn (x, 2, 3, 1) = 7 / 2 := by
    simp only [detFn, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hdet_pos : ∀ᶠ q in 𝓝 (x, 2, 3, 1), 0 < detFn q :=
    hdet_cont.continuousAt.eventually (by rw [hdet_at]; exact Ioi_mem_nhds (by norm_num))
  have ht0_mem : ∀ᶠ q : (Fin 2 → ℝ) × ℝ × ℝ × ℝ in 𝓝 (x, 2, 3, 1), q.1 0 ∈ Ioo (-1 : ℝ) 5 :=
    ((continuous_apply 0).comp continuous_fst).continuousAt.eventually
      (Ioo_mem_nhds (by simp [x]) (by simp [x]))
  have ht1_mem : ∀ᶠ q : (Fin 2 → ℝ) × ℝ × ℝ × ℝ in 𝓝 (x, 2, 3, 1), q.1 1 ∈ Ioo (-1 : ℝ) 5 :=
    ((continuous_apply 1).comp continuous_fst).continuousAt.eventually
      (Ioo_mem_nhds (by simp [x]) (by simp [x]))
  have hξ_mem : ∀ᶠ q : (Fin 2 → ℝ) × ℝ × ℝ × ℝ in 𝓝 (x, 2, 3, 1), q.2.1 ∈ Ioo (-1 : ℝ) 5 :=
    continuous_snd.fst.continuousAt.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hΔ_mem : ∀ᶠ q : (Fin 2 → ℝ) × ℝ × ℝ × ℝ in 𝓝 (x, 2, 3, 1), q.2.2.1 ∈ Ioo (-1 : ℝ) 5 :=
    continuous_snd.snd.fst.continuousAt.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hIV_nhds : ∀ᶠ q : (Fin 2 → ℝ) × ℝ × ℝ × ℝ in 𝓝 (x, 2, 3, 1),
      SatisfiesCondIV 2 f (-1) 5 2 le_rfl m q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    filter_upwards [hdet_pos, ht0_mem, ht1_mem, hξ_mem, hΔ_mem] with q hdet hq0 hq1 hξ hΔ
    intro y₁ y₂ hy₁ hy₂ h0 h1
    have hy₁_lin := hlin_sol hy₁ (q.1 0) hq0
    have hy₂_lin := hlin_sol hy₂ (q.1 0) hq0
    have hy12_0 : y₁ (q.1 0) = y₂ (q.1 0) := by simpa using h0 0 (by decide) 0
    have hy12_1 : y₁ (q.1 1) + ∫ s in q.2.1..q.2.2.1, q.2.2.2 * y₁ s =
        y₂ (q.1 1) + ∫ s in q.2.1..q.2.2.1, q.2.2.2 * y₂ s := by
      simpa using h1 0
    let slope : ℝ := deriv y₁ (q.1 0) - deriv y₂ (q.1 0)
    have h_diff_ode : ∀ s ∈ Ioo (-1 : ℝ) 5, y₁ s - y₂ s = slope * (s - q.1 0) := by
      intro s hs
      rw [hy₁_lin hs, hy₂_lin hs, hy12_0]
      dsimp only [slope]; ring
    have h_diff_1 : y₁ (q.1 1) - y₂ (q.1 1) = slope * (q.1 1 - q.1 0) := h_diff_ode _ hq1
    have hi1 : IntervalIntegrable (fun s ↦ q.2.2.2 * y₁ s) volume q.2.1 q.2.2.1 :=
      (continuousOn_const.mul (hy₁.1.continuousOn.mono
        (ordConnected_Ioo.uIcc_subset hξ hΔ))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ q.2.2.2 * y₂ s) volume q.2.1 q.2.2.1 :=
      (continuousOn_const.mul (hy₂.1.continuousOn.mono
        (ordConnected_Ioo.uIcc_subset hξ hΔ))).intervalIntegrable
    have h_diff_int : (∫ s in q.2.1..q.2.2.1, q.2.2.2 * y₁ s) -
        (∫ s in q.2.1..q.2.2.1, q.2.2.2 * y₂ s) =
        slope * (q.2.2.2 * (((q.2.2.1 - q.1 0) ^ 2 - (q.2.1 - q.1 0) ^ 2) / 2)) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hcongr : ∫ s in q.2.1..q.2.2.1, (q.2.2.2 * y₁ s - q.2.2.2 * y₂ s) =
          ∫ s in q.2.1..q.2.2.1, slope * q.2.2.2 * (s - q.1 0) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hsub : y₁ s - y₂ s = slope * (s - q.1 0) :=
          h_diff_ode s (ordConnected_Ioo.uIcc_subset hξ hΔ hs)
        calc q.2.2.2 * y₁ s - q.2.2.2 * y₂ s = q.2.2.2 * (y₁ s - y₂ s) := by ring
          _ = q.2.2.2 * (slope * (s - q.1 0)) := by rw [hsub]
          _ = slope * q.2.2.2 * (s - q.1 0) := by ring
      rw [hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ slope * q.2.2.2 * (s - q.1 0) ^ 2 / 2)
        (f' := fun s ↦ slope * q.2.2.2 * (s - q.1 0))
        (a := q.2.1) (b := q.2.2.1)
        (fun s _ ↦ by
          have hd_sq := ((hasDerivAt_id' s).sub_const (q.1 0)).pow 2
          convert (hd_sq.const_mul (slope * q.2.2.2)).div_const 2 using 1
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          ring)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable
          q.2.1 q.2.2.1)
      rw [hftc]
      ring
    have hmul0 : slope * detFn q = 0 := by
      dsimp only [detFn]
      linarith
    have hslope0 : slope = 0 := (mul_eq_zero.mp hmul0).resolve_right hdet.ne'
    intro s hs
    have hsub : y₁ s - y₂ s = 0 := by rw [h_diff_ode s hs, hslope0, zero_mul]
    linarith
  have hV : SatisfiesCondV 2 f (-1) 5 2 le_rfl m x 2 3 1 := by
    intro _ w _ hw_var hw_bc
    rw [isVariationalSol_iff] at hw_var
    rw [satisfiesBoundaryConds_iff] at hw_bc
    have hw_ode : IsNthOrderODESol 2 f (-1) 5 w := by
      rw [isNthOrderODESol_iff]
      refine ⟨hw_var.1, fun s hs ↦ ?_⟩
      rw [hw_var.2 s hs]
      simp [partialDerivF_def, f]
    have hzero_ode : IsNthOrderODESol 2 f (-1) 5 0 := by
      rw [isNthOrderODESol_iff]
      refine ⟨contDiffOn_const, fun s _ ↦ ?_⟩
      simp [f]
    refine hIV_nhds.self_of_nhds w 0 hw_ode hzero_ode ?_ ?_
    · intro j hlt i
      simpa using hw_bc.1 j hlt i
    · intro i
      simpa using hw_bc.2 i
  have hden_cont : Continuous (fun q : ℝ × ℝ ↦ 1 + (q.2 ^ 2 - q.1 ^ 2) / 2) := by fun_prop
  have hden_pos : ∀ᶠ q : ℝ × ℝ in 𝓝 ((2 : ℝ), 3), 0 < 1 + (q.2 ^ 2 - q.1 ^ 2) / 2 :=
    (hden_cont.continuousAt.eventually (Ioi_mem_nhds (by norm_num)))
  have hC_deriv : ∀ s : ℝ,
      HasDerivAt (fun c' ↦ 1 + ((1 - (3 - c')) / (1 + (3 ^ 2 - c' ^ 2) / 2)) * s)
        ((2 / 7) * s) 2 := by
    intro s
    have hnum : HasDerivAt (fun c' : ℝ ↦ 1 - (3 - c')) 1 2 := by
      simpa using ((hasDerivAt_const (2 : ℝ) (3 : ℝ)).sub (hasDerivAt_id' (2 : ℝ))).const_sub 1
    have hden : HasDerivAt (fun c' : ℝ ↦ 1 + (3 ^ 2 - c' ^ 2) / 2) (-2) 2 := by
      have hsq : HasDerivAt (fun c' : ℝ ↦ c' ^ 2) (2 * (2 : ℝ) ^ 1) 2 := hasDerivAt_pow 2 2
      have hdiv : HasDerivAt (fun c' : ℝ ↦ (3 ^ 2 - c' ^ 2) / 2) ((0 - 2 * 2 ^ 1) / 2) 2 :=
        ((hasDerivAt_const (2 : ℝ) ((3 : ℝ) ^ 2)).sub hsq).div_const 2
      convert (hasDerivAt_const (2 : ℝ) (1 : ℝ)).add hdiv using 1
      norm_num
    have hquot := hnum.div hden (by norm_num)
    have hmul := hquot.mul_const s
    convert (hasDerivAt_const (2 : ℝ) (1 : ℝ)).add hmul using 1
    norm_num
  have hD_deriv : ∀ s : ℝ,
      HasDerivAt (fun d' ↦ 1 + ((1 - (d' - 2)) / (1 + (d' ^ 2 - 2 ^ 2) / 2)) * s)
        (-(2 / 7) * s) 3 := by
    intro s
    have hnum : HasDerivAt (fun d' : ℝ ↦ 1 - (d' - 2)) (-1) 3 := by
      simpa using ((hasDerivAt_id' (3 : ℝ)).sub_const 2).const_sub 1
    have hden : HasDerivAt (fun d' : ℝ ↦ 1 + (d' ^ 2 - 2 ^ 2) / 2) 3 3 := by
      have hsq : HasDerivAt (fun d' : ℝ ↦ d' ^ 2) (2 * (3 : ℝ) ^ 1) 3 := hasDerivAt_pow 2 3
      have hdiv : HasDerivAt (fun d' : ℝ ↦ (d' ^ 2 - 2 ^ 2) / 2) ((2 * 3 ^ 1) / 2) 3 :=
        (hsq.sub_const ((2 : ℝ) ^ 2)).div_const 2
      convert (hasDerivAt_const (3 : ℝ) (1 : ℝ)).add hdiv using 1
      norm_num
    have hquot := hnum.div hden (by norm_num)
    have hmul := hquot.mul_const s
    convert (hasDerivAt_const (3 : ℝ) (1 : ℝ)).add hmul using 1
    norm_num
  refine ⟨hord, hI, hII, hIII, hIV_nhds, hV, ?_, ?_, ?_⟩
  · filter_upwards [hden_pos] with q hq
    set B := (1 - (q.2 - q.1)) / (1 + (q.2 ^ 2 - q.1 ^ 2) / 2)
    refine ⟨?_, ?_⟩
    · rw [isNthOrderODESol_iff]
      refine ⟨(contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)), fun s _ ↦ ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun t : ℝ ↦ 1 + B * t) = fun _ ↦ B := by
        ext t
        have h := ((hasDerivAt_id' t).const_mul B).const_add (1 : ℝ)
        simp [h.deriv]
      rw [hd1, deriv_const]
    · rw [satisfiesBoundaryConds_iff]
      refine ⟨fun j hlt i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j
        · fin_cases i; simp
        · exfalso; simp at hlt
      · fin_cases i
        simp only [iteratedDeriv_zero, one_mul]
        have hint : ∫ s in q.1..q.2, (1 + B * s) =
            (q.2 - q.1) + B * ((q.2 ^ 2 - q.1 ^ 2) / 2) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) q.1 q.2),
            intervalIntegral.integral_const, smul_eq_mul, mul_one,
            intervalIntegral.integral_const_mul, integral_id]
        rw [hint]
        simp only [Nat.add_one_sub_one, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_one, one_ne_zero, ↓reduceIte]
        have hB_mul : B * (1 + (q.2 ^ 2 - q.1 ^ 2) / 2) = 1 - (q.2 - q.1) :=
          div_mul_cancel₀ _ hq.ne'
        dsimp only [B] at hB_mul
        linarith
  · have hC : ∀ s : ℝ,
        deriv (fun c' ↦ 1 + ((1 - (3 - c')) / (1 + (3 ^ 2 - c' ^ 2) / 2)) * s) 2 =
          (2 / 7) * s := fun s ↦ (hC_deriv s).deriv
    simp only [hC, one_mul]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · have hD : ∀ s : ℝ,
        deriv (fun d' ↦ 1 + ((1 - (d' - 2)) / (1 + (d' ^ 2 - 2 ^ 2) / 2)) * s) 3 =
          -(2 / 7) * s := fun s ↦ (hD_deriv s).deriv
    simp only [hD, one_mul]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num

end Papers.arxiv_2209_08164
