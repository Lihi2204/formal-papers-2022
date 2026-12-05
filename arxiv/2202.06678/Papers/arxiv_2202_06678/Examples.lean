module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosanna Campagna and Costanza Conti,
   "Reproduction Capabilities of Penalized Hyperbolic-polynomial Splines", arXiv:2202.06678 (v1),
   https://arxiv.org/abs/2202.06678. Original paper copyright (c) 2022 Rosanna Campagna and
   Costanza Conti, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2202_06678.HPSpline

/-!
# Concrete Numerical Configurations and Joint Non-Vacuity Witnesses

This module instantiates the HP-spline variational problem, exact reproduction theorems, and
moment-conservation laws on concrete non-degenerate grid configurations corresponding to the
numerical experiments in Section 3 (Figures 1 and 2) of Campagna and Conti (`arXiv:2202.06678v1`):

1. **Concrete five-point sample grid on `[0, 1]` (`sampleGrid5`)**: provides an explicit strictly
   increasing sample grid $x_i = i / 4$ ($i \in \{0, \dots, 4\}$) with $n = 3$ interior knots
   ($2 \le n < m = 5$), witnessing joint satisfiability of all hypotheses of the reproduction and
   moment-conservation theorems.
2. **Exact exponential reproduction at `(α, λ) = (1, 1)`
   (`fig1_expNeg_unique_sol_and_reproduction`, `fig2_mulExpNeg_unique_sol_and_reproduction`)**:
   verifies unique solvability of the normal equations, global minimization of the penalized
   objective, and exact reproduction of both $x \mapsto e^{-x}$ and $x \mapsto x e^{-x}$ in
   $\mathbb{E}_{2,-\alpha} = \mathbb{E}_{2,-1}$ across `[0, 1]` and at all sample sites (matching
   Figures 1 and 2, left panels, where the exponential decay rate `-1` is displayed).
3. **Exponential moment conservation on arbitrary/noisy data and classical `α = 0` specialization
   (`fig_noisy_data_exp_moments_conserved`, `pspline_zero_freq_reproduction_and_moments`)**:
   instantiates exponential moment conservation with weights $e^{-x_i}$ and $x_i e^{-x_i}$ for
   arbitrary data vectors at $\alpha = 1$, as well as classical linear reproduction and
   zeroth/first moment conservation for standard cubic P-splines ($\alpha = 0$).

## Main declarations

* `sampleGrid5`, `strictMono_sampleGrid5`, `sampleGrid5_mem_Icc`
* `fig1_expNeg_unique_sol_and_reproduction`, `fig2_mulExpNeg_unique_sol_and_reproduction`
* `fig_noisy_data_exp_moments_conserved`, `pspline_zero_freq_reproduction_and_moments`

## Source correspondence

* Section 3, Figures 1 and 2 (, , lines
  346--389) and Remark 3.4 (lines 341--344): `sampleGrid5`,
  `fig1_expNeg_unique_sol_and_reproduction`, `fig2_mulExpNeg_unique_sol_and_reproduction`,
  `fig_noisy_data_exp_moments_conserved`, `pspline_zero_freq_reproduction_and_moments`.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2202_06678

/-- Concrete five-point uniform sample grid `x_i = i / 4` (`i = 0, ..., 4`) spanning `[0, 1]`. -/
noncomputable def sampleGrid5 (i : Fin 5) : ℝ := (i : ℝ) / 4

theorem sampleGrid5_def (i : Fin 5) : sampleGrid5 i = (i : ℝ) / 4 := rfl

@[simp, grind =]
theorem sampleGrid5_apply (i : Fin 5) : sampleGrid5 i = (i : ℝ) / 4 := rfl

/-- Strict monotonicity of `sampleGrid5`. -/
theorem strictMono_sampleGrid5 : StrictMono sampleGrid5 := by
  intro i j hij
  simp only [sampleGrid5_apply]
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- Every node of `sampleGrid5` lies in `[0, 1]`. -/
theorem sampleGrid5_mem_Icc (i : Fin 5) : sampleGrid5 i ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [sampleGrid5_apply, Set.mem_Icc]
  have hi : (i : ℝ) ≤ 4 := by exact_mod_cast (by omega : i.1 ≤ 4)
  refine ⟨by positivity, by linarith⟩

private lemma sampleGrid5_zero : sampleGrid5 ⟨0, by omega⟩ = 0 := by
  simp [sampleGrid5_apply]

private lemma sampleGrid5_last : sampleGrid5 ⟨4, by omega⟩ = 1 := by
  norm_num [sampleGrid5_apply]

/-- Concrete realization of Figure 1 (left panel, `α = 1`, `λ = 1`, `n = 3`, `m = 5`): for
noise-free data `y_i = e^{-x_i}` on `sampleGrid5`, the HP-spline normal system has a unique solution
`â`, which is the unique global minimizer of the penalized objective and reproduces `x ↦ e^{-x}`
identically on `[0, 1]` and at every sample site. -/
theorem fig1_expNeg_unique_sol_and_reproduction :
    ∃! â : Fin 5 → ℝ,
      IsHPSplineNormalSol 0 1 3 1 sampleGrid5 (fun _ ↦ 1)
        (fun i ↦ Real.exp (-sampleGrid5 i)) 1 â ∧
      (∀ c : Fin 5 → ℝ,
        hpPenalizedObjective 0 1 3 1 sampleGrid5 (fun _ ↦ 1)
          (fun i ↦ Real.exp (-sampleGrid5 i)) 1 â ≤
        hpPenalizedObjective 0 1 3 1 sampleGrid5 (fun _ ↦ 1)
          (fun i ↦ Real.exp (-sampleGrid5 i)) 1 c) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, hpSplineEval 0 1 3 1 â t = Real.exp (-t)) ∧
      (∀ i : Fin 5, hpSplineEval 0 1 3 1 â (sampleGrid5 i) = Real.exp (-sampleGrid5 i)) := by
  have hf : expGen₀ (-1) ∈ expPolySpace2 (-1) := expGen₀_mem_expPolySpace2 (-1)
  have hy : (fun i : Fin 5 ↦ Real.exp (-sampleGrid5 i)) =
      fun i : Fin 5 ↦ expGen₀ (-1) (sampleGrid5 i) := by
    ext i; simp [expGen₀_apply]
  have huniq := existsUnique_isHPSplineNormalSol (a := 0) (b := 1) (n := 3)
    zero_lt_one (by norm_num : 2 ≤ 3) 1 sampleGrid5_mem_Icc
    ⟨⟨0, by omega⟩, ⟨4, by omega⟩, by norm_num [sampleGrid5_apply]⟩
    (fun _ ↦ zero_lt_one) zero_lt_one (fun i ↦ Real.exp (-sampleGrid5 i))
  obtain ⟨â, hsol, huniq_â⟩ := huniq
  refine ⟨â, ⟨hsol, ?_, ?_, ?_⟩, fun c hc ↦ huniq_â c hc.1⟩
  · exact (isGlobalMinimizer_hpPenalizedObjective_iff_isHPSplineNormalSol
      1 (fun i ↦ Real.exp (-sampleGrid5 i)) (fun _ ↦ zero_le_one) zero_le_one â).mpr hsol
  · intro t ht
    have hsol' : IsHPSplineNormalSol 0 1 3 1 sampleGrid5 (fun _ ↦ 1)
        (fun i ↦ expGen₀ (-1) (sampleGrid5 i)) 1 â := by
      rwa [← hy]
    have hrep := (hpSpline_reproduces_expPolySpace2_neg (a := 0) (b := 1) (n := 3) (m := 5)
      zero_lt_one (by norm_num : 2 ≤ 3) (by norm_num : 3 < 5) 1
      strictMono_sampleGrid5 sampleGrid5_zero sampleGrid5_last zero_lt_one hf hsol').1 t ht
    simpa [expGen₀_apply] using hrep
  · intro i
    have hsol' : IsHPSplineNormalSol 0 1 3 1 sampleGrid5 (fun _ ↦ 1)
        (fun i ↦ expGen₀ (-1) (sampleGrid5 i)) 1 â := by
      rwa [← hy]
    have hrep := (hpSpline_reproduces_expPolySpace2_neg (a := 0) (b := 1) (n := 3) (m := 5)
      zero_lt_one (by norm_num : 2 ≤ 3) (by norm_num : 3 < 5) 1
      strictMono_sampleGrid5 sampleGrid5_zero sampleGrid5_last zero_lt_one hf hsol').2 i
    simpa [expGen₀_apply] using hrep

/-- Concrete realization of Figure 2 (left panel, `α = 1`, `λ = 1`, `n = 3`, `m = 5`): for
noise-free data `y_i = x_i e^{-x_i}` on `sampleGrid5`, the HP-spline normal system has a unique
solution `â`, which is the unique global minimizer of the penalized objective and reproduces
`x ↦ x e^{-x}` identically on `[0, 1]` and at every sample site. -/
theorem fig2_mulExpNeg_unique_sol_and_reproduction :
    ∃! â : Fin 5 → ℝ,
      IsHPSplineNormalSol 0 1 3 1 sampleGrid5 (fun _ ↦ 1)
        (fun i ↦ sampleGrid5 i * Real.exp (-sampleGrid5 i)) 1 â ∧
      (∀ c : Fin 5 → ℝ,
        hpPenalizedObjective 0 1 3 1 sampleGrid5 (fun _ ↦ 1)
          (fun i ↦ sampleGrid5 i * Real.exp (-sampleGrid5 i)) 1 â ≤
        hpPenalizedObjective 0 1 3 1 sampleGrid5 (fun _ ↦ 1)
          (fun i ↦ sampleGrid5 i * Real.exp (-sampleGrid5 i)) 1 c) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, hpSplineEval 0 1 3 1 â t = t * Real.exp (-t)) ∧
      (∀ i : Fin 5,
        hpSplineEval 0 1 3 1 â (sampleGrid5 i) =
          sampleGrid5 i * Real.exp (-sampleGrid5 i)) := by
  have hf : expGen₁ (-1) ∈ expPolySpace2 (-1) := expGen₁_mem_expPolySpace2 (-1)
  have hy : (fun i : Fin 5 ↦ sampleGrid5 i * Real.exp (-sampleGrid5 i)) =
      fun i : Fin 5 ↦ expGen₁ (-1) (sampleGrid5 i) := by
    ext i; simp [expGen₁_apply]
  have huniq := existsUnique_isHPSplineNormalSol (a := 0) (b := 1) (n := 3)
    zero_lt_one (by norm_num : 2 ≤ 3) 1 sampleGrid5_mem_Icc
    ⟨⟨0, by omega⟩, ⟨4, by omega⟩, by norm_num [sampleGrid5_apply]⟩
    (fun _ ↦ zero_lt_one) zero_lt_one (fun i ↦ sampleGrid5 i * Real.exp (-sampleGrid5 i))
  obtain ⟨â, hsol, huniq_â⟩ := huniq
  refine ⟨â, ⟨hsol, ?_, ?_, ?_⟩, fun c hc ↦ huniq_â c hc.1⟩
  · exact (isGlobalMinimizer_hpPenalizedObjective_iff_isHPSplineNormalSol
      1 (fun i ↦ sampleGrid5 i * Real.exp (-sampleGrid5 i))
      (fun _ ↦ zero_le_one) zero_le_one â).mpr hsol
  · intro t ht
    have hsol' : IsHPSplineNormalSol 0 1 3 1 sampleGrid5 (fun _ ↦ 1)
        (fun i ↦ expGen₁ (-1) (sampleGrid5 i)) 1 â := by
      rwa [← hy]
    have hrep := (hpSpline_reproduces_expPolySpace2_neg (a := 0) (b := 1) (n := 3) (m := 5)
      zero_lt_one (by norm_num : 2 ≤ 3) (by norm_num : 3 < 5) 1
      strictMono_sampleGrid5 sampleGrid5_zero sampleGrid5_last zero_lt_one hf hsol').1 t ht
    simpa [expGen₁_apply] using hrep
  · intro i
    have hsol' : IsHPSplineNormalSol 0 1 3 1 sampleGrid5 (fun _ ↦ 1)
        (fun i ↦ expGen₁ (-1) (sampleGrid5 i)) 1 â := by
      rwa [← hy]
    have hrep := (hpSpline_reproduces_expPolySpace2_neg (a := 0) (b := 1) (n := 3) (m := 5)
      zero_lt_one (by norm_num : 2 ≤ 3) (by norm_num : 3 < 5) 1
      strictMono_sampleGrid5 sampleGrid5_zero sampleGrid5_last zero_lt_one hf hsol').2 i
    simpa [expGen₁_apply] using hrep

/-- Exponential moment conservation at `(α, λ) = (1, 1)` on `sampleGrid5` (`n = 3`, `m = 5`) for
arbitrary (e.g. noisy) observation vectors `y : Fin 5 → ℝ`: the unique HP-spline fit preserves
both `∑ i, e^{-x_i} ŷ_i` and `∑ i, x_i e^{-x_i} ŷ_i`. -/
theorem fig_noisy_data_exp_moments_conserved (y : Fin 5 → ℝ) :
    ∃! â : Fin 5 → ℝ,
      IsHPSplineNormalSol 0 1 3 1 sampleGrid5 (fun _ ↦ 1) y 1 â ∧
      (∑ i : Fin 5, Real.exp (-sampleGrid5 i) * hpSplineEval 0 1 3 1 â (sampleGrid5 i) =
        ∑ i : Fin 5, Real.exp (-sampleGrid5 i) * y i) ∧
      (∑ i : Fin 5, sampleGrid5 i * Real.exp (-sampleGrid5 i) *
          hpSplineEval 0 1 3 1 â (sampleGrid5 i) =
        ∑ i : Fin 5, sampleGrid5 i * Real.exp (-sampleGrid5 i) * y i) := by
  have huniq := existsUnique_isHPSplineNormalSol (a := 0) (b := 1) (n := 3)
    zero_lt_one (by norm_num : 2 ≤ 3) 1 sampleGrid5_mem_Icc
    ⟨⟨0, by omega⟩, ⟨4, by omega⟩, by norm_num [sampleGrid5_apply]⟩
    (fun _ ↦ zero_lt_one) zero_lt_one y
  obtain ⟨â, hsol, huniq_â⟩ := huniq
  have hmom := hpSpline_exp_moments_eq (a := 0) (b := 1) (n := 3)
    zero_lt_one (by norm_num : 2 ≤ 3) 1 sampleGrid5_mem_Icc y 1 hsol
  simp only [neg_one_mul] at hmom
  exact ⟨â, ⟨hsol, hmom.1, hmom.2⟩, fun c hc ↦ huniq_â c hc.1⟩

/-- Classical cubic P-spline specialization (`α = 0`, `λ = 1`, `n = 3`, `m = 5`): on `sampleGrid5`,
arbitrary data vectors preserve zeroth and first classical moments (`∑_i ŷ_i = ∑_i y_i` and
`∑_i x_i ŷ_i = ∑_i x_i y_i`), and affine data `y_i = c₀ + c₁ x_i` are reproduced identically on
`[0, 1]`. -/
theorem pspline_zero_freq_reproduction_and_moments (c₀ c₁ : ℝ) (y : Fin 5 → ℝ) :
    (∃! â : Fin 5 → ℝ,
      IsHPSplineNormalSol 0 1 3 0 sampleGrid5 (fun _ ↦ 1) y 1 â ∧
      (∑ i : Fin 5, hpSplineEval 0 1 3 0 â (sampleGrid5 i) = ∑ i : Fin 5, y i) ∧
      (∑ i : Fin 5, sampleGrid5 i * hpSplineEval 0 1 3 0 â (sampleGrid5 i) =
        ∑ i : Fin 5, sampleGrid5 i * y i)) ∧
    (∃! â : Fin 5 → ℝ,
      IsHPSplineNormalSol 0 1 3 0 sampleGrid5 (fun _ ↦ 1)
        (fun i ↦ c₀ + c₁ * sampleGrid5 i) 1 â ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, hpSplineEval 0 1 3 0 â t = c₀ + c₁ * t) := by
  constructor
  · have huniq := existsUnique_isHPSplineNormalSol (a := 0) (b := 1) (n := 3)
      zero_lt_one (by norm_num : 2 ≤ 3) 0 sampleGrid5_mem_Icc
      ⟨⟨0, by omega⟩, ⟨4, by omega⟩, by norm_num [sampleGrid5_apply]⟩
      (fun _ ↦ zero_lt_one) zero_lt_one y
    obtain ⟨â, hsol, huniq_â⟩ := huniq
    have hmom := hpSpline_classical_moments_eq (a := 0) (b := 1) (n := 3)
      zero_lt_one (by norm_num : 2 ≤ 3) sampleGrid5_mem_Icc y 1 hsol
    exact ⟨â, ⟨hsol, hmom.1, hmom.2⟩, fun c hc ↦ huniq_â c hc.1⟩
  · let f : ℝ → ℝ := fun t ↦ c₀ + c₁ * t
    have hf : f ∈ expPolySpace2 (-0) :=
      mem_expPolySpace2_iff.mpr ⟨c₀, c₁, fun x ↦ by simp [f]⟩
    have huniq := existsUnique_isHPSplineNormalSol (a := 0) (b := 1) (n := 3)
      zero_lt_one (by norm_num : 2 ≤ 3) 0 sampleGrid5_mem_Icc
      ⟨⟨0, by omega⟩, ⟨4, by omega⟩, by norm_num [sampleGrid5_apply]⟩
      (fun _ ↦ zero_lt_one) zero_lt_one (fun i ↦ f (sampleGrid5 i))
    obtain ⟨â, hsol, huniq_â⟩ := huniq
    have hrep := (hpSpline_reproduces_expPolySpace2_neg (a := 0) (b := 1) (n := 3) (m := 5)
      zero_lt_one (by norm_num : 2 ≤ 3) (by norm_num : 3 < 5) 0
      strictMono_sampleGrid5 sampleGrid5_zero sampleGrid5_last zero_lt_one hf hsol).1
    exact ⟨â, ⟨hsol, hrep⟩, fun c hc ↦ huniq_â c hc.1⟩

end Papers.arxiv_2202_06678
