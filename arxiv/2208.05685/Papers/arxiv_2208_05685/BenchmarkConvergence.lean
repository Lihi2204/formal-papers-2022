module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Quang A, Nguyen Thanh Huong, Dang
   Quang Long, "Existence results and numerical solution of fully fourth order nonlinear
   functional differential equations", arXiv:2208.05685 (v1), https://arxiv.org/abs/2208.05685.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05685.DiscreteConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Benchmark Convergence Estimates and Section 4 Specializations

Formalization of uniform $C^3([0, 1])$ supremum-norm convergence for the continuous iterative
method (`thm2_supNorm`, `thm2_canonical`, `thm2_canonical_supNorm`, `thm2_tendsto`), nodal and
delayed-nodal $O(N^{-2})$ composite-trapezoidal quadrature bounds (`prop3_eqTp1_eqTp3`),
continuous convergence for Benchmark Example 1 (`example1_continuous_convergence`), second-order
$O(N^{-2})$ discrete convergence for repaired Benchmark Example 2
(`example2Repaired_discrete_secondOrder_convergence`), and global $O(N^{-1})$ discrete convergence
for both formulations of Benchmark Example 4 (`example4Eq45_discrete_convergence`,
`example4Display_discrete_convergence`) under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2208_05685

/-! ### 1. Uniform `supNormIcc` and Canonical Continuous Convergence -/

section ContinuousSupNorm

private lemma continuousOn_iteratedDerivWithin_fin4 {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 4 u (Icc 0 1)) (m : Fin 4) :
    ContinuousOn (iteratedDerivWithin m.1 u (Icc 0 1)) (Icc 0 1) := by
  fin_cases m <;>
    exact hu.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc zero_lt_one)

private lemma iteratedDerivWithin_congr_eqOn_fin4 {u v : ℝ → ℝ}
    (hEq : EqOn u v (Icc 0 1)) (m : Fin 4) :
    EqOn (iteratedDerivWithin m.1 u (Icc 0 1)) (iteratedDerivWithin m.1 v (Icc 0 1)) (Icc 0 1) := by
  have h1 : EqOn (derivWithin u (Icc 0 1)) (derivWithin v (Icc 0 1)) (Icc 0 1) :=
    fun _ ht ↦ derivWithin_congr hEq (hEq ht)
  have h2 : EqOn (iteratedDerivWithin 2 u (Icc 0 1))
      (iteratedDerivWithin 2 v (Icc 0 1)) (Icc 0 1) := fun _ ht ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact derivWithin_congr h1 (h1 ht)
  fin_cases m
  · simpa only [Fin.val_zero, iteratedDerivWithin_zero] using hEq
  · simpa only [Fin.val_one, iteratedDerivWithin_one] using h1
  · exact h2
  · intro t ht
    change iteratedDerivWithin (2 + 1) u (Icc 0 1) t = iteratedDerivWithin (2 + 1) v (Icc 0 1) t
    rw [iteratedDerivWithin_succ]; symm; rw [iteratedDerivWithin_succ]; symm
    exact derivWithin_congr h2 (h2 ht)

/-- Uniform `supNormIcc` convergence estimate for `thm2`:
`‖u_k^(m) - u^(m)‖_[0,1] ≤ M_m * (q^k / (1 - q)) * ‖ψ₁ - ψ₀‖_[0,1]` for `0 ≤ m ≤ 3`. -/
theorem thm2_supNorm (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ} {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M) (k : ℕ) (m : Fin 4) :
    supNormIcc (fun t ↦
        iteratedDerivWithin m.1 (iterU prob ψ₀ k) (Icc 0 1) t -
          iteratedDerivWithin m.1
            (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t) ≤
      greenL1Bound m * (iterErrorFactor (contractionConst L) k *
        supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)) := by
  have huk_cd := iterU_contDiffOn_four prob ψ₀ k
    (iterPsi_continuousOn prob hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd k)
  have hu_cd := (prob.exactSolU_isSolution hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq).1
  have hdiff_cont := (continuousOn_iteratedDerivWithin_fin4 huk_cd m).sub
    (continuousOn_iteratedDerivWithin_fin4 hu_cd m)
  exact (supNormIcc_le_iff hdiff_cont _).mpr fun _ ht ↦
    thm2 prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq hψ₀_cont hψ₀_bd k m ht

/-- Canonical pointwise specialization of `thm2` starting from `ψ₀(t) = f(t, 0, ..., 0)`. -/
theorem thm2_canonical (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) (k : ℕ) (m : Fin 4) {t : ℝ} (ht : t ∈ Icc 0 1) :
    let ψ₀ := canonicalPsiZero prob
    |iteratedDerivWithin m.1 (iterU prob ψ₀ k) (Icc 0 1) t -
        iteratedDerivWithin m.1
          (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t| ≤
      greenL1Bound m * (iterErrorFactor (contractionConst L) k *
        supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)) :=
  thm2 prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    (continuousOn_canonicalPsiZero prob hM hf_cont)
    (fun _ hs ↦ by rw [canonicalPsiZero_apply]; exact hf_bd _ (prob.pair_zero_mem_domainD hM hs))
    k m ht

/-- Canonical uniform `supNormIcc` specialization of `thm2_supNorm` starting from
`ψ₀(t) = f(t, 0, ..., 0)`. -/
theorem thm2_canonical_supNorm (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) (k : ℕ) (m : Fin 4) :
    let ψ₀ := canonicalPsiZero prob
    supNormIcc (fun t ↦
        iteratedDerivWithin m.1 (iterU prob ψ₀ k) (Icc 0 1) t -
          iteratedDerivWithin m.1
            (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t) ≤
      greenL1Bound m * (iterErrorFactor (contractionConst L) k *
        supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)) :=
  thm2_supNorm prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    (continuousOn_canonicalPsiZero prob hM hf_cont)
    (fun _ hs ↦ by rw [canonicalPsiZero_apply]; exact hf_bd _ (prob.pair_zero_mem_domainD hM hs))
    k m

/-- Uniform convergence `‖u_k^(m) - u^(m)‖_[0,1] → 0` as `k → ∞` for `0 ≤ m ≤ 3`. -/
theorem thm2_tendsto (prob : BVPProblem) {M : ℝ} {L : Fin 8 → ℝ} {ψ₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cont : ContinuousOn ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M) (m : Fin 4) :
    Tendsto (fun k : ℕ ↦ supNormIcc (fun t ↦
      iteratedDerivWithin m.1 (iterU prob ψ₀ k) (Icc 0 1) t -
        iteratedDerivWithin m.1
          (prob.exactSolU hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq) (Icc 0 1) t))
      atTop (𝓝 0) := by
  let d := supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)
  have hpow : Tendsto (fun k : ℕ ↦ (contractionConst L) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (contractionConst_nonneg L hL_nn) hq
  have hrhs : Tendsto (fun k : ℕ ↦ greenL1Bound m *
      (iterErrorFactor (contractionConst L) k * d)) atTop (𝓝 0) := by
    have h1 := ((hpow.div_const (1 - contractionConst L)).mul_const d).const_mul (greenL1Bound m)
    simpa only [iterErrorFactor_def, zero_div, zero_mul, mul_zero] using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ supNormIcc_nonneg _)
    (fun k ↦ thm2_supNorm prob hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq hψ₀_cont hψ₀_bd k m)

end ContinuousSupNorm

/-! ### 2. Nodal and Delayed-Nodal Quadrature Estimates -/

section NodalQuadrature

/-- Nodal and delayed-nodal $O(N^{-2})$ composite
trapezoidal quadrature bounds for `discOp0`, `discOp1`, and `discOp2`. -/
theorem prop3_eqTp1_eqTp3 {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1))
    (φ : Fin 4 → ℝ → ℝ) (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, φ m t ∈ Icc 0 1) :
    ∃ C ≥ 0, ∀ {N : ℕ}, 0 < N → ∀ i ≤ N,
      (|ODE.clampedBeamOp0 ψ (gridNode N i) - discOp0 N ψ (gridNode N i)| ≤ C / (N : ℝ) ^ 2 ∧
        |ODE.clampedBeamOp1 ψ (gridNode N i) - discOp1 N ψ (gridNode N i)| ≤ C / (N : ℝ) ^ 2 ∧
        |ODE.clampedBeamOp2 ψ (gridNode N i) - discOp2 N ψ (gridNode N i)| ≤ C / (N : ℝ) ^ 2) ∧
      (∀ m : Fin 4,
        |ODE.clampedBeamOp0 ψ (φ m (gridNode N i)) - discOp0 N ψ (φ m (gridNode N i))| ≤
            C / (N : ℝ) ^ 2 ∧
          |ODE.clampedBeamOp1 ψ (φ m (gridNode N i)) - discOp1 N ψ (φ m (gridNode N i))| ≤
            C / (N : ℝ) ^ 2 ∧
          |ODE.clampedBeamOp2 ψ (φ m (gridNode N i)) - discOp2 N ψ (φ m (gridNode N i))| ≤
            C / (N : ℝ) ^ 2) := by
  obtain ⟨C, hC, h⟩ := prop3_op012 hψ
  refine ⟨C, hC, fun {N} hN i hi ↦ ?_⟩
  have ht := gridNode_mem_Icc hN hi
  exact ⟨h hN ht, fun m ↦ h hN (hφ_mem m _ ht)⟩

end NodalQuadrature

/-! ### 3. Example 1 Continuous Convergence -/

section Example1Continuous

/-- Pointwise and uniform `supNormIcc` convergence of the canonical continuous iterative method
for `example1Prob` (`M = 25`, `L = ![6, 12 / 5, 0, 0, 0, 0, 0, 0]`) to the exact solution
`u(t) = 1 / (t + 1)` and its derivatives up to order `3`. -/
theorem example1_continuous_convergence :
    let ψ₀ := canonicalPsiZero example1Prob
    let d := supNormIcc (fun s ↦ iterPsi example1Prob ψ₀ 1 s - ψ₀ s)
    ∀ (k : ℕ) (m : Fin 4),
      (∀ t ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin m.1 (iterU example1Prob ψ₀ k) (Icc 0 1) t -
            iteratedDerivWithin m.1 (fun s ↦ 1 / (s + 1)) (Icc 0 1) t| ≤
          greenL1Bound m * ((7 / 320 : ℝ) ^ k / (1 - 7 / 320) * d)) ∧
      supNormIcc (fun t ↦
          iteratedDerivWithin m.1 (iterU example1Prob ψ₀ k) (Icc 0 1) t -
            iteratedDerivWithin m.1 (fun s ↦ 1 / (s + 1)) (Icc 0 1) t) ≤
        greenL1Bound m * ((7 / 320 : ℝ) ^ k / (1 - 7 / 320) * d) := by
  intro ψ₀ d k m
  obtain ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example1_thm1_hypotheses
  obtain ⟨_, _, _, _, hu_uniq⟩ := example1_existsUnique
  have hu_eq := hu_uniq _
    (example1Prob.exactSolU_isSolution hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq)
    (example1Prob.exactSolU_satisfiesAPrioriBound hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq)
  have hdm := iteratedDerivWithin_congr_eqOn_fin4 hu_eq m
  have hfac : iterErrorFactor (contractionConst ![6, 12 / 5, 0, 0, 0, 0, 0, 0]) k =
      (7 / 320 : ℝ) ^ k / (1 - 7 / 320) := by rw [iterErrorFactor_def, example1_contractionConst]
  have hsup := thm2_canonical_supNorm example1Prob hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq k m
  rw [hfac] at hsup
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have h := thm2_canonical example1Prob hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq k m ht
    rw [hfac] at h; rwa [hdm ht] at h
  · have hcongr : supNormIcc (fun t ↦
        iteratedDerivWithin m.1 (iterU example1Prob ψ₀ k) (Icc 0 1) t -
          iteratedDerivWithin m.1 (fun s ↦ 1 / (s + 1)) (Icc 0 1) t) =
        supNormIcc (fun t ↦
          iteratedDerivWithin m.1 (iterU example1Prob ψ₀ k) (Icc 0 1) t -
            iteratedDerivWithin m.1 (example1Prob.exactSolU hM.le hφ hφ_mem hf_cont hf_bd
              hL_nn hf_lip hq) (Icc 0 1) t) := by
      simp only [supNormIcc_def]; congr 1; ext y; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by dsimp only; rw [hdm ht]⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by dsimp only; rw [hdm ht]⟩
    rwa [hcongr]

end Example1Continuous

/-! ### 4. Example 2 Repaired Second-Order Discrete Convergence -/

section Example2SecondOrder

private lemma discSupNorm_congr_Icc {N : ℕ} (hN : 0 < N) {g₁ g₂ : ℝ → ℝ}
    (hEq : EqOn g₁ g₂ (Icc 0 1)) : discSupNorm N g₁ = discSupNorm N g₂ := by
  simp only [discSupNorm_def]
  exact Finset.sup'_congr Finset.nonempty_range_add_one rfl fun i hi ↦ by
    rw [hEq (gridNode_mem_Icc hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))]

private lemma hasDerivAt_piecewise1 (a : ℝ) {g₁ g₂ g₁' g₂' : ℝ → ℝ}
    (ha : g₁ a = g₂ a) (ha' : g₁' a = g₂' a)
    (hd1 : ∀ u, HasDerivAt g₁ (g₁' u) u) (hd2 : ∀ u, HasDerivAt g₂ (g₂' u) u) (u : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ a then g₁ x else g₂ x)
      (if u ≤ a then g₁' u else g₂' u) u := by
  have hL : ∀ x ≤ a, (if x ≤ a then g₁ x else g₂ x) = g₁ x := fun _ hx ↦ by split_ifs; rfl
  have hR : ∀ x, a < x → (if x ≤ a then g₁ x else g₂ x) = g₂ x := fun _ hx ↦ by
    split_ifs with h
    · exact absurd h (not_le.mpr hx)
    · rfl
  rcases lt_trichotomy u a with hu | rfl | hu
  · rw [show (if u ≤ a then g₁' u else g₂' u) = g₁' u by
        split_ifs with h <;> [rfl; exact absurd hu.le h]]
    exact (hd1 u).congr_of_eventuallyEq
      (by filter_upwards [eventually_lt_nhds hu] with x hx using hL x hx.le)
  · rw [show (if u ≤ u then g₁' u else g₂' u) = g₁' u by
        split_ifs with h <;> [rfl; exact absurd le_rfl h]]
    have hr : HasDerivWithinAt (fun x ↦ if x ≤ u then g₁ x else g₂ x) (g₁' u) (Ici u) u :=
      (ha' ▸ (hd2 u).hasDerivWithinAt).congr
        (fun x hx ↦ by rcases eq_or_lt_of_le hx with rfl | hgt
                       · exact (hL u le_rfl).trans ha
                       · exact hR x hgt)
        ((hL u le_rfl).trans ha)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using
      (((hd1 u).hasDerivWithinAt (s := Iic u)).congr (fun x hx ↦ hL x hx) (hL u le_rfl)).union hr
  · rw [show (if u ≤ a then g₁' u else g₂' u) = g₂' u by
        split_ifs with h <;> [exact absurd h (not_le.mpr hu); rfl]]
    exact (hd2 u).congr_of_eventuallyEq
      (by filter_upwards [eventually_gt_nhds hu] with x hx using hR x hx)

private noncomputable def smoothClamp (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 / 4 else if u ≤ 1 / 2 then 1 / 4 + 4 * u ^ 3 - 4 * u ^ 4 else u

private noncomputable def smoothClamp' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 / 2 then 12 * u ^ 2 - 16 * u ^ 3 else 1

private noncomputable def smoothClamp'' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 / 2 then 24 * u - 48 * u ^ 2 else 0

private lemma smoothClamp_eq_of_ge_half {u : ℝ} (hu : 1 / 2 ≤ u) : smoothClamp u = u := by
  unfold smoothClamp; split_ifs with h0 h1
  · linarith
  · have : u = 1 / 2 := le_antisymm h1 hu; subst this; norm_num
  · rfl

private lemma smoothClamp_bounds (u : ℝ) :
    1 / 4 ≤ smoothClamp u ∧ smoothClamp u ≤ max (1 / 2) u := by
  unfold smoothClamp; split_ifs with h0 h1
  · exact ⟨le_rfl, le_trans (by norm_num) (le_max_left _ _)⟩
  · push Not at h0
    refine ⟨by nlinarith [pow_nonneg h0.le 3,
        show 4 * u ^ 3 - 4 * u ^ 4 = 4 * u ^ 3 * (1 - u) by ring],
      (?_ : 1 / 4 + 4 * u ^ 3 - 4 * u ^ 4 ≤ 1 / 2).trans (le_max_left _ _)⟩
    have hf : 0 ≤ (1 / 2 - u) * (1 / 2 + u + 2 * u ^ 2 * (1 - 2 * u)) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg u])
    linarith [show 1 / 2 - (1 / 4 + 4 * u ^ 3 - 4 * u ^ 4) =
      (1 / 2 - u) * (1 / 2 + u + 2 * u ^ 2 * (1 - 2 * u)) by ring]
  · push Not at h0 h1; exact ⟨by linarith, le_max_right _ _⟩

private lemma hasDerivAt_smoothClamp (u : ℝ) : HasDerivAt smoothClamp (smoothClamp' u) u :=
  hasDerivAt_piecewise1 0 (g₁ := fun _ ↦ 1 / 4)
    (g₂ := fun x ↦ if x ≤ 1 / 2 then 1 / 4 + 4 * x ^ 3 - 4 * x ^ 4 else x)
    (g₁' := fun _ ↦ 0) (g₂' := fun x ↦ if x ≤ 1 / 2 then 12 * x ^ 2 - 16 * x ^ 3 else 1)
    (by norm_num) (by norm_num)
    (fun x ↦ hasDerivAt_const x (1 / 4 : ℝ))
    (hasDerivAt_piecewise1 (1 / 2)
      (g₁ := fun x ↦ 1 / 4 + 4 * x ^ 3 - 4 * x ^ 4) (g₂ := id)
      (g₁' := fun x ↦ 12 * x ^ 2 - 16 * x ^ 3) (g₂' := fun _ ↦ 1)
      (by norm_num) (by norm_num)
      (fun x ↦ by
        convert (((hasDerivAt_id' x).pow 3).const_mul 4).const_add (1 / 4 : ℝ) |>.sub
          (((hasDerivAt_id' x).pow 4).const_mul 4) using 1; ring)
      (fun x ↦ hasDerivAt_id x)) u

private lemma contDiff_smoothClamp : ContDiff ℝ 2 smoothClamp := by
  have hd2 : ∀ u, HasDerivAt smoothClamp' (smoothClamp'' u) u :=
    hasDerivAt_piecewise1 0 (g₁ := fun _ ↦ 0)
      (g₂ := fun x ↦ if x ≤ 1 / 2 then 12 * x ^ 2 - 16 * x ^ 3 else 1)
      (g₁' := fun _ ↦ 0) (g₂' := fun x ↦ if x ≤ 1 / 2 then 24 * x - 48 * x ^ 2 else 0)
      (by norm_num) (by norm_num)
      (fun x ↦ hasDerivAt_const x (0 : ℝ))
      (hasDerivAt_piecewise1 (1 / 2)
        (g₁ := fun x ↦ 12 * x ^ 2 - 16 * x ^ 3) (g₂ := fun _ ↦ 1)
        (g₁' := fun x ↦ 24 * x - 48 * x ^ 2) (g₂' := fun _ ↦ 0)
        (by norm_num) (by norm_num)
        (fun x ↦ by
          convert (((hasDerivAt_id' x).pow 2).const_mul 12).sub
            (((hasDerivAt_id' x).pow 3).const_mul 16) using 1; ring)
        (fun x ↦ hasDerivAt_const x (1 : ℝ)))
  have hc2 : Continuous smoothClamp'' :=
    Continuous.if_le continuous_const
      (Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
        (fun x (hx : x = 1 / 2) ↦ by rw [hx]; norm_num))
      continuous_id continuous_const (fun x (hx : x = 0) ↦ by rw [hx]; norm_num)
  have hderiv1 : deriv smoothClamp = smoothClamp' := funext fun u ↦ (hasDerivAt_smoothClamp u).deriv
  have hderiv2 : deriv smoothClamp' = smoothClamp'' := funext fun u ↦ (hd2 u).deriv
  have hcd1 : ContDiff ℝ 1 smoothClamp' :=
    contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hd2 u).differentiableAt, hderiv2 ▸ hc2⟩
  rw [show (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) from rfl]
  exact (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun u ↦ (hasDerivAt_smoothClamp u).differentiableAt, fun h ↦ absurd h (by simp),
      hderiv1 ▸ hcd1⟩

private lemma abs_smoothClamp_sub_le (u₁ u₂ : ℝ) :
    |smoothClamp u₁ - smoothClamp u₂| ≤ |u₁ - u₂| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_smoothClamp x).hasDerivWithinAt)
    (fun x _ ↦ by
      have hb : 0 ≤ smoothClamp' x ∧ smoothClamp' x ≤ 1 := by
        unfold smoothClamp'; split_ifs with h0 h1
        · exact ⟨le_rfl, zero_le_one⟩
        · push Not at h0
          exact ⟨by nlinarith [sq_nonneg x,
              show 12 * x ^ 2 - 16 * x ^ 3 = 4 * x ^ 2 * (3 - 4 * x) by ring],
            by nlinarith [sq_nonneg (1 - 2 * x),
              show 1 - (12 * x ^ 2 - 16 * x ^ 3) = (1 - 2 * x) ^ 2 * (1 + 4 * x) by ring]⟩
        · exact ⟨zero_le_one, le_rfl⟩
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hb.2⟩)
    (mem_univ u₂) (mem_univ u₁)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h
  exact h

private lemma rpow32_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma rpow32_lip {R x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxR : x ≤ R) (hyR : y ≤ R) :
    |y ^ (3 / 2 : ℝ) - x ^ (3 / 2 : ℝ)| ≤ (3 / 2) * Real.sqrt R * |y - x| := by
  suffices h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R →
      b ^ (3 / 2 : ℝ) - a ^ (3 / 2 : ℝ) ≤ (3 / 2) * Real.sqrt R * (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx0 hxy (by norm_num))),
        abs_of_nonneg (sub_nonneg.mpr hxy)]; exact h x y hx0 hxy hyR
    · rw [abs_sub_comm (y ^ (3 / 2 : ℝ)), abs_sub_comm y x,
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy0 hyx (by norm_num))),
        abs_of_nonneg (sub_nonneg.mpr hyx)]; exact h y x hy0 hyx hxR
  intro a b ha hab hbR
  rw [rpow32_eq_mul_sqrt ha, rpow32_eq_mul_sqrt (ha.trans hab)]
  have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hsqR : Real.sqrt b ≤ Real.sqrt R := Real.sqrt_le_sqrt hbR
  have hprod : (Real.sqrt b + Real.sqrt a) * (Real.sqrt b - Real.sqrt a) = b - a := by
    nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt (ha.trans hab)]
  have h2a : 2 * a ≤ Real.sqrt b * (Real.sqrt b + Real.sqrt a) := by
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg a)
    nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt (ha.trans hab)]
  have hstep : 2 * a * (Real.sqrt b - Real.sqrt a) ≤ Real.sqrt b * (b - a) := by
    calc 2 * a * (Real.sqrt b - Real.sqrt a)
        ≤ Real.sqrt b * (Real.sqrt b + Real.sqrt a) * (Real.sqrt b - Real.sqrt a) :=
          mul_le_mul_of_nonneg_right h2a (sub_nonneg.mpr hsq)
      _ = Real.sqrt b * (b - a) := by rw [mul_assoc, hprod]
  nlinarith [sub_nonneg.mpr hab]

private noncomputable def example2SmoothProb : BVPProblem where
  f := fun t x ↦ Real.exp (-t) * ((smoothClamp (x 0)) ^ (3 / 2 : ℝ)) * x 1
  φ := fun _ t ↦ t / 2
  a := 1; b := Real.exp 1; c := 1; d := Real.exp 1

private lemma example2Smooth_hypotheses :
    let L : Fin 8 → ℝ := ![7, 5, 0, 0, 0, 0, 0, 0]
    (0 : ℝ) ≤ 13 ∧ (13 : ℝ) < 15 ∧
      (∀ m, ContDiffOn ℝ 2 (example2SmoothProb.φ m) (Icc 0 1)) ∧
      (∀ m, ∀ t ∈ Icc 0 1, example2SmoothProb.φ m t ∈ Icc 0 1) ∧
      ContDiffOn ℝ 2 (Function.uncurry example2SmoothProb.f) (example2SmoothProb.domainD 15) ∧
      (∀ p ∈ example2SmoothProb.domainD 15, |example2SmoothProb.f p.1 p.2| ≤ 13) ∧
      (∀ i, 0 ≤ L i) ∧
      (∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
        (t, x₁) ∈ example2SmoothProb.domainD 15 → (t, x₂) ∈ example2SmoothProb.domainD 15 →
        |example2SmoothProb.f t x₁ - example2SmoothProb.f t x₂| ≤
          ∑ i : Fin 8, L i * |x₁ i - x₂ i|) ∧
      contractionConst L < 1 ∧ L 7 = 0 := by
  intro L
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hB_le : Real.exp 1 + 5 / 128 ≤ 69 / 25 := by linarith
  have hsqrtB : Real.sqrt (69 / 25) ≤ 167 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnorm0 : example2SmoothProb.hermiteDerivNorm 0 = Real.exp 1 := example2_hermiteDerivNorm.1
  have hB0 : example2SmoothProb.stateBound 15 0 = Real.exp 1 + 5 / 128 := by
    rw [BVPProblem.stateBound_zero, hnorm0, greenL1Bound_zero]; ring
  have hB1 : example2SmoothProb.stateBound 15 1 = Real.exp 1 + 5 / 128 := by
    rw [BVPProblem.stateBound_one, hnorm0, greenL1Bound_zero]; ring
  have hsc_bd : ∀ u : ℝ, |u| ≤ 69 / 25 → smoothClamp u ≤ 69 / 25 := fun u hu ↦
    (smoothClamp_bounds u).2.trans (max_le (by norm_num) ((le_abs_self u).trans hu))
  refine ⟨by norm_num, by norm_num, fun _ ↦ (contDiff_id.div_const 2).contDiffOn,
    fun _ t ht ↦ by change t / 2 ∈ Icc 0 1; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ?_, ?_, fun i ↦ by fin_cases i <;> norm_num [L], ?_, ?_, by norm_num [L]⟩
  · have hp0 : ContDiff ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ p.2 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))).contDiff
    have hp1 : ContDiff ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ p.2 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 1).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin 8 → ℝ))).contDiff
    have hrpow : ContDiff ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ (smoothClamp (p.2 0)) ^ (3 / 2 : ℝ)) := by
      rw [contDiff_iff_contDiffAt]; intro p
      exact (Real.contDiffAt_rpow_const_of_ne
        (by linarith [(smoothClamp_bounds (p.2 0)).1])).comp p
        (contDiff_smoothClamp.comp hp0).contDiffAt
    exact (((Real.contDiff_exp.comp contDiff_fst.neg).mul hrpow).mul hp1).contDiffOn
  · intro p hp; rw [example2SmoothProb.mem_domainD_iff] at hp
    have hx0_pos : 0 ≤ smoothClamp (p.2 0) := by linarith [(smoothClamp_bounds (p.2 0)).1]
    have hx0 : smoothClamp (p.2 0) ≤ 69 / 25 := hsc_bd _ ((hB0 ▸ hp.2 0).trans hB_le)
    have hx1 : |p.2 1| ≤ 69 / 25 := (hB1 ▸ hp.2 1).trans hB_le
    have hexp : |Real.exp (-p.1)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [hp.1.1]
    have hsqrtr := (Real.sqrt_le_sqrt hx0).trans hsqrtB
    have hrpow : |(smoothClamp (p.2 0)) ^ (3 / 2 : ℝ)| ≤ (69 / 25) * (167 / 100) := by
      rw [rpow32_eq_mul_sqrt hx0_pos,
        abs_of_nonneg (mul_nonneg hx0_pos (Real.sqrt_nonneg _))]; gcongr
    change |Real.exp (-p.1) * ((smoothClamp (p.2 0)) ^ (3 / 2 : ℝ)) * p.2 1| ≤ 13
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hexp hrpow (abs_nonneg _) zero_le_one) hx1 (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  · intro t x₁ x₂ h1 h2; rw [example2SmoothProb.mem_domainD_iff] at h1 h2
    have hx10_pos : 0 ≤ smoothClamp (x₁ 0) := by linarith [(smoothClamp_bounds (x₁ 0)).1]
    have hx20_pos : 0 ≤ smoothClamp (x₂ 0) := by linarith [(smoothClamp_bounds (x₂ 0)).1]
    have hx10 : smoothClamp (x₁ 0) ≤ 69 / 25 := hsc_bd _ ((hB0 ▸ h1.2 0).trans hB_le)
    have hx20 : smoothClamp (x₂ 0) ≤ 69 / 25 := hsc_bd _ ((hB0 ▸ h2.2 0).trans hB_le)
    have hx11 : |x₁ 1| ≤ 69 / 25 := (hB1 ▸ h1.2 1).trans hB_le
    have hexp_le : |Real.exp (-t)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [h1.1.1]
    have hsqrt_x20 := (Real.sqrt_le_sqrt hx20).trans hsqrtB
    have hrpow_lip : |(smoothClamp (x₁ 0)) ^ (3 / 2 : ℝ) -
        (smoothClamp (x₂ 0)) ^ (3 / 2 : ℝ)| ≤ (3 / 2 : ℝ) * (167 / 100) * |x₁ 0 - x₂ 0| := by
      have hbase := rpow32_lip hx10_pos hx20_pos hx10 hx20
      rw [abs_sub_comm (smoothClamp (x₂ 0) ^ (3 / 2 : ℝ)),
        abs_sub_comm (smoothClamp (x₂ 0))] at hbase
      have hsc_lip := abs_smoothClamp_sub_le (x₁ 0) (x₂ 0)
      nlinarith [abs_nonneg (x₁ 0 - x₂ 0), abs_nonneg (smoothClamp (x₁ 0) - smoothClamp (x₂ 0))]
    have hrpow_bd : |(smoothClamp (x₂ 0)) ^ (3 / 2 : ℝ)| ≤ (69 / 25) * (167 / 100) := by
      rw [rpow32_eq_mul_sqrt hx20_pos,
        abs_of_nonneg (mul_nonneg hx20_pos (Real.sqrt_nonneg _))]; gcongr
    have hdiff : example2SmoothProb.f t x₁ - example2SmoothProb.f t x₂ = Real.exp (-t) *
        (((smoothClamp (x₁ 0)) ^ (3 / 2 : ℝ) - (smoothClamp (x₂ 0)) ^ (3 / 2 : ℝ)) * x₁ 1 +
          (smoothClamp (x₂ 0)) ^ (3 / 2 : ℝ) * (x₁ 1 - x₂ 1)) := by
      change Real.exp (-t) * ((smoothClamp (x₁ 0)) ^ (3 / 2 : ℝ)) * x₁ 1 -
        Real.exp (-t) * ((smoothClamp (x₂ 0)) ^ (3 / 2 : ℝ)) * x₂ 1 = _; ring
    have hmain : |example2SmoothProb.f t x₁ - example2SmoothProb.f t x₂| ≤
        7 * |x₁ 0 - x₂ 0| + 5 * |x₁ 1 - x₂ 1| := by
      rw [hdiff, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hexp_le).trans ((abs_add_le _ _).trans ?_)
      refine add_le_add ?_ ?_
      · rw [abs_mul]; exact (mul_le_mul hrpow_lip hx11 (abs_nonneg _) (by positivity)).trans
          (by nlinarith [abs_nonneg (x₁ 0 - x₂ 0)])
      · rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hrpow_bd (abs_nonneg _)).trans
          (by nlinarith [abs_nonneg (x₁ 1 - x₂ 1)])
    rw [Fin.sum_univ_eight]
    simpa only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero] using hmain
  · rw [example2_contractionConst]; norm_num

private lemma exp_iteratedDerivWithin (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin n Real.exp (Icc 0 1) t = Real.exp t := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    Real.contDiff_exp.contDiffAt ht]
  simpa only [one_mul, one_pow] using congrFun (iteratedDeriv_exp_const_mul n 1) t

private lemma example2Smooth_exactSolU_eq_exp :
    let h := example2Smooth_hypotheses
    EqOn (example2SmoothProb.exactSolU (h.1.trans_lt h.2.1).le
      (fun m ↦ (h.2.2.1 m).continuousOn) h.2.2.2.1 h.2.2.2.2.1.continuousOn
      (fun p hp ↦ (h.2.2.2.2.2.1 p hp).trans h.2.1.le) h.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1) Real.exp (Icc 0 1) := by
  intro h
  obtain ⟨_, _, _, huniq⟩ := example2SmoothProb.thm1 (by norm_num : (0 : ℝ) < 15)
    (fun m ↦ (h.2.2.1 m).continuousOn) h.2.2.2.1 h.2.2.2.2.1.continuousOn
    (fun p hp ↦ (h.2.2.2.2.2.1 p hp).trans h.2.1.le) h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
  have hexp_sol : example2SmoothProb.IsSolution Real.exp := by
    rw [example2SmoothProb.isSolution_iff]
    refine ⟨Real.contDiff_exp.contDiffOn, Real.exp_zero, rfl,
      by change derivWithin Real.exp (Icc 0 1) 0 = 1
         rw [← iteratedDerivWithin_one, exp_iteratedDerivWithin 1 (left_mem_Icc.mpr zero_le_one),
           Real.exp_zero],
      by change derivWithin Real.exp (Icc 0 1) 1 = Real.exp 1
         rw [← iteratedDerivWithin_one, exp_iteratedDerivWithin 1 (right_mem_Icc.mpr zero_le_one)],
      fun t ht ↦ ?_⟩
    rw [exp_iteratedDerivWithin 4 ht]; dsimp only [example2SmoothProb]
    rw [BVPProblem.evalState_zero, BVPProblem.evalState_one,
      smoothClamp_eq_of_ge_half (by linarith [Real.one_le_exp ht.1])]
    change Real.exp t = Real.exp (-t) * ((Real.exp t) ^ (3 / 2 : ℝ)) * Real.exp (t / 2)
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  obtain ⟨_, _, hv_ap, hv_eq, _⟩ := example2Repaired_existsUnique
  have hexp_ap : example2SmoothProb.SatisfiesAPrioriBound 15 Real.exp := fun m t ht ↦ by
    change |iteratedDerivWithin m.1 Real.exp (Icc 0 1) t| ≤
      example2RepairedProb.hermiteDerivNorm m + greenL1Bound m * 15
    rw [← iteratedDerivWithin_congr_eqOn_fin4 hv_eq m ht]; exact hv_ap m t ht
  exact (huniq _ (example2SmoothProb.exactSolU_isSolution _ _ _ _ _ _ _ _)
    (example2SmoothProb.exactSolU_satisfiesAPrioriBound _ _ _ _ _ _ _ _)).trans
    (huniq Real.exp hexp_sol hexp_ap).symm

private lemma example2_canonicalPsiZero_eq :
    canonicalPsiZero example2RepairedProb = canonicalPsiZero example2SmoothProb := by
  ext t; simp [canonicalPsiZero_apply, example2RepairedProb_f, example2SmoothProb]

private lemma example2_iterPsi_eq_smooth (k : ℕ) :
    let ψ₀ := canonicalPsiZero example2RepairedProb
    EqOn (iterPsi example2RepairedProb ψ₀ k) (iterPsi example2SmoothProb ψ₀ k) (Icc 0 1) := by
  intro ψ₀
  obtain ⟨_, hφ, hφ_mem, hf_cont, hf_bd, _, _, _⟩ := example2Repaired_thm1_hypotheses
  have hψ₀_cont := continuousOn_canonicalPsiZero example2RepairedProb (by norm_num) hf_cont
  have hψ₀_bd : ∀ t ∈ Icc (0 : ℝ) 1, |ψ₀ t| ≤ 15 := fun t ht ↦ by
    dsimp only [ψ₀]; rw [canonicalPsiZero_apply]
    exact hf_bd _ (example2RepairedProb.pair_zero_mem_domainD (by norm_num) ht)
  induction k with
  | zero => exact eqOn_refl _ _
  | succ k ih =>
    intro t ht
    have hpos := (example2_inducedState_pos_on_ball example2RepairedProb rfl rfl rfl rfl hφ_mem).1
      (iterPsi_continuousOn example2RepairedProb hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd k)
      (fun _ hs ↦
        iterPsi_abs_le example2RepairedProb hφ hφ_mem hf_cont hf_bd hψ₀_cont hψ₀_bd k hs) t ht
    have hge : 1 / 2 ≤ example2RepairedProb.inducedState (iterPsi example2RepairedProb ψ₀ k) t 0 :=
      (by norm_num : (1 / 2 : ℝ) ≤ 123 / 128).trans hpos.1
    have hst := example2RepairedProb.inducedState_congr_Icc ih t
    have hst_prob : example2RepairedProb.inducedState (iterPsi example2SmoothProb ψ₀ k) t =
        example2SmoothProb.inducedState (iterPsi example2SmoothProb ψ₀ k) t := rfl
    rw [iterPsi_succ_apply, iterPsi_succ_apply, BVPProblem.opA_apply, BVPProblem.opA_apply,
      ← hst_prob, ← hst, example2RepairedProb_f]
    let st := example2RepairedProb.inducedState (iterPsi example2RepairedProb ψ₀ k) t
    change Real.exp (-t) * (st 0 ^ (3 / 2 : ℝ)) * st 1 =
      Real.exp (-t) * ((smoothClamp (st 0)) ^ (3 / 2 : ℝ)) * st 1
    rw [smoothClamp_eq_of_ge_half hge]

private lemma example2_discPsi_eq_smooth {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    let ψ₀ := canonicalPsiZero example2RepairedProb
    ∀ t ∈ Icc (0 : ℝ) 1,
      |discPsi example2RepairedProb ψ₀ N k t| ≤ 15 ∧
        discPsi example2RepairedProb ψ₀ N k t = discPsi example2SmoothProb ψ₀ N k t := by
  intro ψ₀
  have hN_pos : 0 < N := by omega
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsqrtB : Real.sqrt (29 / 10) ≤ 171 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpoly_ge : ∀ s ∈ Icc (0 : ℝ) 1, 1 ≤ example2RepairedProb.hermitePoly s := fun s hs ↦ by
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    change 1 ≤ example2Prob.hermitePoly s; rw [example2_hermitePoly]
    nlinarith [hs.1, pow_nonneg hs.1 2, pow_nonneg hs.1 3]
  have hpoly_le : ∀ s ∈ Icc (0 : ℝ) 1,
      |example2RepairedProb.hermitePoly s| ≤ Real.exp 1 := fun s hs ↦ by
    have hn0 : example2RepairedProb.hermiteDerivNorm 0 = Real.exp 1 := example2_hermiteDerivNorm.1
    rw [← hn0]
    simpa only [Fin.val_zero, iteratedDerivWithin_zero] using
      example2RepairedProb.abs_iteratedDerivWithin_hermitePoly_le_hermiteDerivNorm 0 hs
  obtain ⟨_, _, hφ_mem, _, _, _, _, _⟩ := example2Repaired_thm1_hypotheses
  induction k with
  | zero =>
    intro t _
    have hz : ψ₀ t = 0 := by simp [ψ₀, canonicalPsiZero_apply, example2RepairedProb_f]
    rw [discPsi_zero, discPsi_zero, hz]; exact ⟨by norm_num, rfl⟩
  | succ k ih =>
    have hop_le : ∀ s ∈ Icc (0 : ℝ) 1,
        |discOp0 N (discPsi example2RepairedProb ψ₀ N k) s| ≤ 5 / 32 := fun s hs ↦ by
      have h1 := abs_discOp0_le hN_pos hs
        (fun j hj ↦ (ih _ (gridNode_mem_Icc hN_pos hj)).1)
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hstep : 1 / (64 * (N : ℝ)) ≤ 1 / 128 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [greenL1Bound_zero] at h1; linarith
    intro t ht
    let st := example2RepairedProb.discState N (discPsi example2RepairedProb ψ₀ N k) t
    have hst : st = example2SmoothProb.discState N (discPsi example2SmoothProb ψ₀ N k) t :=
      example2RepairedProb.discState_congr_nodes
        (fun j hj ↦ (ih _ (gridNode_mem_Icc hN_pos hj)).2) t
    have hx0_ge : 1 / 2 ≤ st 0 := by
      dsimp only [st]; rw [BVPProblem.discState_zero]
      have ho := (abs_le.mp (hop_le t ht)).1; linarith [hpoly_ge t ht]
    have hx0_le : st 0 ≤ 29 / 10 := by
      dsimp only [st]; rw [BVPProblem.discState_zero]
      have ho := (abs_le.mp (hop_le t ht)).2
      have hp := (le_abs_self (example2RepairedProb.hermitePoly t)).trans (hpoly_le t ht)
      linarith
    have hx1_abs : |st 1| ≤ 29 / 10 := by
      dsimp only [st]; rw [BVPProblem.discState_one]
      have hφt := hφ_mem 0 t ht
      have hp := hpoly_le _ hφt; have hd := hop_le _ hφt
      linarith [abs_add_le (example2RepairedProb.hermitePoly (example2RepairedProb.φ 0 t))
        (discOp0 N (discPsi example2RepairedProb ψ₀ N k) (example2RepairedProb.φ 0 t))]
    refine ⟨?_, ?_⟩
    · rw [discPsi_succ_apply, BVPProblem.discOpA_apply, example2RepairedProb_f]
      have hx0_nn : 0 ≤ st 0 := by linarith
      have hexp : |Real.exp (-t)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith [ht.1]
      have hsqrtr := (Real.sqrt_le_sqrt hx0_le).trans hsqrtB
      have hrpow : |(st 0) ^ (3 / 2 : ℝ)| ≤ (29 / 10) * (171 / 100) := by
        rw [rpow32_eq_mul_sqrt hx0_nn, abs_of_nonneg (mul_nonneg hx0_nn (Real.sqrt_nonneg _))]
        gcongr
      change |Real.exp (-t) * ((st 0) ^ (3 / 2 : ℝ)) * st 1| ≤ 15
      rw [abs_mul, abs_mul]
      exact (mul_le_mul (mul_le_mul hexp hrpow (abs_nonneg _) zero_le_one) hx1_abs (abs_nonneg _)
        (by norm_num)).trans (by norm_num)
    · rw [discPsi_succ_apply, discPsi_succ_apply, BVPProblem.discOpA_apply,
        BVPProblem.discOpA_apply, ← hst, example2RepairedProb_f]
      change Real.exp (-t) * ((st 0) ^ (3 / 2 : ℝ)) * st 1 =
        Real.exp (-t) * ((smoothClamp (st 0)) ^ (3 / 2 : ℝ)) * st 1
      rw [smoothClamp_eq_of_ge_half hx0_ge]

/-- Second-order $O(N^{-2})$ discrete convergence of the canonical scheme for the repaired
proportional-delay benchmark `example2RepairedProb` directly against `Real.exp`. -/
theorem example2Repaired_discrete_secondOrder_convergence :
    let ψ₀ := canonicalPsiZero example2RepairedProb
    let L : Fin 8 → ℝ := ![7, 5, 0, 0, 0, 0, 0, 0]
    let d := supNormIcc (fun s ↦ iterPsi example2RepairedProb ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 2 ≤ N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU example2RepairedProb ψ₀ N k t - Real.exp t) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discY example2RepairedProb ψ₀ N k t - Real.exp t) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        discSupNorm N (fun t ↦ discV example2RepairedProb ψ₀ N k t - Real.exp t) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ^ 2 ∧
        (∀ i, 0 < i → i < N →
          |discZ example2RepairedProb ψ₀ N k (gridNode N i) - Real.exp (gridNode N i)| ≤
            greenL1Bound 3 * (p_k * d) + C / (N : ℝ) ^ 2) := by
  intro ψ₀ L d
  obtain ⟨hMb, hMlt, hφ_cd, hφ_mem, hf_cd, hf_bd, hL_nn, hf_lip, hq, hL7⟩ :=
    example2Smooth_hypotheses
  obtain ⟨N₀, C, hN₀, hC, hthm⟩ := thm3_canonical_secondOrder_of_noDelayedThirdDeriv
    example2SmoothProb hMb hMlt hφ_cd hφ_mem hf_cd hf_bd hL_nn hf_lip hq hL7
  let uS := example2SmoothProb.exactSolU (hMb.trans_lt hMlt).le
    (fun m ↦ (hφ_cd m).continuousOn) hφ_mem hf_cd.continuousOn
    (fun p hp ↦ (hf_bd p hp).trans hMlt.le) hL_nn hf_lip hq
  have hu_eq : EqOn uS Real.exp (Icc 0 1) := example2Smooth_exactSolU_eq_exp
  have hd_eq : supNormIcc (fun s ↦
      iterPsi example2SmoothProb (canonicalPsiZero example2SmoothProb) 1 s -
        canonicalPsiZero example2SmoothProb s) = d := by
    dsimp only [d, ψ₀]; simp only [supNormIcc_def]; congr 1; ext y; constructor
    · rintro ⟨s, hs, rfl⟩; refine ⟨s, hs, ?_⟩
      dsimp only; rw [← example2_canonicalPsiZero_eq, example2_iterPsi_eq_smooth 1 hs]
    · rintro ⟨s, hs, rfl⟩; refine ⟨s, hs, ?_⟩
      dsimp only; rw [← example2_canonicalPsiZero_eq, example2_iterPsi_eq_smooth 1 hs]
  have hd1 : EqOn (derivWithin Real.exp (Icc 0 1)) Real.exp (Icc 0 1) := fun t ht ↦ by
    rw [← iteratedDerivWithin_one]; exact exp_iteratedDerivWithin 1 ht
  refine ⟨N₀, C, hN₀, hC, fun {N} hN k ↦ ?_⟩
  have hN_pos : 0 < N := by omega
  have hnodes_eq : ∀ j ≤ N,
      discPsi example2RepairedProb ψ₀ N k (gridNode N j) =
        discPsi example2SmoothProb (canonicalPsiZero example2SmoothProb) N k (gridNode N j) := by
    intro j hj; rw [← example2_canonicalPsiZero_eq]
    exact (example2_discPsi_eq_smooth (le_trans hN₀ hN) k _ (gridNode_mem_Icc hN_pos hj)).2
  obtain ⟨hU, hY, hV, hZ⟩ := hthm hN k
  rw [hd_eq] at hU hY hV hZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcongr : discSupNorm N (fun t ↦ discU example2RepairedProb ψ₀ N k t - Real.exp t) =
        discSupNorm N (fun t ↦
          discU example2SmoothProb (canonicalPsiZero example2SmoothProb) N k t - uS t) :=
      discSupNorm_congr_Icc hN_pos fun t ht ↦ by
        rw [discU_apply, discU_apply, discOp0_congr_nodes hnodes_eq, hu_eq ht]; rfl
    rwa [hcongr]
  · have hcongr : discSupNorm N (fun t ↦ discY example2RepairedProb ψ₀ N k t - Real.exp t) =
        discSupNorm N (fun t ↦
          discY example2SmoothProb (canonicalPsiZero example2SmoothProb) N k t -
            derivWithin uS (Icc 0 1) t) :=
      discSupNorm_congr_Icc hN_pos fun t ht ↦ by
        rw [discY_apply, discY_apply, discOp1_congr_nodes hnodes_eq,
          derivWithin_congr hu_eq (hu_eq ht), hd1 ht]; rfl
    rwa [hcongr]
  · have hcongr : discSupNorm N (fun t ↦ discV example2RepairedProb ψ₀ N k t - Real.exp t) =
        discSupNorm N (fun t ↦
          discV example2SmoothProb (canonicalPsiZero example2SmoothProb) N k t -
            iteratedDerivWithin 2 uS (Icc 0 1) t) :=
      discSupNorm_congr_Icc hN_pos fun t ht ↦ by
        have h2 : iteratedDerivWithin 2 uS (Icc 0 1) t =
            iteratedDerivWithin 2 Real.exp (Icc 0 1) t :=
          iteratedDerivWithin_congr_eqOn_fin4 hu_eq 2 ht
        rw [discV_apply, discOp2_congr_nodes hnodes_eq, h2, exp_iteratedDerivWithin 2 ht]; rfl
    rwa [hcongr]
  · intro i hi0 hiN
    have ht := gridNode_mem_Icc hN_pos hiN.le
    have hz := hZ i hi0 hiN
    have h3 : iteratedDerivWithin 3 uS (Icc 0 1) (gridNode N i) =
        iteratedDerivWithin 3 Real.exp (Icc 0 1) (gridNode N i) :=
      iteratedDerivWithin_congr_eqOn_fin4 hu_eq 3 ht
    rw [discZ_apply, discOp3_congr_nodes hnodes_eq]
    change |discZ example2SmoothProb (canonicalPsiZero example2SmoothProb) N k (gridNode N i) -
      Real.exp (gridNode N i)| ≤ _
    rwa [show iteratedDerivWithin 3 (example2SmoothProb.exactSolU _ _ _ _ _ _ _ _)
        (Icc 0 1) (gridNode N i) = iteratedDerivWithin 3 uS (Icc 0 1) (gridNode N i) from rfl,
      h3, exp_iteratedDerivWithin 3 ht] at hz

end Example2SecondOrder

/-! ### 5. Example 4 Global $O(N^{-1})$ Discrete Convergence -/

section Example4Convergence

private lemma example4_hf_bd_strict (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {prob : BVPProblem}
    (hf : prob.f = fun t x ↦ t ^ 2 - (1 / 4) * x 0 + (1 / 4) * x 1 ^ 2 + α * x 2 * x 3 +
      (1 / 8) * (x 4 + x 5) * x 0 + (1 / 4) * (Real.sin (x 6) + Real.cos (x 7)))
    (ha : prob.a = 1) (hb : prob.b = 19 / 6) (hc : prob.c = 1) (hd : prob.d = 7 / 2)
    {p : ℝ × (Fin 8 → ℝ)} (hp : p ∈ prob.domainD 23) : |prob.f p.1 p.2| ≤ 226 / 10 := by
  have hhp : prob.hermitePoly = example4ProbDisplay.hermitePoly := by
    ext t; rw [prob.hermitePoly_apply, ODE.clampedBeamBoundaryPoly_def, ha, hb, hc, hd,
      example4_hermitePoly]; ring
  obtain ⟨hn0, hn1, hn2, _⟩ := example4_hermiteDerivNorm
  have hh0 : prob.hermiteDerivNorm 0 = 19 / 6 := by
    simp only [BVPProblem.hermiteDerivNorm_def, hhp] at hn0 ⊢; exact hn0
  have hh1 : prob.hermiteDerivNorm 1 = 7 / 2 := by
    simp only [BVPProblem.hermiteDerivNorm_def, hhp] at hn1 ⊢; exact hn1
  have hh2 : prob.hermiteDerivNorm 2 = 3 := by
    simp only [BVPProblem.hermiteDerivNorm_def, hhp] at hn2 ⊢; exact hn2
  have hg1 : greenL1Bound 1 < 1 / 120 := by
    rw [greenL1Bound_one]
    have hsq : (173 : ℝ) / 100 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [prob.mem_domainD_iff] at hp
  have hx0 : |p.2 0| ≤ 413 / 128 := by
    have hB : prob.stateBound 23 0 = 413 / 128 := by
      rw [BVPProblem.stateBound_zero, hh0, greenL1Bound_zero]; norm_num
    exact hB ▸ hp.2 0
  have hx1 : |p.2 1| ≤ 413 / 128 := by
    have hB : prob.stateBound 23 1 = 413 / 128 := by
      rw [BVPProblem.stateBound_one, hh0, greenL1Bound_zero]; norm_num
    exact hB ▸ hp.2 1
  have hx2 : |p.2 2| ≤ 37 / 10 := (hp.2 2).trans (by rw [BVPProblem.stateBound_two, hh1]; linarith)
  have hx3 : |p.2 3| ≤ 37 / 10 :=
    (hp.2 3).trans (by rw [BVPProblem.stateBound_three, hh1]; linarith)
  have hx4 : |p.2 4| ≤ 59 / 12 := by
    have hB : prob.stateBound 23 4 = 59 / 12 := by
      rw [BVPProblem.stateBound_four, hh2, greenL1Bound_two]; norm_num
    exact hB ▸ hp.2 4
  have hx5 : |p.2 5| ≤ 59 / 12 := by
    have hB : prob.stateBound 23 5 = 59 / 12 := by
      rw [BVPProblem.stateBound_five, hh2, greenL1Bound_two]; norm_num
    exact hB ▸ hp.2 5
  have ht2 : |p.1 ^ 2| ≤ 1 := by
    rw [abs_pow]; nlinarith [abs_nonneg p.1, show |p.1| ≤
      1 by rw [abs_of_nonneg hp.1.1]; exact hp.1.2]
  have htrig : |(1 / 4 : ℝ) * (Real.sin (p.2 6) + Real.cos (p.2 7))| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith [(abs_add_le _ _).trans
      (add_le_add (Real.abs_sin_le_one (p.2 6)) (Real.abs_cos_le_one (p.2 7)))]
  have h23 : |α * p.2 2 * p.2 3| ≤ (37 / 10) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    linarith [mul_le_mul (mul_le_mul hα1 hx2 (abs_nonneg _) zero_le_one) hx3 (abs_nonneg _)
      (by positivity)]
  have h450 : |(1 / 8 : ℝ) * (p.2 4 + p.2 5) * p.2 0| ≤
      (1 / 8) * (2 * (59 / 12)) * (413 / 128) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith))
      (by norm_num)) hx0 (abs_nonneg _) (by positivity)
  have h0b : |1 / 4 * p.2 0| ≤ (1 / 4) * (413 / 128) := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
  have h1b : |1 / 4 * p.2 1 ^ 2| ≤ (1 / 4) * (413 / 128) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_pow]
    linarith [pow_le_pow_left₀ (abs_nonneg (p.2 1)) hx1 2]
  have hsplit : prob.f p.1 p.2 = p.1 ^ 2 + (-(1 / 4 * p.2 0)) + (1 / 4) * p.2 1 ^ 2 +
      (α * p.2 2 * p.2 3) + (1 / 8) * (p.2 4 + p.2 5) * p.2 0 +
      (1 / 4) * (Real.sin (p.2 6) + Real.cos (p.2 7)) := by rw [hf]; dsimp only; ring
  have ht1 := abs_add_le (p.1 ^ 2 + (-(1 / 4 * p.2 0)) + (1 / 4) * p.2 1 ^ 2 +
    (α * p.2 2 * p.2 3) + (1 / 8) * (p.2 4 + p.2 5) * p.2 0)
    ((1 / 4) * (Real.sin (p.2 6) + Real.cos (p.2 7)))
  have ht2' := abs_add_le (p.1 ^ 2 + (-(1 / 4 * p.2 0)) + (1 / 4) * p.2 1 ^ 2 +
    (α * p.2 2 * p.2 3)) ((1 / 8) * (p.2 4 + p.2 5) * p.2 0)
  have ht3 := abs_add_le (p.1 ^ 2 + (-(1 / 4 * p.2 0)) + (1 / 4) * p.2 1 ^ 2)
    (α * p.2 2 * p.2 3)
  have ht4 := abs_add_le (p.1 ^ 2 + (-(1 / 4 * p.2 0))) ((1 / 4) * p.2 1 ^ 2)
  have ht5 := abs_add_le (p.1 ^ 2) (-(1 / 4 * p.2 0))
  rw [← hsplit] at ht1; rw [abs_neg] at ht5; linarith

private lemma example4_common_discrete_convergence (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {prob : BVPProblem} {L : Fin 8 → ℝ}
    (hf : prob.f = fun t x ↦ t ^ 2 - (1 / 4) * x 0 + (1 / 4) * x 1 ^ 2 + α * x 2 * x 3 +
      (1 / 8) * (x 4 + x 5) * x 0 + (1 / 4) * (Real.sin (x 6) + Real.cos (x 7)))
    (hφ : prob.φ = example4Phi) (ha : prob.a = 1) (hb : prob.b = 19 / 6)
    (hc : prob.c = 1) (hd : prob.d = 7 / 2)
    (hM : (0 : ℝ) < 23) (hφ_cont : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cont : ContinuousOn (Function.uncurry prob.f) (prob.domainD 23))
    (hf_bd : ∀ p ∈ prob.domainD 23, |prob.f p.1 p.2| ≤ 23)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD 23 → (t, x₂) ∈ prob.domainD 23 →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1) :
    let u := prob.exactSolU hM.le hφ_cont hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    let ψ₀ := canonicalPsiZero prob
    let d := supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU prob ψ₀ N k t - u t) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discY prob ψ₀ N k t - derivWithin u (Icc 0 1) t) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discV prob ψ₀ N k t - iteratedDerivWithin 2 u (Icc 0 1) t) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discZ prob ψ₀ N k t - iteratedDerivWithin 3 u (Icc 0 1) t) ≤
          greenL1Bound 3 * (p_k * d) + C / (N : ℝ) := by
  have hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1) := by
    rw [hφ]; intro m; fin_cases m
    · change ContDiffOn ℝ 2 (fun t : ℝ ↦ t / 2) (Icc 0 1); fun_prop
    · change ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Icc 0 1); fun_prop
    · change ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2 / 2) (Icc 0 1); fun_prop
    · change ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2 / 3) (Icc 0 1); fun_prop
  have hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD 23) := by
    rw [hf]
    change ContDiffOn ℝ 2 (fun p : ℝ × (Fin 8 → ℝ) ↦ p.1 ^ 2 - (1 / 4) * p.2 0 +
        (1 / 4) * p.2 1 ^ 2 + α * p.2 2 * p.2 3 + (1 / 8) * (p.2 4 + p.2 5) * p.2 0 +
        (1 / 4) * (Real.sin (p.2 6) + Real.cos (p.2 7))) (prob.domainD 23)
    fun_prop
  exact thm3_canonical_converges_of_strictBound prob (M_b := 226 / 10) (M := 23)
    (by norm_num) (by norm_num) hφ_cd hφ_mem hf_cd
    (fun _ hp ↦ example4_hf_bd_strict α hα0 hα1 hf ha hb hc hd hp)
    hL_nn hf_lip hq

/-- Global $O(N^{-1})$ discrete convergence of the canonical scheme for `example4ProbEq45`
(Equation (45) with coefficient `1/2` on `u'(t)u'(φ₁(t))`) against its unique solution in the
`M = 23` ball. -/
theorem example4Eq45_discrete_convergence :
    let ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example4Eq45_thm1_hypotheses
    let u := example4ProbEq45.exactSolU hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    let ψ₀ := canonicalPsiZero example4ProbEq45
    let L : Fin 8 → ℝ :=
      ![148 / 100, 162 / 100, 37 / 10, 37 / 10, 41 / 100, 41 / 100, 25 / 100, 25 / 100]
    let d := supNormIcc (fun s ↦ iterPsi example4ProbEq45 ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU example4ProbEq45 ψ₀ N k t - u t) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discY example4ProbEq45 ψ₀ N k t - derivWithin u (Icc 0 1) t) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦
            discV example4ProbEq45 ψ₀ N k t - iteratedDerivWithin 2 u (Icc 0 1) t) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦
            discZ example4ProbEq45 ψ₀ N k t - iteratedDerivWithin 3 u (Icc 0 1) t) ≤
          greenL1Bound 3 * (p_k * d) + C / (N : ℝ) :=
  let ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example4Eq45_thm1_hypotheses
  example4_common_discrete_convergence (1 / 2) (by norm_num) (by norm_num)
    rfl rfl rfl rfl rfl rfl hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq

/-- Global $O(N^{-1})$ discrete convergence of the canonical scheme for `example4ProbDisplay`
(displayed nonlinearity with coefficient `1` on `u'(t)u'(φ₁(t))`) against its unique solution in
the `M = 23` ball. -/
theorem example4Display_discrete_convergence :
    let ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example4Display_thm1_hypotheses
    let u := example4ProbDisplay.exactSolU hM.le hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq
    let ψ₀ := canonicalPsiZero example4ProbDisplay
    let L : Fin 8 → ℝ :=
      ![148 / 100, 162 / 100, 37 / 10, 37 / 10, 41 / 100, 41 / 100, 25 / 100, 25 / 100]
    let d := supNormIcc (fun s ↦ iterPsi example4ProbDisplay ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU example4ProbDisplay ψ₀ N k t - u t) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discY example4ProbDisplay ψ₀ N k t - derivWithin u (Icc 0 1) t) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦
            discV example4ProbDisplay ψ₀ N k t - iteratedDerivWithin 2 u (Icc 0 1) t) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦
            discZ example4ProbDisplay ψ₀ N k t - iteratedDerivWithin 3 u (Icc 0 1) t) ≤
          greenL1Bound 3 * (p_k * d) + C / (N : ℝ) :=
  let ⟨hM, hφ, hφ_mem, hf_cont, hf_bd, hL_nn, hf_lip, hq⟩ := example4Display_thm1_hypotheses
  example4_common_discrete_convergence 1 zero_le_one le_rfl
    (by ext t x; simp [example4ProbDisplay_f]) rfl rfl rfl rfl rfl
    hM hφ hφ_mem hf_cont hf_bd hL_nn hf_lip hq

end Example4Convergence

end Papers.arxiv_2208_05685
