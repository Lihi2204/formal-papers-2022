module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Nikolay D. Dimitrov, and
   Jagan Mohan Jonnalagadda, "Green's Functions and Existence of Solutions of Nonlinear Fractional
   Implicit Difference Equations with Dirichlet Boundary Conditions", arXiv:2212.08851 (v1),
   https://arxiv.org/abs/2212.08851. Original paper copyright (c) 2022 Alberto Cabada, Nikolay D.
   Dimitrov, and Jagan Mohan Jonnalagadda, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08851.LinearDirichlet

import PaperLib.Analysis.FixedPoint.GranasDugundji
import PaperLib.Analysis.FixedPoint.KrasnoselskiiZabreiko

/-!
# Existence of Solutions for Nonlinear Implicit Fractional Dirichlet Problems

This module formalizes the nonlinear existence and non-triviality theorems in Section 3 of Cabada,
Dimitrov, and Jonnalagadda (`arXiv:2212.08851v1`, `main.tex`) under
standard Lean axioms:

1. **Asymptotically linear existence (`\ref{KZ 1}`)**:
   `exists_nonlinearImplicitDirichletSol_of_tendsto_div` applies the Krasnosel'skii--Zabreiko
   fixed-point theorem (`FixedPoint.exists_fixedPoint_krasnoselskiiZabreiko_of_forall`) when
   `f(t + υ - 1, r) / r → m` as `|r| → ∞` with `|m| < implicitDirichletBoundConst υ μ α b`, proving
   existence of a solution that is non-trivial whenever `f(t + υ - 1, 0) ≠ 0` for some `t < b + 2`.
2. **A priori growth-bound existence (`\ref{LS 1}`)**:
   `exists_nonlinearImplicitDirichletSol_norm_le_of_bound_const` and
   `exists_nonlinearImplicitDirichletSol_of_bound_const` apply the Leray--Schauder nonlinear
   alternative (`FixedPoint.leraySchauderNonlinearAlternative_univ`) under growth condition `(A1)`
   and threshold condition `(A2)` at `L > 0`, yielding a solution with `‖y‖ ≤ L` (non-trivial under
   `f(t + υ - 1, 0) ≠ 0` for some `t < b + 2`).
3. **Sublinear asymptotic corollary (`\ref{Cor-1}`)**:
   `exists_nonlinearImplicitDirichletSol_of_tendsto_div_atTop` deduces existence (and
   non-triviality under `f(t + υ - 1, 0) ≠ 0` for some `t < b + 2`) whenever `(A1)` holds and
   `L / ψ L → +∞` as `L → +∞`.

## Main declarations

* `exists_nonlinearImplicitDirichletSol_of_tendsto_div`: asymptotically linear existence and
  non-triviality via Krasnosel'skii--Zabreiko.
* `exists_nonlinearImplicitDirichletSol_norm_le_of_bound_const`: growth-bound existence with the
  explicit a priori sup-norm estimate `‖y‖ ≤ L` via the Leray--Schauder nonlinear alternative.
* `exists_nonlinearImplicitDirichletSol_of_bound_const`: growth-bound existence and non-triviality.
* `exists_nonlinearImplicitDirichletSol_of_tendsto_div_atTop`: sublinear growth corollary as
  `L / ψ L → +∞`.

## Source correspondence

* `main.tex` (`arXiv:2212.08851v1`):
  - Section 3 (Theorem `\ref{KZ 1}`): `exists_nonlinearImplicitDirichletSol_of_tendsto_div`.
  - Section 3 (Theorem `\ref{LS 1}`):
    `exists_nonlinearImplicitDirichletSol_norm_le_of_bound_const`,
    `exists_nonlinearImplicitDirichletSol_of_bound_const`.
  - Section 3 (Corollary `\ref{Cor-1}`):
    `exists_nonlinearImplicitDirichletSol_of_tendsto_div_atTop`.

## Formalization notes

* In Section 3 (`main.tex:480--484, 539--546, 564--568`, `arXiv:2212.08851v1`), Theorem
  `\ref{KZ 1}`, Theorem `\ref{LS 1}`, and Corollary `\ref{Cor-1}` omit the Section 2 nonvanishing
  hypothesis `e_{υ - μ, υ}(α, b + 2) ≠ 0`, without which `G` and `d` divide by zero and Corollary
  `\ref{Cor-1}` admits unsolvable boundary value problems (witnessed in `KernelRecurrence.lean` by
  `exists_counterexample_implicitDirichlet_denom_zero`).
* In Section 3 (`main.tex:483, 545, 567`, `arXiv:2212.08851v1`), the non-triviality clause in
  Theorem `\ref{KZ 1}`, Theorem `\ref{LS 1}`, and Corollary `\ref{Cor-1}` writes unshifted
  `f(t, 0) ≠ 0` for at least one `t ∈ I`, whereas `\eqref{LDE NL}` evaluates `f` at `t + υ - 1`
  (witnessed in `KernelRecurrence.lean` by `exists_counterexample_nontrivial_unshifted_f_zero`).
-/

public section

namespace Papers.arxiv_2212_08851

open DiscreteFractional FixedPoint

section NonlinearExistence

open Filter Metric Topology

private lemma exists_uniform_cobounded_div_bound {S : Finset ℝ} {f : ℝ → ℝ → ℝ} {m ε : ℝ}
    (hε : 0 < ε)
    (hlim : ∀ s ∈ S, Filter.Tendsto (fun r : ℝ ↦ f s r / r) (Bornology.cobounded ℝ) (𝓝 m)) :
    ∃ N₁ > 0, ∀ s ∈ S, ∀ r : ℝ, N₁ ≤ |r| → |f s r - m * r| ≤ ε * |r| := by
  classical
  have heach : ∀ s ∈ S, ∃ Ns > 0, ∀ r : ℝ, Ns ≤ |r| → |f s r - m * r| ≤ ε * |r| := by
    intro s hs
    obtain ⟨Ns, _, hNs⟩ :=
      (Filter.hasBasis_cobounded_norm.tendsto_iff Metric.nhds_basis_ball).mp (hlim s hs) ε hε
    refine ⟨max Ns 1, by positivity, fun r hr ↦ ?_⟩
    have hr_pos : 0 < |r| := lt_of_lt_of_le (by positivity) hr
    have hdist : |f s r / r - m| < ε := by
      have hball : dist (f s r / r) m < ε :=
        Metric.mem_ball.mp (hNs r ((le_max_left Ns 1).trans hr))
      simpa only [Real.dist_eq] using hball
    have hmul : |f s r - m * r| = |f s r / r - m| * |r| := by
      rw [← abs_mul, sub_mul, div_mul_cancel₀ _ (abs_pos.mp hr_pos)]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hdist.le hr_pos.le
  clear hlim
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ hx ↦ by simp at hx⟩
  | @insert s S' _ ih =>
    obtain ⟨Ns, hNs_pos, hNs⟩ := heach s (Finset.mem_insert_self s S')
    obtain ⟨N', hN'_pos, hN'⟩ := ih fun x hx ↦ heach x (Finset.mem_insert_of_mem hx)
    refine ⟨max Ns N', lt_max_of_lt_left hNs_pos, fun x hx r hr ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hNs r ((le_max_left Ns N').trans hr)
    · exact hN' x hx' r ((le_max_right Ns N').trans hr)

private lemma exists_uniform_Icc_abs_bound {S : Finset ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ∀ s ∈ S, Continuous (f s)) {N₁ : ℝ} (hN₁ : 0 < N₁) :
    ∃ N ≥ 0, ∀ s ∈ S, ∀ r ∈ Set.Icc (-N₁) N₁, |f s r| ≤ N := by
  classical
  have heach : ∀ s ∈ S, ∃ Cs ≥ 0, ∀ r ∈ Set.Icc (-N₁) N₁, |f s r| ≤ Cs := by
    intro s hs
    have hne : (Set.Icc (-N₁) N₁).Nonempty := ⟨0, by linarith, by linarith⟩
    obtain ⟨r₀, _, hr₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn hne (hf s hs).abs.continuousOn
    exact ⟨|f s r₀|, abs_nonneg _, fun r hr ↦ hr₀_max hr⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun _ hx ↦ by simp at hx⟩
  | @insert s S' _ ih =>
    obtain ⟨Cs, hCs_nn, hCs⟩ := heach s (Finset.mem_insert_self s S')
    obtain ⟨C', hC'_nn, hC'⟩ := ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ heach x (Finset.mem_insert_of_mem hx))
    refine ⟨max Cs C', le_max_of_le_left hCs_nn, fun x hx r hr ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (hCs r hr).trans (le_max_left Cs C')
    · exact (hC' x hx' r hr).trans (le_max_right Cs C')

private lemma isNonlinear_nonvanishing_of_exists_f_zero {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) {f : ℝ → ℝ → ℝ}
    {y : ImplicitDirichletSpace υ b}
    (hsol : IsNonlinearImplicitDirichletSol υ μ α b f (extendByZero υ b y)) :
    (∃ t ∈ Finset.range (b + 2), f ((t : ℝ) + υ - 1) 0 ≠ 0) →
      ¬ ∀ t ∈ dirichletDomain υ b, extendByZero υ b y t = 0 :=
  fun hf0 ↦ hsol.not_equiv_zero_of_exists_f_zero_ne_zero hυ1 hυ2 hμ0 hμ1 hf0

/-- Asymptotically linear existence theorem for the nonlinear implicit fractional Dirichlet
problem: assuming `1 < υ < 2`, `0 < μ < 1`, `|α| < 1`, `e_{υ - μ, υ}(α, b + 2) ≠ 0`, continuity of
`f s` on `ℝ` for every `s ∈ interiorGrid υ b`, and `f(t + υ - 1, r) / r → m` as `|r| → ∞` for
every `t < b + 2` with `|m| < implicitDirichletBoundConst υ μ α b`, the problem admits a solution
`y` on `ImplicitDirichletSpace υ b`, which does not vanish identically on `dirichletDomain υ b`
whenever `f(t + υ - 1, 0) ≠ 0` for at least one `t < b + 2`. -/
theorem exists_nonlinearImplicitDirichletSol_of_tendsto_div {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)
    {f : ℝ → ℝ → ℝ} (hf_cont : ∀ s ∈ interiorGrid υ b, Continuous (f s)) {m : ℝ}
    (hf_lim : ∀ t ∈ Finset.range (b + 2),
      Filter.Tendsto (fun r : ℝ ↦ f ((t : ℝ) + υ - 1) r / r) (Bornology.cobounded ℝ) (𝓝 m))
    (hm : |m| < implicitDirichletBoundConst υ μ α b) :
    ∃ y : ImplicitDirichletSpace υ b,
      IsNonlinearImplicitDirichletSol υ μ α b f (extendByZero υ b y) ∧
        ((∃ t ∈ Finset.range (b + 2), f ((t : ℝ) + υ - 1) 0 ≠ 0) →
          ¬ ∀ t ∈ dirichletDomain υ b, extendByZero υ b y t = 0) := by
  let F := implicitDirichletOp υ μ α b f
  let A := implicitDirichletLinearOp υ μ α m b
  let M : ℝ := implicitDirichletMaxRowSum υ μ α b
  have hM_pos : 0 < M := implicitDirichletMaxRowSum_pos hυ1 hμ0 hμ1 hα hdenom
  have hF_cont : Continuous F := continuous_implicitDirichletOp hf_cont
  have hF_comp : ∀ s : Set (ImplicitDirichletSpace υ b),
      Bornology.IsBounded s → IsCompact (closure (F '' s)) :=
    fun _ hs ↦ isCompact_closure_image_implicitDirichletOp_of_isBounded hf_cont hs
  have hA_eig : ¬ Module.End.HasEigenvalue (A : Module.End ℝ (ImplicitDirichletSpace υ b))
      (1 : ℝ) := by
    intro heig
    obtain ⟨y, hy_vec⟩ := heig.exists_hasEigenvector
    have hy_fix : A y = y := by
      have hmem : ((A : Module.End ℝ (ImplicitDirichletSpace υ b)) y) = (1 : ℝ) • y :=
        Module.End.mem_eigenspace_iff.mp hy_vec.1
      simpa only [one_smul, ContinuousLinearMap.coe_coe] using hmem
    have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_vec.2
    have hpt_le : ∀ t ∈ dirichletDomain υ b, |extendByZero υ b y t| ≤ |m| * ‖y‖ * M := by
      intro t ht
      have heq : extendByZero υ b y t = (A y) ⟨t, ht⟩ := by
        rw [extendByZero_of_mem y ht, hy_fix]
      rw [heq, implicitDirichletLinearOp_apply, abs_mul]
      calc |m| * |∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t s *
            extendByZero υ b y s|
          ≤ |m| * ∑ s ∈ interiorGrid υ b,
              |implicitDirichletGreen υ μ α b t s * extendByZero υ b y s| := by
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg m)
        _ ≤ |m| * ∑ s ∈ interiorGrid υ b, |implicitDirichletGreen υ μ α b t s| * ‖y‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ ?_) (abs_nonneg m)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hsd := interiorGrid_subset_dirichletDomain υ b hs
            rw [extendByZero_of_mem y hsd]
            exact abs_le_norm_of_mem y hsd
        _ = |m| * ‖y‖ * implicitDirichletGreenSum υ μ α b t := by
            rw [← Finset.sum_mul, implicitDirichletGreenSum_def]
            ring
        _ ≤ |m| * ‖y‖ * M := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg m) (norm_nonneg y))
            dsimp only [M]
            rw [implicitDirichletMaxRowSum_def]
            exact Finset.le_sup' (implicitDirichletGreenSum υ μ α b) ht
    have hnorm_le : ‖y‖ ≤ |m| * ‖y‖ * M := by
      conv_lhs => rw [norm_implicitDirichletSpace_eq_sup']
      rw [Finset.sup'_le_iff]
      exact hpt_le
    have hmM_lt : |m| * M < 1 := by
      rw [implicitDirichletBoundConst_def] at hm
      exact (lt_div_iff₀ hM_pos).mp hm
    have hlt : |m| * ‖y‖ * M < ‖y‖ := by
      calc |m| * ‖y‖ * M = (|m| * M) * ‖y‖ := by ring
        _ < 1 * ‖y‖ := mul_lt_mul_of_pos_right hmM_lt hy_norm_pos
        _ = ‖y‖ := one_mul ‖y‖
    linarith
  have hlim_grid : ∀ s ∈ interiorGrid υ b,
      Filter.Tendsto (fun r : ℝ ↦ f s r / r) (Bornology.cobounded ℝ) (𝓝 m) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_interiorGrid_iff.mp hs
    simpa only [show υ - 1 + (t : ℝ) = (t : ℝ) + υ - 1 by ring] using
      hf_lim t (Finset.mem_range.mpr ht)
  have hFA : ∀ ε > 0, ∃ R > 0, ∀ y : ImplicitDirichletSpace υ b,
      R ≤ ‖y‖ → ‖F y - A y‖ ≤ ε * ‖y‖ := by
    intro ε hε
    let ε' : ℝ := ε / (2 * M)
    have hε' : 0 < ε' := div_pos hε (by positivity)
    obtain ⟨N₁, hN₁_pos, hN₁⟩ := exists_uniform_cobounded_div_bound hε' hlim_grid
    obtain ⟨N, hN_nn, hN⟩ := exists_uniform_Icc_abs_bound hf_cont hN₁_pos
    let R : ℝ := max N₁ ((N + |m| * N₁) / ε' + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le hN₁_pos (le_max_left _ _)
    refine ⟨R, hR_pos, fun y hy ↦ ?_⟩
    have hR_le : (N + |m| * N₁) / ε' ≤ ‖y‖ := by
      have h1 : (N + |m| * N₁) / ε' ≤ (N + |m| * N₁) / ε' + 1 := by linarith
      exact h1.trans ((le_max_right N₁ _).trans hy)
    have hterm : ∀ s ∈ interiorGrid υ b,
        |f s (extendByZero υ b y s) - m * extendByZero υ b y s| ≤ ε' * ‖y‖ := by
      intro s hs
      set r := extendByZero υ b y s
      have hr_le : |r| ≤ ‖y‖ := by
        have hsd := interiorGrid_subset_dirichletDomain υ b hs
        dsimp only [r]
        rw [extendByZero_of_mem y hsd]
        exact abs_le_norm_of_mem y hsd
      rcases le_or_gt |r| N₁ with hle | hgt
      · have hr_Icc : r ∈ Set.Icc (-N₁) N₁ := abs_le.mp hle
        calc |f s r - m * r|
            ≤ |f s r| + |m * r| := abs_sub _ _
          _ = |f s r| + |m| * |r| := by rw [abs_mul]
          _ ≤ N + |m| * N₁ := add_le_add (hN s hs r hr_Icc)
              (mul_le_mul_of_nonneg_left hle (abs_nonneg m))
          _ = ε' * ((N + |m| * N₁) / ε') := by field_simp [hε'.ne']
          _ ≤ ε' * ‖y‖ := mul_le_mul_of_nonneg_left hR_le hε'.le
      · exact (hN₁ s hs r hgt.le).trans (mul_le_mul_of_nonneg_left hr_le hε'.le)
    have hpt : ∀ t ∈ dirichletDomain υ b,
        |extendByZero υ b (F y - A y) t| ≤ ε * ‖y‖ := by
      intro t ht
      dsimp only [F, A]
      rw [extendByZero_of_mem _ ht, Pi.sub_apply, implicitDirichletOp_def,
        implicitDirichletLinearOp_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hcongr : ∑ s ∈ interiorGrid υ b,
          (implicitDirichletGreen υ μ α b t s * f s (extendByZero υ b y s) -
            m * (implicitDirichletGreen υ μ α b t s * extendByZero υ b y s)) =
          ∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t s *
            (f s (extendByZero υ b y s) - m * extendByZero υ b y s) := by
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hcongr]
      calc |∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t s *
            (f s (extendByZero υ b y s) - m * extendByZero υ b y s)|
          ≤ ∑ s ∈ interiorGrid υ b, |implicitDirichletGreen υ μ α b t s *
              (f s (extendByZero υ b y s) - m * extendByZero υ b y s)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ interiorGrid υ b, |implicitDirichletGreen υ μ α b t s| * (ε' * ‖y‖) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hterm s hs) (abs_nonneg _)
        _ = (ε' * implicitDirichletGreenSum υ μ α b t) * ‖y‖ := by
            rw [← Finset.sum_mul, implicitDirichletGreenSum_def]
            ring
        _ ≤ (ε' * M) * ‖y‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
            dsimp only [M]
            rw [implicitDirichletMaxRowSum_def]
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ ht) hε'.le
        _ ≤ ε * ‖y‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
            dsimp only [ε']
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * M)]
            nlinarith [hM_pos, hε]
    rw [norm_implicitDirichletSpace_eq_sup', Finset.sup'_le_iff]
    exact hpt
  obtain ⟨y, hy_fix⟩ := exists_fixedPoint_krasnoselskiiZabreiko_of_forall hF_cont hF_comp hA_eig hFA
  have hy_sol :=
    (isNonlinearImplicitDirichletSol_iff_isFixedPt hυ1 hυ2 hμ0 hμ1 hα hdenom f y).mpr hy_fix
  exact ⟨y, hy_sol, isNonlinear_nonvanishing_of_exists_f_zero hυ1 hυ2 hμ0 hμ1 hy_sol⟩

/-- Growth-bound existence theorem with a priori sup-norm estimate `‖y‖ ≤ L`: under `1 < υ < 2`,
`0 < μ < 1`, `|α| < 1`, `e_{υ - μ, υ}(α, b + 2) ≠ 0`, continuity of `f s` on `ℝ` for every
`s ∈ interiorGrid υ b`, pointwise bound `|f(t + υ - 1, r)| ≤ g(t + υ - 1) ψ(|r|)` with
nondecreasing nonnegative `ψ` on `[0, ∞)` and nonnegative `g` on `dirichletDomain υ b`, and strict
threshold inequality `1 < L / (ψ L * sup_t ∑_s g(s) |G(t, s)|)` at `L > 0`, the nonlinear implicit
Dirichlet problem admits a solution `y` satisfying `‖y‖ ≤ L`, which is non-trivial whenever
`f(t + υ - 1, 0) ≠ 0` for at least one `t < b + 2`. -/
theorem exists_nonlinearImplicitDirichletSol_norm_le_of_bound_const {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)
    {f : ℝ → ℝ → ℝ} (hf_cont : ∀ s ∈ interiorGrid υ b, Continuous (f s)) {ψ g : ℝ → ℝ}
    (hpsi_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r) (hpsi_mono : MonotoneOn ψ (Set.Ici (0 : ℝ)))
    (hg_nonneg : ∀ s ∈ dirichletDomain υ b, 0 ≤ g s)
    (hA1 : ∀ t ∈ Finset.range (b + 2), ∀ r : ℝ,
      |f ((t : ℝ) + υ - 1) r| ≤ g ((t : ℝ) + υ - 1) * ψ |r|)
    {L : ℝ} (hL : 0 < L)
    (hA2 : 1 < L / (ψ L * (dirichletDomain υ b).sup' (nonempty_dirichletDomain υ b)
      (fun t ↦ ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t s|))) :
    ∃ y : ImplicitDirichletSpace υ b,
      ‖y‖ ≤ L ∧
        IsNonlinearImplicitDirichletSol υ μ α b f (extendByZero υ b y) ∧
          ((∃ t ∈ Finset.range (b + 2), f ((t : ℝ) + υ - 1) 0 ≠ 0) →
            ¬ ∀ t ∈ dirichletDomain υ b, extendByZero υ b y t = 0) := by
  let F := implicitDirichletOp υ μ α b f
  let M : ℝ := (dirichletDomain υ b).sup' (nonempty_dirichletDomain υ b)
    (fun t ↦ ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t s|)
  have hM_nn : 0 ≤ M := by
    obtain ⟨t₀, ht₀⟩ := nonempty_dirichletDomain υ b
    have hsum_nn : 0 ≤ ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t₀ s| :=
      Finset.sum_nonneg fun s hs ↦
        mul_nonneg (hg_nonneg s (interiorGrid_subset_dirichletDomain υ b hs)) (abs_nonneg _)
    exact hsum_nn.trans
      (Finset.le_sup' (fun t ↦ ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t s|)
        ht₀)
  have hψL_nn : 0 ≤ ψ L := hpsi_nonneg L hL.le
  have hprod_nn : 0 ≤ ψ L * M := mul_nonneg hψL_nn hM_nn
  have hprod_pos : 0 < ψ L * M := by
    rcases eq_or_lt_of_le hprod_nn with hzero | hpos
    · rw [← hzero, div_zero] at hA2
      exact absurd hA2 (by norm_num)
    · exact hpos
  have hprod_lt : ψ L * M < L := (one_lt_div hprod_pos).mp hA2
  have hA1_grid : ∀ s ∈ interiorGrid υ b, ∀ r : ℝ, |f s r| ≤ g s * ψ |r| := by
    intro s hs r
    obtain ⟨t, ht, rfl⟩ := mem_interiorGrid_iff.mp hs
    simpa only [show υ - 1 + (t : ℝ) = (t : ℝ) + υ - 1 by ring] using
      hA1 t (Finset.mem_range.mpr ht) r
  let U : Set (ImplicitDirichletSpace υ b) := Metric.ball (0 : ImplicitDirichletSpace υ b) L
  have hF_cont : Continuous F := continuous_implicitDirichletOp hf_cont
  have hF_comp : ∀ s : Set (ImplicitDirichletSpace υ b),
      Bornology.IsBounded s → IsCompact (closure (F '' s)) :=
    fun _ hs ↦ isCompact_closure_image_implicitDirichletOp_of_isBounded hf_cont hs
  have halt := leraySchauderNonlinearAlternative_univ Metric.isOpen_ball (Metric.mem_ball_self hL)
    Metric.isBounded_ball hF_cont.continuousOn hF_comp
  have hno_ray : ¬ ∃ u ∈ frontier U, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, u = lam • F u := by
    rintro ⟨u, hu_front, lam, hlam, hu_eq⟩
    have hfront : frontier U = closure U \ U := (Metric.isOpen_ball : IsOpen U).frontier_eq
    rw [hfront] at hu_front
    have hu_cl : u ∈ closure U := hu_front.1
    have hu_not : u ∉ U := hu_front.2
    have hu_le : ‖u‖ ≤ L :=
      mem_closedBall_zero_iff.mp (Metric.closure_ball_subset_closedBall hu_cl)
    have hL_le : L ≤ ‖u‖ := by
      simpa only [U, Metric.mem_ball, dist_zero_right, not_lt] using hu_not
    have hu_norm : ‖u‖ = L := le_antisymm hu_le hL_le
    have hpt : ∀ t ∈ dirichletDomain υ b, |extendByZero υ b u t| ≤ ψ L * M := by
      intro t ht
      have hlam_eq : u ⟨t, ht⟩ = lam * (F u) ⟨t, ht⟩ := by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hu_eq ⟨t, ht⟩
      dsimp only [F] at hlam_eq ⊢
      rw [extendByZero_of_mem u ht, hlam_eq, abs_mul, abs_of_pos hlam.1,
        implicitDirichletOp_def]
      calc lam * |∑ s ∈ interiorGrid υ b,
              implicitDirichletGreen υ μ α b t s * f s (extendByZero υ b u s)|
          ≤ 1 * |∑ s ∈ interiorGrid υ b,
              implicitDirichletGreen υ μ α b t s * f s (extendByZero υ b u s)| :=
            mul_le_mul_of_nonneg_right hlam.2.le (abs_nonneg _)
        _ = |∑ s ∈ interiorGrid υ b,
              implicitDirichletGreen υ μ α b t s * f s (extendByZero υ b u s)| := one_mul _
        _ ≤ ∑ s ∈ interiorGrid υ b,
              |implicitDirichletGreen υ μ α b t s * f s (extendByZero υ b u s)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ interiorGrid υ b, (g s * |implicitDirichletGreen υ μ α b t s|) * ψ L := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have hsd := interiorGrid_subset_dirichletDomain υ b hs
            have habs_le : |extendByZero υ b u s| ≤ L := by
              rw [extendByZero_of_mem u hsd, ← hu_norm]
              exact abs_le_norm_of_mem u hsd
            have hψ_le : ψ |extendByZero υ b u s| ≤ ψ L :=
              hpsi_mono (abs_nonneg _) hL.le habs_le
            rw [abs_mul]
            calc |implicitDirichletGreen υ μ α b t s| * |f s (extendByZero υ b u s)|
                ≤ |implicitDirichletGreen υ μ α b t s| * (g s * ψ |extendByZero υ b u s|) :=
                  mul_le_mul_of_nonneg_left (hA1_grid s hs _) (abs_nonneg _)
              _ ≤ |implicitDirichletGreen υ μ α b t s| * (g s * ψ L) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hψ_le (hg_nonneg s hsd)) (abs_nonneg _)
              _ = (g s * |implicitDirichletGreen υ μ α b t s|) * ψ L := by ring
        _ = ψ L * ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t s| := by
            rw [← Finset.sum_mul]
            ring
        _ ≤ ψ L * M := mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun t ↦ ∑ s ∈ interiorGrid υ b,
              g s * |implicitDirichletGreen υ μ α b t s|) ht) hψL_nn
    have hnorm_le : ‖u‖ ≤ ψ L * M := by
      rw [norm_implicitDirichletSpace_eq_sup', Finset.sup'_le_iff]
      exact hpt
    linarith
  obtain ⟨y, hy_cl, hy_fix⟩ := halt.resolve_right hno_ray
  have hy_norm : ‖y‖ ≤ L :=
    mem_closedBall_zero_iff.mp (Metric.closure_ball_subset_closedBall hy_cl)
  have hy_sol :=
    (isNonlinearImplicitDirichletSol_iff_isFixedPt hυ1 hυ2 hμ0 hμ1 hα hdenom f y).mpr hy_fix
  exact ⟨y, hy_norm, hy_sol, isNonlinear_nonvanishing_of_exists_f_zero hυ1 hυ2 hμ0 hμ1 hy_sol⟩

/-- Growth-bound existence theorem for the nonlinear implicit fractional Dirichlet problem:
assuming `1 < υ < 2`, `0 < μ < 1`, `|α| < 1`, `e_{υ - μ, υ}(α, b + 2) ≠ 0`, continuity of `f s` on
`ℝ` for every `s ∈ interiorGrid υ b`, pointwise growth bound
`|f(t + υ - 1, r)| ≤ g(t + υ - 1) ψ(|r|)` with nondecreasing nonnegative `ψ` on `[0, ∞)` and
nonnegative `g` on `dirichletDomain υ b`, and `1 < L / (ψ L * sup_t ∑_s g(s) |G(t, s)|)` at `L > 0`,
the problem admits a solution `y`, which is non-trivial whenever `f(t + υ - 1, 0) ≠ 0` for at least
one `t < b + 2`. -/
theorem exists_nonlinearImplicitDirichletSol_of_bound_const {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)
    {f : ℝ → ℝ → ℝ} (hf_cont : ∀ s ∈ interiorGrid υ b, Continuous (f s)) {ψ g : ℝ → ℝ}
    (hpsi_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r) (hpsi_mono : MonotoneOn ψ (Set.Ici (0 : ℝ)))
    (hg_nonneg : ∀ s ∈ dirichletDomain υ b, 0 ≤ g s)
    (hA1 : ∀ t ∈ Finset.range (b + 2), ∀ r : ℝ,
      |f ((t : ℝ) + υ - 1) r| ≤ g ((t : ℝ) + υ - 1) * ψ |r|)
    {L : ℝ} (hL : 0 < L)
    (hA2 : 1 < L / (ψ L * (dirichletDomain υ b).sup' (nonempty_dirichletDomain υ b)
      (fun t ↦ ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t s|))) :
    ∃ y : ImplicitDirichletSpace υ b,
      IsNonlinearImplicitDirichletSol υ μ α b f (extendByZero υ b y) ∧
        ((∃ t ∈ Finset.range (b + 2), f ((t : ℝ) + υ - 1) 0 ≠ 0) →
          ¬ ∀ t ∈ dirichletDomain υ b, extendByZero υ b y t = 0) := by
  obtain ⟨y, _, hy_sol, hy_nz⟩ := exists_nonlinearImplicitDirichletSol_norm_le_of_bound_const
    hυ1 hυ2 hμ0 hμ1 hα hdenom hf_cont hpsi_nonneg hpsi_mono hg_nonneg hA1 hL hA2
  exact ⟨y, hy_sol, hy_nz⟩

/-- Sublinear growth corollary for the nonlinear implicit fractional Dirichlet problem: assuming
`1 < υ < 2`, `0 < μ < 1`, `|α| < 1`, `e_{υ - μ, υ}(α, b + 2) ≠ 0`, continuity of `f s` on `ℝ` for
every `s ∈ interiorGrid υ b`, pointwise growth bound `|f(t + υ - 1, r)| ≤ g(t + υ - 1) ψ(|r|)` with
nondecreasing nonnegative `ψ` on `[0, ∞)` and nonnegative `g` on `dirichletDomain υ b`, and
`L / ψ L → +∞` as `L → +∞`, the problem admits a solution `y`, which is non-trivial whenever
`f(t + υ - 1, 0) ≠ 0` for at least one `t < b + 2`. -/
theorem exists_nonlinearImplicitDirichletSol_of_tendsto_div_atTop {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)
    {f : ℝ → ℝ → ℝ} (hf_cont : ∀ s ∈ interiorGrid υ b, Continuous (f s)) {ψ g : ℝ → ℝ}
    (hpsi_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r) (hpsi_mono : MonotoneOn ψ (Set.Ici (0 : ℝ)))
    (hg_nonneg : ∀ s ∈ dirichletDomain υ b, 0 ≤ g s)
    (hA1 : ∀ t ∈ Finset.range (b + 2), ∀ r : ℝ,
      |f ((t : ℝ) + υ - 1) r| ≤ g ((t : ℝ) + υ - 1) * ψ |r|)
    (hpsi_tendsto : Filter.Tendsto (fun L : ℝ ↦ L / ψ L) Filter.atTop Filter.atTop) :
    ∃ y : ImplicitDirichletSpace υ b,
      IsNonlinearImplicitDirichletSol υ μ α b f (extendByZero υ b y) ∧
        ((∃ t ∈ Finset.range (b + 2), f ((t : ℝ) + υ - 1) 0 ≠ 0) →
          ¬ ∀ t ∈ dirichletDomain υ b, extendByZero υ b y t = 0) := by
  let M : ℝ := (dirichletDomain υ b).sup' (nonempty_dirichletDomain υ b)
    (fun t ↦ ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t s|)
  have hM_nn : 0 ≤ M := by
    obtain ⟨t₀, ht₀⟩ := nonempty_dirichletDomain υ b
    have hsum_nn : 0 ≤ ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t₀ s| :=
      Finset.sum_nonneg fun s hs ↦
        mul_nonneg (hg_nonneg s (interiorGrid_subset_dirichletDomain υ b hs)) (abs_nonneg _)
    exact hsum_nn.trans
      (Finset.le_sup' (fun t ↦ ∑ s ∈ interiorGrid υ b, g s * |implicitDirichletGreen υ μ α b t s|)
        ht₀)
  rcases eq_or_lt_of_le hM_nn with hM_zero | hM_pos
  · have hA1_grid : ∀ s ∈ interiorGrid υ b, ∀ r : ℝ, |f s r| ≤ g s * ψ |r| := by
      intro s hs r
      obtain ⟨t, ht, rfl⟩ := mem_interiorGrid_iff.mp hs
      simpa only [show υ - 1 + (t : ℝ) = (t : ℝ) + υ - 1 by ring] using
        hA1 t (Finset.mem_range.mpr ht) r
    have hfix0 :
        Function.IsFixedPt (implicitDirichletOp υ μ α b f) (0 : ImplicitDirichletSpace υ b) := by
      ext t
      rw [implicitDirichletOp_def, Pi.zero_apply]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsd := interiorGrid_subset_dirichletDomain υ b hs
      have hrow_zero :
          ∑ s' ∈ interiorGrid υ b, g s' * |implicitDirichletGreen υ μ α b t.1 s'| = 0 := by
        have hle : ∑ s' ∈ interiorGrid υ b, g s' * |implicitDirichletGreen υ μ α b t.1 s'| ≤ M :=
          Finset.le_sup' (fun t' ↦ ∑ s' ∈ interiorGrid υ b,
            g s' * |implicitDirichletGreen υ μ α b t' s'|) t.2
        have hge : 0 ≤ ∑ s' ∈ interiorGrid υ b, g s' * |implicitDirichletGreen υ μ α b t.1 s'| :=
          Finset.sum_nonneg fun s' hs' ↦
            mul_nonneg (hg_nonneg s' (interiorGrid_subset_dirichletDomain υ b hs')) (abs_nonneg _)
        linarith
      have hgs_zero : g s * |implicitDirichletGreen υ μ α b t.1 s| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun s' hs' ↦
          mul_nonneg (hg_nonneg s' (interiorGrid_subset_dirichletDomain υ b hs')) (abs_nonneg _)).mp
          hrow_zero s hs
      have h0 := hA1_grid s hs 0
      rw [abs_zero] at h0
      have hbound : |implicitDirichletGreen υ μ α b t.1 s * f s (extendByZero υ b 0 s)| = 0 := by
        have hle : |implicitDirichletGreen υ μ α b t.1 s * f s (extendByZero υ b 0 s)| ≤
            (g s * |implicitDirichletGreen υ μ α b t.1 s|) * ψ 0 := by
          have hex : extendByZero υ b (0 : ImplicitDirichletSpace υ b) s = 0 := by
            rw [extendByZero_of_mem _ hsd, Pi.zero_apply]
          rw [hex, abs_mul]
          calc |implicitDirichletGreen υ μ α b t.1 s| * |f s 0|
              ≤ |implicitDirichletGreen υ μ α b t.1 s| * (g s * ψ 0) :=
                mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
            _ = (g s * |implicitDirichletGreen υ μ α b t.1 s|) * ψ 0 := by ring
        rw [hgs_zero, zero_mul] at hle
        exact le_antisymm hle (abs_nonneg _)
      exact abs_eq_zero.mp hbound
    have hy_sol :=
      (isNonlinearImplicitDirichletSol_iff_isFixedPt hυ1 hυ2 hμ0 hμ1 hα hdenom f 0).mpr hfix0
    exact ⟨0, hy_sol, isNonlinear_nonvanishing_of_exists_f_zero hυ1 hυ2 hμ0 hμ1 hy_sol⟩
  · obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
      (hpsi_tendsto.eventually (Filter.eventually_ge_atTop (M + 1)))
    let L : ℝ := max L₀ 1
    have hL_pos : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hdiv_ge : M + 1 ≤ L / ψ L := hL₀ L (le_max_left _ _)
    have hψL_pos : 0 < ψ L := by
      have hψL_nn : 0 ≤ ψ L := hpsi_nonneg L hL_pos.le
      rcases eq_or_lt_of_le hψL_nn with hzero | hpos
      · rw [← hzero, div_zero] at hdiv_ge
        linarith
      · exact hpos
    have hA2 : 1 < L / (ψ L * M) := by
      rw [← div_div]
      exact (lt_div_iff₀ hM_pos).mpr (by linarith)
    exact exists_nonlinearImplicitDirichletSol_of_bound_const hυ1 hυ2 hμ0 hμ1 hα hdenom hf_cont
      hpsi_nonneg hpsi_mono hg_nonneg hA1 hL_pos hA2

end NonlinearExistence

end Papers.arxiv_2212_08851
