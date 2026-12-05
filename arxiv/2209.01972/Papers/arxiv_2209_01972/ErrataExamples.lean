module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.PseudoChaoticCharac
public import Papers.arxiv_2209_01972.HawkesTriangular
public import Papers.arxiv_2209_01972.HawkesExpansion
public import Papers.arxiv_2209_01972.AlmostHawkes

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Counterexamples for Source Discrepancies in Hillairet–Réveillac

Formalizes compiling, standard-axiom counterexamples on the canonical carriers (`SpaceX`,
`ConfigX`, `poissonP`, `IsHawkesKernel`, `MemL2TM`, `pseudoChaoticSetTM`, `hawkesLambda`,
`branchingSum`) for the six errata identified in Hillairet and Réveillac, *On the chaotic
expansion for counting processes* (`arXiv:2209.01972v1`):

1. **Theorem 3.12 (`\label{th:characpseudo}`, `main.tex:621-638`)**:
   - `counterexample_characpseudo_outside_rect`: without $F \in L^{2,T,M}(\Omega)$, a centered
     $L^2(\mathbb{P})$ functional supported outside $[0, T] \times [0, M]$ trivially satisfies
     `\label{eq:expectationsumagain}` while failing `MemL2TM` and `pseudoChaoticSetTM`.
   - `counterexample_characpseudo_L2_divergence`: even for $F \in L^{2,1,1}(\Omega)$ satisfying
     `\label{eq:expectationsumagain}`, the $k$-th pseudo-chaotic expansion term need not tend to
     $0$ in $L^2(\mathbb{P})$, so $F \notin \mathcal{P}^{1,1}$.
2. **Proposition 4.4 (`\label{prop:systemHawkesdeterministe}`, `main.tex:770, 780-781, 793`)**:
   - `counterexample_prop_systemHawkes_a1`: refutes the printed
     $a_1 = \mu + \mathbf{1}_{\theta_1 \le \mu}$.
   - `counterexample_prop_systemHawkes_lambdaspecial`: refutes the printed $i \le n - 1$ upper
     limit in `\label{eq:lambdaspecial}` for $t > s_n$ (both $n = 1$ and $n = 2$).
3. **Theorem 4.5 (`\label{th:explicitHawkes}`, `main.tex:836, 841`)**:
   - `counterexample_explicitHawkes_untrimmed_c1`: without the time cutoff $t_1 \le T$,
     $c_1(x_1) = \mathbf{1}_{\{\theta_1 \le \mu\}}$ is not in $L^2(\mathbb{X})$ and counts
     $\mathbb{R}_+ \times [0, \mu]$ as $+\infty$ almost surely.
4. **Lemma 5.3 (`\label{lemma:magic}`, `\label{eq:magic}`, `main.tex:1027`)**:
   - `counterexample_lemma_magic_printed_lhs`: refutes the printed integrand argument
     $\Phi_{n-1}(t - r)$ against the true value $\Phi_{n-1}(u - r)$ ($1/12 \ne 1/24$).
5. **Theorem 2.8 (`\label{th:chaoticgeneral}`, `main.tex:343`)**:
   - `counterexample_chaoticgeneral_codomain_neg`: exhibits $F = L^{1,1} \in L^2(\mathbb{P})$ with
     $L^{1,1} \ge 0$ everywhere yet $f_1^F((1/2, 1/2)) = -1 < 0$.
6. **Discussion 5.3 (`\label{discussion:finale}`, `main.tex:1013`)**:
   - `counterexample_discussion_finale_mark_threshold`: exhibits an atom $z = (1/2, 3/4)$ with
     $\theta > \|\Phi\|_\infty = 1/2$ that still alters `branchingSum 1 Φ 1` because
     $\theta \le \mu = 1$.

## Main declarations

- `Papers.«arxiv-2209.01972».counterexample_characpseudo_outside_rect`,
  `Papers.«arxiv-2209.01972».counterexample_characpseudo_L2_divergence`,
  `Papers.«arxiv-2209.01972».counterexample_prop_systemHawkes_a1`,
  `Papers.«arxiv-2209.01972».counterexample_prop_systemHawkes_lambdaspecial`,
  `Papers.«arxiv-2209.01972».counterexample_explicitHawkes_untrimmed_c1`,
  `Papers.«arxiv-2209.01972».counterexample_lemma_magic_printed_lhs`,
  `Papers.«arxiv-2209.01972».counterexample_chaoticgeneral_codomain_neg`,
  `Papers.«arxiv-2209.01972».counterexample_discussion_finale_mark_threshold`,
  `Papers.«arxiv-2209.01972».nonvacuity_headline_hypotheses`.

## Source correspondence

- `main.tex`:
  - `\label{th:chaoticgeneral}` (`main.tex:343`), `\label{th:characpseudo}` (`main.tex:621-638`),
    `\label{prop:systemHawkesdeterministe}` (`main.tex:770, 780-781, 793`),
    `\label{th:explicitHawkes}` (`main.tex:836, 841`),
    `\label{discussion:finale}` (`main.tex:1013`), `\label{lemma:magic}` (`main.tex:1027`).
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Erratum 5: Codomain Typo in Theorem 2.8 (`\label{th:chaoticgeneral}`) -/

/-- **Erratum 5 (`\label{th:chaoticgeneral}`, `main.tex:343`)**: the paper prints the codomain of
chaos kernels `f_j^F` as $\mathbb{R}_+$, whereas `chaosKernel` is genuinely $\mathbb{R}$-valued.
For the nonnegative square-integrable vanishing Poisson density `F := vanishingDensity 1 1`,
`chaosKernel 1 F (fun _ ↦ (1/2, 1/2)) = -1 < 0`. -/
theorem counterexample_chaoticgeneral_codomain_neg :
    Measurable (vanishingDensity 1 1) ∧
      MemLp (vanishingDensity 1 1) 2 poissonP ∧
      (∀ ω, 0 ≤ vanishingDensity 1 1 ω) ∧
      chaosKernel 1 (vanishingDensity 1 1) (fun _ ↦ ((1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0))) = -1 ∧
      chaosKernel 1 (vanishingDensity 1 1) (fun _ ↦ ((1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0))) < 0 := by
  have hval :
      chaosKernel 1 (vanishingDensity 1 1) (fun _ ↦ ((1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0))) = -1 := by
    let x : Fin 1 → SpaceX := fun _ ↦ ((1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0))
    have hx : x 0 ∈ rectTM 1 1 := mem_rectTM_iff.mpr ⟨by norm_num, by norm_num⟩
    have hiter : ∀ ω, iterDiff x (vanishingDensity 1 1) ω = vanishingDensity 1 1 ω * (-1) :=
      fun ω ↦ by
        rw [iterDiff_vanishingDensity]
        congr 1
        simp [Set.indicator_of_mem hx]
    rw [chaosKernel_apply,
      show (fun ω ↦ iterDiff x (vanishingDensity 1 1) ω) =
        fun ω ↦ vanishingDensity 1 1 ω * (-1) from funext hiter,
      integral_mul_const, integral_vanishingDensity, one_mul]
  refine ⟨measurable_vanishingDensity 1 1, memLp_vanishingDensity_two 1 1,
    vanishingDensity_nonneg 1 1, hval, ?_⟩
  linarith [hval]

/-! ### 2. Erratum 6: Mark Threshold in Discussion 5.3 (`\label{discussion:finale}`) -/

private lemma distinctTuples_succ_ge_two_singleton_isEmpty {m : ℕ} (hm : 1 ≤ m) (z : SpaceX) :
    IsEmpty (distinctTuples (m + 1) ({z} : Set SpaceX)) := by
  refine ⟨fun u ↦ ?_⟩
  have hinj := (mem_distinctTuples_iff.mp u.2).1
  have hsub := (mem_distinctTuples_iff.mp u.2).2
  have h0 : u.1 ⟨0, by omega⟩ = z := Set.mem_singleton_iff.mp (hsub ⟨⟨0, by omega⟩, rfl⟩)
  have h1 : u.1 ⟨1, by omega⟩ = z := Set.mem_singleton_iff.mp (hsub ⟨⟨1, by omega⟩, rfl⟩)
  have heq : (⟨0, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ := hinj (h0.trans h1.symm)
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

/-- **Erratum 6 (`\label{discussion:finale}`, `main.tex:1013`)**: for `μ = 1` and
`Φ = (1/2) * 1_{[0,1]}` (`‖Φ‖_∞ = 1/2`), inserting `z = (1/2, 3/4)` satisfies `‖Φ‖_∞ < θ`, yet
still changes `branchingSum 1 Φ 1` from `0` to `1` because `θ ≤ μ` triggers generation `1`. -/
theorem counterexample_discussion_finale_mark_threshold :
    let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
    let z : SpaceX := ((1 / 2 : ℝ≥0), (3 / 4 : ℝ≥0))
    IsHawkesKernel Φ ∧
      (∀ u, Φ u ≤ 1 / 2) ∧
      (1 / 2 : ℝ) < (z.2 : ℝ) ∧
      branchingSum 1 Φ 1 (PointConfig.empty.insertPt z) = 1 ∧
      branchingSum 1 Φ 1 PointConfig.empty = 0 ∧
      branchingSum 1 Φ 1 (PointConfig.empty.insertPt z) ≠ branchingSum 1 Φ 1 PointConfig.empty := by
  let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  let z : SpaceX := ((1 / 2 : ℝ≥0), (3 / 4 : ℝ≥0))
  have hΦ_le : ∀ u, Φ u ≤ 1 / 2 := fun u ↦ by
    dsimp only [Φ]
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 <;> simp [hu]
  have h_emp : branchingSum 1 Φ 1 PointConfig.empty = 0 := by
    rw [branchingSum_def, branchingSumENN_def]
    have h0 : ∀ m : ℕ, branchingGenENN 1 Φ (m + 1) 1 PointConfig.empty = 0 := fun m ↦ by
      rw [branchingGenENN_succ]
      refine tsum_eq_zero_iff.mpr fun u ↦ False.elim ?_
      have hu := (mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩
      simp at hu
    simp [h0]
  have h_ins : branchingSum 1 Φ 1 (PointConfig.empty.insertPt z) = 1 := by
    let ω : ConfigX := PointConfig.empty.insertPt z
    have hpts : ω.pts = {z} := by simp [ω]
    have hgen0 : branchingGenENN 1 Φ 1 1 ω = 1 := by
      rw [branchingGenENN_succ]
      let u₀ : distinctTuples 1 ω.pts :=
        ⟨fun _ ↦ z, mem_distinctTuples_iff.mpr ⟨fun i j _ ↦ Subsingleton.elim i j, by
          rintro w ⟨_, rfl⟩; simp [hpts]⟩⟩
      rw [tsum_eq_single u₀]
      · have hk1 : branchingChainKernel 1 Φ 1 u₀.1 = 1 := by
          rw [branchingChainKernel_one]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨by norm_num [u₀, z], by norm_num [u₀, z]⟩ h
        have hle : (u₀.1 0).1 ≤ (1 : ℝ≥0) := by norm_num [u₀, z]
        simp [hle, hk1]
      · intro u hu
        exfalso
        apply hu
        refine Subtype.ext (funext fun i ↦ ?_)
        have hi : u.1 i ∈ ({z} : Set SpaceX) := hpts ▸ (mem_distinctTuples_iff.mp u.2).2 ⟨i, rfl⟩
        exact Set.mem_singleton_iff.mp hi
    have hgen_ge : ∀ m : ℕ, 1 ≤ m → branchingGenENN 1 Φ (m + 1) 1 ω = 0 := fun m hm ↦ by
      rw [branchingGenENN_succ]
      have : IsEmpty (distinctTuples (m + 1) ω.pts) :=
        hpts ▸ distinctTuples_succ_ge_two_singleton_isEmpty hm z
      simp
    have hsum_enn : branchingSumENN 1 Φ 1 ω = 1 := by
      rw [branchingSumENN_def, tsum_eq_single 0]
      · exact hgen0
      · intro m hm
        exact hgen_ge m (Nat.one_le_iff_ne_zero.mpr hm)
    rw [branchingSum_def, hsum_enn, ENNReal.toReal_one]
  refine ⟨isHawkesKernel_indicator_half, hΦ_le, by norm_num [z], h_ins, h_emp, ?_⟩
  rw [h_ins, h_emp]
  norm_num

/-! ### 3. Erratum 2: Deterministic Hawkes System (`\label{prop:systemHawkesdeterministe}`) -/

/-- **Erratum 2a (`\label{eq:systemHawkes1}`, `main.tex:770, 780-781`)**: for `μ = 1`,
`Φ = (1/2) * 1_{[0,1]}`, and `y = ![(1/2, 1/2)]`, the true intensity `hawkesLambda 1 Φ (1/2)`
equals `1`, whereas the printed `a_1 = μ + 1_{θ_1 ≤ μ}` gives `2 ≠ 1`. -/
theorem counterexample_prop_systemHawkes_a1 :
    let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
    let y : Fin 1 → SpaceX := fun _ ↦ ((1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0))
    IsHawkesKernel Φ ∧
      (0 : ℝ≥0) < (y 0).1 ∧
      ((y 0).2 : ℝ) ≤ 1 ∧
      hawkesLambda 1 Φ (1 / 2 : ℝ≥0) (finiteConfig y) = 1 ∧
      (1 : ℝ) + (if ((y 0).2 : ℝ) ≤ 1 then (1 : ℝ) else 0) = 2 ∧
      hawkesLambda 1 Φ (1 / 2 : ℝ≥0) (finiteConfig y) ≠
        (1 : ℝ) + (if ((y 0).2 : ℝ) ≤ 1 then (1 : ℝ) else 0) := by
  let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  let y : Fin 1 → SpaceX := fun _ ↦ ((1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0))
  have hΦ := isHawkesKernel_indicator_half
  have hlam : hawkesLambda 1 Φ (1 / 2 : ℝ≥0) (finiteConfig y) = 1 := by
    have hjump := hawkesLambda_finiteConfig_at_jump (μ := 1) (y := y) zero_le_one hΦ.nonneg
      (fun i j _ ↦ Subsingleton.elim i j) (fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]) 0
    dsimp only [Φ]
    simpa [y, hawkesTriangular_zero_succ] using hjump
  have hprint : (1 : ℝ) + (if ((y 0).2 : ℝ) ≤ 1 then (1 : ℝ) else 0) = 2 := by
    norm_num [y]
  refine ⟨hΦ, by norm_num [y], by norm_num [y], hlam, hprint, ?_⟩
  rw [hlam, hprint]
  norm_num

/-- **Erratum 2b (`\label{eq:lambdaspecial}`, `main.tex:793`)**: the printed formula sums only up
to `i = n - 1` for `t ≥ s_n`, omitting the `n`-th jump when `t > s_n`. Shown for both `n = 1`
(where `hawkesLambda = 3/2 ≠ 1`) and `n = 2` (where `hawkesLambda = 2 ≠ 3/2`). -/
theorem counterexample_prop_systemHawkes_lambdaspecial :
    let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
    let y₁ : Fin 1 → SpaceX := fun _ ↦ ((1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0))
    let y₂ : Fin 2 → SpaceX := ![((1 / 4 : ℝ≥0), (1 / 4 : ℝ≥0)), ((1 / 2 : ℝ≥0), (1 / 4 : ℝ≥0))]
    IsHawkesKernel Φ ∧
      hawkesLambda 1 Φ 1 (finiteConfig y₁) = 3 / 2 ∧
      (1 : ℝ) + (∑ _i : Fin (1 - 1), (0 : ℝ)) = 1 ∧
      hawkesLambda 1 Φ 1 (finiteConfig y₁) ≠ 1 ∧
      hawkesLambda 1 Φ 1 (finiteConfig y₂) = 2 ∧
      (1 : ℝ) + (∑ i : Fin (2 - 1),
        if ((y₂ i.castSucc).2 : ℝ) ≤ hawkesTriangular 1 Φ y₂ i.castSucc ∧ (y₂ i.castSucc).1 < 1
          then Φ ((1 : ℝ) - ((y₂ i.castSucc).1 : ℝ)) else 0) = 3 / 2 ∧
      hawkesLambda 1 Φ 1 (finiteConfig y₂) ≠ 3 / 2 := by
  let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  let y₁ : Fin 1 → SpaceX := fun _ ↦ ((1 / 2 : ℝ≥0), (1 / 2 : ℝ≥0))
  let y₂ : Fin 2 → SpaceX := ![((1 / 4 : ℝ≥0), (1 / 4 : ℝ≥0)), ((1 / 2 : ℝ≥0), (1 / 4 : ℝ≥0))]
  have hΦ := isHawkesKernel_indicator_half
  have hlam1 : hawkesLambda 1 Φ 1 (finiteConfig y₁) = 3 / 2 := by
    rw [hawkesLambda_finiteConfig_eq_of_gt (μ := 1) zero_le_one hΦ.nonneg
      (fun i j _ ↦ Subsingleton.elim i j) (fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j])
      (fun i ↦ by rw [Fin.eq_zero i]; norm_num [y₁])
      (fun i ↦ by rw [Fin.eq_zero i]; norm_num [y₁])]
    rw [Fin.sum_univ_one, hawkesTriangular_zero_succ]
    have hθ : ((y₁ 0).2 : ℝ) ≤ 1 := by norm_num [y₁]
    have hΦ12 : Φ ((1 : ℝ) - ((y₁ 0).1 : ℝ)) = 1 / 2 := by
      dsimp only [Φ, y₁]
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)]
    dsimp only [Φ] at hΦ12
    simp only [NNReal.coe_one]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hθ h, hΦ12]
    norm_num
  have hy₂_inj : Function.Injective y₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · simp [y₂] at hij
    · simp [y₂] at hij
    · rfl
  have hy₂_mono : StrictMono (fun i ↦ (y₂ i).1) := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    norm_num [y₂]
  have ha0 : hawkesTriangular 1 Φ y₂ 0 = 1 := hawkesTriangular_zero_succ 1 Φ y₂
  have ha1 : hawkesTriangular 1 Φ y₂ 1 = 3 / 2 := by
    rw [hawkesTriangular_succ_of_strictMono 1 Φ (by norm_num [y₂]) hy₂_mono 1]
    have hflt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    rw [hflt, Finset.sum_singleton, ha0]
    have hθ : ((y₂ 0).2 : ℝ) ≤ 1 := by norm_num [y₂]
    have hΦ14 : Φ (((y₂ 1).1 : ℝ) - ((y₂ 0).1 : ℝ)) = 1 / 2 := by
      dsimp only [Φ, y₂]
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hθ h, hΦ14]
    norm_num
  have hlam2 : hawkesLambda 1 Φ 1 (finiteConfig y₂) = 2 := by
    rw [hawkesLambda_finiteConfig_eq_of_gt (μ := 1) zero_le_one hΦ.nonneg hy₂_inj
      hy₂_mono.monotone (fun i ↦ by fin_cases i <;> norm_num [y₂])
      (fun i ↦ by fin_cases i <;> norm_num [y₂])]
    rw [Fin.sum_univ_two, ha0, ha1]
    have hθ0 : ((y₂ 0).2 : ℝ) ≤ 1 := by norm_num [y₂]
    have hθ1 : ((y₂ 1).2 : ℝ) ≤ 3 / 2 := by norm_num [y₂]
    have hΦ0 : Φ ((1 : ℝ) - ((y₂ 0).1 : ℝ)) = 1 / 2 := by
      dsimp only [Φ, y₂]
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)]
    have hΦ1 : Φ ((1 : ℝ) - ((y₂ 1).1 : ℝ)) = 1 / 2 := by
      dsimp only [Φ, y₂]
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)]
    dsimp only [Φ] at hΦ0 hΦ1
    simp only [NNReal.coe_one]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hθ0 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hθ1 h, hΦ0, hΦ1]
    norm_num
  have hprint2 : (1 : ℝ) + (∑ i : Fin (2 - 1),
      if ((y₂ i.castSucc).2 : ℝ) ≤ hawkesTriangular 1 Φ y₂ i.castSucc ∧ (y₂ i.castSucc).1 < 1
        then Φ ((1 : ℝ) - ((y₂ i.castSucc).1 : ℝ)) else 0) = 3 / 2 := by
    change (1 : ℝ) + (∑ i : Fin 1,
      if ((y₂ i.castSucc).2 : ℝ) ≤ hawkesTriangular 1 Φ y₂ i.castSucc ∧ (y₂ i.castSucc).1 < 1
        then Φ ((1 : ℝ) - ((y₂ i.castSucc).1 : ℝ)) else 0) = 3 / 2
    rw [Fin.sum_univ_one]
    have hcs : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    rw [hcs, ha0]
    have hcond : ((y₂ 0).2 : ℝ) ≤ 1 ∧ (y₂ 0).1 < 1 := by norm_num [y₂]
    have hΦ0 : Φ ((1 : ℝ) - ((y₂ 0).1 : ℝ)) = 1 / 2 := by
      dsimp only [Φ, y₂]
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hΦ0]
    norm_num
  refine ⟨hΦ, hlam1, by simp, by rw [hlam1]; norm_num, hlam2, hprint2, by rw [hlam2]; norm_num⟩

/-! ### 4. Erratum 4: Printed Argument in Lemma 5.3 (`\label{lemma:magic}`) -/

private lemma iterConv_indicator_half_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    iterConv ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))) 2 x = (1 / 4 : ℝ) * x := by
  let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  rw [iterConv_succ Φ le_rfl x]
  simp only [iterConv_one_apply]
  have hcongr : Set.EqOn (fun r ↦ Φ (x - r) * Φ r) (fun _ ↦ (1 / 4 : ℝ)) (Set.Ioc 0 x) := by
    intro r hr
    dsimp only
    have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hx.2⟩
    have hxr_mem : x - r ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2, by linarith [hx.2, hr.1]⟩
    dsimp only [Φ]
    rw [Set.indicator_of_mem hxr_mem, Set.indicator_of_mem hr_mem]
    norm_num
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx.1]
  ring

/-- **Erratum 4 (`\label{lemma:magic}`, `\label{eq:magic}`, `main.tex:1027`)**: for
`Φ = (1/2) * 1_{[0,1]}`, `f = 1_{[0,1]}`, `n = 3`, `s = 0`, `t = 1`, the printed left-hand side
with $\Phi_{2}(1 - r)$ evaluates to $1/12$, whereas the right-hand side `nestedSlice Φ f 3 0 1`
(and repaired left-hand side with $\Phi_{2}(u - r)$) equals $1/24$. -/
theorem counterexample_lemma_magic_printed_lhs :
    let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
    let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    IsHawkesKernel Φ ∧
      (∫ u in Set.Ioc (0 : ℝ) 1, ∫ r in Set.Ioc (0 : ℝ) u, iterConv Φ 2 (1 - r) * f r) =
        1 / 12 ∧
      (∫ u in Set.Ioc (0 : ℝ) 1, ∫ r in Set.Ioc (0 : ℝ) u, iterConv Φ 2 (u - r) * f r) =
        1 / 24 ∧
      (∫ u in Set.Ioc (0 : ℝ) 1, nestedSlice Φ f 3 0 u) = 1 / 24 ∧
      (∫ u in Set.Ioc (0 : ℝ) 1, ∫ r in Set.Ioc (0 : ℝ) u, iterConv Φ 2 (1 - r) * f r) ≠
        ∫ u in Set.Ioc (0 : ℝ) 1, nestedSlice Φ f 3 0 u := by
  let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hΦ := isHawkesKernel_indicator_half
  have hfm : Measurable f := measurable_const.indicator measurableSet_Icc
  have hfi : IntegrableOn f (Set.Ici 0) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).integrableOn
  have hlhs_printed :
      (∫ u in Set.Ioc (0 : ℝ) 1, ∫ r in Set.Ioc (0 : ℝ) u, iterConv Φ 2 (1 - r) * f r) =
        1 / 12 := by
    have h_outer : Set.EqOn
        (fun u ↦ ∫ r in Set.Ioc (0 : ℝ) u, iterConv Φ 2 (1 - r) * f r)
        (fun u ↦ (1 / 4 : ℝ) * (u - u ^ 2 / 2)) (Set.Ioc 0 1) := by
      intro u hu
      dsimp only
      have h_inner : Set.EqOn (fun r ↦ iterConv Φ 2 (1 - r) * f r)
          (fun r ↦ (1 / 4 : ℝ) * (1 - r)) (Set.Ioc 0 u) := by
        intro r hr
        dsimp only [Φ, f]
        have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hu.2⟩
        have h1r_mem : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr_mem.2], by linarith [hr_mem.1]⟩
        rw [iterConv_indicator_half_of_mem_Icc h1r_mem, Set.indicator_of_mem hr_mem, mul_one]
      rw [setIntegral_congr_fun measurableSet_Ioc h_inner,
        ← intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      norm_num
    rw [setIntegral_congr_fun measurableSet_Ioc h_outer,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ x ^ 2 / 2)
        (continuous_id.intervalIntegrable _ _)
        (((continuous_pow 2).intervalIntegrable _ _).div_const 2),
      integral_id, intervalIntegral.integral_div, integral_pow]
    norm_num
  have hlhs_repaired :
      (∫ u in Set.Ioc (0 : ℝ) 1, ∫ r in Set.Ioc (0 : ℝ) u, iterConv Φ 2 (u - r) * f r) =
        1 / 24 := by
    have h_outer : Set.EqOn
        (fun u ↦ ∫ r in Set.Ioc (0 : ℝ) u, iterConv Φ 2 (u - r) * f r)
        (fun u ↦ (1 / 8 : ℝ) * u ^ 2) (Set.Ioc 0 1) := by
      intro u hu
      dsimp only
      have h_inner : Set.EqOn (fun r ↦ iterConv Φ 2 (u - r) * f r)
          (fun r ↦ (1 / 4 : ℝ) * (u - r)) (Set.Ioc 0 u) := by
        intro r hr
        dsimp only [Φ, f]
        have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hu.2⟩
        have hur_mem : u - r ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2, by linarith [hu.2, hr.1]⟩
        rw [iterConv_indicator_half_of_mem_Icc hur_mem, Set.indicator_of_mem hr_mem, mul_one]
      rw [setIntegral_congr_fun measurableSet_Ioc h_inner,
        ← intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (f := fun _ ↦ u) (g := fun x : ℝ ↦ x)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      norm_num; ring
    rw [setIntegral_congr_fun measurableSet_Ioc h_outer,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_pow]
    norm_num
  have hrhs : (∫ u in Set.Ioc (0 : ℝ) 1, nestedSlice Φ f 3 0 u) = 1 / 24 := by
    rw [← lemma_magic hΦ.measurable hΦ.nonneg hΦ.integrableOn hfm hfi (by omega : 3 ≤ 3) le_rfl]
    exact hlhs_repaired
  refine ⟨hΦ, hlhs_printed, hlhs_repaired, hrhs, ?_⟩
  rw [hlhs_printed, hrhs]
  norm_num

/-! ### 5. Erratum 3: Untrimmed $c_1$ in Theorem 4.5 (`\label{th:explicitHawkes}`) -/

/-- Untrimmed first-order Hawkes coefficient $c_1(x_1) := \mathbf{1}_{\{\theta_1 \le 1\}}$
without the time cutoff $t_1 \le T$. -/
def c1_untrimmed (x : Fin 1 → SpaceX) : ℝ :=
  if ((x 0).2 : ℝ) ≤ 1 then 1 else 0

lemma c1_untrimmed_def :
    c1_untrimmed = fun x : Fin 1 → SpaceX ↦ if ((x 0).2 : ℝ) ≤ 1 then 1 else 0 := (rfl)

@[simp, grind =] theorem c1_untrimmed_apply (x : Fin 1 → SpaceX) :
    c1_untrimmed x = if ((x 0).2 : ℝ) ≤ 1 then 1 else 0 := (rfl)

/-- **Erratum 3 (`\label{th:explicitHawkes}`, `main.tex:836, 841`)**: for `μ = 1`, the untrimmed
kernel `c1_untrimmed` printed in `\label{eq:pseudochaosHawkes}` is not square-integrable on
`spaceMeasure 1` (`¬ MemLp c1_untrimmed 2 (spaceMeasure 1)`), and `canonN ω (ℝ_+ × [0, 1]) = ⊤`
`poissonP`-almost surely, whereas `hawkesHENN 1 Φ T ω < ⊤` almost surely. -/
theorem counterexample_explicitHawkes_untrimmed_c1 :
    ¬ MemLp c1_untrimmed 2 (spaceMeasure 1) ∧
      (∀ᵐ ω ∂poissonP, canonN ω (Set.univ ×ˢ Set.Icc (0 : ℝ≥0) 1) = ⊤) ∧
      (∀ {Φ : ℝ → ℝ}, IsHawkesKernel Φ → ∀ T : ℝ≥0, ∀ᵐ ω ∂poissonP, hawkesHENN 1 Φ T ω < ⊤) := by
  refine ⟨?_, ?_, fun hΦ T ↦ ae_hawkesHENN_lt_top zero_le_one hΦ T⟩
  · intro hmem
    have hlt : ∫⁻ x : Fin 1 → SpaceX, ‖c1_untrimmed x‖ₑ ^ 2 ∂spaceMeasure 1 < ⊤ := by
      have hsq := hmem.integrable_sq.2
      dsimp only [HasFiniteIntegral] at hsq
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hsq
      rw [eNorm_pow]
    have hge : ∀ n : ℕ, (n : ℝ≥0∞) ≤
        ∫⁻ x : Fin 1 → SpaceX, ‖c1_untrimmed x‖ₑ ^ 2 ∂spaceMeasure 1 := fun n ↦ by
      have hbox_le : rectMeasureTM (n : ℝ≥0) 1 1 Set.univ ≤
          ∫⁻ x : Fin 1 → SpaceX, ‖c1_untrimmed x‖ₑ ^ 2 ∂spaceMeasure 1 := by
        rw [rectMeasureTM_eq_restrict_rectBox, Measure.restrict_apply_univ]
        calc (spaceMeasure 1) (rectBox (n : ℝ≥0) 1 1)
            = ∫⁻ x in rectBox (n : ℝ≥0) 1 1, (1 : ℝ≥0∞) ∂spaceMeasure 1 := by
                rw [setLIntegral_one]
          _ = ∫⁻ x in rectBox (n : ℝ≥0) 1 1, ‖c1_untrimmed x‖ₑ ^ 2 ∂spaceMeasure 1 := by
                refine setLIntegral_congr_fun (measurableSet_rectBox _ _ 1) fun x hx ↦ ?_
                have hθ : ((x 0).2 : ℝ) ≤ 1 := by
                  exact_mod_cast (mem_rectTM_iff.mp ((mem_rectBox_iff.mp hx) 0)).2
                simp [c1_untrimmed_apply, hθ]
          _ ≤ ∫⁻ x : Fin 1 → SpaceX, ‖c1_untrimmed x‖ₑ ^ 2 ∂spaceMeasure 1 :=
                setLIntegral_le_lintegral _ _
      have hmass : rectMeasureTM (n : ℝ≥0) 1 1 Set.univ = (n : ℝ≥0∞) := by
        rw [rectMeasureTM_def, Measure.pi_univ]
        simp only [Fin.prod_univ_one, Measure.restrict_apply_univ, lebesgueX_rectTM]
        simp
      exact hmass ▸ hbox_le
    let n : ℕ :=
      Nat.floor (∫⁻ x : Fin 1 → SpaceX, ‖c1_untrimmed x‖ₑ ^ 2 ∂spaceMeasure 1).toReal + 1
    have hlt_n : (∫⁻ x : Fin 1 → SpaceX, ‖c1_untrimmed x‖ₑ ^ 2 ∂spaceMeasure 1) < (n : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_natCast]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      dsimp only [n]
      push_cast
      exact Nat.lt_floor_add_one _
    exact (hge n).not_gt hlt_n
  · have hmA : MeasurableSet (Set.univ ×ˢ Set.Icc (0 : ℝ≥0) 1 : Set SpaceX) :=
      MeasurableSet.univ.prod measurableSet_Icc
    have hnn_univ : nnvolume (Set.univ : Set ℝ≥0) = ⊤ := by
      refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
      obtain ⟨n, hn⟩ := exists_nat_ge c.toReal
      have hc_lt : c < (n : ℝ≥0∞) + 1 := by
        rw [← ENNReal.ofReal_toReal hc.ne, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      refine lt_of_lt_of_le hc_lt ?_
      have hsub : Set.Icc (0 : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) ⊆ Set.univ := Set.subset_univ _
      calc ((n : ℝ≥0∞) + 1 : ℝ≥0∞) = nnvolume (Set.Icc (0 : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0)) := by
            rw [nnvolume_Icc, tsub_zero]; push_cast; rfl
        _ ≤ nnvolume Set.univ := measure_mono hsub
    have hΛ : lebesgueX (Set.univ ×ˢ Set.Icc (0 : ℝ≥0) 1) = ⊤ := by
      rw [lebesgueX_def, Measure.prod_prod, hnn_univ, nnvolume_Icc, tsub_zero]
      exact ENNReal.top_mul (by simp)
    exact isPoissonRandomMeasure_canonN.ae_eq_top hmA hΛ

/-! ### 6. Erratum 1: Failure of Converse of Theorem 3.12 (`\label{th:characpseudo}`) -/

/-- Support rectangle `(T, T + 1] × [0, 1]` outside `[0, T] × [0, M]` for `F_out`. -/
def rectOut (T : ℝ≥0) : Set SpaceX :=
  Set.Ioc T (T + 1) ×ˢ Set.Icc (0 : ℝ≥0) 1

lemma rectOut_def (T : ℝ≥0) :
    rectOut T = Set.Ioc T (T + 1) ×ˢ Set.Icc (0 : ℝ≥0) 1 := (rfl)

private lemma measurableSet_rectOut (T : ℝ≥0) : MeasurableSet (rectOut T) :=
  measurableSet_Ioc.prod measurableSet_Icc

private lemma isBounded_rectOut (T : ℝ≥0) : Bornology.IsBounded (rectOut T) :=
  (isBounded_rectTM (T + 1) 1).subset fun _ hx ↦
    mem_rectTM_iff.mpr ⟨hx.1.2, hx.2.2⟩

private lemma lebesgueX_rectOut (T : ℝ≥0) : lebesgueX (rectOut T) = 1 := by
  rw [rectOut, lebesgueX_def, Measure.prod_prod, nnvolume_Ioc, nnvolume_Icc, tsub_zero,
    add_tsub_cancel_left]
  simp

/-- Functional supported on the rectangle `(T, T + 1] × [0, 1]` outside `[0, T] × [0, M]`:
`F_out T ω := N((T, T + 1] × [0, 1])(ω) - 1`. -/
def F_out (T : ℝ≥0) (ω : ConfigX) : ℝ :=
  (canonN ω (rectOut T)).toReal - 1

lemma F_out_def (T : ℝ≥0) :
    F_out T = fun ω ↦ (canonN ω (rectOut T)).toReal - 1 := (rfl)

@[simp, grind =] theorem F_out_apply (T : ℝ≥0) (ω : ConfigX) :
    F_out T ω = (canonN ω (rectOut T)).toReal - 1 := (rfl)

private lemma canonN_rectOut_eq_natCast (T : ℝ≥0) (ω : ConfigX) :
    canonN ω (rectOut T) = (((ω.pts ∩ rectOut T).ncard : ℕ) : ℝ≥0∞) := by
  have hfin := ω.finite_inter (isBounded_rectOut T)
  rw [canonN_def, ω.toMeasure_apply (measurableSet_rectOut T), ← hfin.cast_ncard_eq,
    ENat.toENNReal_coe]

private lemma floor_canonN_rectOut_eq_ncard (T : ℝ≥0) (ω : ConfigX) :
    ⌊(canonN ω (rectOut T)).toNNReal⌋₊ = (ω.pts ∩ rectOut T).ncard := by
  rw [canonN_rectOut_eq_natCast T ω]
  simp

private lemma toReal_canonN_rectOut_eq (T : ℝ≥0) (ω : ConfigX) :
    (canonN ω (rectOut T)).toReal = (⌊(canonN ω (rectOut T)).toNNReal⌋₊ : ℝ) := by
  rw [floor_canonN_rectOut_eq_ncard, canonN_rectOut_eq_natCast, ENNReal.toReal_natCast]

/-- **Erratum 1a (`\label{th:characpseudo}`, `main.tex:621-638`)**: without assuming
$F \in L^{2,T,M}(\Omega)$, `F_out T` belongs to $L^2(\mathbb{P})$, has mean $0$, and has all
chaos kernels `chaosKernel j (F_out T)` vanishing on `rectBox T M j` (`j ≥ 1`), so the
alternating sum `\label{eq:expectationsumagain}` holds trivially; yet `¬ MemL2TM T M (F_out T)`
and `F_out T ∉ pseudoChaoticSetTM T M`. -/
theorem counterexample_characpseudo_outside_rect (T M : ℝ≥0) :
    Measurable (F_out T) ∧
      MemLp (F_out T) 2 poissonP ∧
      (∫ ω, F_out T ω ∂poissonP) = 0 ∧
      (∀ (j : ℕ), 1 ≤ j → ∀ x ∈ rectBox T M j, chaosKernel j (F_out T) x = 0) ∧
      HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
          ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) (F_out T) x ∂rectMeasureTM T M (m + 1))
        (∫ ω, F_out T ω ∂poissonP) ∧
      ¬ MemL2TM T M (F_out T) ∧
      F_out T ∉ pseudoChaoticSetTM T M := by
  have hm_canon : Measurable fun ω : ConfigX ↦ canonN ω (rectOut T) :=
    (Measure.measurable_coe (measurableSet_rectOut T)).comp measurable_canonN
  have hmeas : Measurable (F_out T) :=
    (ENNReal.measurable_toReal.comp hm_canon).sub measurable_const
  let K : ConfigX → ℕ := fun ω ↦ ⌊(canonN ω (rectOut T)).toNNReal⌋₊
  have hK_law : HasLaw K (poissonMeasure 1) poissonP := by
    have hlaw := isPoissonRandomMeasure_canonN.hasLaw_natFloor (measurableSet_rectOut T)
      (by rw [lebesgueX_rectOut]; exact ENNReal.one_lt_top)
    simpa only [lebesgueX_rectOut, ENNReal.toNNReal_one] using hlaw
  have hK_real_law : HasLaw (fun ω ↦ (K ω : ℝ)) (Po(ℝ, 1)) poissonP := by
    exact (hasLaw_map (P := poissonMeasure 1) Measurable.of_discrete.aemeasurable).comp hK_law
  have hK_lp : MemLp (fun ω ↦ (K ω : ℝ)) 2 poissonP := by
    have hmeasK : Measurable fun ω ↦ (K ω : ℝ) :=
      Measurable.of_discrete.comp
        (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp hm_canon))
    have hmap := memLp_id_map_cast_poissonMeasure 1 2
    rw [← hK_real_law.map_eq] at hmap
    exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable hmeasK.aemeasurable).mp hmap
  have hF_lp : MemLp (F_out T) 2 poissonP := by
    have heq : F_out T = fun ω ↦ (K ω : ℝ) - 1 := funext fun ω ↦ by
      rw [F_out_apply, toReal_canonN_rectOut_eq]
    rw [heq]
    exact hK_lp.sub (memLp_const 1)
  have hint_eq : (∫ ω, F_out T ω ∂poissonP) = 0 := by
    have heq : F_out T = fun ω ↦ (K ω : ℝ) - 1 := funext fun ω ↦ by
      rw [F_out_apply, toReal_canonN_rectOut_eq]
    rw [heq, integral_sub (hK_lp.integrable one_le_two) (integrable_const 1),
      integral_of_hasLaw_map_cast_poissonMeasure hK_real_law]
    simp
  have hck_rect : ∀ (j : ℕ), 1 ≤ j → ∀ x ∈ rectBox T M j, chaosKernel j (F_out T) x = 0 := by
    intro j hj x hx
    have hx_rect : ∀ i, x i ∈ rectTM T M := mem_rectBox_iff.mp hx
    have hiter0 : ∀ ω, iterDiff x (F_out T) ω = 0 := fun ω ↦ by
      have hconst : ∀ J : Finset (Fin j), F_out T (addFinset x J ω) = F_out T ω := fun J ↦ by
        have hpts : (addFinset x J ω).pts ∩ rectOut T = ω.pts ∩ rectOut T := by
          ext z
          simp only [addFinset_def, PointConfig.pts_union, Set.mem_inter_iff, Set.mem_union,
            Finset.coe_image, Set.mem_image, Finset.mem_coe]
          constructor
          · rintro ⟨hz | ⟨i, _, rfl⟩, hz_out⟩
            · exact ⟨hz, hz_out⟩
            · exact False.elim (not_lt_of_ge (mem_rectTM_iff.mp (hx_rect i)).1 hz_out.1.1)
          · rintro ⟨hz, hz_out⟩
            exact ⟨Or.inl hz, hz_out⟩
        rw [F_out_apply, F_out_apply, canonN_rectOut_eq_natCast, canonN_rectOut_eq_natCast, hpts]
      rw [iterDiff_eq_sum_powerset]
      simp_rw [hconst]
      have hsum0 := iterDiff_const hj x (F_out T ω) ω
      rwa [iterDiff_eq_sum_powerset] at hsum0
    rw [chaosKernel_apply]
    simp_rw [hiter0, integral_zero]
  have hsum : HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
      ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) (F_out T) x ∂rectMeasureTM T M (m + 1))
      (∫ ω, F_out T ω ∂poissonP) := by
    have hterm0 : ∀ m : ℕ, ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
        ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) (F_out T) x ∂rectMeasureTM T M (m + 1) =
        0 := fun m ↦ by
      have hae0 : chaosKernel (m + 1) (F_out T) =ᵐ[rectMeasureTM T M (m + 1)] 0 := by
        rw [rectMeasureTM_eq_restrict_rectBox]
        filter_upwards [ae_restrict_mem (measurableSet_rectBox T M (m + 1))] with x hx
        exact hck_rect (m + 1) (Nat.succ_pos m) x hx
      rw [integral_congr_ae hae0, Pi.zero_def, integral_zero, mul_zero]
    simp_rw [hterm0, hint_eq]
    exact hasSum_zero
  have hnot_memL2 : ¬ MemL2TM T M (F_out T) := by
    intro hmem
    have hae0 := chaosKernel_ae_eq_zero_of_memL2TM hmem (le_refl 1)
    let B : Set (Fin 1 → SpaceX) := Set.univ.pi fun _ : Fin 1 ↦ rectOut T
    have hB_val : ∀ x ∈ B, (∃ i, x i ∉ rectTM T M) ∧ chaosKernel 1 (F_out T) x = 1 := by
      intro x hx
      have hx0 : x 0 ∈ rectOut T := hx 0 (Set.mem_univ 0)
      have hnot : x 0 ∉ rectTM T M := fun h ↦
        not_lt_of_ge (mem_rectTM_iff.mp h).1 hx0.1.1
      refine ⟨⟨0, hnot⟩, ?_⟩
      rw [chaosKernel_apply]
      have hae_ω : ∀ᵐ ω ∂poissonP, iterDiff x (F_out T) ω = 1 := by
        filter_upwards [ae_poissonP_notMem_pts x] with ω hω
        have hnotω : x 0 ∉ ω.pts := hω 0
        rw [iterDiff_succ, diffOne_def, iterDiff_zero, iterDiff_zero, Fin.last_zero, F_out_apply,
          F_out_apply, addOnePoint_def, toReal_canonN_rectOut_eq, toReal_canonN_rectOut_eq,
          floor_canonN_rectOut_eq_ncard, floor_canonN_rectOut_eq_ncard]
        have hpts_ins : (ω.insertPt (x 0)).pts ∩ rectOut T = insert (x 0) (ω.pts ∩ rectOut T) := by
          ext z
          simp only [PointConfig.pts_insertPt, Set.mem_inter_iff, Set.mem_insert_iff]
          exact ⟨fun ⟨hz, hzr⟩ ↦ hz.elim Or.inl fun h ↦ Or.inr ⟨h, hzr⟩,
            fun h ↦ h.elim (fun he ↦ ⟨Or.inl he, he ▸ hx0⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
        have hcard_ins : ((ω.insertPt (x 0)).pts ∩ rectOut T).ncard =
            (ω.pts ∩ rectOut T).ncard + 1 := by
          rw [hpts_ins, Set.ncard_insert_of_notMem (fun (h : x 0 ∈ ω.pts ∩ rectOut T) ↦ hnotω h.1)
            (ω.finite_inter (isBounded_rectOut T))]
        rw [hcard_ins]
        push_cast
        ring
      rw [integral_congr_ae hae_ω, integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul]
    have hB_zero : spaceMeasure 1 B = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae0)
      have hv := hB_val x hx
      intro himp
      have h0 := himp hv.1
      rw [hv.2] at h0
      norm_num at h0
    have hB_one : spaceMeasure 1 B = 1 := by
      rw [spaceMeasure_def, Measure.pi_pi]
      simp [lebesgueX_rectOut]
    rw [hB_one] at hB_zero
    exact one_ne_zero hB_zero
  exact ⟨hmeas, hF_lp, hint_eq, hck_rect, hsum, hnot_memL2,
    fun hp ↦ hnot_memL2 (hasSum_chaosKernel_of_mem_pseudoChaoticSetTM T M hp).1⟩

/-- Divergence coefficient sequence $g(0) = 0$ and
$g(n) = (-1)^n \sqrt{n!} / n$ for $n \ge 1$. -/
def gDiv : ℕ → ℝ
  | 0 => 0
  | n + 1 => (-1 : ℝ) ^ (n + 1) * Real.sqrt (((n + 1).factorial : ℝ)) / ((n + 1 : ℕ) : ℝ)

@[simp, grind =] theorem gDiv_zero : gDiv 0 = 0 := (rfl)

@[simp, grind =] theorem gDiv_succ (n : ℕ) :
    gDiv (n + 1) = (-1 : ℝ) ^ (n + 1) * Real.sqrt (((n + 1).factorial : ℝ)) / ((n + 1 : ℕ) : ℝ) :=
  (rfl)

/-- Window-invariant functional $F_{\mathrm{div}}(\omega) := g(| \omega \cap [0,1]^2 |)$
exhibiting $L^2(\mathbb{P})$ divergence of the pseudo-chaotic expansion despite satisfying
$F_{\mathrm{div}} \in L^{2,1,1}(\Omega)$ and `\label{eq:expectationsumagain}`. -/
def F_div (ω : ConfigX) : ℝ :=
  gDiv ((ω.pts ∩ rectTM 1 1).ncard)

lemma F_div_def :
    F_div = fun ω ↦ gDiv ((ω.pts ∩ rectTM 1 1).ncard) := (rfl)

@[simp, grind =] theorem F_div_apply (ω : ConfigX) :
    F_div ω = gDiv ((ω.pts ∩ rectTM 1 1).ncard) := (rfl)

private lemma F_div_window (ω : ConfigX) : F_div (ω.window (rectTM 1 1)) = F_div ω := by
  simp [F_div_apply, PointConfig.pts_window]

private lemma canonN_rectTM_11_eq_natCast (ω : ConfigX) :
    canonN ω (rectTM 1 1) = (((ω.pts ∩ rectTM 1 1).ncard : ℕ) : ℝ≥0∞) := by
  have hfin := ω.finite_inter (isBounded_rectTM 1 1)
  rw [canonN_def, ω.toMeasure_apply (measurableSet_rectTM 1 1), ← hfin.cast_ncard_eq,
    ENat.toENNReal_coe]

private lemma floor_canonN_rectTM_11_eq_ncard (ω : ConfigX) :
    ⌊(canonN ω (rectTM 1 1)).toNNReal⌋₊ = (ω.pts ∩ rectTM 1 1).ncard := by
  rw [canonN_rectTM_11_eq_natCast ω]
  simp

private lemma pts_inter_rectTM_addFinset_empty {k : ℕ} {x : Fin k → SpaceX}
    (hx_rect : ∀ i, x i ∈ rectTM 1 1) (J : Finset (Fin k)) :
    (addFinset x J PointConfig.empty).pts ∩ rectTM 1 1 = x '' (J : Set (Fin k)) := by
  ext z
  simp only [addFinset_def, PointConfig.pts_union, PointConfig.pts_empty, Set.empty_union,
    Set.mem_inter_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨i, hi, heq⟩ ↦ ⟨⟨i, hi, heq⟩, heq ▸ hx_rect i⟩⟩

private def pseudoChaosCoeffDivVal (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k *
    ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * (Real.sqrt (j.factorial : ℝ) / (j : ℝ))

private lemma pseudoChaosCoeffTM_F_div_eq {k : ℕ} {x : Fin k → SpaceX}
    (hx_inj : Function.Injective x) (hx_rect : ∀ i, x i ∈ rectTM 1 1) :
    pseudoChaosCoeffTM 1 1 k F_div x = pseudoChaosCoeffDivVal k := by
  rw [pseudoChaosCoeffTM_eq_iterDiff_empty_of_window F_div_window hx_rect, iterDiff_eq_sum_powerset]
  have hterm : ∀ J : Finset (Fin k),
      (-1 : ℝ) ^ (k - J.card) * F_div (addFinset x J PointConfig.empty) =
        (-1 : ℝ) ^ (k - J.card) * gDiv J.card := fun J ↦ by
    congr 1
    rw [F_div_apply, pts_inter_rectTM_addFinset_empty hx_rect J,
      Set.ncard_image_of_injective _ hx_inj, Set.ncard_coe_finset]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (k + 1))
    (fun J _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ J)))]
  have hfib : ∀ j ∈ Finset.range (k + 1),
      (∑ _J ∈ Finset.univ.filter (fun J : Finset (Fin k) ↦ J.card = j),
          (-1 : ℝ) ^ (k - j) * gDiv j) =
        (k.choose j : ℝ) * ((-1 : ℝ) ^ (k - j) * gDiv j) := fun j _ ↦ by
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hpow : (Finset.univ.filter (fun J : Finset (Fin k) ↦ J.card = j)) =
        Finset.univ.powersetCard j := by
      ext J; simp
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcongr_fib : ∀ j ∈ Finset.range (k + 1),
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) ↦ J.card = j),
          (-1 : ℝ) ^ (k - J.card) * gDiv J.card) =
        (k.choose j : ℝ) * ((-1 : ℝ) ^ (k - j) * gDiv j) := fun j hj ↦ by
    rw [← hfib j hj]
    exact Finset.sum_congr rfl fun J hJ ↦ by
      have hc : J.card = j := (Finset.mem_filter.mp hJ).2
      rw [hc]
  rw [Finset.sum_congr rfl hcongr_fib]
  have hsplit : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ((-1 : ℝ) ^ (k - j) * gDiv j)) =
      ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * ((-1 : ℝ) ^ (k - j) * gDiv j) := by
    rcases k with _ | m
    · simp
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (m + 1))]
      simp only [gDiv_zero, mul_zero, zero_add]
      rw [Nat.succ_eq_add_one, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]
  rw [hsplit, pseudoChaosCoeffDivVal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
  rw [gDiv_succ]
  have hsign : (-1 : ℝ) ^ (k - (m + 1)) * (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  calc (k.choose (m + 1) : ℝ) * ((-1 : ℝ) ^ (k - (m + 1)) *
        ((-1 : ℝ) ^ (m + 1) * Real.sqrt ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ)))
      = (k.choose (m + 1) : ℝ) *
          (((-1 : ℝ) ^ (k - (m + 1)) * (-1 : ℝ) ^ (m + 1)) *
            (Real.sqrt ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ))) := by ring
    _ = (-1 : ℝ) ^ k * ((k.choose (m + 1) : ℝ) *
          (Real.sqrt ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ))) := by rw [hsign]; ring

private def distinctTuplesCardEquiv {T M : ℝ≥0} (k : ℕ) (ω : ConfigX)
    (hcard : (ω.pts ∩ rectTM T M).ncard = k) :
    distinctTuples k (ω.pts ∩ rectTM T M) ≃
      (Fin k ≃ (ω.finite_inter (isBounded_rectTM T M)).toFinset) := by
  classical
  let hfin := ω.finite_inter (isBounded_rectTM T M)
  let S : Finset SpaceX := hfin.toFinset
  have hS_card : S.card = k := by rw [← Set.ncard_eq_toFinset_card _ hfin, hcard]
  refine
    { toFun := fun u ↦
        let f : Fin k → S := fun i ↦
          ⟨u.1 i, hfin.mem_toFinset.mpr ((mem_distinctTuples_iff.mp u.2).2 ⟨i, rfl⟩)⟩
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨fun _ _ h ↦ (mem_distinctTuples_iff.mp u.2).1 (congrArg Subtype.val h),
            by simp [hS_card]⟩)
      invFun := fun σ ↦
        ⟨fun i ↦ (σ i).1, mem_distinctTuples_iff.mpr
          ⟨Subtype.val_injective.comp σ.injective, by
            rintro z ⟨i, rfl⟩
            exact hfin.mem_toFinset.mp (σ i).2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl }

private lemma sq_pseudoChaosCoeffDivVal_div_factorial_ge {k : ℕ} (hk : 4 ≤ k) :
    (1 / 9 : ℝ) ≤ (pseudoChaosCoeffDivVal k) ^ 2 / (k.factorial : ℝ) := by
  have hk3 : 3 ≤ k := by omega
  have hm_pos : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_mem : k - 3 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm_ge : (k.choose (k - 3) : ℝ) *
        (Real.sqrt ((k - 3).factorial : ℝ) / ((k - 3 : ℕ) : ℝ)) ≤
      |pseudoChaosCoeffDivVal k| := by
    rw [pseudoChaosCoeffDivVal, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity)]
    exact Finset.single_le_sum
      (f := fun j ↦ (k.choose j : ℝ) * (Real.sqrt (j.factorial : ℝ) / (j : ℝ)))
      (fun j _ ↦ by positivity) hm_mem
  have hsq_ge : ((k.choose (k - 3) : ℝ) *
        (Real.sqrt ((k - 3).factorial : ℝ) / ((k - 3 : ℕ) : ℝ))) ^ 2 ≤
      (pseudoChaosCoeffDivVal k) ^ 2 := by
    rw [← sq_abs (pseudoChaosCoeffDivVal k)]
    exact pow_le_pow_left₀ (by positivity) hterm_ge 2
  have hchoose_symm : k.choose (k - 3) = k.choose 3 := by
    rw [← Nat.choose_symm hk3]
  have hcomb_nat : k.choose 3 * 6 * (k - 3).factorial = k.factorial := by
    simpa [Nat.factorial] using Nat.choose_mul_factorial_mul_factorial hk3
  have hfac_split : k.factorial = k * (k - 1) * (k - 2) * (k - 3).factorial := by
    rcases Nat.exists_eq_add_of_le' hk3 with ⟨d, rfl⟩
    simp only [Nat.add_sub_cancel_right]
    simp [Nat.factorial_succ]
    ring
  have hchoose_eq : (k.choose (k - 3) : ℝ) * 6 = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    rw [hchoose_symm]
    have hnat : k.choose 3 * 6 * (k - 3).factorial =
        k * (k - 1) * (k - 2) * (k - 3).factorial := hcomb_nat.trans hfac_split
    have hcancel := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k - 3)) hnat
    have hreal : ((k.choose 3 * 6 : ℕ) : ℝ) = ((k * (k - 1) * (k - 2) : ℕ) : ℝ) := by
      exact_mod_cast hcancel
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] at hreal
    exact hreal
  have hdiv_eq : ((k.choose (k - 3) : ℝ) *
        (Real.sqrt ((k - 3).factorial : ℝ) / ((k - 3 : ℕ) : ℝ))) ^ 2 / (k.factorial : ℝ) =
      ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) / (36 * ((k - 3 : ℕ) : ℝ) ^ 2) := by
    have hcomb_r : (k.choose (k - 3) : ℝ) * 6 * ((k - 3).factorial : ℝ) = (k.factorial : ℝ) := by
      rw [hchoose_symm]
      exact_mod_cast hcomb_nat
    have hsqrt_sq : (Real.sqrt ((k - 3).factorial : ℝ)) ^ 2 = ((k - 3).factorial : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have hm_ne : ((k - 3 : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
    have hfac_ne : ((k - 3).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_pow, div_pow, hsqrt_sq, ← hcomb_r, ← hchoose_eq]
    field_simp
    ring
  have hr : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_cast : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ k)]; norm_num
  have hnum_ge : 4 * ((k - 3 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    rw [hm_cast]
    nlinarith
  calc (1 / 9 : ℝ)
      = (4 * ((k - 3 : ℕ) : ℝ) ^ 2) / (36 * ((k - 3 : ℕ) : ℝ) ^ 2) := by field_simp; ring
    _ ≤ ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) / (36 * ((k - 3 : ℕ) : ℝ) ^ 2) := by
        gcongr
    _ = ((k.choose (k - 3) : ℝ) *
          (Real.sqrt ((k - 3).factorial : ℝ) / ((k - 3 : ℕ) : ℝ))) ^ 2 / (k.factorial : ℝ) :=
        hdiv_eq.symm
    _ ≤ (pseudoChaosCoeffDivVal k) ^ 2 / (k.factorial : ℝ) := by
        gcongr

/-- **Erratum 1b (`\label{th:characpseudo}`, `main.tex:621-638`)**: `F_div` belongs to
$L^{2,1,1}(\Omega)$ and satisfies the alternating chaos-kernel sum identity
`\label{eq:expectationsumagain}`, yet the $L^2(\mathbb{P})$ norm of the $(K+1)$-th term
`pseudoChaosPartialSumTM 1 1 (K + 1) F_div - pseudoChaosPartialSumTM 1 1 K F_div` is bounded below
by `ENNReal.ofReal (Real.exp (-1) / 9) ^ (1/2) > 0` for all `K ≥ 3`, so
`F_div ∉ pseudoChaoticSetTM 1 1`. -/
theorem counterexample_characpseudo_L2_divergence :
    Measurable F_div ∧
      MemLp F_div 2 poissonP ∧
      MemL2TM 1 1 F_div ∧
      (∫ ω, vanishingDensity 1 1 ω * F_div ω ∂poissonP) = 0 ∧
      HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
          ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F_div x ∂rectMeasureTM 1 1 (m + 1))
        (∫ ω, F_div ω ∂poissonP) ∧
      (∀ k : ℕ, 4 ≤ k → ENNReal.ofReal (Real.exp (-1) / 9) ^ (1 / 2 : ℝ) ≤
        eLpNorm (fun ω ↦ (1 / (k.factorial : ℝ)) *
          factorialIntTM 1 1 k (pseudoChaosCoeffTM 1 1 k F_div) ω) 2 poissonP) ∧
      ¬ Tendsto (fun k : ℕ ↦ eLpNorm (fun ω ↦ (1 / (k.factorial : ℝ)) *
          factorialIntTM 1 1 k (pseudoChaosCoeffTM 1 1 k F_div) ω) 2 poissonP) atTop (𝓝 0) ∧
      F_div ∉ pseudoChaoticSetTM 1 1 := by
  have hm_canon : Measurable fun ω : ConfigX ↦ canonN ω (rectTM 1 1) :=
    (Measure.measurable_coe (measurableSet_rectTM 1 1)).comp measurable_canonN
  have hmeas : Measurable F_div := by
    rw [F_div_def]
    exact (Measurable.of_discrete (f := gDiv)).comp
      (measurable_ncard_inter_of_isBounded (isBounded_rectTM 1 1) (measurableSet_rectTM 1 1))
  let K : ConfigX → ℕ := fun ω ↦ ⌊(canonN ω (rectTM 1 1)).toNNReal⌋₊
  have hmK : Measurable K := Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp hm_canon)
  have hK_law : HasLaw K (poissonMeasure 1) poissonP := by
    have hlaw := isPoissonRandomMeasure_canonN.hasLaw_natFloor (measurableSet_rectTM 1 1)
      (by rw [lebesgueX_rectTM]; simp)
    simpa only [lebesgueX_rectTM, mul_one, ENNReal.coe_one, ENNReal.toNNReal_one] using hlaw
  have hF_lp : MemLp F_div 2 poissonP := by
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    refine ⟨(hmeas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hF_eq : (fun ω : ConfigX ↦ ‖(F_div ω) ^ 2‖ₑ) =
        fun ω ↦ ENNReal.ofReal ((gDiv (K ω)) ^ 2) := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), F_div_apply]
      dsimp only [K]
      rw [floor_canonN_rectTM_11_eq_ncard]
    rw [hF_eq, ← lintegral_map (Measurable.of_discrete (f := fun n : ℕ ↦
        ENNReal.ofReal ((gDiv n) ^ 2))) hmK, hK_law.map_eq]
    have hsum_nat : Summable (fun n : ℕ ↦ Real.exp (-1) * (1 : ℝ) ^ n / (n.factorial : ℝ) *
        (gDiv n) ^ 2) := by
      have hp : Summable (fun n : ℕ ↦ Real.exp (-1) * (1 / (n : ℝ) ^ 2)) :=
        (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
      refine hp.congr fun n ↦ ?_
      rcases n with _ | m
      · simp
      · rw [gDiv_succ, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have h1 : ((-1 : ℝ) ^ (m + 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hfac : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [h1, one_pow, one_mul]
        field_simp
    have hlin := lintegral_ofReal_poissonMeasure (fun n ↦ sq_nonneg (gDiv n)) 1 hsum_nat.hasSum
    rw [hlin]
    exact ENNReal.ofReal_lt_top
  have hmemL2 : MemL2TM 1 1 F_div := memL2TM_of_window_measurable hmeas hF_lp F_div_window
  have hempty : F_div PointConfig.empty = 0 := by simp [F_div_apply]
  have hvan : (∫ ω, vanishingDensity 1 1 ω * F_div ω ∂poissonP) = 0 :=
    (integral_vanishingDensity_mul_eq_empty_of_window F_div_window).trans hempty
  have hsum : HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ (m + 2) / ((m + 1).factorial : ℝ)) *
      ∫ x : Fin (m + 1) → SpaceX, chaosKernel (m + 1) F_div x ∂rectMeasureTM 1 1 (m + 1))
      (∫ ω, F_div ω ∂poissonP) :=
    (hasSum_chaosKernel_eq_integral_iff_integral_vanishingDensity_eq_zero 1 1 hmeas hF_lp).mpr hvan
  have hterm_lb : ∀ k : ℕ, 4 ≤ k → ENNReal.ofReal (Real.exp (-1) / 9) ^ (1 / 2 : ℝ) ≤
      eLpNorm (fun ω ↦ (1 / (k.factorial : ℝ)) *
        factorialIntTM 1 1 k (pseudoChaosCoeffTM 1 1 k F_div) ω) 2 poissonP := by
    intro k hk
    let T_k : ConfigX → ℝ := fun ω ↦
      (1 / (k.factorial : ℝ)) * factorialIntTM 1 1 k (pseudoChaosCoeffTM 1 1 k F_div) ω
    have hT_meas : Measurable T_k := measurable_const.mul
      (measurable_factorialIntTM 1 1 k (measurable_pseudoChaosCoeffTM 1 1 k hmeas))
    have hT_lp : MemLp T_k 2 poissonP :=
      (memLp_factorialIntTM_two 1 1 k (measurable_pseudoChaosCoeffTM 1 1 k hmeas)
        (memLp_pseudoChaosCoeffTM_two 1 1 k hmeas hF_lp)).const_mul _
    rw [eLpNorm_two_sq_eq_integral_sq hT_meas.aestronglyMeasurable hT_lp]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
    let E_k : Set ConfigX := {ω | (ω.pts ∩ rectTM 1 1).ncard = k}
    have hE_meas : MeasurableSet E_k := (measurableSet_singleton k).preimage
      (measurable_ncard_inter_of_isBounded (isBounded_rectTM 1 1) (measurableSet_rectTM 1 1))
    have hE_val : ∀ ω ∈ E_k, T_k ω = pseudoChaosCoeffDivVal k := fun ω hω ↦ by
      have hcard : (ω.pts ∩ rectTM 1 1).ncard = k := hω
      dsimp only [T_k]
      rw [factorialIntTM_def]
      have hcongr : ∀ u : distinctTuples k (ω.pts ∩ rectTM 1 1),
          pseudoChaosCoeffTM 1 1 k F_div u.1 = pseudoChaosCoeffDivVal k := fun u ↦
        pseudoChaosCoeffTM_F_div_eq (mem_distinctTuples_iff.mp u.2).1 fun i ↦
          ((mem_distinctTuples_iff.mp u.2).2 ⟨i, rfl⟩).2
      simp_rw [hcongr]
      let hfin := ω.finite_inter (isBounded_rectTM 1 1)
      have := (distinctTuplesCardEquiv k ω hcard).finite_iff.mpr inferInstance
      let _ : Fintype (distinctTuples k (ω.pts ∩ rectTM 1 1)) := Fintype.ofFinite _
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_congr (distinctTuplesCardEquiv k ω hcard)]
      have hS_card : Fintype.card hfin.toFinset = k := by
        rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hfin, hcard]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hS_card])),
        Fintype.card_fin]
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
    have hE_prob : poissonP.real E_k = Real.exp (-1) / (k.factorial : ℝ) := by
      have hpre : E_k = K ⁻¹' {k} := by
        ext ω
        simp [E_k, K, floor_canonN_rectTM_11_eq_ncard]
      rw [measureReal_def, hpre, ← Measure.map_apply hmK (measurableSet_singleton k),
        hK_law.map_eq, poissonMeasure_singleton, ENNReal.toReal_ofReal]
      · simp
      · positivity
    calc Real.exp (-1) / 9
        = Real.exp (-1) * (1 / 9) := by ring
      _ ≤ Real.exp (-1) * ((pseudoChaosCoeffDivVal k) ^ 2 / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (sq_pseudoChaosCoeffDivVal_div_factorial_ge hk)
              (Real.exp_pos _).le
      _ = (Real.exp (-1) / (k.factorial : ℝ)) * (pseudoChaosCoeffDivVal k) ^ 2 := by ring
      _ = ∫ _ω in E_k, (pseudoChaosCoeffDivVal k) ^ 2 ∂poissonP := by
            rw [setIntegral_const, smul_eq_mul, hE_prob]
      _ = ∫ ω in E_k, (T_k ω) ^ 2 ∂poissonP :=
            setIntegral_congr_fun hE_meas fun ω hω ↦ by rw [hE_val ω hω]
      _ ≤ ∫ ω, (T_k ω) ^ 2 ∂poissonP := setIntegral_le_integral hT_lp.integrable_sq
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hnot_tendsto : ¬ Tendsto (fun k : ℕ ↦ eLpNorm (fun ω ↦ (1 / (k.factorial : ℝ)) *
      factorialIntTM 1 1 k (pseudoChaosCoeffTM 1 1 k F_div) ω) 2 poissonP) atTop (𝓝 0) := by
    intro hten
    have hc_pos : 0 < ENNReal.ofReal (Real.exp (-1) / 9) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
    have hc0 : ENNReal.ofReal (Real.exp (-1) / 9) ^ (1 / 2 : ℝ) = 0 :=
      le_antisymm (ge_of_tendsto hten (eventually_atTop.mpr ⟨4, hterm_lb⟩)) bot_le
    exact hc_pos.ne' hc0
  have hnot_mem : F_div ∉ pseudoChaoticSetTM 1 1 := by
    intro hp
    have hexp := (hasPseudoChaoticExpansionTM_iff _ _ _ _).mp
      (hasPseudoChaoticExpansionTM_pseudoChaosCoeffTM_of_mem 1 1 hp)
    have hconv := hexp.2.2
    have hdiff_tendsto : Tendsto (fun K : ℕ ↦ eLpNorm (fun ω ↦ (1 / ((K + 1).factorial : ℝ)) *
        factorialIntTM 1 1 (K + 1) (pseudoChaosCoeffTM 1 1 (K + 1) F_div) ω) 2 poissonP)
        atTop (𝓝 0) := by
      let S (N : ℕ) (ω : ConfigX) : ℝ :=
        ∑ j ∈ Finset.Icc 1 N,
          (1 / (j.factorial : ℝ)) * factorialIntTM 1 1 j (pseudoChaosCoeffTM 1 1 j F_div) ω
      have hT_le : ∀ K : ℕ, eLpNorm (fun ω ↦ (1 / ((K + 1).factorial : ℝ)) *
            factorialIntTM 1 1 (K + 1) (pseudoChaosCoeffTM 1 1 (K + 1) F_div) ω) 2 poissonP ≤
          eLpNorm (fun ω ↦ F_div ω - S (K + 1) ω) 2 poissonP +
            eLpNorm (fun ω ↦ F_div ω - S K ω) 2 poissonP := fun K ↦ by
        have hT_eq : (fun ω ↦ (1 / ((K + 1).factorial : ℝ)) *
              factorialIntTM 1 1 (K + 1) (pseudoChaosCoeffTM 1 1 (K + 1) F_div) ω) =
            (fun ω ↦ -(F_div ω - S (K + 1) ω)) + (fun ω ↦ F_div ω - S K ω) := funext fun ω ↦ by
          dsimp only [S, Pi.add_apply]
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
          ring
        have hneg : (fun ω ↦ -(F_div ω - S (K + 1) ω)) = -(fun ω ↦ F_div ω - S (K + 1) ω) := rfl
        rw [hT_eq]
        refine (eLpNorm_add_le one_le_two).trans_eq ?_
        rw [hneg, eLpNorm_neg]
      have hconv' : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F_div ω - S N ω) 2 poissonP)
          atTop (𝓝 0) := hconv
      have hconv_succ : Tendsto (fun K : ℕ ↦ eLpNorm (fun ω ↦ F_div ω - S (K + 1) ω) 2 poissonP)
          atTop (𝓝 0) := hconv'.comp (tendsto_add_atTop_nat 1)
      have hrhs_tendsto : Tendsto (fun K : ℕ ↦
          eLpNorm (fun ω ↦ F_div ω - S (K + 1) ω) 2 poissonP +
            eLpNorm (fun ω ↦ F_div ω - S K ω) 2 poissonP) atTop (𝓝 0) := by
        simpa only [add_zero] using hconv_succ.add hconv'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
        (fun _ ↦ bot_le) hT_le
    apply hnot_tendsto
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hdiff_tendsto
  exact ⟨hmeas, hF_lp, hmemL2, hvan, hsum, hterm_lb, hnot_tendsto, hnot_mem⟩

/-! ### 7. Unconditional Joint Non-Vacuity Witness for Headline Hypotheses -/

/-- **Non-vacuity witness**: simultaneously inhabits all standing and local hypotheses of the
headline theorems (`IsHawkesKernel`, bounded excitation kernel, `IsLinearHawkesProcess`,
window-invariant predictable bounded intensity for `theorem_pseudochaotic_counting`, `MemL2TM`,
`HasPseudoChaoticExpansionTM`, and `IsSymmetricFun`) on the non-degenerate subcritical Hawkes
model with $\mu = 1$ and $\Phi = \frac{1}{2}\mathbf{1}_{[0, 1]}$. -/
theorem nonvacuity_headline_hypotheses :
    let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
    (0 : ℝ) < 1 ∧
      IsHawkesKernel Φ ∧
      (∀ u ≥ 0, Φ u ≤ 1 / 2) ∧
      IsLinearHawkesProcess poissonP natFiltration 1 Φ (hawkesH 1 Φ) (hawkesLambda 1 Φ) ∧
      Measurable (Function.uncurry (hawkesTruncLambda 1 1 Φ)) ∧
      (∀ s ≤ (1 : ℝ≥0), ∀ ω : ConfigX,
        hawkesTruncLambda 1 1 Φ s (ω.window (rectTM 1 1)) = hawkesTruncLambda 1 1 Φ s ω) ∧
      (∀ s ≤ (1 : ℝ≥0), ∀ ω : ConfigX,
        hawkesTruncLambda 1 1 Φ s (ω.window (Set.Iio s ×ˢ Set.univ)) =
          hawkesTruncLambda 1 1 Φ s ω) ∧
      MemL2TM 1 1 (hawkesTruncH 1 1 Φ 1) ∧
      HasPseudoChaoticExpansionTM 1 1 (hawkesTruncH 1 1 Φ 1) (hawkesPseudoChaosCoeff 1 Φ 1) ∧
      IsSymmetricFun (hawkesPseudoChaosCoeff 1 Φ 1 2) := by
  let Φ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ))
  have hΦ : IsHawkesKernel Φ := isHawkesKernel_indicator_half
  have hΦC : ∀ u ≥ 0, Φ u ≤ 1 / 2 := fun u _ ↦ by
    dsimp only [Φ]
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 <;> simp [hu]
  have hexp : HasPseudoChaoticExpansionTM 1 1 (hawkesTruncH 1 1 Φ 1)
      (hawkesPseudoChaosCoeff 1 Φ 1) :=
    hawkesTruncH_pseudoChaoticExpansionTM 1 1 hΦ.measurable 1
  exact ⟨zero_lt_one, hΦ, hΦC, isLinearHawkesProcess_hawkesH zero_lt_one hΦ,
    measurable_hawkesTruncLambda_uncurry 1 1 hΦ.measurable,
    fun s hs ω ↦ hawkesTruncLambda_window_rectTM 1 1 Φ hs ω,
    fun s hs ω ↦ hawkesTruncLambda_window_Iio 1 1 Φ hs ω,
    ((hasPseudoChaoticExpansionTM_iff _ _ _ _).mp hexp).1,
    hexp,
    isSymmetricFun_hawkesPseudoChaosCoeff 1 Φ 1 2⟩

end Papers.arxiv_2209_01972
