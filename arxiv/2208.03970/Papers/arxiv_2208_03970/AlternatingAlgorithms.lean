module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chikun Liao, Feng Wang, Vincent K. N. Lau,
   "Optimized Design for IRS-Assisted Integrated Sensing and Communication Systems in Clutter
   Environments", arXiv:2208.03970 (v1), https://arxiv.org/abs/2208.03970v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Papers.arxiv_2208_03970.TypeIIPhaseOpt
public import Papers.arxiv_2208_03970.TypeIISdr

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Alternating-Optimization Algorithms for Type-I and Type-II ISAC (`Algorithms 1` and `2`)

Iterative alternating-optimization algorithms (`Algorithm 1` for Type-I CUs and `Algorithm 2` for
Type-II CUs) coupling SDR-based transmit beamforming and rank-one reconstruction (`Section III.A` /
`Section IV.A`) with SDP phase relaxation and Gaussian randomization candidate selection
(`Section III.B` / `Section IV.B`), together with unconditional iterate feasibility, monotonic
objective non-decrease, convergence, and finite-step $\epsilon$-termination, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2208_03970.AoDesign`: state tuple $(\{\boldsymbol{w}_k\}_{k=1}^K,
  \boldsymbol{R}_0, \boldsymbol{\varphi})$ of BS beamformers, sensing covariance, and IRS phase
  angles.
- `Papers.arxiv_2208_03970.bestPhaseCandidate`: finite-pool Gaussian randomization phase
  selection retaining the baseline feasible phase vector $\boldsymbol{\varphi}^{(i)}$ so the
  minimum target beampattern gain never decreases.
- `Papers.arxiv_2208_03970.alg1Step`, `Papers.arxiv_2208_03970.alg1Iter`,
  `Papers.arxiv_2208_03970.alg1Iter_feasible`,
  `Papers.arxiv_2208_03970.alg1Iter_obj_monotone`,
  `Papers.arxiv_2208_03970.alg1Iter_obj_tendsto`, and
  `Papers.arxiv_2208_03970.alg1Iter_eps_termination`: `Algorithm 1` (`Section III.C`) and its
  monotonicity, convergence, and finite-step $\epsilon$-termination guarantees.
- `Papers.arxiv_2208_03970.alg2Step`, `Papers.arxiv_2208_03970.alg2Iter`,
  `Papers.arxiv_2208_03970.alg2Iter_feasible`,
  `Papers.arxiv_2208_03970.alg2Iter_obj_monotone`,
  `Papers.arxiv_2208_03970.alg2Iter_obj_tendsto`, and
  `Papers.arxiv_2208_03970.alg2Iter_eps_termination`: `Algorithm 2` (`Section IV.C`) and its
  monotonicity, convergence, and finite-step $\epsilon$-termination guarantees.

## Source correspondence

- `arXiv:2208.03970v1`, Section III.B–III.C (`Algorithm 1`, `main.tex`, lines 260–279):
  `bestPhaseCandidate`, `alg1Step`, `alg1Iter`, `alg1Iter_feasible`, `alg1Iter_obj_monotone`,
  `alg1Iter_obj_tendsto`, `alg1Iter_eps_termination`.
- `arXiv:2208.03970v1`, Section IV.B–IV.C (`Algorithm 2`, `main.tex`, lines 343–358):
  `alg2Step`, `alg2Iter`, `alg2Iter_feasible`, `alg2Iter_obj_monotone`, `alg2Iter_obj_tendsto`,
  `alg2Iter_eps_termination`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_03970

open scoped ComplexConjugate ComplexOrder Matrix

/-! ### Iterate Design State and Monotone Gaussian Randomization Phase Selection -/

/-- Joint BS beamforming, sensing covariance, and IRS phase-angle iterate
$(\{\boldsymbol{w}_k\}_{k=1}^K, \boldsymbol{R}_0, \boldsymbol{\varphi})$ maintained by the
alternating-optimization algorithms. -/
@[ext]
structure AoDesign (M N K : ℕ) where
  /-- BS transmit beamforming vectors $\{\boldsymbol{w}_k\}_{k=1}^K$. -/
  beamformer : Fin K → Fin M → ℂ
  /-- BS dedicated sensing covariance matrix $\boldsymbol{R}_0 \in \mathbb{C}^{M \times M}$. -/
  sensingCov : Matrix (Fin M) (Fin M) ℂ
  /-- IRS passive phase-shift angles $\{\phi_n\}_{n=1}^N$. -/
  phase : Fin N → ℝ

/-- Minimum target sensing beampattern gain achieved by an `AoDesign` iterate. -/
@[expose] noncomputable def AoDesign.obj {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (d : AoDesign M N K) : ℝ :=
  minBeampatternGain hL ch (phaseMatrix d.phase) d.sensingCov d.beamformer

lemma AoDesign.obj_def {M N K Q L : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (d : AoDesign M N K) :
    d.obj hL ch = minBeampatternGain hL ch (phaseMatrix d.phase) d.sensingCov d.beamformer := rfl

private noncomputable def phaseCandidateFromTrial {N I : ℕ} (φ₀ : Fin N → ℝ)
    (trials : Fin I → Fin (N + 1) → ℂ) (idx : Option (Fin I)) : Fin N → ℝ :=
  match idx with
  | none => φ₀
  | some t => gaussianProjectPhase (trials t)

private noncomputable def phaseCandidateSet {N I : ℕ} (feasPred : (Fin N → ℝ) → Prop)
    (trials : Fin I → Fin (N + 1) → ℂ) : Finset (Option (Fin I)) :=
  insert none ((@Finset.filter _ (fun t : Fin I ↦ feasPred (gaussianProjectPhase (trials t)))
    (Classical.decPred _) Finset.univ).image some)

private noncomputable def selectBestPhaseIdx {M N K Q L I : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (feasPred : (Fin N → ℝ) → Prop)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (φ₀ : Fin N → ℝ) (trials : Fin I → Fin (N + 1) → ℂ) : Option (Fin I) :=
  let candSet := phaseCandidateSet feasPred trials
  have hne : candSet.Nonempty := ⟨none, Finset.mem_insert_self none _⟩
  Classical.choose (Finset.exists_max_image candSet
    (fun idx ↦ minBeampatternGain hL ch
      (phaseMatrix (phaseCandidateFromTrial φ₀ trials idx)) R0 w) hne)

/-- Best feasible IRS phase vector selected from a baseline feasible phase vector `φ₀` and `I`
Gaussian randomization trials projected via `gaussianProjectPhase`, maximizing the minimum target
beampattern gain over all feasible candidates. -/
noncomputable def bestPhaseCandidate {M N K Q L I : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (feasPred : (Fin N → ℝ) → Prop)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (φ₀ : Fin N → ℝ) (trials : Fin I → Fin (N + 1) → ℂ) : Fin N → ℝ :=
  phaseCandidateFromTrial φ₀ trials (selectBestPhaseIdx hL ch feasPred w R0 φ₀ trials)

private lemma selectBestPhaseIdx_spec {M N K Q L I : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (feasPred : (Fin N → ℝ) → Prop)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (φ₀ : Fin N → ℝ) (trials : Fin I → Fin (N + 1) → ℂ) :
    let idx := selectBestPhaseIdx hL ch feasPred w R0 φ₀ trials
    (idx = none ∨ ∃ t : Fin I, idx = some t ∧ feasPred (gaussianProjectPhase (trials t))) ∧
    minBeampatternGain hL ch (phaseMatrix φ₀) R0 w ≤
      minBeampatternGain hL ch
        (phaseMatrix (phaseCandidateFromTrial φ₀ trials idx)) R0 w := by
  let candSet := phaseCandidateSet feasPred trials
  have hne : candSet.Nonempty := ⟨none, Finset.mem_insert_self none _⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image candSet
    (fun idx ↦ minBeampatternGain hL ch
      (phaseMatrix (phaseCandidateFromTrial φ₀ trials idx)) R0 w) hne)
  refine ⟨?_, hspec.2 none (Finset.mem_insert_self none _)⟩
  have hmem : selectBestPhaseIdx hL ch feasPred w R0 φ₀ trials ∈ candSet := hspec.1
  simp only [candSet, phaseCandidateSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with hnone | ⟨t, ht, hsome⟩
  · exact Or.inl hnone
  · exact Or.inr ⟨t, hsome.symm, ht⟩

/-- `bestPhaseCandidate` preserves feasibility whenever the baseline phase vector `φ₀` is
feasible. -/
theorem bestPhaseCandidate_feasible {M N K Q L I : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (feasPred : (Fin N → ℝ) → Prop)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    {φ₀ : Fin N → ℝ} (hφ₀ : feasPred φ₀) (trials : Fin I → Fin (N + 1) → ℂ) :
    feasPred (bestPhaseCandidate hL ch feasPred w R0 φ₀ trials) := by
  have h := (selectBestPhaseIdx_spec hL ch feasPred w R0 φ₀ trials).1
  dsimp only [bestPhaseCandidate, phaseCandidateFromTrial]
  rcases h with hnone | ⟨t, hsome, ht⟩
  · rw [hnone]; exact hφ₀
  · rw [hsome]; exact ht

/-- `bestPhaseCandidate` never decreases the minimum target beampattern gain relative to the
baseline phase vector `φ₀`. -/
theorem le_bestPhaseCandidate_obj {M N K Q L I : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (feasPred : (Fin N → ℝ) → Prop)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    (φ₀ : Fin N → ℝ) (trials : Fin I → Fin (N + 1) → ℂ) :
    minBeampatternGain hL ch (phaseMatrix φ₀) R0 w ≤
      minBeampatternGain hL ch
        (phaseMatrix (bestPhaseCandidate hL ch feasPred w R0 φ₀ trials)) R0 w :=
  (selectBestPhaseIdx_spec hL ch feasPred w R0 φ₀ trials).2

/-- Every angle of `bestPhaseCandidate` lies in `(0, 2π]` whenever every angle of `φ₀` lies in
`(0, 2π]`. -/
theorem bestPhaseCandidate_mem_Ioc {M N K Q L I : ℕ} (hL : 0 < L)
    (ch : IrsIsacChannel M N K Q L) (feasPred : (Fin N → ℝ) → Prop)
    (w : Fin K → Fin M → ℂ) (R0 : Matrix (Fin M) (Fin M) ℂ)
    {φ₀ : Fin N → ℝ} (hφ₀ : ∀ n : Fin N, φ₀ n ∈ Set.Ioc 0 (2 * Real.pi))
    (trials : Fin I → Fin (N + 1) → ℂ) (n : Fin N) :
    bestPhaseCandidate hL ch feasPred w R0 φ₀ trials n ∈ Set.Ioc 0 (2 * Real.pi) := by
  have h := (selectBestPhaseIdx_spec hL ch feasPred w R0 φ₀ trials).1
  dsimp only [bestPhaseCandidate, phaseCandidateFromTrial]
  rcases h with hnone | ⟨t, hsome, _⟩
  · rw [hnone]; exact hφ₀ n
  · rw [hsome]; exact gaussianProjectPhase_mem_Ioc (trials t) n

/-! ### Algorithm 1: Alternating Optimization for Type-I CUs (`Section III.C`) -/

private noncomputable def chooseOptimalTypeIBeamformer {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (d : AoDesign M N K) (hfeas : FeasibleTypeI ch d.beamformer d.sensingCov d.phase) :
    (Fin K → Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ :=
  let hex := exists_optimal_feasibleTypeIFixedPhase hL hnoise hgamma
    ⟨d.beamformer, d.sensingCov, hfeas⟩
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

private lemma chooseOptimalTypeIBeamformer_spec {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (d : AoDesign M N K) (hfeas : FeasibleTypeI ch d.beamformer d.sensingCov d.phase) :
    let p := chooseOptimalTypeIBeamformer hL hnoise hgamma d hfeas
    FeasibleTypeI ch p.1 p.2 d.phase ∧
    ∀ w' R0', FeasibleTypeI ch w' R0' d.phase →
      minBeampatternGain hL ch (phaseMatrix d.phase) R0' w' ≤
        minBeampatternGain hL ch (phaseMatrix d.phase) p.2 p.1 := by
  dsimp only [chooseOptimalTypeIBeamformer]
  exact Classical.choose_spec (Classical.choose_spec
    (exists_optimal_feasibleTypeIFixedPhase hL hnoise hgamma ⟨d.beamformer, d.sensingCov, hfeas⟩))

/-- One alternating-optimization iteration of `Algorithm 1` (`Section III.C`):
1. Given current phase vector $\boldsymbol{\varphi}^{(i)}$, solve `(P1.1)` via SDR and rank-one
   reconstruction (`Lemma 1`) to obtain optimal BS beamformers and sensing covariance
   $(\boldsymbol{w}^{(i+1)}, \boldsymbol{R}_0^{(i+1)})$;
2. Given $(\boldsymbol{w}^{(i+1)}, \boldsymbol{R}_0^{(i+1)})$, project Gaussian randomization
   vectors from `(P1.3)` onto $(0, 2\pi]^N$ and select the best feasible phase vector
   $\boldsymbol{\varphi}^{(i+1)}$. -/
noncomputable def alg1Step {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : Fin I → Fin (N + 1) → ℂ) (d : AoDesign M N K) : AoDesign M N K := by
  classical
  by_cases hfeas : FeasibleTypeI ch d.beamformer d.sensingCov d.phase
  · let p := chooseOptimalTypeIBeamformer hL hnoise hgamma d hfeas
    let φNext := bestPhaseCandidate hL ch (fun φ ↦ FeasibleTypeI ch p.1 p.2 φ)
      p.1 p.2 d.phase trials
    exact ⟨p.1, p.2, φNext⟩
  · exact d

/-- Sequence of iterates produced by `Algorithm 1` starting from initial design `d₀` and Gaussian
randomization trial schedule `trials : ℕ → Fin I → Fin (N + 1) → ℂ`. -/
noncomputable def alg1Iter {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) (d₀ : AoDesign M N K) : ℕ → AoDesign M N K
  | 0 => d₀
  | t + 1 => alg1Step hL hnoise hgamma (trials t) (alg1Iter hL hnoise hgamma trials d₀ t)

/-- Every iterate generated by `Algorithm 1` is feasible for problem `(P1)` whenever the initial
design `d₀` is feasible. -/
theorem alg1Iter_feasible {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) {d₀ : AoDesign M N K}
    (hfeas₀ : FeasibleTypeI ch d₀.beamformer d₀.sensingCov d₀.phase) :
    ∀ t : ℕ, FeasibleTypeI ch (alg1Iter hL hnoise hgamma trials d₀ t).beamformer
      (alg1Iter hL hnoise hgamma trials d₀ t).sensingCov
      (alg1Iter hL hnoise hgamma trials d₀ t).phase
  | 0 => hfeas₀
  | t + 1 => by
    have ht := alg1Iter_feasible hL hnoise hgamma trials hfeas₀ t
    dsimp only [alg1Iter, alg1Step]
    split_ifs
    have hp := (chooseOptimalTypeIBeamformer_spec hL hnoise hgamma
      (alg1Iter hL hnoise hgamma trials d₀ t) ht).1
    exact bestPhaseCandidate_feasible hL ch _ _ _ hp (trials t)

/-- If the initial IRS phase angles lie in `(0, 2π]`, then every iterate of `Algorithm 1` has phase
angles in `(0, 2π]`. -/
theorem alg1Iter_phase_mem_Ioc {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) {d₀ : AoDesign M N K}
    (hfeas₀ : FeasibleTypeI ch d₀.beamformer d₀.sensingCov d₀.phase)
    (hφ₀ : ∀ n : Fin N, d₀.phase n ∈ Set.Ioc 0 (2 * Real.pi)) :
    ∀ (t : ℕ) (n : Fin N),
      (alg1Iter hL hnoise hgamma trials d₀ t).phase n ∈ Set.Ioc 0 (2 * Real.pi)
  | 0, n => hφ₀ n
  | t + 1, n => by
    have ht := alg1Iter_feasible hL hnoise hgamma trials hfeas₀ t
    have hφt := alg1Iter_phase_mem_Ioc hL hnoise hgamma trials hfeas₀ hφ₀ t
    dsimp only [alg1Iter, alg1Step]
    split_ifs
    exact bestPhaseCandidate_mem_Ioc hL ch _ _ _ hφt (trials t) n

/-- Single-step objective improvement for `Algorithm 1`:
`d.obj hL ch ≤ (alg1Step hL hnoise hgamma trials d).obj hL ch`. -/
theorem alg1Step_obj_ge {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : Fin I → Fin (N + 1) → ℂ) (d : AoDesign M N K) :
    d.obj hL ch ≤ (alg1Step hL hnoise hgamma trials d).obj hL ch := by
  dsimp only [alg1Step]
  split_ifs with hfeas
  · have hspec := chooseOptimalTypeIBeamformer_spec hL hnoise hgamma d hfeas
    set p := chooseOptimalTypeIBeamformer hL hnoise hgamma d hfeas
    have h1 : d.obj hL ch ≤ minBeampatternGain hL ch (phaseMatrix d.phase) p.2 p.1 :=
      hspec.2 d.beamformer d.sensingCov hfeas
    have h2 : minBeampatternGain hL ch (phaseMatrix d.phase) p.2 p.1 ≤
        (AoDesign.mk p.1 p.2
          (bestPhaseCandidate hL ch (fun φ ↦ FeasibleTypeI ch p.1 p.2 φ)
            p.1 p.2 d.phase trials)).obj hL ch :=
      le_bestPhaseCandidate_obj hL ch (fun φ ↦ FeasibleTypeI ch p.1 p.2 φ)
        p.1 p.2 d.phase trials
    exact h1.trans h2
  · exact le_rfl

/-- The minimum target beampattern gain sequence generated by `Algorithm 1` is monotonically
non-decreasing over iterations. -/
theorem alg1Iter_obj_monotone {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) (d₀ : AoDesign M N K) :
    Monotone (fun t : ℕ ↦ (alg1Iter hL hnoise hgamma trials d₀ t).obj hL ch) :=
  monotone_nat_of_le_succ fun t ↦ alg1Step_obj_ge hL hnoise hgamma (trials t) _

/-- Every iterate of `Algorithm 1` has minimum target beampattern gain bounded above by the
global Type-I optimum `optValTypeI hL ch`. -/
theorem alg1Iter_obj_le_optValTypeI {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) {d₀ : AoDesign M N K}
    (hfeas₀ : FeasibleTypeI ch d₀.beamformer d₀.sensingCov d₀.phase) (t : ℕ) :
    (alg1Iter hL hnoise hgamma trials d₀ t).obj hL ch ≤ optValTypeI hL ch := by
  have ht := alg1Iter_feasible hL hnoise hgamma trials hfeas₀ t
  have hP0 : 0 ≤ ch.maxPower := (transmitPower_nonneg ht.1 _).trans ht.2.1
  set dt := alg1Iter hL hnoise hgamma trials d₀ t
  exact le_csSup (bddAbove_objTypeI hL ch hP0) ⟨dt.beamformer, dt.sensingCov, dt.phase, ht, rfl⟩

/-- Convergence of `Algorithm 1`: the minimum target beampattern gain sequence converges to its
finite supremum `⨆ t, (alg1Iter ... t).obj hL ch ≤ optValTypeI hL ch`. -/
theorem alg1Iter_obj_tendsto {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) {d₀ : AoDesign M N K}
    (hfeas₀ : FeasibleTypeI ch d₀.beamformer d₀.sensingCov d₀.phase) :
    Filter.Tendsto (fun t : ℕ ↦ (alg1Iter hL hnoise hgamma trials d₀ t).obj hL ch)
      Filter.atTop (nhds (⨆ t : ℕ, (alg1Iter hL hnoise hgamma trials d₀ t).obj hL ch)) := by
  refine tendsto_atTop_ciSup (alg1Iter_obj_monotone hL hnoise hgamma trials d₀) ?_
  exact ⟨optValTypeI hL ch, by
    rintro _ ⟨t, rfl⟩
    exact alg1Iter_obj_le_optValTypeI hL hnoise hgamma trials hfeas₀ t⟩

/-- Finite-step $\epsilon$-termination of `Algorithm 1`: for every tolerance $\epsilon > 0$, there
exists an iteration index $t \in \mathbb{N}$ where the objective improvement is strictly less than
$\epsilon$. -/
theorem alg1Iter_eps_termination {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) {d₀ : AoDesign M N K}
    (hfeas₀ : FeasibleTypeI ch d₀.beamformer d₀.sensingCov d₀.phase)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ,
      (alg1Iter hL hnoise hgamma trials d₀ (t + 1)).obj hL ch -
        (alg1Iter hL hnoise hgamma trials d₀ t).obj hL ch < ε := by
  let f : ℕ → ℝ := fun t ↦ (alg1Iter hL hnoise hgamma trials d₀ t).obj hL ch
  by_contra! hall
  have hgrow : ∀ t : ℕ, f 0 + (t : ℝ) * ε ≤ f t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := hall t
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((optValTypeI hL ch - f 0) / ε)
  have hmul : optValTypeI hL ch - f 0 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hle := alg1Iter_obj_le_optValTypeI hL hnoise hgamma trials hfeas₀ n
  linarith [hgrow n]

/-! ### Algorithm 2: Alternating Optimization for Type-II CUs (`Section IV.C`) -/

private noncomputable def chooseOptimalTypeIIBeamformer {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (d : AoDesign M N K) (hfeas : FeasibleTypeII ch d.beamformer d.sensingCov d.phase) :
    (Fin K → Fin M → ℂ) × Matrix (Fin M) (Fin M) ℂ :=
  let hex := exists_optimal_feasibleTypeIIFixedPhase hL hnoise hgamma
    ⟨d.beamformer, d.sensingCov, hfeas⟩
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

private lemma chooseOptimalTypeIIBeamformer_spec {M N K Q L : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (d : AoDesign M N K) (hfeas : FeasibleTypeII ch d.beamformer d.sensingCov d.phase) :
    let p := chooseOptimalTypeIIBeamformer hL hnoise hgamma d hfeas
    FeasibleTypeII ch p.1 p.2 d.phase ∧
    ∀ w' R0', FeasibleTypeII ch w' R0' d.phase →
      minBeampatternGain hL ch (phaseMatrix d.phase) R0' w' ≤
        minBeampatternGain hL ch (phaseMatrix d.phase) p.2 p.1 := by
  dsimp only [chooseOptimalTypeIIBeamformer]
  exact Classical.choose_spec (Classical.choose_spec
    (exists_optimal_feasibleTypeIIFixedPhase hL hnoise hgamma ⟨d.beamformer, d.sensingCov, hfeas⟩))

/-- One alternating-optimization iteration of `Algorithm 2` (`Section IV.C`):
1. Given current phase vector $\boldsymbol{\varphi}^{(t)}$, solve `(P2.1)` via SDR and rank-one
   reconstruction (`Section IV.A`) to obtain optimal BS beamformers and sensing covariance
   $(\boldsymbol{w}^{(t+1)}, \boldsymbol{R}_0^{(t+1)})$;
2. Given $(\boldsymbol{w}^{(t+1)}, \boldsymbol{R}_0^{(t+1)})$, project Gaussian randomization
   vectors from `(P2.2)` onto $(0, 2\pi]^N$ and select the best feasible phase vector
   $\boldsymbol{\varphi}^{(t+1)}$. -/
noncomputable def alg2Step {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : Fin I → Fin (N + 1) → ℂ) (d : AoDesign M N K) : AoDesign M N K := by
  classical
  by_cases hfeas : FeasibleTypeII ch d.beamformer d.sensingCov d.phase
  · let p := chooseOptimalTypeIIBeamformer hL hnoise hgamma d hfeas
    let φNext := bestPhaseCandidate hL ch (fun φ ↦ FeasibleTypeII ch p.1 p.2 φ)
      p.1 p.2 d.phase trials
    exact ⟨p.1, p.2, φNext⟩
  · exact d

/-- Sequence of iterates produced by `Algorithm 2` starting from initial design `d₀` and Gaussian
randomization trial schedule `trials : ℕ → Fin I → Fin (N + 1) → ℂ`. -/
noncomputable def alg2Iter {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) (d₀ : AoDesign M N K) : ℕ → AoDesign M N K
  | 0 => d₀
  | t + 1 => alg2Step hL hnoise hgamma (trials t) (alg2Iter hL hnoise hgamma trials d₀ t)

/-- Every iterate generated by `Algorithm 2` is feasible for problem `(P2)` whenever the initial
design `d₀` is feasible. -/
theorem alg2Iter_feasible {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) {d₀ : AoDesign M N K}
    (hfeas₀ : FeasibleTypeII ch d₀.beamformer d₀.sensingCov d₀.phase) :
    ∀ t : ℕ, FeasibleTypeII ch (alg2Iter hL hnoise hgamma trials d₀ t).beamformer
      (alg2Iter hL hnoise hgamma trials d₀ t).sensingCov
      (alg2Iter hL hnoise hgamma trials d₀ t).phase
  | 0 => hfeas₀
  | t + 1 => by
    have ht := alg2Iter_feasible hL hnoise hgamma trials hfeas₀ t
    dsimp only [alg2Iter, alg2Step]
    split_ifs
    have hp := (chooseOptimalTypeIIBeamformer_spec hL hnoise hgamma
      (alg2Iter hL hnoise hgamma trials d₀ t) ht).1
    exact bestPhaseCandidate_feasible hL ch _ _ _ hp (trials t)

/-- If the initial IRS phase angles lie in `(0, 2π]`, then every iterate of `Algorithm 2` has phase
angles in `(0, 2π]`. -/
theorem alg2Iter_phase_mem_Ioc {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) {d₀ : AoDesign M N K}
    (hfeas₀ : FeasibleTypeII ch d₀.beamformer d₀.sensingCov d₀.phase)
    (hφ₀ : ∀ n : Fin N, d₀.phase n ∈ Set.Ioc 0 (2 * Real.pi)) :
    ∀ (t : ℕ) (n : Fin N),
      (alg2Iter hL hnoise hgamma trials d₀ t).phase n ∈ Set.Ioc 0 (2 * Real.pi)
  | 0, n => hφ₀ n
  | t + 1, n => by
    have ht := alg2Iter_feasible hL hnoise hgamma trials hfeas₀ t
    have hφt := alg2Iter_phase_mem_Ioc hL hnoise hgamma trials hfeas₀ hφ₀ t
    dsimp only [alg2Iter, alg2Step]
    split_ifs
    exact bestPhaseCandidate_mem_Ioc hL ch _ _ _ hφt (trials t) n

/-- Single-step objective improvement for `Algorithm 2`:
`d.obj hL ch ≤ (alg2Step hL hnoise hgamma trials d).obj hL ch`. -/
theorem alg2Step_obj_ge {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : Fin I → Fin (N + 1) → ℂ) (d : AoDesign M N K) :
    d.obj hL ch ≤ (alg2Step hL hnoise hgamma trials d).obj hL ch := by
  dsimp only [alg2Step]
  split_ifs with hfeas
  · have hspec := chooseOptimalTypeIIBeamformer_spec hL hnoise hgamma d hfeas
    set p := chooseOptimalTypeIIBeamformer hL hnoise hgamma d hfeas
    have h1 : d.obj hL ch ≤ minBeampatternGain hL ch (phaseMatrix d.phase) p.2 p.1 :=
      hspec.2 d.beamformer d.sensingCov hfeas
    have h2 : minBeampatternGain hL ch (phaseMatrix d.phase) p.2 p.1 ≤
        (AoDesign.mk p.1 p.2
          (bestPhaseCandidate hL ch (fun φ ↦ FeasibleTypeII ch p.1 p.2 φ)
            p.1 p.2 d.phase trials)).obj hL ch :=
      le_bestPhaseCandidate_obj hL ch (fun φ ↦ FeasibleTypeII ch p.1 p.2 φ)
        p.1 p.2 d.phase trials
    exact h1.trans h2
  · exact le_rfl

/-- The minimum target beampattern gain sequence generated by `Algorithm 2` is monotonically
non-decreasing over iterations. -/
theorem alg2Iter_obj_monotone {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) (d₀ : AoDesign M N K) :
    Monotone (fun t : ℕ ↦ (alg2Iter hL hnoise hgamma trials d₀ t).obj hL ch) :=
  monotone_nat_of_le_succ fun t ↦ alg2Step_obj_ge hL hnoise hgamma (trials t) _

/-- Every iterate of `Algorithm 2` has minimum target beampattern gain bounded above by the
global Type-II optimum `optValTypeII hL ch`. -/
theorem alg2Iter_obj_le_optValTypeII {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) {d₀ : AoDesign M N K}
    (hfeas₀ : FeasibleTypeII ch d₀.beamformer d₀.sensingCov d₀.phase) (t : ℕ) :
    (alg2Iter hL hnoise hgamma trials d₀ t).obj hL ch ≤ optValTypeII hL ch := by
  have ht := alg2Iter_feasible hL hnoise hgamma trials hfeas₀ t
  have hP0 : 0 ≤ ch.maxPower := (transmitPower_nonneg ht.1 _).trans ht.2.1
  set dt := alg2Iter hL hnoise hgamma trials d₀ t
  exact le_csSup (bddAbove_objTypeII hL ch hP0 hnoise)
    ⟨dt.beamformer, dt.sensingCov, dt.phase, ht, rfl⟩

/-- Convergence of `Algorithm 2`: the minimum target beampattern gain sequence converges to its
finite supremum `⨆ t, (alg2Iter ... t).obj hL ch ≤ optValTypeII hL ch`. -/
theorem alg2Iter_obj_tendsto {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) {d₀ : AoDesign M N K}
    (hfeas₀ : FeasibleTypeII ch d₀.beamformer d₀.sensingCov d₀.phase) :
    Filter.Tendsto (fun t : ℕ ↦ (alg2Iter hL hnoise hgamma trials d₀ t).obj hL ch)
      Filter.atTop (nhds (⨆ t : ℕ, (alg2Iter hL hnoise hgamma trials d₀ t).obj hL ch)) := by
  refine tendsto_atTop_ciSup (alg2Iter_obj_monotone hL hnoise hgamma trials d₀) ?_
  exact ⟨optValTypeII hL ch, by
    rintro _ ⟨t, rfl⟩
    exact alg2Iter_obj_le_optValTypeII hL hnoise hgamma trials hfeas₀ t⟩

/-- Finite-step $\epsilon$-termination of `Algorithm 2`: for every tolerance $\epsilon > 0$, there
exists an iteration index $t \in \mathbb{N}$ where the objective improvement is strictly less than
$\epsilon$. -/
theorem alg2Iter_eps_termination {M N K Q L I : ℕ} (hL : 0 < L)
    {ch : IrsIsacChannel M N K Q L} (hnoise : ∀ k : Fin K, 0 < ch.noiseVar k)
    (hgamma : ∀ k : Fin K, 0 < ch.sinrThresh k)
    (trials : ℕ → Fin I → Fin (N + 1) → ℂ) {d₀ : AoDesign M N K}
    (hfeas₀ : FeasibleTypeII ch d₀.beamformer d₀.sensingCov d₀.phase)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ,
      (alg2Iter hL hnoise hgamma trials d₀ (t + 1)).obj hL ch -
        (alg2Iter hL hnoise hgamma trials d₀ t).obj hL ch < ε := by
  let f : ℕ → ℝ := fun t ↦ (alg2Iter hL hnoise hgamma trials d₀ t).obj hL ch
  by_contra! hall
  have hgrow : ∀ t : ℕ, f 0 + (t : ℝ) * ε ≤ f t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := hall t
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((optValTypeII hL ch - f 0) / ε)
  have hmul : optValTypeII hL ch - f 0 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hle := alg2Iter_obj_le_optValTypeII hL hnoise hgamma trials hfeas₀ n
  linarith [hgrow n]

end Papers.arxiv_2208_03970
