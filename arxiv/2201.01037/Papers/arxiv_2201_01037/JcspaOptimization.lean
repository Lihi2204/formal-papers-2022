module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenwu Zhang, Hancheng Lu, Zhuojia Gu,
   "Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and
   Backhaul", arXiv:2201.01037 (v1), https://arxiv.org/abs/2201.01037. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01037.AptOptimization

/-!
# JCSPA Alternating Optimization, Convergence, and Exact Profile Global Optimality

This module formalizes Sub-problem `P3`, Algorithm 1 (`GCDPA`), Algorithm 2 (`JCSPA`), and the
convergence and optimality analysis of Theorem 1 in Sections IV-C and IV-D of Chenwu Zhang,
Hancheng Lu, and Zhuojia Gu, *Analysis and Optimization of Cache-Enabled mmWave HetNets with
Integrated Access and Backhaul* (`arXiv:2201.01037v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».feasibleCacheFinset`, `Papers.«arxiv-2201.01037».GcdpaSolver`,
  `Papers.«arxiv-2201.01037».exactFinsetMaxStep`, `Papers.«arxiv-2201.01037».exactCacheStep`,
  `Papers.«arxiv-2201.01037».exactGcdpaSolver`: power-feasible cache set, monotone cache-decision
  operators, and deterministic `O(C_max)` exhaustive cache-decision step.
* `Papers.«arxiv-2201.01037».JcspaState`, `Papers.«arxiv-2201.01037».jcspaInit`,
  `Papers.«arxiv-2201.01037».jcspaStep`, `Papers.«arxiv-2201.01037».jcspaRun`: state record and
  alternating-optimization loop for Joint Cache Decision, Spectrum Partition, and Power Allocation.
* `Papers.«arxiv-2201.01037».jcspa_step_monotone`,
  `Papers.«arxiv-2201.01037».reducedHetNetApt_le_sum_density_bound`,
  `Papers.«arxiv-2201.01037».jcspaRun_terminates_le_cmax`,
  `Papers.«arxiv-2201.01037».jcspaRun_coordinateOptimal_of_zero_tol`: per-step monotonicity,
  uniform APT bound, `C_max + 1` finite-step termination, and block-coordinate optimality.
* `Papers.«arxiv-2201.01037».optimalProfileCache`,
  `Papers.«arxiv-2201.01037».optimalJointDecision`,
  `Papers.«arxiv-2201.01037».optimalJointApt`,
  `Papers.«arxiv-2201.01037».exactProfileOpt_isGlobalMax`: exact `O(C_max)` global maximizer of
  Problem `P` over `FeasibleJointDecision`.

## Source correspondence

* Sections IV-C & IV-D (`Alter_APT1211revise.tex:964-1064`, `\label{P3a}`–`\label{P3c}`,
  `\label{alg:algorithm1}`, `\label{alg:algorithm2}`, `\label{BCDconvergence}`,
  `\label{covergenceA}`–`\label{covergence}`): Sub-problem `P3`, Algorithm 1, Algorithm 2, and
  Theorem 1 (`GcdpaSolver`, `exactCacheStep`, `jcspaRun`, `jcspa_step_monotone`,
  `jcspaRun_terminates_le_cmax`, `jcspaRun_coordinateOptimal_of_zero_tol`,
  `exactProfileOpt_isGlobalMax`). Note that block coordinate maximization of `reducedHetNetApt`
  guarantees coordinate-wise optimality at zero tolerance rather than global optimality, while
  `exactProfileOpt_isGlobalMax` obtains the global maximum over `FeasibleJointDecision` in
  `O(C_max)` evaluations; see `AptBaselines.jcspa_zero_init_strict_suboptimal` for a concrete
  `C^(0) = 0` coordinate-wise optimal trap strictly below the global optimum.
-/

public section

namespace Papers.arxiv_2201_01037

open Real Set

private theorem reducedHetNetApt_eq_withHitRatio (F : ℕ)
    (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s η : ℝ) (C : ℕ) :
    reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s
        η C =
      reducedHetNetAptWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m
        P_cov_s P_s_max P_s_fc ω_ca s ρ_s η C := by
  rw [reducedHetNetApt_def, hetNetApt_def, sbsTierApt_def, reducedHetNetAptWithHitRatio_def,
    hetNetAptWithHitRatio_def]

/-! ### Sections IV-C & IV-D: Cache Decision Operators, Alternating Optimization, and Convergence -/

/-- Finite set `{C ∈ {0, ..., C_max} | 0 ≤ fullBudgetTransmitPower ... C}` of power-feasible cache
capacities. -/
noncomputable def feasibleCacheFinset (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun C ↦ 0 ≤ fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C)
    (fun _ ↦ Classical.propDecidable _) (Finset.Iic C_max)

@[simp]
theorem mem_feasibleCacheFinset {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {C_max C : ℕ} :
    C ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max ↔
      C ≤ C_max ∧ 0 ≤ fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C := by
  simp [feasibleCacheFinset]

theorem feasibleCacheFinset_subset_Iic {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {C_max : ℕ} :
    feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max ⊆ Finset.Iic C_max :=
  fun _ hc ↦ Finset.mem_Iic.mpr (mem_feasibleCacheFinset.mp hc).1

theorem zero_mem_feasibleCacheFinset {P_s_max P_s_fc ω_ca s ρ_s : ℝ} (C_max : ℕ)
    (hρ : 0 < ρ_s) (hfc : P_s_fc ≤ P_s_max) :
    0 ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max := by
  rw [mem_feasibleCacheFinset, fullBudgetTransmitPower_def, Nat.cast_zero, mul_zero, sub_zero]
  exact ⟨Nat.zero_le C_max, div_nonneg (sub_nonneg.mpr hfc) hρ.le⟩

/-- Monotone cache-decision operator on a finite feasible set `S ⊆ ℕ` for a fitness family
`fit : ℝ → ℕ → ℝ`. -/
@[ext]
structure GcdpaSolver (S : Finset ℕ) (fit : ℝ → ℕ → ℝ) where
  /-- Updated discrete cache decision `C*` for spectrum ratio `η` starting from seed `C`. -/
  step : ℝ → ℕ → ℕ
  /-- Invariance of the feasible cache set `S`. -/
  step_mem : ∀ η C, C ∈ S → step η C ∈ S
  /-- Nondecreasing fitness guarantee `fit η C ≤ fit η (step η C)` on `S`. -/
  fit_mono : ∀ η C, C ∈ S → fit η C ≤ fit η (step η C)

private noncomputable def foldMaxStep (f : ℕ → ℝ) : ℕ → List ℕ → ℕ
  | best, [] => best
  | best, c :: cs => foldMaxStep f (@ite _ (f best < f c) (Classical.propDecidable _) c best) cs

private theorem foldMaxStep_eq_or_mem (f : ℕ → ℝ) (b : ℕ) (l : List ℕ) :
    foldMaxStep f b l = b ∨ foldMaxStep f b l ∈ l := by
  induction l generalizing b with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    simp only [foldMaxStep]; split_ifs
    · rcases ih c with h | h
      · rw [h]; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem c h)
    · rcases ih b with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem c h)

private theorem le_foldMaxStep_init (f : ℕ → ℝ) (b : ℕ) (l : List ℕ) :
    f b ≤ f (foldMaxStep f b l) := by
  induction l generalizing b with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [foldMaxStep]; split_ifs with h
    · exact h.le.trans (ih c)
    · exact ih b

private theorem le_foldMaxStep_of_mem (f : ℕ → ℝ) (b : ℕ) {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    f x ≤ f (foldMaxStep f b l) := by
  induction l generalizing b with
  | nil => cases hx
  | cons c cs ih =>
    simp only [foldMaxStep]
    rcases List.mem_cons.mp hx with rfl | hmem
    · split_ifs with h
      · exact le_foldMaxStep_init f x cs
      · exact (not_lt.mp h).trans (le_foldMaxStep_init f b cs)
    · exact ih _ hmem

private theorem lt_foldMaxStep_of_ne_init (f : ℕ → ℝ) (b : ℕ) (l : List ℕ)
    (hne : foldMaxStep f b l ≠ b) : f b < f (foldMaxStep f b l) := by
  induction l generalizing b with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    simp only [foldMaxStep] at hne ⊢; split_ifs with h
    · exact h.trans_le (le_foldMaxStep_init f c cs)
    · simp only [h] at hne; exact ih b hne

/-- Deterministic exhaustive maximizer of `f` over `S : Finset ℕ` retaining `C_prev` whenever
`C_prev ∈ S` already attains the maximum of `f` on `S`. -/
noncomputable def exactFinsetMaxStep (S : Finset ℕ) (f : ℕ → ℝ) (C_prev : ℕ) : ℕ :=
  match (List.range (S.sup id + 1)).filter (· ∈ S) with
  | [] => C_prev
  | c₀ :: cs => foldMaxStep f (if C_prev ∈ S then C_prev else c₀) (c₀ :: cs)

private theorem mem_filter_range_sup_iff {S : Finset ℕ} {c : ℕ} :
    c ∈ (List.range (S.sup id + 1)).filter (· ∈ S) ↔ c ∈ S := by
  simp only [List.mem_filter, List.mem_range, decide_eq_true_iff]
  exact ⟨fun h ↦ h.2, fun hc ↦ ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hc), hc⟩⟩

/-- Specification of `exactFinsetMaxStep` on a nonempty finite set `S`. -/
theorem exactFinsetMaxStep_spec {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℝ) (C_prev : ℕ) :
    exactFinsetMaxStep S f C_prev ∈ S ∧
      (∀ c ∈ S, f c ≤ f (exactFinsetMaxStep S f C_prev)) ∧
      (C_prev ∈ S → exactFinsetMaxStep S f C_prev ≠ C_prev →
        f C_prev < f (exactFinsetMaxStep S f C_prev)) := by
  set l := (List.range (S.sup id + 1)).filter (· ∈ S)
  rcases hS with ⟨w, hw⟩
  have hwl : w ∈ l := mem_filter_range_sup_iff.mpr hw
  cases hl : l with
  | nil => rw [hl] at hwl; cases hwl
  | cons c₀ cs =>
    have hc₀l : c₀ ∈ l := by rw [hl]; exact List.mem_cons_self
    have hc₀ : c₀ ∈ S := mem_filter_range_sup_iff.mp hc₀l
    set init := if C_prev ∈ S then C_prev else c₀
    have hinit_mem : init ∈ S := by
      dsimp only [init]; split_ifs with h
      · exact h
      · exact hc₀
    have heq : exactFinsetMaxStep S f C_prev = foldMaxStep f init (c₀ :: cs) := by
      simp [exactFinsetMaxStep, l, hl, init]
    rw [heq]
    refine ⟨?_, fun c hc ↦ ?_, fun hprev hne ↦ ?_⟩
    · rcases foldMaxStep_eq_or_mem f init (c₀ :: cs) with h | h
      · rw [h]; exact hinit_mem
      · have hmeml : foldMaxStep f init (c₀ :: cs) ∈ l := by rw [hl]; exact h
        exact mem_filter_range_sup_iff.mp hmeml
    · have hcl : c ∈ c₀ :: cs := by rw [← hl]; exact mem_filter_range_sup_iff.mpr hc
      exact le_foldMaxStep_of_mem f init hcl
    · have hinit_eq : init = C_prev := by dsimp only [init]; split_ifs; rfl
      rw [hinit_eq] at hne ⊢; exact lt_foldMaxStep_of_ne_init f C_prev (c₀ :: cs) hne

/-- Exact `O(C_max)` exhaustive cache-decision step over `feasibleCacheFinset`, keeping `C_prev`
whenever `C_prev` already attains the maximum of `reducedHetNetApt`. -/
noncomputable def exactCacheStep (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) (η : ℝ) (C_prev : ℕ) : ℕ :=
  exactFinsetMaxStep (feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max)
    (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s η)
    C_prev

theorem exactCacheStep_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) (η : ℝ) (C_prev : ℕ) :
    exactCacheStep F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max η C_prev =
      exactFinsetMaxStep (feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max)
        (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s η) C_prev := by rfl

/-- Canonical `GcdpaSolver` instance induced by `exactCacheStep` on `feasibleCacheFinset`. -/
noncomputable def exactGcdpaSolver (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    GcdpaSolver (feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max)
      (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s) where
  step := exactCacheStep F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C_max
  step_mem η C hC := (exactFinsetMaxStep_spec ⟨C, hC⟩
    (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s η) C).1
  fit_mono η C hC := (exactFinsetMaxStep_spec ⟨C, hC⟩
    (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s η) C).2.1 C hC

@[simp]
theorem exactGcdpaSolver_step (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    (exactGcdpaSolver F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max).step =
      exactCacheStep F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max := by rfl

/-- Iterate record `(t, cache, eta, apt1, apt2)` of the JCSPA alternating optimization procedure. -/
@[ext]
structure JcspaState where
  /-- Iteration counter `t`. -/
  t : ℕ
  /-- Current SBS cache capacity `C^(t)`. -/
  cache : ℕ
  /-- Current spectrum partition ratio `η^(t)`. -/
  eta : ℝ
  /-- Network APT `APT_1^(t)` after the spectrum-partition update `(η^(t), C^(t-1))`. -/
  apt1 : ℝ
  /-- Network APT `APT_2^(t)` after the cache-decision update `(η^(t), C^(t))`. -/
  apt2 : ℝ

/-- Initial JCSPA iterate `(0, C_0, 0, 0, 0)` prior to the repeat-until loop. -/
def jcspaInit (C_0 : ℕ) : JcspaState := { t := 0, cache := C_0, eta := 0, apt1 := 0, apt2 := 0 }

/-- Single JCSPA alternating step updating `η` via `solveSpectrumEta` and `cache` via `solver`. -/
noncomputable def jcspaStep (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) {S : Finset ℕ}
    (solver : GcdpaSolver S (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s)) (st : JcspaState) : JcspaState :=
  let η' := solveSpectrumEta F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s st.cache
  let y1 := reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s η' st.cache
  let c' := solver.step η' st.cache
  let y2 := reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s η' c'
  { t := st.t + 1, cache := c', eta := η', apt1 := y1, apt2 := y2 }

private noncomputable def jcspaLoop (stepFn : JcspaState → JcspaState) (ε : ℝ) :
    ℕ → JcspaState → JcspaState
  | 0, st => st
  | k + 1, st => @ite _ (|st.apt2 - st.apt1| ≤ ε) (Classical.propDecidable _) st
      (jcspaLoop stepFn ε k (stepFn st))

/-- Execution of the JCSPA repeat-until loop up to `iterMax` iterations with tolerance `ε` from
`C_0`, executing at least one alternating step whenever `1 ≤ iterMax`. -/
noncomputable def jcspaRun (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) {S : Finset ℕ}
    (solver : GcdpaSolver S (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s)) (iterMax : ℕ) (ε : ℝ) (C_0 : ℕ) : JcspaState :=
  let stepFn := jcspaStep F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s solver
  match iterMax with
  | 0 => jcspaInit C_0
  | k + 1 => jcspaLoop stepFn ε k (stepFn (jcspaInit C_0))

/-- Fixed-point 1-step termination of `jcspaRun`: if `1 ≤ iterMax`, `0 ≤ ε`, and the first cache
update keeps `C_0` fixed at `η' = solveSpectrumEta ... C_0`, then `jcspaRun` halts at `t = 1` with
`cache = C_0`, `eta = η'`, and `apt1 = apt2 = reducedHetNetApt ... η' C_0`. -/
theorem jcspaRun_eq_one_of_fixed {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {S : Finset ℕ}
    (solver : GcdpaSolver S (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s)) {iterMax : ℕ} {ε : ℝ} {C_0 : ℕ}
    (hiter : 1 ≤ iterMax) (hε : 0 ≤ ε)
    (hfix : solver.step (solveSpectrumEta F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_0) C_0 = C_0) :
    let η' := solveSpectrumEta F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_0
    let out := jcspaRun F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s solver iterMax ε C_0
    out.t = 1 ∧ out.cache = C_0 ∧ out.eta = η' ∧
      out.apt1 = reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η' C_0 ∧
      out.apt2 = reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η' C_0 ∧
      |out.apt2 - out.apt1| = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : iterMax ≠ 0)
  intro η' out
  set stepFn := jcspaStep F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s solver
  let st1 := stepFn (jcspaInit C_0)
  have hst1_t : st1.t = 1 := rfl
  have hst1_eta : st1.eta = η' := rfl
  have hst1_cache : st1.cache = C_0 := hfix
  have hst1_apt1 : st1.apt1 = reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s η' C_0 := rfl
  have hst1_apt2 : st1.apt2 = reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s η' C_0 := by
    change reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s η' st1.cache = _
    rw [hst1_cache]
  have hst1_diff : |st1.apt2 - st1.apt1| = 0 := by rw [hst1_apt2, hst1_apt1, sub_self, abs_zero]
  have hout_eq : out = st1 := by
    cases k with
    | zero => rfl
    | succ k' =>
      change jcspaLoop stepFn ε (k' + 1) st1 = st1
      simp only [jcspaLoop]; split_ifs with h
      · rfl
      · exfalso; exact h (hst1_diff ▸ hε)
  rw [hout_eq]
  exact ⟨hst1_t, hst1_cache, hst1_eta, hst1_apt1, hst1_apt2, hst1_diff⟩

/-- Per-iteration alternating monotonicity across both coordinate updates and their composition. -/
theorem jcspa_step_monotone {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ} {P_cov_s : ℝ → ℝ}
    {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {S : Finset ℕ}
    (solver : GcdpaSolver S (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s)) {st : JcspaState}
    (hF : 0 < F) (hlam_s : 0 ≤ lam_s) (hlam_m : 0 < lam_m) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hbh : 0 < P_cov_bh) (hm : 0 ≤ P_cov_m)
    (hPsC : 0 ≤ P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s st.cache))
    (hC : st.cache ∈ S) (hη : st.eta ∈ Icc (0 : ℝ) 1) :
    let st' := jcspaStep F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s solver st
    let f := reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s
    f st.eta st.cache ≤ f st'.eta st.cache ∧ f st'.eta st.cache ≤ f st'.eta st'.cache ∧
      f st.eta st.cache ≤ f st'.eta st'.cache := by
  intro st' f
  have hph : cacheHitRatio F γ_p st.cache ∈ Icc (0 : ℝ) 1 :=
    ⟨cacheHitRatio_nonneg F γ_p st.cache, cacheHitRatio_le_one hF γ_p st.cache⟩
  have hspec := solveSpectrumEtaWithHitRatio_spec hph hlam_s hlam_m hW hγ0 hbh hm hPsC
  have h1 : f st.eta st.cache ≤ f st'.eta st.cache := by
    have heq : f st'.eta st.cache = optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m
        P_cov_s P_s_max P_s_fc ω_ca s ρ_s st.cache := by
      dsimp only [f, st', jcspaStep]
      rw [reducedHetNetApt_eq_withHitRatio, solveSpectrumEta_def, optimalSpectrumApt_def]
      exact hspec.2.1
    have hle : f st.eta st.cache ≤ optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m
        P_cov_s P_s_max P_s_fc ω_ca s ρ_s st.cache := by
      dsimp only [f]
      rw [reducedHetNetApt_eq_withHitRatio, optimalSpectrumApt_def]
      exact hspec.2.2 st.eta hη
    exact hle.trans_eq heq.symm
  have h2 : f st'.eta st.cache ≤ f st'.eta st'.cache := solver.fit_mono st'.eta st.cache hC
  exact ⟨h1, h2, h1.trans h2⟩

/-- Uniform upper bound `(lam_s + lam_m) * W * log_2(1 + γ_0)` on `reducedHetNetApt` when coverage
probabilities are at most `1`. -/
theorem reducedHetNetApt_le_sum_density_bound {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {P_s_max P_s_fc ω_ca s ρ_s η : ℝ} {C : ℕ}
    (hlam_s : 0 ≤ lam_s) (hlam_m : 0 ≤ lam_m) (hW : 0 ≤ W) (hγ0 : 0 ≤ γ_0) (hm : P_cov_m ≤ 1)
    (hs : P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C) ≤ 1)
    (hη : η ∈ Icc (0 : ℝ) 1) :
    reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s
        η C ≤ (lam_s + lam_m) * W * Real.logb 2 (1 + γ_0) := by
  rw [reducedHetNetApt_eq_min_branches]; refine (min_le_right _ _).trans ?_
  simp only [reducedAccessBranch_def, aptAccessBranch_def, aptCoeffA2_apply, aptCoeffA3_apply]
  have hlog : 0 ≤ Real.logb 2 (1 + γ_0) := Real.logb_nonneg one_lt_two (by linarith)
  have hAs : 0 ≤ lam_s * W * Real.logb 2 (1 + γ_0) := by positivity
  have hAm : 0 ≤ lam_m * W * Real.logb 2 (1 + γ_0) := by positivity
  have hηs : η * P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C) ≤ 1 := by
    nlinarith [hη.1, hη.2]
  have hηm : η * P_cov_m ≤ 1 := by nlinarith [hη.1, hη.2]
  nlinarith

private theorem jcspaLoop_spec (stepFn : JcspaState → JcspaState) (ε : ℝ) (k : ℕ)
    (st : JcspaState) :
    ∃ m ≤ k, jcspaLoop stepFn ε k st = stepFn^[m] st ∧
      (m = k ∨ |((stepFn^[m] st).apt2) - ((stepFn^[m] st).apt1)| ≤ ε) ∧
      ∀ j < m, ¬ (|((stepFn^[j] st).apt2) - ((stepFn^[j] st).apt1)| ≤ ε) := by
  induction k generalizing st with
  | zero => exact ⟨0, le_rfl, rfl, Or.inl rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    simp only [jcspaLoop]; split_ifs with h
    · exact ⟨0, Nat.zero_le _, rfl, Or.inr h, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    · rcases ih (stepFn st) with ⟨m, hmk, heq, hstop, hprev⟩
      refine ⟨m + 1, Nat.succ_le_succ hmk, by rwa [Function.iterate_succ_apply], ?_, ?_⟩
      · rcases hstop with rfl | htol
        · exact Or.inl rfl
        · right; rwa [Function.iterate_succ_apply]
      · intro j hj; rcases j with _ | j
        · exact h
        · rw [Function.iterate_succ_apply]; exact hprev j (Nat.lt_of_succ_lt_succ hj)

private theorem jcspa_iterate_t_and_mem (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) {S : Finset ℕ}
    (solver : GcdpaSolver S (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s)) {C_0 : ℕ} (hC0 : C_0 ∈ S) (n : ℕ) :
    let st := (jcspaStep F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s solver)^[n] (jcspaInit C_0)
    st.t = n ∧ st.cache ∈ S := by
  induction n with
  | zero => exact ⟨rfl, hC0⟩
  | succ n ih =>
    dsimp only at ih ⊢; rw [Function.iterate_succ_apply', jcspaStep]
    exact ⟨congrArg (· + 1) ih.1, solver.step_mem _ _ ih.2⟩

/-- Finite-step termination of `jcspaRun`: terminates in at most `iterMax` steps unconditionally,
and for `0 ≤ ε` on `S ⊆ Finset.Iic C_max`, terminates in at most `C_max + 1` steps for arbitrarily
large `iterMax` (guaranteeing `|out.apt2 - out.apt1| ≤ ε` whenever `C_max + 1 ≤ iterMax`). -/
theorem jcspaRun_terminates_le_cmax {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {S : Finset ℕ} {C_max : ℕ}
    (solver : GcdpaSolver S (reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s)) {iterMax : ℕ} {ε : ℝ} {C_0 : ℕ}
    (hF : 0 < F) (hlam_s : 0 ≤ lam_s) (hlam_m : 0 < lam_m) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hbh : 0 < P_cov_bh) (hm : 0 ≤ P_cov_m)
    (hPsS : ∀ c ∈ S, 0 ≤ P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s c))
    (hS : S ⊆ Finset.Iic C_max) (hC0 : C_0 ∈ S) (hε : 0 ≤ ε) :
    let out := jcspaRun F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s solver iterMax ε C_0
    out.t ≤ iterMax ∧ out.t ≤ C_max + 1 ∧ out.cache ∈ S ∧
      (C_max + 1 ≤ iterMax → |out.apt2 - out.apt1| ≤ ε) := by
  intro out
  let stepFn := jcspaStep F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s solver
  cases iterMax with
  | zero => exact ⟨le_rfl, Nat.zero_le _, hC0, fun h ↦ absurd h (by omega)⟩
  | succ k =>
    rcases jcspaLoop_spec stepFn ε k (stepFn (jcspaInit C_0)) with ⟨m, hmk, heq, hstop, hprev⟩
    have hout_eq : out = stepFn^[m + 1] (jcspaInit C_0) := by
      simpa [out, jcspaRun, stepFn, Function.iterate_succ_apply] using heq
    have hit := jcspa_iterate_t_and_mem F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s solver hC0
    have ht : out.t = m + 1 := hout_eq ▸ (hit (m + 1)).1
    have hcache : out.cache ∈ S := hout_eq ▸ (hit (m + 1)).2
    let v := optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s
    let cSeq := fun j : ℕ ↦ (stepFn^[j] (jcspaInit C_0)).cache
    have hcSeq_mem : ∀ j, cSeq j ∈ S := fun j ↦ (hit j).2
    have hv_step : ∀ j, ¬ (|(stepFn^[j + 1] (jcspaInit C_0)).apt2 -
        (stepFn^[j + 1] (jcspaInit C_0)).apt1| ≤ ε) → v (cSeq j) < v (cSeq (j + 1)) := by
      intro j hnot
      have hst_eq : stepFn^[j + 1] (jcspaInit C_0) = stepFn (stepFn^[j] (jcspaInit C_0)) :=
        Function.iterate_succ_apply' stepFn j (jcspaInit C_0)
      have hph_j : cacheHitRatio F γ_p (cSeq j) ∈ Icc (0 : ℝ) 1 :=
        ⟨cacheHitRatio_nonneg F γ_p (cSeq j), cacheHitRatio_le_one hF γ_p (cSeq j)⟩
      have hph_j1 : cacheHitRatio F γ_p (cSeq (j + 1)) ∈ Icc (0 : ℝ) 1 :=
        ⟨cacheHitRatio_nonneg F γ_p (cSeq (j + 1)), cacheHitRatio_le_one hF γ_p (cSeq (j + 1))⟩
      have hspec_j := solveSpectrumEtaWithHitRatio_spec hph_j hlam_s hlam_m hW hγ0 hbh hm
        (hPsS _ (hcSeq_mem j))
      have hspec_j1 := solveSpectrumEtaWithHitRatio_spec hph_j1 hlam_s hlam_m hW hγ0 hbh hm
        (hPsS _ (hcSeq_mem (j + 1)))
      have hapt1_le_apt2 :
          (stepFn^[j + 1] (jcspaInit C_0)).apt1 ≤ (stepFn^[j + 1] (jcspaInit C_0)).apt2 := by
        rw [hst_eq]; exact solver.fit_mono _ _ (hcSeq_mem j)
      have hgt : ε < |(stepFn^[j + 1] (jcspaInit C_0)).apt2 -
          (stepFn^[j + 1] (jcspaInit C_0)).apt1| := not_le.mp hnot
      rw [abs_of_nonneg (sub_nonneg.mpr hapt1_le_apt2)] at hgt
      have hapt1_eq : (stepFn^[j + 1] (jcspaInit C_0)).apt1 = v (cSeq j) := by
        rw [hst_eq]; dsimp only [stepFn, jcspaStep, v, cSeq]
        rw [reducedHetNetApt_eq_withHitRatio, solveSpectrumEta_def, optimalSpectrumApt_def]
        exact hspec_j.2.1
      have hapt2_le : (stepFn^[j + 1] (jcspaInit C_0)).apt2 ≤ v (cSeq (j + 1)) := by
        have hη_mem : (stepFn (stepFn^[j] (jcspaInit C_0))).eta ∈ Icc (0 : ℝ) 1 := by
          dsimp only [stepFn, jcspaStep, cSeq]
          rw [solveSpectrumEta_def]
          exact hspec_j.1
        have hle : reducedHetNetAptWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0
            P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s
            (stepFn (stepFn^[j] (jcspaInit C_0))).eta (cSeq (j + 1)) ≤
          v (cSeq (j + 1)) := by
          dsimp only [v]; rw [optimalSpectrumApt_def]; exact hspec_j1.2.2 _ hη_mem
        have hapt2_eq : (stepFn^[j + 1] (jcspaInit C_0)).apt2 =
            reducedHetNetAptWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0
              P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s
              (stepFn (stepFn^[j] (jcspaInit C_0))).eta (cSeq (j + 1)) := by
          dsimp only [cSeq]; rw [hst_eq, ← reducedHetNetApt_eq_withHitRatio]; rfl
        exact hapt2_eq ▸ hle
      linarith
    have hv_chain : ∀ n, (∀ j < n, v (cSeq j) < v (cSeq (j + 1))) → n ≤ C_max := by
      intro n hinc
      have hstrict : ∀ a b, a < b → b ≤ n → v (cSeq a) < v (cSeq b) := by
        intro a b hab hbn
        induction b with
        | zero => omega
        | succ b ih =>
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
          · exact hinc a (Nat.lt_of_succ_le hbn)
          · exact (ih hlt (Nat.le_of_succ_le hbn)).trans (hinc b (Nat.lt_of_succ_le hbn))
      let fInj : Fin (n + 1) → {x : ℕ // x ∈ Finset.Iic C_max} :=
        fun i ↦ ⟨cSeq i.1, hS (hcSeq_mem i.1)⟩
      have hinj : Function.Injective fInj := by
        intro i₁ i₂ heq_f
        have hc_eq : cSeq i₁.1 = cSeq i₂.1 := Subtype.ext_iff.mp heq_f
        rcases lt_trichotomy i₁.1 i₂.1 with hlt | hEq | hgt
        · exact False.elim ((ne_of_lt (hstrict i₁.1 i₂.1 hlt (Nat.le_of_lt_succ i₂.2)))
            (congrArg v hc_eq))
        · exact Fin.ext hEq
        · exact False.elim ((ne_of_lt (hstrict i₂.1 i₁.1 hgt (Nat.le_of_lt_succ i₁.2)))
            (congrArg v hc_eq.symm))
      have hcard := Fintype.card_le_of_injective fInj hinj
      simp only [Fintype.card_fin, Fintype.card_coe, Nat.card_Iic] at hcard; omega
    have hm_le : m ≤ C_max := hv_chain m (fun j hj ↦ hv_step j
      (by simpa [Function.iterate_succ_apply] using hprev j hj))
    refine ⟨by omega, by omega, hcache, fun hbig ↦ ?_⟩
    rcases hstop with rfl | htol
    · by_contra hnot_tol
      have hm1_le : m + 1 ≤ C_max := hv_chain (m + 1) (fun j hj ↦ hv_step j (by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
        · simpa [hout_eq] using hnot_tol
        · simpa [Function.iterate_succ_apply] using hprev j hlt))
      omega
    · simpa [hout_eq, Function.iterate_succ_apply] using htol

/-- Block-coordinate (Nash) optimality of `jcspaRun` with `exactGcdpaSolver` at tolerance `ε = 0`:
whenever `1 ≤ iterMax` and `|out.apt2 - out.apt1| ≤ 0`, `(out.cache, out.eta)` simultaneously
maximizes `η ↦ reducedHetNetApt η out.cache` on `[0, 1]` and `C ↦ reducedHetNetApt out.eta C` on
`feasibleCacheFinset`. -/
theorem jcspaRun_coordinateOptimal_of_zero_tol {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {C_max iterMax C_0 : ℕ}
    (hF : 0 < F) (hlam_s : 0 ≤ lam_s) (hlam_m : 0 < lam_m) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hbh : 0 < P_cov_bh) (hm : 0 ≤ P_cov_m)
    (hPsS : ∀ c ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max,
      0 ≤ P_cov_s (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s c))
    (hC0 : C_0 ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max) (hiter : 1 ≤ iterMax) :
    let out := jcspaRun F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s
      (exactGcdpaSolver F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max) iterMax 0 C_0
    let f := reducedHetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s
    |out.apt2 - out.apt1| ≤ 0 →
      out.cache ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max ∧
        out.eta ∈ Icc (0 : ℝ) 1 ∧
        (∀ η ∈ Icc (0 : ℝ) 1, f η out.cache ≤ f out.eta out.cache) ∧
        (∀ C ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max,
          f out.eta C ≤ f out.eta out.cache) := by
  intro out f htol
  set solver := exactGcdpaSolver F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C_max
  set stepFn := jcspaStep F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s solver
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : iterMax ≠ 0)
  rcases jcspaLoop_spec stepFn 0 k (stepFn (jcspaInit C_0)) with ⟨m, _, heq, _, _⟩
  let prev := stepFn^[m] (jcspaInit C_0)
  have hout : out = stepFn prev := by
    change jcspaLoop stepFn 0 k (stepFn (jcspaInit C_0)) = stepFn (stepFn^[m] (jcspaInit C_0))
    rw [heq, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hprev_mem : prev.cache ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max :=
    (jcspa_iterate_t_and_mem F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s solver hC0 m).2
  have hexact := exactFinsetMaxStep_spec ⟨prev.cache, hprev_mem⟩ (f out.eta) prev.cache
  have hapt_eq : out.apt2 = out.apt1 := by
    linarith [le_abs_self (out.apt2 - out.apt1), neg_le_abs (out.apt2 - out.apt1)]
  have hout_cache_def : out.cache = exactFinsetMaxStep
      (feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max) (f out.eta) prev.cache := by
    simp only [hout, stepFn, jcspaStep, solver, exactGcdpaSolver, exactCacheStep, f]
  have hout_apt1_def : out.apt1 = f out.eta prev.cache := by simp only [hout, stepFn, jcspaStep, f]
  have hout_apt2_def : out.apt2 = f out.eta out.cache := by simp only [hout, stepFn, jcspaStep, f]
  have hcache_eq : out.cache = prev.cache := by
    by_contra hne
    have hlt := hexact.2.2 hprev_mem (hout_cache_def ▸ hne)
    rw [← hout_cache_def, ← hout_apt1_def, ← hout_apt2_def] at hlt; linarith
  have hout_mem : out.cache ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max :=
    hcache_eq ▸ hprev_mem
  have hph : cacheHitRatio F γ_p out.cache ∈ Icc (0 : ℝ) 1 :=
    ⟨cacheHitRatio_nonneg F γ_p out.cache, cacheHitRatio_le_one hF γ_p out.cache⟩
  have hspec := solveSpectrumEtaWithHitRatio_spec hph hlam_s hlam_m hW hγ0 hbh hm (hPsS _ hout_mem)
  have heta_eq : out.eta = solveSpectrumEta F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s out.cache := by
    rw [hcache_eq]; simp only [hout, stepFn, jcspaStep]
  have heta_mem : out.eta ∈ Icc (0 : ℝ) 1 := by
    rw [heta_eq, solveSpectrumEta_def]
    exact hspec.1
  refine ⟨hout_mem, heta_mem, fun η hη ↦ ?_, fun C hC ↦ ?_⟩
  · rw [heta_eq]
    have hval : f (solveSpectrumEta F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s out.cache) out.cache =
      optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s out.cache := by
      dsimp only [f]
      rw [reducedHetNetApt_eq_withHitRatio, solveSpectrumEta_def, optimalSpectrumApt_def]
      exact hspec.2.1
    have hle : f η out.cache ≤ optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m
        P_cov_s P_s_max P_s_fc ω_ca s ρ_s out.cache := by
      dsimp only [f]
      rw [reducedHetNetApt_eq_withHitRatio, optimalSpectrumApt_def]
      exact hspec.2.2 η hη
    exact hle.trans_eq hval.symm
  · rw [hout_cache_def]; exact hexact.2.1 C hC

/-- Globally optimal cache capacity maximizing `optimalSpectrumAptWithHitRatio` on
`feasibleCacheFinset`. -/
noncomputable def optimalProfileCacheWithHitRatio (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) : ℕ :=
  exactFinsetMaxStep (feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max)
    (optimalSpectrumAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s) 0

theorem optimalProfileCacheWithHitRatio_def (p_h : ℕ → ℝ)
    (lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ) (P_cov_s : ℝ → ℝ)
    (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    optimalProfileCacheWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max =
      exactFinsetMaxStep (feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max)
        (optimalSpectrumAptWithHitRatio p_h lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s) 0 := by rfl

/-- Globally optimal cache capacity maximizing `optimalSpectrumApt` over `feasibleCacheFinset`. -/
noncomputable def optimalProfileCache (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) : ℕ :=
  optimalProfileCacheWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C_max

theorem optimalProfileCache_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    optimalProfileCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max =
      optimalProfileCacheWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m
        P_cov_s P_s_max P_s_fc ω_ca s ρ_s C_max := by rfl

/-- Exact `O(C_max)` joint decision `(C*, η*(C*), fullBudgetTransmitPower ... C*)`. -/
noncomputable def optimalJointDecision (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) : ℕ × ℝ × ℝ :=
  let cStar := optimalProfileCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C_max
  (cStar, solveSpectrumEta F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s cStar,
    fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s cStar)

theorem optimalJointDecision_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    optimalJointDecision F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max =
      let cStar := optimalProfileCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max
      (cStar, solveSpectrumEta F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s cStar,
        fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s cStar) := by rfl

/-- Optimal joint Area Packet Throughput `optimalSpectrumApt ... C*` achieved by
`optimalJointDecision`. -/
noncomputable def optimalJointApt (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) : ℝ :=
  optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s
    (optimalProfileCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max)

theorem optimalJointApt_def (F : ℕ) (γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ)
    (P_cov_s : ℝ → ℝ) (P_s_max P_s_fc ω_ca s ρ_s : ℝ) (C_max : ℕ) :
    optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
        P_s_max P_s_fc ω_ca s ρ_s C_max =
      optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s P_s_max P_s_fc ω_ca s ρ_s
        (optimalProfileCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s C_max) := by rfl

/-- Exact `O(C_max)` profile optimization theorem: `optimalJointDecision` is jointly feasible,
attains `optimalJointApt`, and is a global maximizer of `hetNetApt` on `FeasibleJointDecision`. -/
theorem exactProfileOpt_isGlobalMax {F : ℕ} {γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m : ℝ}
    {P_cov_s : ℝ → ℝ} {P_s_max P_s_fc ω_ca s ρ_s : ℝ} {C_max : ℕ}
    (hF : 0 < F) (hρ : 0 < ρ_s) (hfc : P_s_fc ≤ P_s_max)
    (hlam_s : 0 ≤ lam_s) (hlam_m : 0 < lam_m) (hW : 0 < W) (hγ0 : 0 < γ_0)
    (hbh : 0 < P_cov_bh) (hm : 0 ≤ P_cov_m) (hPs0 : 0 ≤ P_cov_s 0)
    (hPs : MonotoneOn P_cov_s (Ici 0)) :
    let xStar := optimalJointDecision F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max
    FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max xStar ∧
      hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s xStar.2.1 xStar.1 xStar.2.2 =
        optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
          P_s_max P_s_fc ω_ca s ρ_s C_max ∧
      IsMaxOn (fun z : ℕ × ℝ × ℝ ↦
          hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s z.2.1 z.1 z.2.2)
        {z | FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max z} xStar := by
  intro xStar
  have h0_mem : 0 ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max :=
    zero_mem_feasibleCacheFinset C_max hρ hfc
  have hexact := exactFinsetMaxStep_spec ⟨0, h0_mem⟩
    (optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s) 0
  have hfun_opt : optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s =
    optimalSpectrumAptWithHitRatio (cacheHitRatio F γ_p) lam_s lam_m W γ_0 P_cov_bh P_cov_m
      P_cov_s P_s_max P_s_fc ω_ca s ρ_s :=
    funext fun C ↦ optimalSpectrumApt_def F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C
  let cStar := optimalProfileCache F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
    P_s_max P_s_fc ω_ca s ρ_s C_max
  have hcStar_mem : cStar ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max := by
    dsimp only [cStar, optimalProfileCache, optimalProfileCacheWithHitRatio]
    rw [← hfun_opt]
    exact hexact.1
  rcases mem_feasibleCacheFinset.mp hcStar_mem with ⟨hcStar_le, hPtr_nonneg⟩
  have hPs_nonneg : ∀ p ≥ 0, 0 ≤ P_cov_s p := fun p hp ↦
    hPs0.trans (hPs (le_rfl : (0 : ℝ) ∈ Ici 0) hp hp)
  have hph_star : cacheHitRatio F γ_p cStar ∈ Icc (0 : ℝ) 1 :=
    ⟨cacheHitRatio_nonneg F γ_p cStar, cacheHitRatio_le_one hF γ_p cStar⟩
  have hspec_star := solveSpectrumEtaWithHitRatio_spec hph_star hlam_s hlam_m hW hγ0 hbh hm
    (hPs_nonneg _ hPtr_nonneg)
  have hxStar_feas : FeasibleJointDecision ρ_s P_s_fc ω_ca s P_s_max C_max xStar := by
    dsimp only [xStar, optimalJointDecision]
    rw [feasibleJointDecision_iff]
    refine ⟨(bsTotalPower_fullBudgetTransmitPower hρ.ne' P_s_max P_s_fc ω_ca s cStar).le,
      hPtr_nonneg, hcStar_le, ?_⟩
    rw [solveSpectrumEta_def]; exact hspec_star.1
  have hxStar_val : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      xStar.2.1 xStar.1 xStar.2.2 =
    optimalJointApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C_max := by
    dsimp only [xStar, optimalJointDecision, optimalJointApt]
    rw [hetNetApt_def, sbsTierApt_def, ← hetNetAptWithHitRatio_def,
      ← reducedHetNetAptWithHitRatio_def, solveSpectrumEta_def, optimalSpectrumApt_def]
    exact hspec_star.2.1
  refine ⟨hxStar_feas, hxStar_val, fun z hz ↦ ?_⟩
  rcases z with ⟨C, η, P_s_tr⟩
  rcases proposition3_exists_fullBudget (F := F) (γ_p := γ_p) (lam_m := lam_m)
    (P_cov_bh := P_cov_bh) (P_cov_m := P_cov_m) hρ hW.le hγ0.le hlam_s hPs hz with
    ⟨hz_full, _, _, hapt_le⟩
  have hC_mem : C ∈ feasibleCacheFinset P_s_max P_s_fc ω_ca s ρ_s C_max :=
    mem_feasibleCacheFinset.mpr ⟨(feasibleJointDecision_iff _ _ _ _ _ _ _ _ _).mp hz_full |>.2.2.1,
      (feasibleJointDecision_iff _ _ _ _ _ _ _ _ _).mp hz_full |>.2.1⟩
  have hph_C : cacheHitRatio F γ_p C ∈ Icc (0 : ℝ) 1 :=
    ⟨cacheHitRatio_nonneg F γ_p C, cacheHitRatio_le_one hF γ_p C⟩
  have hspec_C := solveSpectrumEtaWithHitRatio_spec hph_C hlam_s hlam_m hW hγ0 hbh hm
    (hPs_nonneg _ ((feasibleJointDecision_iff _ _ _ _ _ _ _ _ _).mp hz_full).2.1)
  change hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s η C P_s_tr ≤
    hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s xStar.2.1 xStar.1 xStar.2.2
  rw [hxStar_val, optimalJointApt_def]
  have hle_spec : hetNetApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      η C (fullBudgetTransmitPower P_s_max P_s_fc ω_ca s ρ_s C) ≤
    optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C := by
    rw [← reducedHetNetApt_def, reducedHetNetApt_eq_withHitRatio, optimalSpectrumApt_def]
    exact hspec_C.2.2 η ((feasibleJointDecision_iff _ _ _ _ _ _ _ _ _).mp hz_full).2.2.2
  have hmax_C : optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s C ≤
    optimalSpectrumApt F γ_p lam_s lam_m W γ_0 P_cov_bh P_cov_m P_cov_s
      P_s_max P_s_fc ω_ca s ρ_s cStar := by
    dsimp only [cStar, optimalProfileCache, optimalProfileCacheWithHitRatio]
    rw [← hfun_opt]
    exact hexact.2.1 C hC_mem
  exact hapt_le.trans (hle_spec.trans hmax_C)

end Papers.arxiv_2201_01037
