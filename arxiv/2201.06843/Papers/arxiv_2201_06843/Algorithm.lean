module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohitash Chandra, Yash Vardhan Sharma,
   "Surrogate-assisted distributed swarm optimisation for computationally expensive
   geoscientific models", arXiv:2201.06843, https://arxiv.org/abs/2201.06843, DOI:
   https://doi.org/10.1007/s10596-023-10223-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2201_06843.Benchmarks
public import Papers.arxiv_2201_06843.Fitness
public import Papers.arxiv_2201_06843.PSO

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surrogate-Assisted Distributed Swarm Optimization (Algorithm 1)

Formalizes the surrogate-assisted distributed particle swarm optimization (SD-PSO) framework
from Section 3.2, Equation (3) (`main.tex:243-248`), and Algorithm 1 (,
`main.tex:285-403`) of Chandra and Sharma (`arXiv:2201.06843`), together with structural
invariants governing true-fitness authenticity, monotone elitism, training-batch purity,
surrogate evaluation savings, inter-swarm migration, and ensemble combination.

## Main definitions

- `Papers.arxiv_2201_06843.TrainingSample`: a `(point, fitness)` pair in the surrogate
  training dataset `Θ = [Φ, λ]` (Equation (3), `main.tex:243-248`).
- `Papers.arxiv_2201_06843.SurrogatePolicy`: hyperparameters `S_prob`, `ψ`, `φ`, `β`, `T_max`
  of Algorithm 1 (`main.tex:236, 291, 318, 353`).
- `Papers.arxiv_2201_06843.Particle`, `Swarm`, `DistributedEnsemble`: particle, island swarm,
  and distributed manager-ensemble structures.
- `Papers.arxiv_2201_06843.movingAverage3`, `surrogateBlend`: Stage 1.3–1.4 moving average
  and convex surrogate-history blend (`main.tex:319-320`).
- `Papers.arxiv_2201_06843.initSwarm`, `particleStep`, `exchangeSwarmParticles`,
  `collectGlobalTrainingData`, `signalTermination`, `ensembleBest`: Stages 0–6 of Algorithm 1.
- `Papers.arxiv_2201_06843.SwarmAuthentic`, `EnsembleAuthentic`: true-fitness authenticity,
  box feasibility, global-best optimality, and training-batch purity invariants.

## Main results

- `Papers.arxiv_2201_06843.surrogateBlend_error_le`: explicit error bound for the
  `0.5 * F_pseudo + 0.5 * F_past` estimator.
- `Papers.arxiv_2201_06843.initSwarm_authentic`, `particleStep_preserves_authentic`:
  Stages 0 and 1 preserve box feasibility, exact `pbest`/`gbest` true-fitness authenticity
  (`main.tex:272`), and training-batch purity for arbitrary (even adversarial) surrogates.
- `Papers.arxiv_2201_06843.particleStep_gbestFitness_antitone`,
  `particleStep_surrogate_saves_eval`, `particleStep_warmup_uses_true`: monotone elitism,
  true-evaluation savings, and exact warm-up behavior for `evals ≤ ψ`.
- `Papers.arxiv_2201_06843.unverified_surrogate_corrupts_pbest`: sharpness witness showing
  that omitting the Stage 1.6.1 verification check (`main.tex:330-334`) breaks authenticity.
- `Papers.arxiv_2201_06843.exchangeSwarmParticles_preserves_authentic`,
  `collectGlobalTrainingData_pure`, `signalTermination_iterate_zero`,
  `ensembleBest_authentic_and_le`: Stage 2–6 invariants across distributed islands.
- `Papers.arxiv_2201_06843.nonvacuity_sdpso_badlands`: unconditional non-degenerate witness
  instantiating all invariants on the 6D Continental-Margin Badlands box (`Table 1`).
-/

public section

namespace Papers.arxiv_2201_06843

/-- A single evaluated `(x, F(x))` pair stored in the surrogate training dataset `Θ = [Φ, λ]`
(Equation (3), `main.tex:243-248`, and Stage 1.6, `main.tex:324`). -/
@[ext]
structure TrainingSample (d : ℕ) where
  /-- Evaluated candidate parameter vector `x`. -/
  point : EuclideanSpace ℝ (Fin d)
  /-- Recorded fitness value `F(x)`. -/
  fitness : ℝ

/-- Control hyperparameters of Algorithm 1 (`main.tex:236, 291, 318, 353`). -/
@[ext]
structure SurrogatePolicy where
  /-- Probability `S_prob` of using the surrogate estimator. -/
  surrogateProb : ℝ
  /-- Surrogate training interval `ψ` (warm-up threshold in Stage 1.2). -/
  surrogateInterval : ℕ
  /-- Inter-swarm exchange interval `φ` (Stage 2.0). -/
  swapInterval : ℕ
  /-- Neighboring swarm exchange probability `β` (Stage 2.1). -/
  swapProb : ℝ
  /-- Maximum evaluation budget `T_max` per swarm (Stage 1.0). -/
  maxEvals : ℕ

/-- Individual particle record inside a swarm (`main.tex:303-305, 319`). -/
@[ext]
structure Particle (d : ℕ) where
  /-- Current particle position `x_i`. -/
  position : EuclideanSpace ℝ (Fin d)
  /-- Current particle velocity `v_i`. -/
  velocity : EuclideanSpace ℝ (Fin d)
  /-- Personal best position `x_pbest^i`. -/
  pbest : EuclideanSpace ℝ (Fin d)
  /-- True fitness value `δ_best^i` at `x_pbest^i`. -/
  pbestFitness : ℝ
  /-- Last three fitness values `(F_{g-1}, F_{g-2}, F_{g-3})` for Stage 1.3 moving average. -/
  history : Fin 3 → ℝ

/-- A single swarm (island process `m`) in Algorithm 1 (`main.tex:298-364`). -/
@[ext]
structure Swarm (d popSize : ℕ) where
  /-- Population of `pop_size` particles. -/
  particles : Fin popSize → Particle d
  /-- Global best position `x_gbest` across the swarm. -/
  gbest : EuclideanSpace ℝ (Fin d)
  /-- Best true fitness `δ_s` across the swarm. -/
  gbestFitness : ℝ
  /-- Total fitness evaluations performed (`evals`). -/
  evals : ℕ
  /-- Total true objective evaluations performed (`TEE`). -/
  trueEvals : ℕ
  /-- Collected true-fitness training pairs `Θ_m` (Stage 1.6 / Stage 3.0). -/
  trainingBatch : List (TrainingSample d)

/-- Manager-coordinated ensemble of `numSwarms` parallel island swarms (`main.tex:289-396`). -/
@[ext]
structure DistributedEnsemble (d numSwarms popSize : ℕ) where
  /-- Array of `M` island swarms. -/
  swarms : Fin numSwarms → Swarm d popSize
  /-- Number of currently active swarm processes (`alive`). -/
  alive : ℕ

private noncomputable def argMinFinAux {n : ℕ} (f : Fin n → ℝ) :
    (k : ℕ) → k < n → Fin n
  | 0, h => ⟨0, h⟩
  | k + 1, h =>
    let prev := argMinFinAux f k (Nat.lt_of_succ_lt h)
    if f ⟨k + 1, h⟩ < f prev then ⟨k + 1, h⟩ else prev

private lemma argMinFinAux_le {n : ℕ} (f : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k < n) (i : Fin n), i.1 ≤ k → f (argMinFinAux f k hk) ≤ f i
  | 0, hk, i, hi => by
    have hi0 : i = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
    subst hi0
    exact le_rfl
  | k + 1, hk, i, hi => by
    dsimp only [argMinFinAux]
    split_ifs with hlt
    · by_cases heq : i.1 = k + 1
      · have hfin : i = ⟨k + 1, hk⟩ := Fin.ext heq
        subst hfin
        exact le_rfl
      · exact hlt.le.trans (argMinFinAux_le f k (Nat.lt_of_succ_lt hk) i (by omega))
    · by_cases heq : i.1 = k + 1
      · have hfin : i = ⟨k + 1, hk⟩ := Fin.ext heq
        subst hfin
        exact le_of_not_gt hlt
      · exact argMinFinAux_le f k (Nat.lt_of_succ_lt hk) i (by omega)

/-- Deterministic index minimizing a real-valued function over nonempty `Fin n`. -/
noncomputable def argMinFin {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : Fin n :=
  argMinFinAux f (n - 1) (Nat.sub_lt hn Nat.one_pos)

/-- `argMinFin` attains the minimum value over `Fin n`. -/
theorem argMinFin_le {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) (i : Fin n) :
    f (argMinFin hn f) ≤ f i :=
  argMinFinAux_le f (n - 1) (Nat.sub_lt hn Nat.one_pos) i (by omega)

/-- Moving average `F_past = (F_{g-1} + F_{g-2} + F_{g-3}) / 3` of the past three fitness
values (Algorithm 1 Stage 1.3, `main.tex:272, 319`). -/
noncomputable def movingAverage3 (h : Fin 3 → ℝ) : ℝ :=
  (h 0 + h 1 + h 2) / 3

/-- Surrogate-history blended fitness estimate `F_i = 0.5 * F_pseudo + 0.5 * F_past`
(Algorithm 1 Stage 1.4, `main.tex:320`). -/
noncomputable def surrogateBlend (fPseudo : ℝ) (h : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * fPseudo + (1 / 2 : ℝ) * movingAverage3 h

/-- Shifts the 3-step fitness history window to record a new fitness value `fNew`. -/
def shiftHistory (h : Fin 3 → ℝ) (fNew : ℝ) : Fin 3 → ℝ :=
  fun k ↦ if k = 0 then fNew else if k = 1 then h 0 else h 1

/-- The moving average of a constant history equals that constant. -/
@[simp]
theorem movingAverage3_const (c : ℝ) : movingAverage3 (fun _ ↦ c) = c := by
  unfold movingAverage3
  ring

/-- `surrogateBlend` lies in the closed interval between `fPseudo` and `movingAverage3 h`. -/
theorem surrogateBlend_mem_Icc (fPseudo : ℝ) (h : Fin 3 → ℝ) :
    min fPseudo (movingAverage3 h) ≤ surrogateBlend fPseudo h ∧
      surrogateBlend fPseudo h ≤ max fPseudo (movingAverage3 h) := by
  unfold surrogateBlend
  constructor
  · have h1 : min fPseudo (movingAverage3 h) ≤ fPseudo := min_le_left _ _
    have h2 : min fPseudo (movingAverage3 h) ≤ movingAverage3 h := min_le_right _ _
    linarith
  · have h1 : fPseudo ≤ max fPseudo (movingAverage3 h) := le_max_left _ _
    have h2 : movingAverage3 h ≤ max fPseudo (movingAverage3 h) := le_max_right _ _
    linarith

/-- Explicit error bound for the Stage 1.4 blended estimator `F_i = 0.5 F_pseudo + 0.5 F_past`. -/
theorem surrogateBlend_error_le (fPseudo fTrue : ℝ) (h : Fin 3 → ℝ) :
    |surrogateBlend fPseudo h - fTrue| ≤
      (1 / 2 : ℝ) * |fPseudo - fTrue| +
        (1 / 6 : ℝ) * (|h 0 - fTrue| + |h 1 - fTrue| + |h 2 - fTrue|) := by
  have hrew :
      surrogateBlend fPseudo h - fTrue =
        (1 / 2 : ℝ) * (fPseudo - fTrue) +
          ((1 / 6 : ℝ) * (h 0 - fTrue) + (1 / 6 : ℝ) * (h 1 - fTrue) +
            (1 / 6 : ℝ) * (h 2 - fTrue)) := by
    unfold surrogateBlend movingAverage3
    ring
  rw [hrew]
  have h1 := abs_add_le ((1 / 2 : ℝ) * (fPseudo - fTrue))
    ((1 / 6 : ℝ) * (h 0 - fTrue) + (1 / 6 : ℝ) * (h 1 - fTrue) + (1 / 6 : ℝ) * (h 2 - fTrue))
  have h2 := abs_add_le ((1 / 6 : ℝ) * (h 0 - fTrue) + (1 / 6 : ℝ) * (h 1 - fTrue))
    ((1 / 6 : ℝ) * (h 2 - fTrue))
  have h3 := abs_add_le ((1 / 6 : ℝ) * (h 0 - fTrue)) ((1 / 6 : ℝ) * (h 1 - fTrue))
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at h1 h2 h3
  linarith

/-- If both `fPseudo` and the past three fitness values lie within `ε` of `fTrue`, then the
Stage 1.4 blended estimate lies within `ε` of `fTrue`. -/
theorem surrogateBlend_error_uniform {fPseudo fTrue ε : ℝ} {h : Fin 3 → ℝ}
    (hp : |fPseudo - fTrue| ≤ ε) (hh : ∀ k : Fin 3, |h k - fTrue| ≤ ε) :
    |surrogateBlend fPseudo h - fTrue| ≤ ε := by
  have hbound := surrogateBlend_error_le fPseudo fTrue h
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  linarith

/-- Structural authenticity invariant for a single swarm (`main.tex:272, 302-343, 363`):
all positions, personal bests, and global best lie in `box`; every `pbestFitness` and
`gbestFitness` equals the true objective value (never corrupted by pseudo-fitness); `gbestFitness`
is at most every particle's `pbestFitness`; and every sample in `trainingBatch` is a feasible
true-fitness pair. -/
def SwarmAuthentic {d popSize : ℕ} (objective : EuclideanSpace ℝ (Fin d) → ℝ)
    (box : SearchBox d) (sw : Swarm d popSize) : Prop :=
  (∀ i : Fin popSize,
    box.MemBox (sw.particles i).position ∧
    box.MemBox (sw.particles i).pbest ∧
    (sw.particles i).pbestFitness = objective (sw.particles i).pbest ∧
    sw.gbestFitness ≤ (sw.particles i).pbestFitness) ∧
  box.MemBox sw.gbest ∧
  sw.gbestFitness = objective sw.gbest ∧
  ∀ sample ∈ sw.trainingBatch,
    box.MemBox sample.point ∧ sample.fitness = objective sample.point

/-- Structural authenticity invariant for an ensemble of `numSwarms` swarms. -/
def EnsembleAuthentic {d numSwarms popSize : ℕ} (objective : EuclideanSpace ℝ (Fin d) → ℝ)
    (box : SearchBox d) (ens : DistributedEnsemble d numSwarms popSize) : Prop :=
  ∀ m : Fin numSwarms, SwarmAuthentic objective box (ens.swarms m)

/-- Stage 0 initialization of a swarm (`main.tex:300-306`): clamps initial positions to `box`,
evaluates true fitness `F(x_i)` for every particle, sets `x_pbest^i = x_i`, selects `x_gbest`
with minimum fitness `δ_s`, and records the initial true-fitness pairs in `trainingBatch`. -/
noncomputable def initSwarm {d popSize : ℕ} (hpop : 0 < popSize)
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (initPos initVel : Fin popSize → EuclideanSpace ℝ (Fin d)) : Swarm d popSize :=
  let ps : Fin popSize → Particle d := fun i ↦
    let x := box.clamp (initPos i)
    let f := objective x
    { position := x
      velocity := initVel i
      pbest := x
      pbestFitness := f
      history := fun _ ↦ f }
  let best := argMinFin hpop (fun i ↦ (ps i).pbestFitness)
  { particles := ps
    gbest := (ps best).pbest
    gbestFitness := (ps best).pbestFitness
    evals := 0
    trueEvals := popSize
    trainingBatch := (List.finRange popSize).map fun i ↦ ⟨(ps i).position, (ps i).pbestFitness⟩ }

/-- Stage 0 initialization establishes `SwarmAuthentic`. -/
theorem initSwarm_authentic {d popSize : ℕ} (hpop : 0 < popSize)
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (initPos initVel : Fin popSize → EuclideanSpace ℝ (Fin d)) :
    SwarmAuthentic objective box (initSwarm hpop objective box initPos initVel) := by
  unfold SwarmAuthentic initSwarm
  dsimp only
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro i
    refine ⟨clamp_memBox box (initPos i), clamp_memBox box (initPos i), rfl, ?_⟩
    exact argMinFin_le hpop (fun j ↦ objective (box.clamp (initPos j))) i
  · exact clamp_memBox box _
  · intro sample hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨i, _, rfl⟩
    exact ⟨clamp_memBox box (initPos i), rfl⟩

/-- Stage 0 ensemble initialization (`main.tex:289-306`): initializes `numSwarms` parallel swarms
via `initSwarm` and sets `alive = numSwarms`. -/
noncomputable def initEnsemble {d numSwarms popSize : ℕ} (hpop : 0 < popSize)
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (initPos initVel : Fin numSwarms → Fin popSize → EuclideanSpace ℝ (Fin d)) :
    DistributedEnsemble d numSwarms popSize where
  swarms := fun m ↦ initSwarm hpop objective box (initPos m) (initVel m)
  alive := numSwarms

/-- Stage 0 ensemble initialization establishes `EnsembleAuthentic` with `alive = numSwarms`. -/
theorem initEnsemble_authentic {d numSwarms popSize : ℕ} (hpop : 0 < popSize)
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (initPos initVel : Fin numSwarms → Fin popSize → EuclideanSpace ℝ (Fin d)) :
    EnsembleAuthentic objective box (initEnsemble hpop objective box initPos initVel) :=
  fun m ↦ initSwarm_authentic hpop objective box (initPos m) (initVel m)

/-- Single particle update step from Algorithm 1 Stages 1.1–1.6 and lines 329–345
(`main.tex:313-345`): updates velocity and position via Eqs. (1)–(2), enforces box bounds,
selects surrogate blend vs true evaluation according to `κ < S_prob ∧ ψ < evals`, verifies any
surrogate-proposed personal-best improvement against the true objective (`actual_err = F(x_i)`),
updates `x_gbest` if improved, and appends true-fitness evaluations to `trainingBatch`. -/
noncomputable def particleStep {d popSize : ℕ}
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (cfg : PsoCoefficients) (policy : SurrogatePolicy)
    (sw : Swarm d popSize) (i : Fin popSize) (γ₁ γ₂ κ fPseudo : ℝ) : Swarm d popSize :=
  let p := sw.particles i
  let vNew := psoVelocityUpdate cfg γ₁ γ₂ p.velocity p.position p.pbest sw.gbest
  let xNew := box.clamp (p.position + vNew)
  let useSurr : Prop := κ < policy.surrogateProb ∧ policy.surrogateInterval < sw.evals
  let fEst : ℝ := if useSurr then surrogateBlend fPseudo p.history else objective xNew
  let improve : Prop :=
    if useSurr then fEst < p.pbestFitness ∧ objective xNew < p.pbestFitness
    else objective xNew < p.pbestFitness
  let pbestNew := if improve then xNew else p.pbest
  let pbestFitNew := if improve then objective xNew else p.pbestFitness
  let addedTrueEvals : ℕ :=
    if useSurr then (if fEst < p.pbestFitness then 1 else 0) else 1
  let pNew : Particle d :=
    { position := xNew
      velocity := vNew
      pbest := pbestNew
      pbestFitness := pbestFitNew
      history := shiftHistory p.history fEst }
  let batchNew :=
    if useSurr then sw.trainingBatch else ⟨xNew, objective xNew⟩ :: sw.trainingBatch
  { particles := fun j ↦ if j = i then pNew else sw.particles j
    gbest := if pbestFitNew < sw.gbestFitness then pbestNew else sw.gbest
    gbestFitness := if pbestFitNew < sw.gbestFitness then pbestFitNew else sw.gbestFitness
    evals := sw.evals + 1
    trueEvals := sw.trueEvals + addedTrueEvals
    trainingBatch := batchNew }

private lemma particleStep_pbest_props {d popSize : ℕ}
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (cfg : PsoCoefficients) (policy : SurrogatePolicy)
    (sw : Swarm d popSize) (i : Fin popSize) (γ₁ γ₂ κ fPseudo : ℝ)
    (hauth : SwarmAuthentic objective box sw) :
    let sw' := particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo
    box.MemBox (sw'.particles i).pbest ∧
      (sw'.particles i).pbestFitness = objective (sw'.particles i).pbest ∧
      (sw'.particles i).pbestFitness ≤ (sw.particles i).pbestFitness := by
  classical
  obtain ⟨hparts, _, _, _⟩ := hauth
  obtain ⟨_, hp_mem, hp_eq, _⟩ := hparts i
  dsimp only [particleStep]
  simp only [↓reduceIte]
  split_ifs with h1 h2 h3
  · exact ⟨clamp_memBox box _, rfl, h2.2.le⟩
  · exact ⟨hp_mem, hp_eq, le_rfl⟩
  · exact ⟨clamp_memBox box _, rfl, h3.le⟩
  · exact ⟨hp_mem, hp_eq, le_rfl⟩

/-- Algorithm 1 Stage 1 preserves `SwarmAuthentic` for every objective `F` and every
(possibly adversarial) surrogate prediction `fPseudo` (`main.tex:272, 329-343`). -/
theorem particleStep_preserves_authentic {d popSize : ℕ}
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (cfg : PsoCoefficients) (policy : SurrogatePolicy)
    (sw : Swarm d popSize) (i : Fin popSize) (γ₁ γ₂ κ fPseudo : ℝ)
    (hauth : SwarmAuthentic objective box sw) :
    SwarmAuthentic objective box
      (particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo) := by
  classical
  have hpb := particleStep_pbest_props objective box cfg policy sw i γ₁ γ₂ κ fPseudo hauth
  obtain ⟨hp_mem', hp_eq', _⟩ := hpb
  obtain ⟨hparts, hg_mem, hg_eq, hbatch⟩ := hauth
  set sw' := particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo
  have hpi_mem : box.MemBox (sw'.particles i).position := by
    dsimp only [sw', particleStep]
    simp only [↓reduceIte]
    exact clamp_memBox box _
  have hg_def : sw'.gbest =
      if (sw'.particles i).pbestFitness < sw.gbestFitness then
        (sw'.particles i).pbest else sw.gbest := by
    dsimp only [sw', particleStep]
    simp only [↓reduceIte]
  have hgf_def : sw'.gbestFitness =
      if (sw'.particles i).pbestFitness < sw.gbestFitness then
        (sw'.particles i).pbestFitness else sw.gbestFitness := by
    dsimp only [sw', particleStep]
    simp only [↓reduceIte]
  have hg_props : box.MemBox sw'.gbest ∧ sw'.gbestFitness = objective sw'.gbest ∧
      sw'.gbestFitness ≤ sw.gbestFitness ∧
      sw'.gbestFitness ≤ (sw'.particles i).pbestFitness := by
    rw [hg_def, hgf_def]
    split_ifs with hlt
    · exact ⟨hp_mem', hp_eq', hlt.le, le_rfl⟩
    · exact ⟨hg_mem, hg_eq, le_rfl, le_of_not_gt hlt⟩
  obtain ⟨hg_mem', hg_eq', hg_le_old, hg_le_i⟩ := hg_props
  refine ⟨?_, hg_mem', hg_eq', ?_⟩
  · intro j
    by_cases hj : j = i
    · rw [hj]
      exact ⟨hpi_mem, hp_mem', hp_eq', hg_le_i⟩
    · have hpartj : sw'.particles j = sw.particles j := by
        change (if j = i then _ else sw.particles j) = sw.particles j
        simp [hj]
      rw [hpartj]
      obtain ⟨hpos, hpbj, hfitj, hglej⟩ := hparts j
      exact ⟨hpos, hpbj, hfitj, hg_le_old.trans hglej⟩
  · intro sample hmem
    change sample ∈ (if κ < policy.surrogateProb ∧ policy.surrogateInterval < sw.evals then
      sw.trainingBatch else ⟨_, objective _⟩ :: sw.trainingBatch) at hmem
    split_ifs at hmem with _
    · exact hbatch sample hmem
    · rcases List.mem_cons.mp hmem with rfl | htail
      · exact ⟨clamp_memBox box _, rfl⟩
      · exact hbatch sample htail

/-- Monotone elitism for personal best fitness: `particleStep` never increases any particle's
`pbestFitness`. -/
theorem particleStep_pbestFitness_antitone {d popSize : ℕ}
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (cfg : PsoCoefficients) (policy : SurrogatePolicy)
    (sw : Swarm d popSize) (i j : Fin popSize) (γ₁ γ₂ κ fPseudo : ℝ)
    (hauth : SwarmAuthentic objective box sw) :
    ((particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo).particles j).pbestFitness ≤
      (sw.particles j).pbestFitness := by
  by_cases hj : j = i
  · subst hj
    exact (particleStep_pbest_props objective box cfg policy sw j γ₁ γ₂ κ fPseudo hauth).2.2
  · have hpartj : (particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo).particles j =
        sw.particles j := by
      change (if j = i then _ else sw.particles j) = sw.particles j
      simp [hj]
    rw [hpartj]

/-- Monotone elitism for swarm global best fitness: `particleStep` never increases
`gbestFitness`. -/
theorem particleStep_gbestFitness_antitone {d popSize : ℕ}
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (cfg : PsoCoefficients) (policy : SurrogatePolicy)
    (sw : Swarm d popSize) (i : Fin popSize) (γ₁ γ₂ κ fPseudo : ℝ) :
    (particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo).gbestFitness ≤
      sw.gbestFitness := by
  classical
  set sw' := particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo
  have hgf_def : sw'.gbestFitness =
      if (sw'.particles i).pbestFitness < sw.gbestFitness then
        (sw'.particles i).pbestFitness else sw.gbestFitness := by
    dsimp only [sw', particleStep]
    simp only [↓reduceIte]
  rw [hgf_def]
  split_ifs with hlt
  · exact hlt.le
  · exact le_rfl

/-- Every `particleStep` performs at most one true objective evaluation. -/
theorem particleStep_trueEvals_le {d popSize : ℕ}
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (cfg : PsoCoefficients) (policy : SurrogatePolicy)
    (sw : Swarm d popSize) (i : Fin popSize) (γ₁ γ₂ κ fPseudo : ℝ) :
    (particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo).trueEvals ≤ sw.trueEvals + 1 := by
  classical
  dsimp only [particleStep]
  split_ifs <;> omega

/-- Surrogate evaluation saving: when the surrogate branch is active (`κ < S_prob ∧ ψ < evals`)
and the blended estimate does not beat `pbestFitness`, zero true objective evaluations are spent. -/
theorem particleStep_surrogate_saves_eval {d popSize : ℕ}
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (cfg : PsoCoefficients) (policy : SurrogatePolicy)
    (sw : Swarm d popSize) (i : Fin popSize) (γ₁ γ₂ κ fPseudo : ℝ)
    (hκ : κ < policy.surrogateProb) (hψ : policy.surrogateInterval < sw.evals)
    (hnoimp : (sw.particles i).pbestFitness ≤
      surrogateBlend fPseudo (sw.particles i).history) :
    (particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo).trueEvals = sw.trueEvals := by
  classical
  have hsurr : κ < policy.surrogateProb ∧ policy.surrogateInterval < sw.evals := ⟨hκ, hψ⟩
  have hnotlt : ¬ surrogateBlend fPseudo (sw.particles i).history <
      (sw.particles i).pbestFitness := not_lt.mpr hnoimp
  dsimp only [particleStep]
  simp only [hsurr, and_self, ↓reduceIte, hnotlt, add_zero]

/-- Warm-up guarantee (`main.tex:272, 318`): until the first surrogate interval is surpassed
(`evals ≤ ψ`), every particle step performs a true fitness evaluation and appends it to
`trainingBatch`. -/
theorem particleStep_warmup_uses_true {d popSize : ℕ}
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (cfg : PsoCoefficients) (policy : SurrogatePolicy)
    (sw : Swarm d popSize) (i : Fin popSize) (γ₁ γ₂ κ fPseudo : ℝ)
    (hwarm : sw.evals ≤ policy.surrogateInterval) :
    (particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo).trueEvals = sw.trueEvals + 1 ∧
      (particleStep objective box cfg policy sw i γ₁ γ₂ κ fPseudo).trainingBatch.length =
        sw.trainingBatch.length + 1 := by
  classical
  have hnosurr : ¬ (κ < policy.surrogateProb ∧ policy.surrogateInterval < sw.evals) := by
    intro h
    omega
  dsimp only [particleStep]
  simp only [hnosurr, ↓reduceIte, List.length_cons, and_self]

/-- Variant of `particleStep` with the Stage 1.6.1 true-fitness verification guard
(`main.tex:330-334`) removed, trusting `fEst` directly for `pbestFitness` and `gbestFitness`. -/
noncomputable def unverifiedParticleStep {d popSize : ℕ}
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (cfg : PsoCoefficients) (policy : SurrogatePolicy)
    (sw : Swarm d popSize) (i : Fin popSize) (γ₁ γ₂ κ fPseudo : ℝ) : Swarm d popSize :=
  let p := sw.particles i
  let vNew := psoVelocityUpdate cfg γ₁ γ₂ p.velocity p.position p.pbest sw.gbest
  let xNew := box.clamp (p.position + vNew)
  let useSurr : Prop := κ < policy.surrogateProb ∧ policy.surrogateInterval < sw.evals
  let fEst : ℝ := if useSurr then surrogateBlend fPseudo p.history else objective xNew
  let pbestNew := if fEst < p.pbestFitness then xNew else p.pbest
  let pbestFitNew := if fEst < p.pbestFitness then fEst else p.pbestFitness
  let pNew : Particle d :=
    { position := xNew
      velocity := vNew
      pbest := pbestNew
      pbestFitness := pbestFitNew
      history := shiftHistory p.history fEst }
  { particles := fun j ↦ if j = i then pNew else sw.particles j
    gbest := if pbestFitNew < sw.gbestFitness then pbestNew else sw.gbest
    gbestFitness := if pbestFitNew < sw.gbestFitness then pbestFitNew else sw.gbestFitness
    evals := sw.evals + 1
    trueEvals := sw.trueEvals
    trainingBatch := sw.trainingBatch }

/-- Necessity of the Stage 1.6.1 true-fitness verification guard (`main.tex:272, 330-334`):
without verifying surrogate improvements against `F(x_i)`, a biased surrogate prediction corrupts
`pbestFitness` and violates `SwarmAuthentic` on the `2D` Spherical benchmark. -/
theorem unverified_surrogate_corrupts_pbest :
    ∃ (box : SearchBox 2) (policy : SurrogatePolicy) (sw : Swarm 2 2),
      SwarmAuthentic (spherical (n := 2)) box sw ∧
        ¬ SwarmAuthentic (spherical (n := 2)) box
            (unverifiedParticleStep (spherical (n := 2)) box paperPsoCoefficients policy
              sw 0 (1 / 2) (1 / 2) (1 / 4) (-10)) := by
  classical
  let box : SearchBox 2 :=
    { lower := WithLp.toLp 2 (fun _ : Fin 2 ↦ (-5 : ℝ))
      upper := WithLp.toLp 2 (fun _ : Fin 2 ↦ (5 : ℝ))
      lower_le := fun _ ↦ by norm_num }
  let policy : SurrogatePolicy :=
    { surrogateProb := 1 / 2
      surrogateInterval := 1
      swapInterval := 5
      swapProb := 1 / 2
      maxEvals := 100 }
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let sw0 := initSwarm (by norm_num : 0 < 2) (spherical (n := 2)) box (fun _ ↦ x0) (fun _ ↦ 0)
  let sw : Swarm 2 2 := { sw0 with evals := 2 }
  have hauth : SwarmAuthentic (spherical (n := 2)) box sw :=
    initSwarm_authentic (by norm_num : 0 < 2) (spherical (n := 2)) box (fun _ ↦ x0) (fun _ ↦ 0)
  refine ⟨box, policy, sw, hauth, ?_⟩
  intro hbad
  have hsurr : (1 / 4 : ℝ) < policy.surrogateProb ∧ policy.surrogateInterval < sw.evals := by
    constructor <;> (dsimp [policy, sw]; norm_num)
  have hx0_mem : box.MemBox x0 := by
    rw [SearchBox.memBox_iff]
    intro j
    change (-5 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 5
    norm_num
  have hfx0 : spherical x0 = 2 := by
    change spherical (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) = 2
    rw [spherical_const]
    norm_num
  have hp0_fit : (sw.particles 0).pbestFitness = 2 := by
    change spherical (box.clamp x0) = 2
    rw [clamp_eq_self_of_memBox box hx0_mem, hfx0]
  have hp0_hist : (sw.particles 0).history = fun _ ↦ 2 := by
    funext k
    change spherical (box.clamp x0) = 2
    rw [clamp_eq_self_of_memBox box hx0_mem, hfx0]
  have hblend : surrogateBlend (-10) (sw.particles 0).history = -4 := by
    rw [hp0_hist]
    unfold surrogateBlend
    rw [movingAverage3_const]
    norm_num
  have hfit_neg :
      ((unverifiedParticleStep (spherical (n := 2)) box paperPsoCoefficients policy
          sw 0 (1 / 2) (1 / 2) (1 / 4) (-10)).particles 0).pbestFitness = -4 := by
    dsimp only [unverifiedParticleStep]
    simp only [↓reduceIte, hsurr, and_self, hblend, hp0_fit]
    norm_num
  have heq := (hbad.1 0).2.2.1
  have hnonneg := spherical_nonneg
    ((unverifiedParticleStep (spherical (n := 2)) box paperPsoCoefficients policy
        sw 0 (1 / 2) (1 / 2) (1 / 4) (-10)).particles 0).pbest
  linarith

/-- Stage 2.0 neighboring swarm particle exchange (`main.tex:231, 272, 352-358`): replaces each
weak particle `i` selected by `replace i = some j` with strong particle `j` from `donor`,
retaining the best true fitness across the post-exchange swarm and prior `gbest`. -/
noncomputable def exchangeSwarmParticles {d popSize : ℕ} (hpop : 0 < popSize)
    (sw donor : Swarm d popSize) (replace : Fin popSize → Option (Fin popSize)) :
    Swarm d popSize :=
  let newParticles : Fin popSize → Particle d := fun i ↦
    match replace i with
    | some j => donor.particles j
    | none => sw.particles i
  let bestIdx := argMinFin hpop (fun i ↦ (newParticles i).pbestFitness)
  let cand := newParticles bestIdx
  { particles := newParticles
    gbest := if cand.pbestFitness < sw.gbestFitness then cand.pbest else sw.gbest
    gbestFitness := if cand.pbestFitness < sw.gbestFitness then cand.pbestFitness
      else sw.gbestFitness
    evals := sw.evals
    trueEvals := sw.trueEvals
    trainingBatch := sw.trainingBatch }

/-- Stage 2.0 inter-swarm exchange preserves `SwarmAuthentic`. -/
theorem exchangeSwarmParticles_preserves_authentic {d popSize : ℕ} (hpop : 0 < popSize)
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (sw donor : Swarm d popSize) (replace : Fin popSize → Option (Fin popSize))
    (hsw : SwarmAuthentic objective box sw) (hdonor : SwarmAuthentic objective box donor) :
    SwarmAuthentic objective box (exchangeSwarmParticles hpop sw donor replace) := by
  obtain ⟨hswP, hswGMem, hswGEq, hswB⟩ := hsw
  obtain ⟨hdonP, _, _, _⟩ := hdonor
  set sw' := exchangeSwarmParticles hpop sw donor replace
  have hpart_def : ∀ i : Fin popSize,
      sw'.particles i =
        match replace i with
        | some j => donor.particles j
        | none => sw.particles i := fun _ ↦ rfl
  have hpart_props : ∀ i : Fin popSize,
      box.MemBox (sw'.particles i).position ∧
        box.MemBox (sw'.particles i).pbest ∧
        (sw'.particles i).pbestFitness = objective (sw'.particles i).pbest := by
    intro i
    rw [hpart_def i]
    cases replace i with
    | none =>
      obtain ⟨h1, h2, h3, _⟩ := hswP i
      exact ⟨h1, h2, h3⟩
    | some j =>
      obtain ⟨h1, h2, h3, _⟩ := hdonP j
      exact ⟨h1, h2, h3⟩
  set bestIdx := argMinFin hpop (fun i ↦ (sw'.particles i).pbestFitness)
  have hbest_le : ∀ i : Fin popSize,
      (sw'.particles bestIdx).pbestFitness ≤ (sw'.particles i).pbestFitness :=
    fun i ↦ argMinFin_le hpop (fun k ↦ (sw'.particles k).pbestFitness) i
  have hcand := hpart_props bestIdx
  have hg_def : sw'.gbest =
      if (sw'.particles bestIdx).pbestFitness < sw.gbestFitness then
        (sw'.particles bestIdx).pbest else sw.gbest := rfl
  have hgf_def : sw'.gbestFitness =
      if (sw'.particles bestIdx).pbestFitness < sw.gbestFitness then
        (sw'.particles bestIdx).pbestFitness else sw.gbestFitness := rfl
  refine ⟨?_, ?_, ?_, hswB⟩
  · intro i
    obtain ⟨h1, h2, h3⟩ := hpart_props i
    refine ⟨h1, h2, h3, ?_⟩
    rw [hgf_def]
    split_ifs with hlt
    · exact hbest_le i
    · exact (le_of_not_gt hlt).trans (hbest_le i)
  · rw [hg_def]
    split_ifs
    · exact hcand.2.1
    · exact hswGMem
  · rw [hgf_def, hg_def]
    split_ifs
    · exact hcand.2.2
    · exact hswGEq

/-- Stage 2.0 inter-swarm exchange never worsens `gbestFitness` and improves it to at most any
incoming particle's `pbestFitness`. -/
theorem exchangeSwarmParticles_gbestFitness_le {d popSize : ℕ} (hpop : 0 < popSize)
    (sw donor : Swarm d popSize) (replace : Fin popSize → Option (Fin popSize)) :
    (exchangeSwarmParticles hpop sw donor replace).gbestFitness ≤ sw.gbestFitness ∧
      ∀ i j : Fin popSize, replace i = some j →
        (exchangeSwarmParticles hpop sw donor replace).gbestFitness ≤
          (donor.particles j).pbestFitness := by
  dsimp only [exchangeSwarmParticles]
  set newParticles : Fin popSize → Particle d := fun i ↦
    match replace i with
    | some j => donor.particles j
    | none => sw.particles i
  set bestIdx := argMinFin hpop (fun i ↦ (newParticles i).pbestFitness)
  constructor
  · split_ifs with hlt
    · exact hlt.le
    · exact le_rfl
  · intro i j hrep
    have hle : (newParticles bestIdx).pbestFitness ≤ (donor.particles j).pbestFitness := by
      have h := argMinFin_le hpop (fun k ↦ (newParticles k).pbestFitness) i
      simpa [newParticles, hrep] using h
    split_ifs with hlt
    · exact hle
    · exact (le_of_not_gt hlt).trans hle

/-- Stages 3.0 and 4.1–4.2 (`main.tex:243-248, 363-378`, Equation (3)): collects the global
surrogate training dataset `Υ = [Θ₁, …, Θ_M]` across all parallel island swarms. -/
def collectGlobalTrainingData {d numSwarms popSize : ℕ}
    (ens : DistributedEnsemble d numSwarms popSize) : List (TrainingSample d) :=
  (List.finRange numSwarms).flatMap fun m ↦ (ens.swarms m).trainingBatch

/-- Every sample in the aggregated global surrogate training dataset `Υ` is box-feasible and
labeled with its exact true objective value (zero pseudo-fitness contamination). -/
theorem collectGlobalTrainingData_pure {d numSwarms popSize : ℕ}
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (ens : DistributedEnsemble d numSwarms popSize)
    (hens : EnsembleAuthentic objective box ens) :
    ∀ sample ∈ collectGlobalTrainingData ens,
      box.MemBox sample.point ∧ sample.fitness = objective sample.point := by
  intro sample hmem
  unfold collectGlobalTrainingData at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨m, _, hsm⟩
  exact (hens m).2.2.2 sample hsm

/-- Stage 5.0–5.1 (`main.tex:289, 386-393`): manager decrements the active swarm count `alive`
upon receiving a swarm termination signal. -/
def signalTermination {d numSwarms popSize : ℕ}
    (ens : DistributedEnsemble d numSwarms popSize) : DistributedEnsemble d numSwarms popSize :=
  { ens with alive := ens.alive - 1 }

/-- Starting from `alive = M`, `M` swarm termination signals bring `alive` to `0`, satisfying
the outer termination criterion `alive ≠ 0` (`main.tex:289, 294, 390`). -/
theorem signalTermination_iterate_zero {d numSwarms popSize : ℕ}
    (ens : DistributedEnsemble d numSwarms popSize) (halive : ens.alive = numSwarms) :
    ((signalTermination^[numSwarms]) ens).alive = 0 := by
  have hgen : ∀ k : ℕ, ((signalTermination^[k]) ens).alive = ens.alive - k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((signalTermination^[k]) ens).alive - 1 = ens.alive - (k + 1)
      rw [ih]
      omega
  rw [hgen numSwarms, halive, Nat.sub_self]

/-- Stage 6 (`main.tex:395`): combines island results by selecting the particle with best fitness
across all `M` swarms in the ensemble. -/
noncomputable def ensembleBest {d numSwarms popSize : ℕ} (hM : 0 < numSwarms)
    (ens : DistributedEnsemble d numSwarms popSize) : EuclideanSpace ℝ (Fin d) × ℝ :=
  let mBest := argMinFin hM (fun m ↦ (ens.swarms m).gbestFitness)
  ((ens.swarms mBest).gbest, (ens.swarms mBest).gbestFitness)

/-- Stage 6 correctness: the ensemble output `(xBest, fBest)` is box-feasible, attains exact
true fitness `fBest = objective xBest`, and dominates every swarm's global best and every
particle's personal best across the entire distributed ensemble. -/
theorem ensembleBest_authentic_and_le {d numSwarms popSize : ℕ} (hM : 0 < numSwarms)
    (objective : EuclideanSpace ℝ (Fin d) → ℝ) (box : SearchBox d)
    (ens : DistributedEnsemble d numSwarms popSize)
    (hens : EnsembleAuthentic objective box ens) :
    let res := ensembleBest hM ens
    box.MemBox res.1 ∧
      res.2 = objective res.1 ∧
      ∀ (m : Fin numSwarms) (i : Fin popSize),
        res.2 ≤ ((ens.swarms m).particles i).pbestFitness := by
  intro res
  set mBest := argMinFin hM (fun m ↦ (ens.swarms m).gbestFitness)
  obtain ⟨_, hmem, heq, _⟩ := hens mBest
  refine ⟨hmem, heq, fun m i ↦ ?_⟩
  have h1 : (ens.swarms mBest).gbestFitness ≤ (ens.swarms m).gbestFitness :=
    argMinFin_le hM (fun k ↦ (ens.swarms k).gbestFitness) m
  have h2 : (ens.swarms m).gbestFitness ≤ ((ens.swarms m).particles i).pbestFitness :=
    ((hens m).1 i).2.2.2
  exact h1.trans h2

/-- Joint non-vacuity witness instantiating the entire SD-PSO pipeline (`badlandsCmBox` in 6D,
`paperPsoCoefficients` with `α = 0.729, c₁ = c₂ = 1.4`, `M = 2` swarms of `4` particles each,
Stage 0 initialization, Stage 1 surrogate-assisted update, Stage 2 inter-swarm exchange,
Stages 3–4 global training aggregation, Stage 5 termination, and Stage 6 ensemble selection)
under `spherical` with strictly interior Table 1 parameters. -/
theorem nonvacuity_sdpso_badlands :
    ∃ (ens : DistributedEnsemble 6 2 4),
      ens.alive = 2 ∧
      EnsembleAuthentic (spherical (n := 6)) badlandsCmBox ens ∧
      ((signalTermination^[2]) ens).alive = 0 ∧
      badlandsCmBox.MemBox (ensembleBest (by norm_num : 0 < 2) ens).1 ∧
      (ensembleBest (by norm_num : 0 < 2) ens).2 =
        spherical (ensembleBest (by norm_num : 0 < 2) ens).1 ∧
      (∀ sample ∈ collectGlobalTrainingData ens,
        badlandsCmBox.MemBox sample.point ∧ sample.fitness = spherical sample.point) := by
  let policy : SurrogatePolicy :=
    { surrogateProb := 1 / 2
      surrogateInterval := 10
      swapInterval := 5
      swapProb := 1 / 2
      maxEvals := 10000 }
  let swInit0 := initSwarm (by norm_num : 0 < 4) (spherical (n := 6)) badlandsCmBox
    (fun _ ↦ badlandsCmTrueVector) (fun _ ↦ 0)
  let swInit1 := initSwarm (by norm_num : 0 < 4) (spherical (n := 6)) badlandsCmBox
    (fun _ ↦ badlandsCmLower) (fun _ ↦ 0)
  have hauth0 : SwarmAuthentic (spherical (n := 6)) badlandsCmBox swInit0 :=
    initSwarm_authentic (by norm_num : 0 < 4) (spherical (n := 6)) badlandsCmBox _ _
  have hauth1 : SwarmAuthentic (spherical (n := 6)) badlandsCmBox swInit1 :=
    initSwarm_authentic (by norm_num : 0 < 4) (spherical (n := 6)) badlandsCmBox _ _
  let swStep0 := particleStep (spherical (n := 6)) badlandsCmBox paperPsoCoefficients policy
    swInit0 0 (1 / 2) (1 / 2) (1 / 4) (1 / 10)
  have hstep0 : SwarmAuthentic (spherical (n := 6)) badlandsCmBox swStep0 :=
    particleStep_preserves_authentic (spherical (n := 6)) badlandsCmBox paperPsoCoefficients
      policy swInit0 0 (1 / 2) (1 / 2) (1 / 4) (1 / 10) hauth0
  let swExch1 := exchangeSwarmParticles (by norm_num : 0 < 4) swInit1 swStep0
    (fun i ↦ if i = 0 then some 0 else none)
  have hexch1 : SwarmAuthentic (spherical (n := 6)) badlandsCmBox swExch1 :=
    exchangeSwarmParticles_preserves_authentic (by norm_num : 0 < 4) (spherical (n := 6))
      badlandsCmBox swInit1 swStep0 _ hauth1 hstep0
  let ens : DistributedEnsemble 6 2 4 :=
    { swarms := fun m ↦ if m = 0 then swStep0 else swExch1
      alive := 2 }
  have hens : EnsembleAuthentic (spherical (n := 6)) badlandsCmBox ens := by
    intro m
    fin_cases m
    · simpa [ens] using hstep0
    · simpa [ens] using hexch1
  have hbest := ensembleBest_authentic_and_le (by norm_num : 0 < 2)
    (spherical (n := 6)) badlandsCmBox ens hens
  exact ⟨ens, rfl, hens, signalTermination_iterate_zero ens rfl, hbest.1, hbest.2.1,
    collectGlobalTrainingData_pure (spherical (n := 6)) badlandsCmBox ens hens⟩

end Papers.arxiv_2201_06843

end
