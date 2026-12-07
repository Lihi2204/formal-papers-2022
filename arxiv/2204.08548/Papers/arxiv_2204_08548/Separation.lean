module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolas Koumpis, Anastasios Tsiamis, and Dionysios Kalogerias, "State-Output Risk-Constrained
Quadratic Control of Partially Observed Linear Systems", arXiv:2204.08548 (arXiv:2204.08548v1),
https://arxiv.org/abs/2204.08548. Original paper copyright (c) 2022 Nikolas Koumpis, Anastasios
Tsiamis, and Dionysios Kalogerias, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_08548.Model

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Control-Invariance of Observation Filtrations and Estimation Errors (Lemma 2)

This module formalizes Lemma 2 (Section 3.2, `main.tex:377–379`) and Appendix 6.2 of
`arXiv:2204.08548v1`, showing that for every causal control policy `u` (and in particular every
deterministic feedback policy `u_t = π_t(y_{0:t})`), the observation filtration
`ℱ_t = σ(y_{0:t}, u_{0:t-1})` coincides with the noise-only observation filtration `σ(y^r_{0:t})`,
and consequently the estimation error `e_t`, one-step prediction error `ρ_{t+1}`, and conditional
error covariances `Σ_{t|t}`, `Σ_{t+1|t}`, `H_{t+1|t}` are invariant across policies (a.e. equal to
their noise-only counterparts) and orthogonal to `ℱ_t`-measurable controls.

It also provides a finite non-Gaussian counterexample showing that `e_t` need not be *statistically*
independent of `u_t` in general non-Gaussian systems, clarifying that the appendix proof establishes
policy invariance of `(ℱ_t, e_t, ρ_{t+1})` and orthogonality rather than full probabilistic
independence.

## Main declarations

- `Papers.arxiv_2204_08548.noiseObsFiltration_le_obsFiltration`: `σ(y^r_{0:t}) ≤ ℱ_t` for any
  control sequence `u`.
- `Papers.arxiv_2204_08548.obsFiltration_eq_noiseObsFiltration`: `ℱ_t = σ(y^r_{0:t})` for
  every causal policy `u` and all `t ≤ N`, together with measurability of `forcedStateProcess`.
- `Papers.arxiv_2204_08548.forcedOutputMap_of_policy`,
  `Papers.arxiv_2204_08548.obsFiltration_eq_noiseObsFiltration_of_policy`: deterministic
  feedback policy formulation `y^d_t = φ_t(y^r_{0:t-1})` from Appendix 6.2.
- `Papers.arxiv_2204_08548.stateEstimate_ae_eq_noiseEstimate_add_forced`,
  `Papers.arxiv_2204_08548.estError_ae_eq_noiseEstError`,
  `Papers.arxiv_2204_08548.statePredNext_ae_eq_noisePredNext_add_forced`,
  `Papers.arxiv_2204_08548.predError_ae_eq_noisePredError`: policy invariance of `e_t` and
  `ρ_{t+1}` and additive separation of state estimates.
- `Papers.arxiv_2204_08548.estErrorCov_ae_eq_noiseEstErrorCov`,
  `Papers.arxiv_2204_08548.predErrorCov_ae_eq_noisePredErrorCov`,
  `Papers.arxiv_2204_08548.crossErrorCov_ae_eq_noiseCrossErrorCov`: policy invariance of the
  conditional error covariances `Σ_{t|t}`, `Σ_{t+1|t}`, and `H_{t+1|t}`.
- `Papers.arxiv_2204_08548.integral_dotProduct_mulVec_estError_eq_zero`,
  `Papers.arxiv_2204_08548.integral_dotProduct_mulVec_predError_eq_zero`: orthogonality of
  `e_t` and `ρ_{t+1}` against `ℱ_t`-measurable vectors.
- `Papers.arxiv_2204_08548.lemma2_not_indepFun_nonGaussian_counterexample`: non-Gaussian
  counterexample to literal statistical independence between `e_0` and `u_0`.

## Source correspondence

Corresponds to Section 3.2 (Lemma 2) and Appendix 6.2 (eqs. (40)–(44)) of
`arXiv:2204.08548v1`, with the following clarifications:

- Lemma 2 states that `e_t` and `ρ_t` are "statistically independent of the controls",
  whereas Appendix 6.2 proves `ℱ_t = σ(y^r_{0:t})` (policy invariance of
  `(ℱ_t, e_t, ρ_{t+1})` and zero conditional expectation given `ℱ_t`); for non-Gaussian systems,
  `e_0` and `u_0` need not be statistically independent
  (`lemma2_not_indepFun_nonGaussian_counterexample`).
- Appendix 6.2 (`main.tex:816–835`) prints `x^r_{t+1} = A x^r_t + w_t`,
  `x^d_{t+1} = A x^d_t + u_t` (omitting `B` and shifting `w_{t+1}` to `w_t`),
  `y^r_t = C x^r_t + v_t` (using `v_t` for `ε_t`), and writes `(y_t, u_{0:t})` instead of
  `(y_t, u_{0:t-1})`; the formalization uses the exact superposition of `stateProcess` and
  `outputProcess` from `Model.lean`.
-/

public section

namespace Papers.arxiv_2204_08548

open MeasureTheory
open scoped Matrix MeasureTheory ProbabilityTheory ENNReal

section Helpers

private lemma measurable_mulVec_sep {Ω ι κ : Type*} [Fintype ι] (m : MeasurableSpace Ω)
    (M : Matrix κ ι ℝ) {f : Ω → ι → ℝ} (hf : Measurable[m] f) :
    Measurable[m] (fun ω ↦ M *ᵥ f ω) := by
  have hm : Measurable (fun v : ι → ℝ ↦ M *ᵥ v) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  exact hm.comp hf

private lemma memLp_mulVec_sep {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {μ : Measure Ω} (M : Matrix κ ι ℝ) {f : Ω → ι → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (fun ω ↦ M *ᵥ f ω) p μ := by
  rw [memLp_pi_iff] at hf ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hf j).const_mul (M i j)

private lemma condExp_congr_ae_of_eq_filtration {Ω E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m₀ m₁ m₂ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} (hm : m₁ = m₂) {f g : Ω → E} (hfg : f =ᵐ[μ] g) :
    @condExp Ω E m₁ m₀ _ _ μ f =ᵐ[μ] @condExp Ω E m₂ m₀ _ _ μ g := by
  subst hm
  exact condExp_congr_ae hfg

end Helpers

section FiltrationEquivalence

variable {Ω n m q : Type*} [Fintype n] [Fintype m]

/-- For every control sequence `u`, `forcedStateProcess A B u k` is `obsFiltration y u t`-measurable
for all `k ≤ t`. -/
theorem measurable_obsFiltration_forcedStateProcess
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (y : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) :
    ∀ {k t : ℕ}, k ≤ t → Measurable[obsFiltration y u t] (forcedStateProcess A B u k) := by
  intro k t hkt
  let mF := obsFiltration y u t
  induction k with
  | zero => exact @measurable_const (n → ℝ) Ω _ mF (0 : n → ℝ)
  | succ k ih =>
    have hkt' : k ≤ t := Nat.le_of_lt hkt
    have h1 : Measurable[mF] (fun ω ↦ A *ᵥ forcedStateProcess A B u k ω) :=
      measurable_mulVec_sep mF A (ih hkt')
    have h2 : Measurable[mF] (fun ω ↦ B *ᵥ u k ω) :=
      measurable_mulVec_sep mF B (measurable_obsFiltration_control y u hkt)
    exact @Measurable.add (n → ℝ) Ω _ _ mF (fun ω ↦ A *ᵥ forcedStateProcess A B u k ω)
      (fun ω ↦ B *ᵥ u k ω) _ h1 h2

/-- Reverse inclusion of Appendix 6.2: `σ(y^r_{0:t}) ≤ ℱ_t` for every
control sequence `u` and every `t : ℕ`. -/
theorem noiseObsFiltration_le_obsFiltration
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ) (u : ℕ → Ω → m → ℝ) (t : ℕ) :
    noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t ≤
      obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u t := by
  let x := stateProcess A B x₀ w u
  let y := outputProcess C x ε
  let yr := noiseOutputProcess C A x₀ w ε
  let mF := obsFiltration y u t
  refine iSup_le fun k ↦ ?_
  have hk : k.1 ≤ t := Nat.lt_succ_iff.mp k.2
  have hy_meas : Measurable[mF] (y k.1) := measurable_obsFiltration_output y u hk
  have hyd_meas : Measurable[mF] (forcedOutputProcess C A B u k.1) :=
    measurable_mulVec_sep mF C (measurable_obsFiltration_forcedStateProcess A B y u hk)
  have hyr_eq : yr k.1 = fun ω ↦ y k.1 ω - forcedOutputProcess C A B u k.1 ω := by
    ext ω i
    have h := congrFun (outputProcess_eq_noise_add_forced C A B x₀ w u ε k.1 ω) i
    dsimp [y, yr, x] at h ⊢
    linarith
  have hyr_meas : Measurable[mF] (yr k.1) := by
    rw [hyr_eq]
    exact @Measurable.sub (q → ℝ) Ω _ _ mF (y k.1) (forcedOutputProcess C A B u k.1) _
      hy_meas hyd_meas
  exact hyr_meas.comap_le

private theorem obsFiltration_le_and_forcedState_measurable
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hu : ∀ t < N, StronglyMeasurable[obsFiltration
      (outputProcess C (stateProcess A B x₀ w u) ε) u t] (u t)) :
    ∀ t ≤ N,
      obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u t ≤
        noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t ∧
      Measurable[noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t]
        (forcedStateProcess A B u t) ∧
      (∀ k ≤ t, Measurable[noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t]
        (forcedStateProcess A B u k)) := by
  let x := stateProcess A B x₀ w u
  let y := outputProcess C x ε
  let yr := noiseOutputProcess C A x₀ w ε
  let xd := forcedStateProcess A B u
  intro t ht
  induction t with
  | zero =>
    let m0 := noiseObsFiltration yr 0
    have hy0_eq : y 0 = yr 0 := by
      ext ω i
      simp [y, yr, x, outputProcess_apply, noiseOutputProcess_apply]
    have hy0_m : Measurable[m0] (y 0) := by
      rw [hy0_eq]
      exact measurable_noiseObsFiltration yr le_rfl
    have hle : obsFiltration y u 0 ≤ m0 :=
      @obsFiltration_le Ω m q m0 y u 0 (fun k hk ↦ Nat.le_zero.mp hk ▸ hy0_m)
        (fun k hk ↦ False.elim (Nat.not_lt_zero k hk))
    have hxd0 : Measurable[m0] (xd 0) := @measurable_const (n → ℝ) Ω _ m0 (0 : n → ℝ)
    exact ⟨hle, hxd0, fun k hk ↦ by obtain rfl : k = 0 := Nat.le_zero.mp hk; exact hxd0⟩
  | succ t ih =>
    have ht_lt : t < N := ht
    obtain ⟨hle_t, hxd_t, hxd_le_t⟩ := ih (Nat.le_of_lt ht_lt)
    let mt := noiseObsFiltration yr t
    let ms := noiseObsFiltration yr (t + 1)
    have hmono : mt ≤ ms := noiseObsFiltration_mono yr (Nat.le_succ t)
    have hu_t : Measurable[mt] (u t) := (hu t ht_lt).measurable.mono hle_t le_rfl
    have hxd_s : Measurable[mt] (xd (t + 1)) := by
      have h1 : Measurable[mt] (fun ω ↦ A *ᵥ xd t ω) := measurable_mulVec_sep mt A hxd_t
      have h2 : Measurable[mt] (fun ω ↦ B *ᵥ u t ω) := measurable_mulVec_sep mt B hu_t
      exact @Measurable.add (n → ℝ) Ω _ _ mt (fun ω ↦ A *ᵥ xd t ω) (fun ω ↦ B *ᵥ u t ω) _ h1 h2
    have hxd_s' : Measurable[ms] (xd (t + 1)) := hxd_s.mono hmono le_rfl
    have hyd_s : Measurable[ms] (forcedOutputProcess C A B u (t + 1)) :=
      measurable_mulVec_sep ms C hxd_s'
    have hy_s_eq : y (t + 1) = fun ω ↦ yr (t + 1) ω + forcedOutputProcess C A B u (t + 1) ω := by
      ext ω i
      have h := congrFun (outputProcess_eq_noise_add_forced C A B x₀ w u ε (t + 1) ω) i
      dsimp [y, yr, x] at h ⊢
      exact h
    have hy_s : Measurable[ms] (y (t + 1)) := by
      rw [hy_s_eq]
      exact @Measurable.add (q → ℝ) Ω _ _ ms (yr (t + 1)) (forcedOutputProcess C A B u (t + 1)) _
        (measurable_noiseObsFiltration yr le_rfl) hyd_s
    have hle_s : obsFiltration y u (t + 1) ≤ ms := by
      refine @obsFiltration_le Ω m q ms y u (t + 1) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · exact ((measurable_obsFiltration_output y u (Nat.lt_succ_iff.mp hlt)).mono
            (hle_t.trans hmono) le_rfl)
        · exact hy_s
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact ((measurable_obsFiltration_control y u hlt).mono (hle_t.trans hmono) le_rfl)
        · exact hu_t.mono hmono le_rfl
    refine ⟨hle_s, hxd_s', fun k hk ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact (hxd_le_t k (Nat.lt_succ_iff.mp hlt)).mono hmono le_rfl
    · exact hxd_s'

/-- **Filtration equivalence (Appendix 6.2, eq. (44))**: for every causal control policy
`u` and all `t ≤ N`, `obsFiltration y u t = noiseObsFiltration yr t`. -/
theorem obsFiltration_eq_noiseObsFiltration
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hu : ∀ t < N, StronglyMeasurable[obsFiltration
      (outputProcess C (stateProcess A B x₀ w u) ε) u t] (u t)) :
    ∀ t ≤ N,
      obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u t =
        noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t := fun t ht ↦
  le_antisymm (obsFiltration_le_and_forcedState_measurable A B C hu t ht).1
    (noiseObsFiltration_le_obsFiltration A B C x₀ w ε u t)

/-- Measurability of the control-forced state trajectory `x^d_t` w.r.t. `σ(y^r_{0:t-1})` (and
hence `σ(y^r_{0:t})`) for causal policies. -/
theorem measurable_noiseObsFiltration_forcedStateProcess
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hu : ∀ t < N, StronglyMeasurable[obsFiltration
      (outputProcess C (stateProcess A B x₀ w u) ε) u t] (u t)) :
    ∀ t ≤ N,
      Measurable[noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t]
        (forcedStateProcess A B u t) :=
  fun t ht ↦ (obsFiltration_le_and_forcedState_measurable A B C hu t ht).2.1

/-- For every causal policy and every `t < N`, `x^d_{t+1}` is already `σ(y^r_{0:t})`-measurable. -/
theorem measurable_noiseObsFiltration_forcedStateProcess_succ
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hu : ∀ t < N, StronglyMeasurable[obsFiltration
      (outputProcess C (stateProcess A B x₀ w u) ε) u t] (u t))
    {t : ℕ} (ht : t < N) :
    Measurable[noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t]
      (forcedStateProcess A B u (t + 1)) := by
  let mt := noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t
  have h1 : Measurable[mt] (fun ω ↦ A *ᵥ forcedStateProcess A B u t ω) :=
    measurable_mulVec_sep mt A (measurable_noiseObsFiltration_forcedStateProcess A B C hu t ht.le)
  have hu_t : Measurable[mt] (u t) := by
    change Measurable[noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t] (u t)
    rw [← obsFiltration_eq_noiseObsFiltration A B C hu t ht.le]
    exact (hu t ht).measurable
  have h2 : Measurable[mt] (fun ω ↦ B *ᵥ u t ω) := measurable_mulVec_sep mt B hu_t
  exact @Measurable.add (n → ℝ) Ω _ _ mt (fun ω ↦ A *ᵥ forcedStateProcess A B u t ω)
    (fun ω ↦ B *ᵥ u t ω) _ h1 h2

end FiltrationEquivalence

section DeterministicPolicyMaps

variable {Ω n m q : Type*} [Fintype n] [Fintype m]

/-- Deterministic path maps `(x^d_t, y^d_t)` as functions of the noise-only output history
`y^r_{0:t-1}` induced by a deterministic feedback policy `u_t = π_t(y_{0:t})`. -/
@[expose] def forcedPairMapOfPolicy (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (π : ∀ t : ℕ, (Fin (t + 1) → q → ℝ) → (m → ℝ)) :
    ∀ t : ℕ, (Fin t → q → ℝ) → (n → ℝ) × (Fin (t + 1) → q → ℝ)
  | 0 => fun _ ↦ (0, fun _ ↦ 0)
  | t + 1 => fun yrHist ↦
    let prev := forcedPairMapOfPolicy A B C π t (fun k : Fin t ↦ yrHist k.castSucc)
    let xdPrev := prev.1
    let ydPrev := prev.2
    let yPrefix : Fin (t + 1) → q → ℝ := fun k ↦ yrHist k + ydPrev k
    let uVal := π t yPrefix
    let xdNext := A *ᵥ xdPrev + B *ᵥ uVal
    let ydNext := C *ᵥ xdNext
    (xdNext, Fin.snoc ydPrev ydNext)

/-- Deterministic forced output map `φ_t(y^r_{0:t-1}) = C x^d_t` from Appendix 6.2. -/
@[expose] def forcedOutputMapOfPolicy (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (π : ∀ t : ℕ, (Fin (t + 1) → q → ℝ) → (m → ℝ)) (t : ℕ) (yrHist : Fin t → q → ℝ) :
    q → ℝ :=
  (forcedPairMapOfPolicy A B C π t yrHist).2 ⟨t, Nat.lt_succ_self t⟩

/-- Factorization of closed-loop trajectories under a deterministic feedback policy
`u_t = π_t(y_{0:t})` as deterministic maps of `y^r_{0:t-1}`. -/
theorem forcedState_and_output_eq_map_of_policy
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    (π : ∀ t : ℕ, (Fin (t + 1) → q → ℝ) → (m → ℝ))
    (u : ℕ → Ω → m → ℝ)
    (hu : ∀ t ω, u t ω =
      π t (fun k : Fin (t + 1) ↦ outputProcess C (stateProcess A B x₀ w u) ε k.1 ω)) :
    ∀ t ω,
      forcedStateProcess A B u t ω =
        (forcedPairMapOfPolicy A B C π t
          (fun k : Fin t ↦ noiseOutputProcess C A x₀ w ε k.1 ω)).1 ∧
      (∀ k : Fin (t + 1),
        forcedOutputProcess C A B u k.1 ω =
          (forcedPairMapOfPolicy A B C π t
            (fun j : Fin t ↦ noiseOutputProcess C A x₀ w ε j.1 ω)).2 k) := by
  intro t ω
  induction t with
  | zero =>
    refine ⟨rfl, fun k ↦ ?_⟩
    obtain ⟨k, hk⟩ := k
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simp [forcedPairMapOfPolicy, forcedOutputProcess_apply]
  | succ t ih =>
    obtain ⟨ih_x, ih_y⟩ := ih
    have hy_prefix :
        (fun k : Fin (t + 1) ↦ outputProcess C (stateProcess A B x₀ w u) ε k.1 ω) =
        fun k : Fin (t + 1) ↦
          noiseOutputProcess C A x₀ w ε k.1 ω +
            (forcedPairMapOfPolicy A B C π t
              (fun j : Fin t ↦ noiseOutputProcess C A x₀ w ε j.1 ω)).2 k := by
      ext k i
      have hsplit := congrFun (outputProcess_eq_noise_add_forced C A B x₀ w u ε k.1 ω) i
      rw [ih_y k] at hsplit
      exact hsplit
    have hut : u t ω =
        π t (fun k : Fin (t + 1) ↦
          noiseOutputProcess C A x₀ w ε k.1 ω +
            (forcedPairMapOfPolicy A B C π t
              (fun j : Fin t ↦ noiseOutputProcess C A x₀ w ε j.1 ω)).2 k) := by
      rw [hu t ω, hy_prefix]
    have hxd_eq :
        forcedStateProcess A B u (t + 1) ω =
          (forcedPairMapOfPolicy A B C π (t + 1)
            (fun k : Fin (t + 1) ↦ noiseOutputProcess C A x₀ w ε k.1 ω)).1 := by
      simp only [forcedStateProcess_succ, forcedPairMapOfPolicy, Fin.val_castSucc]
      rw [← ih_x, ← hut]
    refine ⟨hxd_eq, fun k ↦ ?_⟩
    induction k using Fin.lastCases with
    | last =>
      simp only [forcedPairMapOfPolicy, Fin.val_last, Fin.snoc_last, forcedOutputProcess_apply]
      change C *ᵥ forcedStateProcess A B u (t + 1) ω =
        C *ᵥ (forcedPairMapOfPolicy A B C π (t + 1)
          (fun k : Fin (t + 1) ↦ noiseOutputProcess C A x₀ w ε k.1 ω)).1
      rw [hxd_eq]
    | cast j =>
      simp only [forcedPairMapOfPolicy, Fin.val_castSucc, Fin.snoc_castSucc]
      exact ih_y j

/-- Measurable deterministic policy specialization of Lemma 2 (Appendix 6.2):
when `u_t = π_t(y_{0:t})` with measurable `π_t`, `u` is causal and `ℱ_t = σ(y^r_{0:t})`. -/
theorem obsFiltration_eq_noiseObsFiltration_of_policy
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ε : ℕ → Ω → q → ℝ)
    (π : ∀ t : ℕ, (Fin (t + 1) → q → ℝ) → (m → ℝ))
    (hπ : ∀ t, Measurable (π t)) (u : ℕ → Ω → m → ℝ)
    (hu : ∀ t ω, u t ω =
      π t (fun k : Fin (t + 1) ↦ outputProcess C (stateProcess A B x₀ w u) ε k.1 ω)) :
    (∀ t, StronglyMeasurable[obsFiltration
      (outputProcess C (stateProcess A B x₀ w u) ε) u t] (u t)) ∧
    (∀ t, obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u t =
      noiseObsFiltration (noiseOutputProcess C A x₀ w ε) t) := by
  let y := outputProcess C (stateProcess A B x₀ w u) ε
  have hu_sm : ∀ t, StronglyMeasurable[obsFiltration y u t] (u t) := fun t ↦ by
    have hfun : u t = π t ∘ fun ω (k : Fin (t + 1)) ↦ y k.1 ω := by
      ext ω i; exact congrFun (hu t ω) i
    rw [hfun]
    have hhist : Measurable[obsFiltration y u t] (fun ω (k : Fin (t + 1)) ↦ y k.1 ω) :=
      @Measurable.of_eval Ω (Fin (t + 1)) (fun _ ↦ q → ℝ) (obsFiltration y u t)
        (fun _ ↦ inferInstance) _ fun k ↦
          measurable_obsFiltration_output y u (Nat.lt_succ_iff.mp k.2)
    exact ((hπ t).comp hhist).stronglyMeasurable
  exact ⟨hu_sm, fun t ↦ obsFiltration_eq_noiseObsFiltration A B C (fun k _ ↦ hu_sm k) t le_rfl⟩

end DeterministicPolicyMaps

section PolicyInvariance

variable {Ω n m q : Type*} [m₀ : MeasurableSpace Ω] [Fintype n] [Fintype m] [Fintype q]

omit [Fintype q] in
/-- Additive separation of the MMSE state estimate:
`x̂_{t|t} = x̂^r_{t|t} + x^d_t` a.e. for every causal control policy `u`. -/
theorem stateEstimate_ae_eq_noiseEstimate_add_forced
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ)
    (hu : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N) :
    ∀ t ≤ N,
      stateEstimate μ
        (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t =ᵐ[μ]
      fun ω ↦
        stateEstimate μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
          (noiseStateProcess A x₀ w) t ω +
        forcedStateProcess A B u t ω := by
  let x := stateProcess A B x₀ w u
  let y := outputProcess C x ε
  let ℱ := obsFiltration y u
  let xr := noiseStateProcess A x₀ w
  let yr := noiseOutputProcess C A x₀ w ε
  let ℱr := noiseObsFiltration yr
  let xd := forcedStateProcess A B u
  have hfilt := admissible_filtrations_le_and_measurable A B C hx₀_meas
    (fun t _ ↦ hw_meas t) (fun t _ ↦ hε_meas t) (fun t ht ↦ (hu t ht).1)
  have hx_L2 := memLp_stateProcess A B C hx₀_L2 hw_L2 hu
  have hxr_L2 : ∀ t ≤ N, MemLp (xr t) 2 μ := by
    have h0_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w 0) ε) 0 N :=
      fun _ _ ↦ ⟨stronglyMeasurable_const,
        show MemLp (fun _ : Ω ↦ (0 : m → ℝ)) 2 μ from MemLp.zero⟩
    have hx0_L2 := memLp_stateProcess A B C hx₀_L2 hw_L2 h0_adm
    intro t ht
    have hxeq : xr t = stateProcess A B x₀ w 0 t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        ext ω i
        change (A *ᵥ xr t ω + w (t + 1) ω) i =
          (A *ᵥ stateProcess A B x₀ w 0 t ω + B *ᵥ (0 : ℕ → Ω → m → ℝ) t ω + w (t + 1) ω) i
        rw [ih (Nat.le_of_lt ht)]
        simp
    rw [hxeq]; exact hx0_L2 t ht
  intro t ht
  have hℱ_eq : ℱ t = ℱr t := obsFiltration_eq_noiseObsFiltration A B C (fun k hk ↦ (hu k hk).1) t ht
  have hℱr_le : ℱr t ≤ m₀ := hℱ_eq ▸ (hfilt t ht).1
  have hxd_sm : StronglyMeasurable[ℱr t] (xd t) :=
    (measurable_noiseObsFiltration_forcedStateProcess A B C
      (fun k hk ↦ (hu k hk).1) t ht).stronglyMeasurable
  have hxd_L2 : MemLp (xd t) 2 μ := by
    have hxd_eq : xd t = fun ω ↦ x t ω - xr t ω := by
      ext ω i; have h := congrFun (stateProcess_eq_noise_add_forced A B x₀ w u t ω) i
      dsimp [x, xr, xd] at h ⊢; linarith
    rw [hxd_eq]; exact (hx_L2 t ht).sub (hxr_L2 t ht)
  have hx_split : x t = fun ω ↦ xr t ω + xd t ω := by
    ext ω i; exact congrFun (stateProcess_eq_noise_add_forced A B x₀ w u t ω) i
  have h1 : μ[x t | ℱ t] =ᵐ[μ] μ[fun ω ↦ xr t ω + xd t ω | ℱr t] :=
    condExp_congr_ae_of_eq_filtration (m₀ := m₀) (μ := μ) hℱ_eq (Filter.EventuallyEq.of_eq hx_split)
  have h2 : μ[fun ω ↦ xr t ω + xd t ω | ℱr t] =ᵐ[μ] μ[xr t | ℱr t] + μ[xd t | ℱr t] :=
    condExp_add ((hxr_L2 t ht).integrable one_le_two) (hxd_L2.integrable one_le_two) (ℱr t)
  have h3 : μ[xd t | ℱr t] = xd t :=
    condExp_of_stronglyMeasurable hℱr_le hxd_sm (hxd_L2.integrable one_le_two)
  filter_upwards [h1, h2] with ω ha hb
  simp only [stateEstimate_def] at ha hb ⊢
  rw [ha, hb, Pi.add_apply, h3]

omit [Fintype q] in
/-- **Policy invariance of the estimation error `e_t` (Lemma 2)**: for every causal policy `u`
and `t ≤ N`, `e_t` agrees a.e. with `e^r_t = x^r_t - E[x^r_t | σ(y^r_{0:t})]`. -/
theorem estError_ae_eq_noiseEstError
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ)
    (hu : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N) :
    ∀ t ≤ N,
      estError μ
        (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t =ᵐ[μ]
      estError μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t := by
  intro t ht
  have hsep := stateEstimate_ae_eq_noiseEstimate_add_forced A B C hx₀_meas hw_meas hε_meas
    hx₀_L2 hw_L2 hu t ht
  filter_upwards [hsep] with ω hω
  simp only [estError_def] at hω ⊢
  rw [hω, stateProcess_eq_noise_add_forced]
  ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

omit [Fintype q] in
/-- Additive separation of the one-step state prediction:
`x̂_{t+1|t} = x̂^r_{t+1|t} + x^d_{t+1}` a.e. for every causal control policy `u` and `t < N`. -/
theorem statePredNext_ae_eq_noisePredNext_add_forced
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ)
    (hu : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N) :
    ∀ t < N,
      statePredNext μ
        (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t =ᵐ[μ]
      fun ω ↦
        statePredNext μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
          (noiseStateProcess A x₀ w) t ω +
        forcedStateProcess A B u (t + 1) ω := by
  let x := stateProcess A B x₀ w u
  let y := outputProcess C x ε
  let ℱ := obsFiltration y u
  let xr := noiseStateProcess A x₀ w
  let yr := noiseOutputProcess C A x₀ w ε
  let ℱr := noiseObsFiltration yr
  let xd := forcedStateProcess A B u
  have hfilt := admissible_filtrations_le_and_measurable A B C hx₀_meas
    (fun t _ ↦ hw_meas t) (fun t _ ↦ hε_meas t) (fun t ht ↦ (hu t ht).1)
  have hx_L2 := memLp_stateProcess A B C hx₀_L2 hw_L2 hu
  have hxr_L2 : ∀ t ≤ N, MemLp (xr t) 2 μ := by
    have h0_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w 0) ε) 0 N :=
      fun _ _ ↦ ⟨stronglyMeasurable_const,
        show MemLp (fun _ : Ω ↦ (0 : m → ℝ)) 2 μ from MemLp.zero⟩
    have hx0_L2 := memLp_stateProcess A B C hx₀_L2 hw_L2 h0_adm
    intro t ht
    have hxeq : xr t = stateProcess A B x₀ w 0 t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        ext ω i
        change (A *ᵥ xr t ω + w (t + 1) ω) i =
          (A *ᵥ stateProcess A B x₀ w 0 t ω + B *ᵥ (0 : ℕ → Ω → m → ℝ) t ω + w (t + 1) ω) i
        rw [ih (Nat.le_of_lt ht)]
        simp
    rw [hxeq]; exact hx0_L2 t ht
  intro t ht
  have hℱ_eq : ℱ t = ℱr t :=
    obsFiltration_eq_noiseObsFiltration A B C (fun k hk ↦ (hu k hk).1) t ht.le
  have hℱr_le : ℱr t ≤ m₀ := hℱ_eq ▸ (hfilt t ht.le).1
  have hxd_sm : StronglyMeasurable[ℱr t] (xd (t + 1)) :=
    (measurable_noiseObsFiltration_forcedStateProcess_succ A B C
      (fun k hk ↦ (hu k hk).1) ht).stronglyMeasurable
  have hxd_L2 : MemLp (xd (t + 1)) 2 μ := by
    have hxd_eq : xd (t + 1) = fun ω ↦ x (t + 1) ω - xr (t + 1) ω := by
      ext ω i; have h := congrFun (stateProcess_eq_noise_add_forced A B x₀ w u (t + 1) ω) i
      dsimp [x, xr, xd] at h ⊢; linarith
    rw [hxd_eq]; exact (hx_L2 (t + 1) ht).sub (hxr_L2 (t + 1) ht)
  have hx_split : x (t + 1) = fun ω ↦ xr (t + 1) ω + xd (t + 1) ω := by
    ext ω i; exact congrFun (stateProcess_eq_noise_add_forced A B x₀ w u (t + 1) ω) i
  have h1 : μ[x (t + 1) | ℱ t] =ᵐ[μ] μ[fun ω ↦ xr (t + 1) ω + xd (t + 1) ω | ℱr t] :=
    condExp_congr_ae_of_eq_filtration (m₀ := m₀) (μ := μ) hℱ_eq (Filter.EventuallyEq.of_eq hx_split)
  have h2 : μ[fun ω ↦ xr (t + 1) ω + xd (t + 1) ω | ℱr t] =ᵐ[μ]
      μ[xr (t + 1) | ℱr t] + μ[xd (t + 1) | ℱr t] :=
    condExp_add ((hxr_L2 (t + 1) ht).integrable one_le_two) (hxd_L2.integrable one_le_two) (ℱr t)
  have h3 : μ[xd (t + 1) | ℱr t] = xd (t + 1) :=
    condExp_of_stronglyMeasurable hℱr_le hxd_sm (hxd_L2.integrable one_le_two)
  filter_upwards [h1, h2] with ω ha hb
  simp only [statePredNext_def] at ha hb ⊢
  rw [ha, hb, Pi.add_apply, h3]

omit [Fintype q] in
/-- **Policy invariance of the prediction error `ρ_{t+1}` (Lemma 2)**: for every causal policy `u`
and `t < N`, `ρ_{t+1}` agrees a.e. with the noise-only prediction error `ρ^r_{t+1}`. -/
theorem predError_ae_eq_noisePredError
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ)
    (hu : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N) :
    ∀ t < N,
      predError μ
        (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t =ᵐ[μ]
      predError μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t := by
  intro t ht
  have hsep := statePredNext_ae_eq_noisePredNext_add_forced A B C hx₀_meas hw_meas hε_meas
    hx₀_L2 hw_L2 hu t ht
  filter_upwards [hsep] with ω hω
  simp only [predError_def] at hω ⊢
  rw [hω, stateProcess_eq_noise_add_forced]
  ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

omit [Fintype q] in
/-- **Policy invariance of conditional estimation error covariance `Σ_{t|t}`**: for any causal
policy `u` and `t ≤ N`, `estErrorCov μ ℱ x t =ᵐ[μ] estErrorCov μ ℱr xr t`. -/
theorem estErrorCov_ae_eq_noiseEstErrorCov
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ)
    (hu : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N) :
    ∀ t ≤ N,
      estErrorCov μ
        (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t =ᵐ[μ]
      estErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t := by
  intro t ht
  have he := estError_ae_eq_noiseEstError A B C hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hu t ht
  have hℱ := obsFiltration_eq_noiseObsFiltration A B C (fun k hk ↦ (hu k hk).1) t ht
  have hcoord : ∀ i j : n,
      (fun ω ↦ estErrorCov μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t ω i j) =ᵐ[μ]
      fun ω ↦ estErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t ω i j := fun i j ↦ by
    have hprod : (fun ω ↦ estError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) t ω i *
        estError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) t ω j) =ᵐ[μ]
        fun ω ↦ estError μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
          (noiseStateProcess A x₀ w) t ω i *
        estError μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
          (noiseStateProcess A x₀ w) t ω j := by
      filter_upwards [he] with ω hω; rw [hω]
    simpa [estErrorCov_apply] using
      condExp_congr_ae_of_eq_filtration (m₀ := m₀) (μ := μ) hℱ hprod
  have hall : ∀ᵐ ω ∂μ, ∀ i j : n,
      estErrorCov μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t ω i j =
      estErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t ω i j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcoord i j
  filter_upwards [hall] with ω hω
  ext i j; exact hω i j

omit [Fintype q] in
/-- **Policy invariance of conditional predicted error covariance `Σ_{t+1|t}`**: for any causal
policy `u` and `t < N`, `predErrorCov μ ℱ x t =ᵐ[μ] predErrorCov μ ℱr xr t`. -/
theorem predErrorCov_ae_eq_noisePredErrorCov
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ)
    (hu : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N) :
    ∀ t < N,
      predErrorCov μ
        (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t =ᵐ[μ]
      predErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t := by
  intro t ht
  have he := estError_ae_eq_noiseEstError A B C hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hu (t + 1) ht
  have hℱ := obsFiltration_eq_noiseObsFiltration A B C (fun k hk ↦ (hu k hk).1) t ht.le
  have hcoord : ∀ i j : n,
      (fun ω ↦ predErrorCov μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t ω i j) =ᵐ[μ]
      fun ω ↦ predErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t ω i j := fun i j ↦ by
    have hprod : (fun ω ↦ estError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) (t + 1) ω i *
        estError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) (t + 1) ω j) =ᵐ[μ]
        fun ω ↦ estError μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
          (noiseStateProcess A x₀ w) (t + 1) ω i *
        estError μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
          (noiseStateProcess A x₀ w) (t + 1) ω j := by
      filter_upwards [he] with ω hω; rw [hω]
    simpa [predErrorCov_apply] using
      condExp_congr_ae_of_eq_filtration (m₀ := m₀) (μ := μ) hℱ hprod
  have hall : ∀ᵐ ω ∂μ, ∀ i j : n,
      predErrorCov μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t ω i j =
      predErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t ω i j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcoord i j
  filter_upwards [hall] with ω hω
  ext i j; exact hω i j

omit [Fintype q] in
/-- **Policy invariance of conditional cross error covariance `H_{t+1|t}`**: for any causal
policy `u` and `t < N`, `crossErrorCov μ ℱ x t =ᵐ[μ] crossErrorCov μ ℱr xr t`. -/
theorem crossErrorCov_ae_eq_noiseCrossErrorCov
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {x₀ : Ω → n → ℝ} {w : ℕ → Ω → n → ℝ} {ε : ℕ → Ω → q → ℝ} {u : ℕ → Ω → m → ℝ} {N : ℕ}
    (hx₀_meas : Measurable x₀) (hw_meas : ∀ t, Measurable (w t)) (hε_meas : ∀ t, Measurable (ε t))
    (hx₀_L2 : MemLp x₀ 2 μ) (hw_L2 : ∀ t ∈ Set.Icc 1 N, MemLp (w t) 2 μ)
    (hu : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u N) :
    ∀ t < N,
      crossErrorCov μ
        (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t =ᵐ[μ]
      crossErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t := by
  intro t ht
  have he := estError_ae_eq_noiseEstError A B C hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hu (t + 1) ht
  have hρ := predError_ae_eq_noisePredError A B C hx₀_meas hw_meas hε_meas hx₀_L2 hw_L2 hu t ht
  have hℱ := obsFiltration_eq_noiseObsFiltration A B C (fun k hk ↦ (hu k hk).1) t ht.le
  have hcoord : ∀ i j : n,
      (fun ω ↦ crossErrorCov μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t ω i j) =ᵐ[μ]
      fun ω ↦ crossErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t ω i j := fun i j ↦ by
    have hprod : (fun ω ↦ estError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) (t + 1) ω i *
        predError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) t ω j) =ᵐ[μ]
        fun ω ↦ estError μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
          (noiseStateProcess A x₀ w) (t + 1) ω i *
        predError μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
          (noiseStateProcess A x₀ w) t ω j := by
      filter_upwards [he, hρ] with ω h1 h2; rw [h1, h2]
    simpa [crossErrorCov_apply] using
      condExp_congr_ae_of_eq_filtration (m₀ := m₀) (μ := μ) hℱ hprod
  have hall : ∀ᵐ ω ∂μ, ∀ i j : n,
      crossErrorCov μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) t ω i j =
      crossErrorCov μ (noiseObsFiltration (noiseOutputProcess C A x₀ w ε))
        (noiseStateProcess A x₀ w) t ω i j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcoord i j
  filter_upwards [hall] with ω hω
  ext i j; exact hω i j

omit [Fintype q] in
/-- Orthogonality of estimation error `e_t` against `ℱ_t`-measurable controls/vectors `z ∈ L²`. -/
theorem integral_dotProduct_mulVec_estError_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {x : ℕ → Ω → n → ℝ} {t : ℕ} {z : Ω → n → ℝ}
    (hℱ : ℱ t ≤ m₀) (hz_meas : StronglyMeasurable[ℱ t] z) (hz : MemLp z 2 μ)
    (hx : MemLp (x t) 2 μ) (M : Matrix n n ℝ) :
    ∫ ω, z ω ⬝ᵥ (M *ᵥ estError μ ℱ x t ω) ∂μ = 0 := by
  have hcond := condExp_dotProduct_mulVec_estError (ℱ := ℱ) hz_meas hz hx M
  rw [← integral_condExp hℱ, integral_congr_ae hcond]
  exact integral_zero _ _

omit [Fintype q] in
/-- Orthogonality of one-step prediction error `ρ_{t+1}` against `ℱ_t`-measurable
vectors `z ∈ L²`. -/
theorem integral_dotProduct_mulVec_predError_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {x : ℕ → Ω → n → ℝ} {t : ℕ} {z : Ω → n → ℝ}
    (hℱ : ℱ t ≤ m₀) (hz_meas : StronglyMeasurable[ℱ t] z) (hz : MemLp z 2 μ)
    (hx : MemLp (x (t + 1)) 2 μ) (M : Matrix n n ℝ) :
    ∫ ω, z ω ⬝ᵥ (M *ᵥ predError μ ℱ x t ω) ∂μ = 0 := by
  have he_int : Integrable (predError μ ℱ x t) μ := (memLp_predError hx).integrable one_le_two
  have hz_c := memLp_pi_iff.mp hz
  have hMρ_L2 : MemLp (fun ω ↦ M *ᵥ predError μ ℱ x t ω) 2 μ :=
    memLp_mulVec_sep M (memLp_predError hx)
  have hMρ_c := memLp_pi_iff.mp hMρ_L2
  have hterm_int : ∀ i : n, Integrable (fun ω ↦ z ω i * (M *ᵥ predError μ ℱ x t ω) i) μ :=
    fun i ↦ (hz_c i).integrable_mul (hMρ_c i)
  have hρ_zero : μ[predError μ ℱ x t | ℱ t] =ᵐ[μ] 0 :=
    condExp_predError ℱ x t (hx.integrable one_le_two)
  have hρ_coord_zero : ∀ j : n, μ[fun ω ↦ predError μ ℱ x t ω j | ℱ t] =ᵐ[μ] 0 := fun j ↦ by
    have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp_condExp_comm
      (m := ℱ t) he_int
    refine hc.symm.trans ?_; filter_upwards [hρ_zero] with ω hω; simp [hω]
  have hMρ_zero : ∀ i : n, μ[fun ω ↦ (M *ᵥ predError μ ℱ x t ω) i | ℱ t] =ᵐ[μ] 0 := fun i ↦ by
    have hfun : (fun ω ↦ (M *ᵥ predError μ ℱ x t ω) i) =
        ∑ j : n, fun ω ↦ M i j * predError μ ℱ x t ω j := by
      ext ω; simp [Matrix.mulVec, dotProduct]
    rw [hfun]
    refine (condExp_finsetSum (fun j _ ↦
      ((memLp_pi_iff.mp (memLp_predError hx) j).integrable one_le_two).const_mul (M i j))
      (ℱ t)).trans ?_
    have hj : ∀ j : n, μ[fun ω ↦ M i j * predError μ ℱ x t ω j | ℱ t] =ᵐ[μ] 0 := fun j ↦
      (condExp_smul (M i j) (fun ω ↦ predError μ ℱ x t ω j) (ℱ t)).trans
        (by filter_upwards [hρ_coord_zero j] with ω hω; simp [hω])
    filter_upwards [ae_all_iff.mpr hj] with ω hω; simp [Finset.sum_apply, hω]
  have hterm_zero : ∀ i : n, μ[fun ω ↦ z ω i * (M *ᵥ predError μ ℱ x t ω) i | ℱ t] =ᵐ[μ] 0 :=
    fun i ↦
      (condExp_mul_of_stronglyMeasurable_left ((continuous_apply i).comp_stronglyMeasurable hz_meas)
        (hterm_int i) ((hMρ_c i).integrable one_le_two)).trans
        (by filter_upwards [hMρ_zero i] with ω hω; simp [hω])
  have hfun : (fun ω ↦ z ω ⬝ᵥ (M *ᵥ predError μ ℱ x t ω)) =
      ∑ i : n, fun ω ↦ z ω i * (M *ᵥ predError μ ℱ x t ω) i := by
    ext ω; simp [dotProduct]
  have hcond : μ[fun ω ↦ z ω ⬝ᵥ (M *ᵥ predError μ ℱ x t ω) | ℱ t] =ᵐ[μ] 0 := by
    rw [hfun]
    refine (condExp_finsetSum (fun i _ ↦ hterm_int i) (ℱ t)).trans ?_
    filter_upwards [ae_all_iff.mpr hterm_zero] with ω hω; simp [Finset.sum_apply, hω]
  rw [← integral_condExp hℱ, integral_congr_ae hcond]
  exact integral_zero _ _

end PolicyInvariance

section NonGaussianCounterexample

private noncomputable def uniformBool : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

private lemma isProb_uniformBool : IsProbabilityMeasure uniformBool := by
  refine ⟨?_⟩
  simp only [uniformBool, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private lemma integral_uniformBool (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBool = (1 / 2 : ℝ) * (f true + f false) := by
  simp only [uniformBool, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]

/-- Non-Gaussian counterexample to literal statistical independence in Lemma 2
(Section 3.2, `main.tex:378`):
for independent Bernoulli(1/2) initial state `x_0 ∈ {0, 1}` and output noise `ε_0 ∈ {0, 1}` with
`y_0 = x_0 + ε_0` and feedback control `u_0 = y_0`, the estimation error `e_0` is identically `0`
on `{u_0 = 0}` (measure `1/4`) while `P(e_0 = 0) = 1/2`, so `¬ (e_0 ⟂ᵢ[μ] u_0)`. -/
theorem lemma2_not_indepFun_nonGaussian_counterexample :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B C : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Ω → Fin 1 → ℝ)
      (w : ℕ → Ω → Fin 1 → ℝ) (ε u : ℕ → Ω → Fin 1 → ℝ),
      C ≠ 0 ∧
      Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (ε t)) ∧
      HasFiniteFourthMoment μ x₀ ∧
      (∀ t, HasFiniteFourthMoment μ (w t)) ∧
      (∀ t, HasFiniteFourthMoment μ (ε t)) ∧
      IsNoiseProcessIndependent μ x₀ w ε ∧
      IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u 1 ∧
      ¬ (estError μ
        (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) 0 ⟂ᵢ[μ] u 0) := by
  let _ : MeasurableSpace Bool := ⊤
  have : IsProbabilityMeasure uniformBool := isProb_uniformBool
  let μ : Measure (Bool × Bool) := uniformBool.prod uniformBool
  have hμ_prob : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x₀ : Bool × Bool → Fin 1 → ℝ := fun ω _ ↦ if ω.1 then 1 else 0
  let w : ℕ → Bool × Bool → Fin 1 → ℝ := 0
  let ε : ℕ → Bool × Bool → Fin 1 → ℝ := fun t ω _ ↦ if t = 0 ∧ ω.2 then 1 else 0
  let u : ℕ → Bool × Bool → Fin 1 → ℝ := fun t ω ↦
    if t = 0 then fun _ ↦ (if ω.1 then 1 else 0) + (if ω.2 then 1 else 0) else 0
  have hind : IsNoiseProcessIndependent μ x₀ w ε := by
    rw [isNoiseProcessIndependent_iff, ProbabilityTheory.iIndep_iff]
    intro s f hf
    have hprod : ProbabilityTheory.IndepFun (Prod.fst : Bool × Bool → Bool) Prod.snd μ :=
      ProbabilityTheory.indepFun_prod measurable_id measurable_id
    have hind_σ := (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp hprod
    have hbot : ∀ k : Option ℕ, k ≠ none → k ≠ some 0 →
        Option.elim k (MeasurableSpace.comap x₀ inferInstance)
          (fun t ↦ MeasurableSpace.comap (fun ω ↦ (w t ω, ε t ω)) inferInstance) = ⊥ := by
      intro k hk0 hks0
      cases k with
      | none => exact absurd rfl hk0
      | some t =>
        have ht0 : t ≠ 0 := fun h ↦ hks0 (congrArg some h)
        have hconst : (fun ω : Bool × Bool ↦ (w t ω, ε t ω)) = fun _ ↦ (0, 0) := by
          ext ω <;> simp [w, ε, ht0]
        change MeasurableSpace.comap (fun ω : Bool × Bool ↦ (w t ω, ε t ω)) inferInstance = ⊥
        rw [hconst]
        ext S
        simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.measurableSet_bot_iff]
        constructor
        · rintro ⟨U, _, rfl⟩
          by_cases hU : (0, 0) ∈ U <;> [right; left] <;> ext ω <;> simp [hU]
        · rintro (rfl | rfl)
          · exact ⟨∅, MeasurableSet.empty, by simp⟩
          · exact ⟨Set.univ, MeasurableSet.univ, by simp⟩
    have huniv : ∀ k ∈ s, k ≠ none → k ≠ some 0 → f k = Set.univ ∨ f k = ∅ := by
      intro k hk hk0 hks0
      have hm := hf k hk
      rw [hbot k hk0 hks0, MeasurableSpace.measurableSet_bot_iff] at hm
      exact hm.symm
    by_cases hem : ∃ k ∈ s, k ≠ none ∧ k ≠ some 0 ∧ f k = ∅
    · obtain ⟨k, hks, hk0, hks0, hfk⟩ := hem
      have hinter : (⋂ i ∈ s, f i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have := Set.mem_iInter₂.mp hω k hks; simp [hfk] at this
      rw [hinter, measure_empty, Finset.prod_eq_zero hks (by simp [hfk])]
    · have huniv' : ∀ k ∈ s, k ≠ none → k ≠ some 0 → f k = Set.univ := fun k hks hk0 hks0 ↦
        (huniv k hks hk0 hks0).resolve_right fun h ↦ hem ⟨k, hks, hk0, hks0, h⟩
      have hnone_le : MeasurableSpace.comap x₀ inferInstance ≤
          MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) inferInstance := by
        change MeasurableSpace.comap
          ((fun (b : Bool) (_ : Fin 1) ↦ if b then (1 : ℝ) else 0) ∘ Prod.fst) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
      have hzero_le : MeasurableSpace.comap (fun ω ↦ (w 0 ω, ε 0 ω)) inferInstance ≤
          MeasurableSpace.comap (Prod.snd : Bool × Bool → Bool) inferInstance := by
        have h : (fun ω : Bool × Bool ↦ (w 0 ω, ε 0 ω)) =
            (fun b : Bool ↦ ((0 : Fin 1 → ℝ), fun _ ↦ if b then (1 : ℝ) else 0)) ∘ Prod.snd := by
          ext ω <;> simp [w, ε]
        rw [h, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
      have hsub_inter : (⋂ i ∈ s, f i) =
          (if none ∈ s then f none else Set.univ) ∩
            (if some 0 ∈ s then f (some 0) else Set.univ) := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_inter_iff]
        constructor
        · intro h
          constructor
          · split_ifs with hs
            · exact h none hs
            · trivial
          · split_ifs with hs
            · exact h (some 0) hs
            · trivial
        · rintro ⟨h1ω, h2ω⟩ i his
          by_cases hi1 : i = none
          · subst hi1; simpa [his] using h1ω
          · by_cases hi2 : i = some 0
            · subst hi2; simpa [his] using h2ω
            · rw [huniv' i his hi1 hi2]; trivial
      have hsub_prod : (∏ i ∈ s, μ (f i)) =
          (if none ∈ s then μ (f none) else 1) * (if some 0 ∈ s then μ (f (some 0)) else 1) := by
        have hterm : ∀ i ∈ s, μ (f i) = if i = none ∨ i = some 0 then μ (f i) else 1 := by
          intro i his
          split_ifs with h
          · rfl
          · push Not at h; rw [huniv' i his h.1 h.2, measure_univ]
        rw [Finset.prod_congr rfl hterm]
        by_cases hs1 : none ∈ s <;> by_cases hs2 : some 0 ∈ s
        · have h12 : ({none, some 0} : Finset (Option ℕ)) ⊆ s := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [← Finset.prod_sdiff h12, Finset.prod_pair (by decide)]
          have hsd : (∏ x ∈ s \ {none, some 0},
              if x = none ∨ x = some 0 then μ (f x) else 1) = 1 :=
            Finset.prod_eq_one fun x hx ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              simp [hx.2.1, hx.2.2]
          simp [hs1, hs2, hsd]
        · have hs1' : ({none} : Finset (Option ℕ)) ⊆ s := Finset.singleton_subset_iff.mpr hs1
          rw [← Finset.prod_sdiff hs1', Finset.prod_singleton]
          have hsd : (∏ x ∈ s \ {none}, if x = none ∨ x = some 0 then μ (f x) else 1) = 1 :=
            Finset.prod_eq_one fun x hx ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
              have hx2 : x ≠ some 0 := fun h ↦ hs2 (h ▸ hx.1)
              simp [hx.2, hx2]
          simp [hs1, hs2, hsd]
        · have hs2' : ({some 0} : Finset (Option ℕ)) ⊆ s := Finset.singleton_subset_iff.mpr hs2
          rw [← Finset.prod_sdiff hs2', Finset.prod_singleton]
          have hsd : (∏ x ∈ s \ {some 0}, if x = none ∨ x = some 0 then μ (f x) else 1) = 1 :=
            Finset.prod_eq_one fun x hx ↦ by
              simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
              have hx1 : x ≠ none := fun h ↦ hs1 (h ▸ hx.1)
              simp [hx1, hx.2]
          simp [hs1, hs2, hsd]
        · have hsd : (∏ x ∈ s, if x = none ∨ x = some 0 then μ (f x) else 1) = 1 :=
            Finset.prod_eq_one fun x hx ↦ by
              have hx1 : x ≠ none := fun h ↦ hs1 (h ▸ hx)
              have hx2 : x ≠ some 0 := fun h ↦ hs2 (h ▸ hx)
              simp [hx1, hx2]
          simp [hs1, hs2, hsd]
      rw [hsub_inter, hsub_prod]
      by_cases hs1 : none ∈ s <;> by_cases hs2 : some 0 ∈ s
      · simp only [hs1, hs2, ↓reduceIte]
        exact (ProbabilityTheory.Indep_iff _ _ _).mp hind_σ _ _
          (hnone_le _ (hf _ hs1)) (hzero_le _ (hf _ hs2))
      · simp [hs1, hs2]
      · simp [hs1, hs2]
      · simp [hs1, hs2]
  have hy0_eq : outputProcess C (stateProcess A B x₀ w u) ε 0 = u 0 := by
    ext ω i; simp [outputProcess_apply, stateProcess_zero, C, x₀, ε, u]
  have hu_adm : IsAdmissibleControl μ (outputProcess C (stateProcess A B x₀ w u) ε) u 1 := by
    intro t ht
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    refine ⟨?_, ?_⟩
    · rw [← hy0_eq]
      exact stronglyMeasurable_obsFiltration_output _ u le_rfl
    · exact memLp_pi_iff.mpr fun _ ↦ MemLp.of_discrete
  have hμ_eval : ∀ g : Bool × Bool → ℝ, ∫ ω, g ω ∂μ =
      (1 / 4 : ℝ) * (g (true, true) + g (true, false) + g (false, true) + g (false, false)) := by
    intro g
    rw [integral_prod _ Integrable.of_finite]
    simp_rw [integral_uniformBool]
    ring
  have hμ_set : ∀ s : Set (Bool × Bool),
      μ.real s = (1 / 4 : ℝ) *
        (s.indicator (fun _ ↦ (1 : ℝ)) (true, true) +
         s.indicator (fun _ ↦ (1 : ℝ)) (true, false) +
         s.indicator (fun _ ↦ (1 : ℝ)) (false, true) +
         s.indicator (fun _ ↦ (1 : ℝ)) (false, false)) := by
    intro s
    have h := integral_indicator_one (μ := μ) (s := s) (MeasurableSet.of_discrete)
    rw [← h, hμ_eval]
    rfl
  have hℱ0_eq : obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u 0 =
      MeasurableSpace.comap (u 0) inferInstance := by
    rw [obsFiltration_def]
    have h1 : (⨆ k : Fin 1, MeasurableSpace.comap
        (outputProcess C (stateProcess A B x₀ w u) ε k.1) inferInstance) =
        MeasurableSpace.comap (u 0) inferInstance := by
      refine le_antisymm (iSup_le fun k ↦ ?_) ?_
      · obtain ⟨k, hk⟩ := k; obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; rw [hy0_eq]
      · rw [← hy0_eq]
        exact le_iSup (fun k : Fin 1 ↦ MeasurableSpace.comap
          (outputProcess C (stateProcess A B x₀ w u) ε k.1) inferInstance) 0
    have h2 : (⨆ k : Fin 0, MeasurableSpace.comap (u k.1) inferInstance) = ⊥ :=
      iSup_of_empty _
    rw [h1, h2, sup_bot_eq]
  have he0_ff : estError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
      (stateProcess A B x₀ w u) 0 (false, false) = 0 := by
    have hset : (u 0) ⁻¹' {u 0 (false, false)} = {(false, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [u, funext_iff]
    have hm_set : MeasurableSet[obsFiltration
        (outputProcess C (stateProcess A B x₀ w u) ε) u 0] {(false, false)} := by
      rw [hℱ0_eq, ← hset]
      exact ⟨{u 0 (false, false)}, MeasurableSet.singleton _, rfl⟩
    have hint : ∫ ω in {(false, false)}, x₀ ω ∂μ =
        ∫ ω in {(false, false)},
          stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
            (stateProcess A B x₀ w u) 0 ω ∂μ :=
      (setIntegral_condExp (obsFiltration_le (fun k hk ↦ by
        obtain rfl : k = 0 := Nat.le_zero.mp hk; exact measurable_of_finite _)
        (fun k hk ↦ False.elim (Nat.not_lt_zero k hk)))
        Integrable.of_finite hm_set).symm
    have hval : stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) 0 (false, false) = 0 := by
      rw [integral_singleton, integral_singleton] at hint
      have hreal : μ.real {(false, false)} ≠ 0 := by rw [hμ_set]; norm_num
      have hx_ff : x₀ (false, false) = 0 := by ext i; simp [x₀]
      rw [hx_ff, smul_zero] at hint
      exact (smul_eq_zero.mp hint.symm).resolve_left hreal
    ext i; simp [estError_def, stateProcess_zero, hval, x₀]
  have he0_tt : estError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
      (stateProcess A B x₀ w u) 0 (true, true) = 0 := by
    have hset : (u 0) ⁻¹' {u 0 (true, true)} = {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [u, funext_iff]; norm_num
    have hm_set : MeasurableSet[obsFiltration
        (outputProcess C (stateProcess A B x₀ w u) ε) u 0] {(true, true)} := by
      rw [hℱ0_eq, ← hset]
      exact ⟨{u 0 (true, true)}, MeasurableSet.singleton _, rfl⟩
    have hint : ∫ ω in {(true, true)}, x₀ ω ∂μ =
        ∫ ω in {(true, true)},
          stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
            (stateProcess A B x₀ w u) 0 ω ∂μ :=
      (setIntegral_condExp (obsFiltration_le (fun k hk ↦ by
        obtain rfl : k = 0 := Nat.le_zero.mp hk; exact measurable_of_finite _)
        (fun k hk ↦ False.elim (Nat.not_lt_zero k hk)))
        Integrable.of_finite hm_set).symm
    have hval : stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) 0 (true, true) = x₀ (true, true) := by
      rw [integral_singleton, integral_singleton] at hint
      have hreal : μ.real {(true, true)} ≠ 0 := by rw [hμ_set]; norm_num
      have hdiff : μ.real {(true, true)} •
          (stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
            (stateProcess A B x₀ w u) 0 (true, true) - x₀ (true, true)) = 0 := by
        rw [smul_sub, hint, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hreal)
    ext i; simp [estError_def, stateProcess_zero, hval]
  have hxhat_eq_tfft :
      stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) 0 (true, false) =
      stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) 0 (false, true) := by
    have hsm : StronglyMeasurable[MeasurableSpace.comap (u 0) inferInstance]
        (stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) 0) := by
      rw [← hℱ0_eq]; exact stronglyMeasurable_condExp
    have hu_eq : u 0 (true, false) = u 0 (false, true) := by ext i; simp [u]
    exact Measurable.factorsThrough hsm.measurable hu_eq
  have he0_tf_ne : estError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
      (stateProcess A B x₀ w u) 0 (true, false) ≠ 0 := by
    intro h0
    have he_tf : stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) 0 (true, false) 0 = 1 := by
      have := congrFun h0 0
      simp only [estError_def, stateProcess_zero, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      simpa [x₀] using this.symm
    have he_ft : stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) 0 (false, true) 0 = 1 := by
      rw [← hxhat_eq_tfft]; exact he_tf
    have hset : (u 0) ⁻¹' {u 0 (true, false)} = {(true, false), (false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [u, funext_iff]
    have hm_set : MeasurableSet[obsFiltration
        (outputProcess C (stateProcess A B x₀ w u) ε) u 0] {(true, false), (false, true)} := by
      rw [hℱ0_eq, ← hset]
      exact ⟨{u 0 (true, false)}, MeasurableSet.singleton _, rfl⟩
    have hint := setIntegral_condExp (μ := μ) (f := x₀) (obsFiltration_le (fun k hk ↦ by
      obtain rfl : k = 0 := Nat.le_zero.mp hk; exact measurable_of_finite _)
      (fun k hk ↦ False.elim (Nat.not_lt_zero k hk)))
      Integrable.of_finite hm_set
    have h0_eval := congrFun hint 0
    rw [eval_integral (fun _ ↦ Integrable.of_finite) 0,
      eval_integral (fun _ ↦ Integrable.of_finite) 0] at h0_eval
    have h_l : ∫ ω in {(true, false), (false, true)},
        stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) 0 ω 0 ∂μ = 1 / 2 := by
      rw [← integral_indicator (MeasurableSet.of_discrete), hμ_eval]
      simp [Set.indicator, he_tf, he_ft]; norm_num
    have h_r : ∫ ω in {(true, false), (false, true)}, x₀ ω 0 ∂μ = 1 / 4 := by
      rw [← integral_indicator (MeasurableSet.of_discrete), hμ_eval]
      simp [Set.indicator, x₀]
    change ∫ x in {(true, false), (false, true)},
        stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) 0 x 0 ∂μ =
      ∫ x in {(true, false), (false, true)}, x₀ x 0 ∂μ at h0_eval
    rw [h_l, h_r] at h0_eval
    exact absurd h0_eval (by norm_num)
  have he0_ft_ne : estError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
      (stateProcess A B x₀ w u) 0 (false, true) ≠ 0 := by
    intro h0
    have he_ft : stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) 0 (false, true) 0 = 0 := by
      have := congrFun h0 0
      simp only [estError_def, stateProcess_zero, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      simpa [x₀] using this.symm
    have he_tf : stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
        (stateProcess A B x₀ w u) 0 (true, false) 0 = 0 := by
      rw [hxhat_eq_tfft]; exact he_ft
    have hset : (u 0) ⁻¹' {u 0 (true, false)} = {(true, false), (false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [u, funext_iff]
    have hm_set : MeasurableSet[obsFiltration
        (outputProcess C (stateProcess A B x₀ w u) ε) u 0] {(true, false), (false, true)} := by
      rw [hℱ0_eq, ← hset]
      exact ⟨{u 0 (true, false)}, MeasurableSet.singleton _, rfl⟩
    have hint := setIntegral_condExp (μ := μ) (f := x₀) (obsFiltration_le (fun k hk ↦ by
      obtain rfl : k = 0 := Nat.le_zero.mp hk; exact measurable_of_finite _)
      (fun k hk ↦ False.elim (Nat.not_lt_zero k hk)))
      Integrable.of_finite hm_set
    have h0_eval := congrFun hint 0
    rw [eval_integral (fun _ ↦ Integrable.of_finite) 0,
      eval_integral (fun _ ↦ Integrable.of_finite) 0] at h0_eval
    have h_l : ∫ ω in {(true, false), (false, true)},
        stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) 0 ω 0 ∂μ = 0 := by
      rw [← integral_indicator (MeasurableSet.of_discrete), hμ_eval]
      simp [Set.indicator, he_tf, he_ft]
    have h_r : ∫ ω in {(true, false), (false, true)}, x₀ ω 0 ∂μ = 1 / 4 := by
      rw [← integral_indicator (MeasurableSet.of_discrete), hμ_eval]
      simp [Set.indicator, x₀]
    change ∫ x in {(true, false), (false, true)},
        stateEstimate μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
          (stateProcess A B x₀ w u) 0 x 0 ∂μ =
      ∫ x in {(true, false), (false, true)}, x₀ x 0 ∂μ at h0_eval
    rw [h_l, h_r] at h0_eval
    exact absurd h0_eval (by norm_num)
  refine ⟨Bool × Bool, Prod.instMeasurableSpace, μ, hμ_prob, A, B, C, x₀, w, ε, u,
    by simp [C],
    measurable_of_finite _, fun _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _,
    memLp_pi_iff.mpr fun _ ↦ MemLp.of_discrete,
    fun _ ↦ memLp_pi_iff.mpr fun _ ↦ MemLp.of_discrete,
    fun _ ↦ memLp_pi_iff.mpr fun _ ↦ MemLp.of_discrete,
    hind, hu_adm, ?_⟩
  intro hind_eu
  have hmeas := hind_eu.measure_inter_preimage_eq_mul
    (s := {(0 : Fin 1 → ℝ)}) (t := {(0 : Fin 1 → ℝ)})
    (MeasurableSet.singleton _) (MeasurableSet.singleton _)
  have hs1 : (estError μ (obsFiltration (outputProcess C (stateProcess A B x₀ w u) ε) u)
      (stateProcess A B x₀ w u) 0) ⁻¹' {(0 : Fin 1 → ℝ)} = {(true, true), (false, false)} := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp [he0_tt, he0_ff, he0_tf_ne, he0_ft_ne]
  have hs2 : (u 0) ⁻¹' {(0 : Fin 1 → ℝ)} = {(false, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp [u, funext_iff]
  have hs_inter : ({(true, true), (false, false)} : Set (Bool × Bool)) ∩ {(false, false)} =
      {(false, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  rw [hs1, hs2, hs_inter] at hmeas
  have hreal := congrArg ENNReal.toReal hmeas
  simp only [ENNReal.toReal_mul] at hreal
  change μ.real {(false, false)} = μ.real {(true, true), (false, false)} * μ.real {(false, false)}
    at hreal
  rw [hμ_set {(false, false)}, hμ_set {(true, true), (false, false)}] at hreal
  simp [Set.indicator] at hreal
  norm_num at hreal

end NonGaussianCounterexample

end Papers.arxiv_2204_08548
