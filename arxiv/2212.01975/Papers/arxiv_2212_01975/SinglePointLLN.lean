module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. A. Pechersky, E. L. Presman, A. A.
   Yambartsev, "Sojourn times of Markov symmetric processes in continuous time",
   arXiv:2212.01975, https://arxiv.org/abs/2212.01975. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01975.Defs

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Canonical CTMC, Step-Path Density, and Single-Point LLN (`arXiv:2212.01975`, §3–§4.1)

Formalization of Sections 3 and 4.1 of Pechersky, Presman, and Yambartsev (`arXiv:2212.01975`):

* Canonical CTMC construction (`birthDeathUniformizedMatrix`, `birthDeathJumpMeasure`,
  `birthDeathJumpProcess`, `isMarkovJumpProcess_birthDeathJumpProcess`,
  `exists_birthDeathJumpProcess`).
* Density of scaled right-constant step trajectories with `±1` jumps in `C[0, T]` under the
  uniform metric (`continuousOn_mem_closure_stepPaths`, `§3`,
  `\mathbf{C}[0, T] \subseteq \bar{\mathbf{D}}[0, T]`).
* Uniformized Doob `L²` coupling bound (`probReal_uniformDeviation_init_le`) and the single-point
  Law of Large Numbers (`tendsto_singlePoint_lln`, `tendsto_singlePoint_lln_sSup`, Theorem 4.1,
  `\label{7.1}`).
* Departure-rate counterexample (`birthDeathQ_departureRate_gt_N`, `birthDeathQ_departureRate_four`)
  to the Section 4.1 remark `\mathbb{E}(J^N(T)) \le N T`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2212_01975

/-! ### 1. Canonical CTMC Construction and Step-Path Density (`§3`) -/

private def birthDeathUnifRate (N : ℕ) (lam : ℝ) : ℝ := 2 * max lam 1 * max (N : ℝ) 1

private lemma departureRate_birthDeathQ_le_unif {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin N) :
    Matrix.departureRate (birthDeathQ N lam) i ≤ birthDeathUnifRate N lam := by
  refine (departureRate_birthDeathQ_le hlam i).trans ?_
  have h1 : lam ≤ max lam 1 := le_max_left _ _
  have h2 : (N : ℝ) ≤ max (N : ℝ) 1 := le_max_left _ _
  have h3 : 0 ≤ max (N : ℝ) 1 := by positivity
  dsimp only [birthDeathUnifRate]; nlinarith

/-- Uniformized discrete-time transition kernel for `birthDeathQ N lam`. -/
def birthDeathUniformizedMatrix (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Matrix.rowStochastic ℝ≥0 (Fin N) :=
  Matrix.uniformizedRowStochastic (isMarkovGenerator_birthDeathQ hlam)
    (by dsimp only [birthDeathUnifRate]; positivity) (departureRate_birthDeathQ_le_unif hlam)

/-- Canonical product measure driving the uniformized birth-death process. -/
def birthDeathJumpMeasure (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) (ν : Measure (Fin N)) :
    Measure ((ℕ → ℝ) × (ℕ → Fin N)) :=
  (Measure.infinitePi (fun _ : ℕ ↦ expMeasure (birthDeathUnifRate N lam))).prod
    (TauCeti.Probability.markovChainLaw ν
      (Matrix.rowStochastic.toKernel (birthDeathUniformizedMatrix N hlam)))

/-- Uniformized birth-death trajectory on `((ℕ → ℝ) × (ℕ → Fin N))`. -/
def birthDeathJumpProcess {N : ℕ} (t : ℝ≥0) (ω : (ℕ → ℝ) × (ℕ → Fin N)) : Fin N :=
  uniformizedJumpProcess (fun n ω ↦ ω.2 n)
    (TauCeti.Probability.renewalCountNat (fun n ω ↦ Real.toNNReal (ω.1 n))) t ω

private lemma exp_infinitePi_props {r : ℝ} (hr : 0 < r) :
    let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure r)
    iIndepFun (fun n (w : ℕ → ℝ) ↦ Real.toNNReal (w n)) μE ∧
      ∀ n, HasLaw (fun w : ℕ → ℝ ↦ ((Real.toNNReal (w n) : ℝ≥0) : ℝ)) (expMeasure r) μE := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure r)
  refine ⟨(iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure r)
    (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id).comp
    (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal), fun n ↦ ?_⟩
  have hc : HasLaw (fun w : ℕ → ℝ ↦ w n) (expMeasure r) μE :=
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  exact hc.congr ((TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hc).mono fun w hw ↦
    Real.coe_toNNReal (w n) hw.le)

private lemma exp_infinitePi_prod_props {Ω₂ : Type*} [MeasurableSpace Ω₂] {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₂] {r : ℝ} (hr : 0 < r) :
    let μE := Measure.infinitePi (fun _ : ℕ ↦ expMeasure r)
    iIndepFun (fun n (ω : (ℕ → ℝ) × Ω₂) ↦ Real.toNNReal (ω.1 n)) (μE.prod μ₂) ∧
      (∀ n, HasLaw (fun ω : (ℕ → ℝ) × Ω₂ ↦ ((Real.toNNReal (ω.1 n) : ℝ≥0) : ℝ))
        (expMeasure r) (μE.prod μ₂)) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure r)
  obtain ⟨hi, hl⟩ := exp_infinitePi_props hr
  refine ⟨?_, fun n ↦ (hl n).comp (measurePreserving_fst (μ := μE) (ν := μ₂)).hasLaw⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro S sets hS
  have hp (i : ℕ) : (fun ω : (ℕ → ℝ) × Ω₂ ↦ Real.toNNReal (ω.1 i)) ⁻¹' sets i =
      ((fun w : ℕ → ℝ ↦ Real.toNNReal (w i)) ⁻¹' sets i) ×ˢ Set.univ := by ext; simp
  rw [show (⋂ i ∈ S, (fun ω : (ℕ → ℝ) × Ω₂ ↦ Real.toNNReal (ω.1 i)) ⁻¹' sets i) =
      (⋂ i ∈ S, (fun w : ℕ → ℝ ↦ Real.toNNReal (w i)) ⁻¹' sets i) ×ˢ Set.univ by ext; simp,
    Measure.prod_prod, measure_univ, mul_one, hi S hS]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hp i, Measure.prod_prod, measure_univ, mul_one]

/-- For `1 ≤ N`, `0 ≤ lam`, and `[IsProbabilityMeasure ν]`, `birthDeathJumpProcess` under
`birthDeathJumpMeasure N hlam ν` is an `IsMarkovJumpProcess` with generator `birthDeathQ N lam`. -/
theorem isMarkovJumpProcess_birthDeathJumpProcess {N : ℕ} (_hN : 1 ≤ N) {lam : ℝ}
    (hlam : 0 ≤ lam) (ν : Measure (Fin N)) [IsProbabilityMeasure ν] :
    IsMarkovJumpProcess (birthDeathJumpMeasure N hlam ν) birthDeathJumpProcess ν
      (birthDeathQ N lam) := by
  let r := birthDeathUnifRate N lam
  have hr : 0 < r := by dsimp only [r, birthDeathUnifRate]; positivity
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure r)
  let μY := TauCeti.Probability.markovChainLaw ν
    (Matrix.rowStochastic.toKernel (birthDeathUniformizedMatrix N hlam))
  obtain ⟨hE_indep, hE_law⟩ := exp_infinitePi_prod_props (Ω₂ := ℕ → Fin N) (μ₂ := μY) hr
  change IsMarkovJumpProcess (μE.prod μY) birthDeathJumpProcess ν (birthDeathQ N lam)
  exact isMarkovJumpProcess_uniformized_of_expMeasure (Q := birthDeathQ N lam)
    (isMarkovGenerator_birthDeathQ hlam) ‹IsProbabilityMeasure ν› hr
    (departureRate_birthDeathQ_le_unif hlam) (fun n ↦ (measurable_pi_apply n).comp measurable_snd)
    ⟨measurable_snd.aemeasurable, (measurePreserving_snd (μ := μE) (ν := μY)).map_eq⟩
    (fun n ↦ measurable_real_toNNReal.comp ((measurable_pi_apply n).comp measurable_fst))
    hE_indep hE_law (indepFun_prod
      (measurable_pi_iff.mpr fun n ↦ measurable_real_toNNReal.comp (measurable_pi_apply n))
      measurable_id)

/-- Existence of a canonical birth-death Markov jump process with initial law `ν`. -/
theorem exists_birthDeathJumpProcess {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    (ν : Measure (Fin N)) [IsProbabilityMeasure ν] :
    ∃ (P : Measure ((ℕ → ℝ) × (ℕ → Fin N))) (X : ℝ≥0 → (ℕ → ℝ) × (ℕ → Fin N) → Fin N),
      IsMarkovJumpProcess P X ν (birthDeathQ N lam) :=
  ⟨birthDeathJumpMeasure N hlam.le ν, birthDeathJumpProcess,
    isMarkovJumpProcess_birthDeathJumpProcess hN hlam.le ν⟩

private def gridIdx (N : ℕ) (hN : 1 ≤ N) (y : ℝ) : Fin N :=
  ⟨min ⌊(N : ℝ) * y⌋₊ (N - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩

private lemma abs_scaledState_gridIdx_sub_le {N : ℕ} (hN : 1 ≤ N) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |scaledState (gridIdx N hN y) - y| ≤ 1 / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · have hidx : (gridIdx N hN 1).1 = N - 1 := by
      dsimp only [gridIdx]; rw [mul_one, Nat.floor_natCast]; exact min_eq_right (Nat.sub_le N 1)
    have hsc : scaledState (gridIdx N hN 1) = 1 := by
      rw [scaledState_apply, hidx, Nat.sub_add_cancel hN, div_self hNp.ne']
    rw [hsc, sub_self, abs_zero]; positivity
  · have hNy : (N : ℝ) * y < N := (mul_lt_iff_lt_one_right hNp).mpr hy1
    have hfl_lt : ⌊(N : ℝ) * y⌋₊ < N := (Nat.floor_lt (mul_nonneg hNp.le hy.1)).mpr hNy
    have hidx : (gridIdx N hN y).1 = ⌊(N : ℝ) * y⌋₊ := by
      dsimp only [gridIdx]; exact min_eq_left (Nat.le_sub_one_of_lt hfl_lt)
    rw [scaledState_apply, hidx]
    have h1 : (⌊(N : ℝ) * y⌋₊ : ℝ) ≤ (N : ℝ) * y := Nat.floor_le (mul_nonneg hNp.le hy.1)
    have h2 : (N : ℝ) * y < (⌊(N : ℝ) * y⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one ((N : ℝ) * y)
    have hpos : 0 < ((⌊(N : ℝ) * y⌋₊ + 1 : ℕ) : ℝ) / N - y := by
      rw [sub_pos, lt_div_iff₀ hNp, mul_comm]; push_cast; exact h2
    have hle : ((⌊(N : ℝ) * y⌋₊ + 1 : ℕ) : ℝ) / N - y ≤ 1 / (N : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hNp, add_mul, div_mul_cancel₀ _ hNp.ne']
      push_cast; linarith
    rwa [abs_of_pos hpos]

private lemma natAbs_gridIdx_sub_le_one {N : ℕ} (hN : 1 ≤ N) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁)
    (hy₂ : 0 ≤ y₂) (hdist : |y₁ - y₂| < 1 / (N : ℝ)) :
    Int.natAbs (((gridIdx N hN y₁).1 : ℤ) - (gridIdx N hN y₂).1) ≤ 1 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNy : |(N : ℝ) * y₁ - (N : ℝ) * y₂| < 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos hNp]
    exact (mul_lt_mul_of_pos_left hdist hNp).trans_eq (mul_one_div_cancel hNp.ne')
  obtain ⟨hlow, hupp⟩ := abs_lt.mp hNy
  have h1 : ⌊(N : ℝ) * y₁⌋₊ ≤ ⌊(N : ℝ) * y₂⌋₊ + 1 := by
    by_contra! hgt
    have : ((⌊(N : ℝ) * y₂⌋₊ + 2 : ℕ) : ℝ) ≤ ⌊(N : ℝ) * y₁⌋₊ := by exact_mod_cast hgt
    have hf1 : (⌊(N : ℝ) * y₁⌋₊ : ℝ) ≤ (N : ℝ) * y₁ := Nat.floor_le (mul_nonneg hNp.le hy₁)
    have hf2 : (N : ℝ) * y₂ < (⌊(N : ℝ) * y₂⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one ((N : ℝ) * y₂)
    push_cast at this; linarith
  have h2 : ⌊(N : ℝ) * y₂⌋₊ ≤ ⌊(N : ℝ) * y₁⌋₊ + 1 := by
    by_contra! hgt
    have : ((⌊(N : ℝ) * y₁⌋₊ + 2 : ℕ) : ℝ) ≤ ⌊(N : ℝ) * y₂⌋₊ := by exact_mod_cast hgt
    have hf2 : (⌊(N : ℝ) * y₂⌋₊ : ℝ) ≤ (N : ℝ) * y₂ := Nat.floor_le (mul_nonneg hNp.le hy₂)
    have hf1 : (N : ℝ) * y₁ < (⌊(N : ℝ) * y₁⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one ((N : ℝ) * y₁)
    push_cast at this; linarith
  dsimp only [gridIdx]; omega

private lemma finite_not_continuousAt_and_pm_one {N K : ℕ} {g : ℝ≥0 → Fin N}
    {τ : Fin (K + 1) → ℝ≥0} (hK : 1 ≤ K) (hτ_mono : StrictMono τ) (hτ0 : τ 0 = 0)
    (hconst_Ico : ∀ j : Fin K, ∀ t ∈ Set.Ico (τ j.castSucc) (τ j.succ), g t = g (τ j.castSucc))
    (hconst_tail : ∀ t : ℝ≥0, τ (Fin.last K) ≤ t → g t = g (τ (Fin.last K)))
    (hstep : ∀ j : Fin K, Int.natAbs (((g (τ j.succ)).1 : ℤ) - (g (τ j.castSucc)).1) ≤ 1) :
    {t : ℝ≥0 | ¬ ContinuousAt g t}.Finite ∧
      ∀ t : ℝ≥0, ¬ ContinuousAt g t → ∃ l : Fin N, Tendsto g (𝓝[<] t) (𝓝 l) ∧
        (((g t).1 : ℤ) - l.1 = 1 ∨ ((g t).1 : ℤ) - l.1 = -1) := by
  have hsub : {t : ℝ≥0 | ¬ ContinuousAt g t} ⊆ Set.range (fun j : Fin K ↦ τ j.succ) := by
    intro t ht
    by_contra hnot
    apply ht
    rcases lt_or_ge t (τ (Fin.last K)) with hlt_last | hge_last
    · have hex : ∃ j : Fin K, τ j.castSucc ≤ t ∧ t < τ j.succ := by
        let S : Finset (Fin (K + 1)) := Finset.univ.filter fun i ↦ τ i ≤ t
        have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ0 ▸ zero_le⟩⟩
        let i := S.max' hS
        have hi_le : τ i ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        have hi_lt : i.1 < K := by
          by_contra! hge
          have : i = Fin.last K := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp i.isLt) hge)
          rw [this] at hi_le; exact not_lt_of_ge hi_le hlt_last
        refine ⟨⟨i.1, hi_lt⟩, hi_le, ?_⟩
        by_contra! hle
        have hmem : (⟨i.1 + 1, Nat.add_lt_add_right hi_lt 1⟩ : Fin (K + 1)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have := Finset.le_max' S _ hmem
        change i.1 + 1 ≤ i.1 at this; omega
      obtain ⟨j, hj1, hj2⟩ := hex
      rcases eq_or_lt_of_le hj1 with rfl | hj1_lt
      · have hj0 : j.1 = 0 := by
          by_contra hne
          have hpos : 0 < j.1 := Nat.pos_of_ne_zero hne
          let j' : Fin K := ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
          exact hnot ⟨j', congrArg τ (Fin.ext (Nat.sub_add_cancel hpos))⟩
        have hj' : j.castSucc = 0 := Fin.ext hj0
        have hIio : Set.Iio (τ j.succ) ∈ 𝓝 (τ j.castSucc) := isOpen_Iio.mem_nhds hj2
        refine (continuousAt_const (y := g (τ j.castSucc))).congr ?_
        filter_upwards [hIio] with s hs
        exact (hconst_Ico j s ⟨hj'.symm ▸ hτ0 ▸ zero_le, hs⟩).symm
      · have hIoo : Set.Ioo (τ j.castSucc) (τ j.succ) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hj1_lt, hj2⟩
        refine (continuousAt_const (y := g (τ j.castSucc))).congr ?_
        filter_upwards [hIoo] with s hs
        exact (hconst_Ico j s ⟨hs.1.le, hs.2⟩).symm
    · rcases eq_or_lt_of_le hge_last with rfl | hgt_last
      · exact False.elim (hnot ⟨⟨K - 1, Nat.sub_lt hK zero_lt_one⟩,
          congrArg τ (Fin.ext (Nat.sub_add_cancel hK))⟩)
      · have hIoi : Set.Ioi (τ (Fin.last K)) ∈ 𝓝 t := isOpen_Ioi.mem_nhds hgt_last
        refine (continuousAt_const (y := g (τ (Fin.last K)))).congr ?_
        filter_upwards [hIoi] with s hs
        exact (hconst_tail s hs.le).symm
  refine ⟨(Set.finite_range _).subset hsub, fun t ht ↦ ?_⟩
  obtain ⟨j, hj⟩ := hsub ht
  dsimp only at hj
  subst hj
  refine ⟨g (τ j.castSucc), ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (hτ_mono j.castSucc_lt_succ)] with s hs
    exact (hconst_Ico j s ⟨hs.1.le, hs.2⟩).symm
  · have hne : g (τ j.succ) ≠ g (τ j.castSucc) := by
      intro heq
      apply ht
      refine (continuousAt_const (y := g (τ j.succ))).congr ?_
      by_cases hj1 : j.1 + 1 < K
      · let j' : Fin K := ⟨j.1 + 1, hj1⟩
        have hj'_eq : j'.castSucc = j.succ := Fin.ext rfl
        have hIoo : Set.Ioo (τ j.castSucc) (τ j'.succ) ∈ 𝓝 (τ j.succ) :=
          isOpen_Ioo.mem_nhds ⟨hτ_mono j.castSucc_lt_succ, hτ_mono (hj'_eq ▸ j'.castSucc_lt_succ)⟩
        filter_upwards [hIoo] with s hs
        rcases lt_or_ge s (τ j.succ) with hs1 | hs2
        · exact ((hconst_Ico j s ⟨hs.1.le, hs1⟩).trans heq.symm).symm
        · exact (hconst_Ico j' s ⟨hj'_eq ▸ hs2, hs.2⟩).symm
      · have hj_last : j.succ = Fin.last K := Fin.ext (by change j.1 + 1 = K; omega)
        have hIoi : Set.Ioi (τ j.castSucc) ∈ 𝓝 (τ j.succ) :=
          isOpen_Ioi.mem_nhds (hτ_mono j.castSucc_lt_succ)
        filter_upwards [hIoi] with s hs
        rcases lt_or_ge s (τ j.succ) with hs1 | hs2
        · exact ((hconst_Ico j s ⟨hs.le, hs1⟩).trans heq.symm).symm
        · exact ((hconst_tail s (hj_last ▸ hs2)).trans
            (congrArg (fun x ↦ g (τ x)) hj_last.symm)).symm
    have hna := hstep j
    have hval_ne : (g (τ j.succ)).1 ≠ (g (τ j.castSucc)).1 := fun h ↦ hne (Fin.ext h)
    omega

/-- Density of scaled right-constant step trajectories with `±1` jumps in `C[0, T]` under the
uniform norm (`§3`, `\mathbf{C}[0, T] \subseteq \bar{\mathbf{D}}[0, T]`). -/
theorem continuousOn_mem_closure_stepPaths {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hf_mem : ∀ t ∈ Set.Icc 0 T, f t ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ), 1 ≤ N ∧ ∃ (g : ℝ≥0 → Fin N) (K : ℕ) (τ : Fin (K + 1) → ℝ≥0),
      1 ≤ K ∧ StrictMono τ ∧ τ 0 = 0 ∧ T < (τ (Fin.last K) : ℝ) ∧
      IsRightConstantPath g ∧
      (∀ j : Fin K, ∀ t ∈ Set.Ico (τ j.castSucc) (τ j.succ), g t = g (τ j.castSucc)) ∧
      (∀ t : ℝ≥0, τ (Fin.last K) ≤ t → g t = g (τ (Fin.last K))) ∧
      (∀ j : Fin K, Int.natAbs (((g (τ j.succ)).1 : ℤ) - (g (τ j.castSucc)).1) ≤ 1) ∧
      {t : ℝ≥0 | ¬ ContinuousAt g t}.Finite ∧
      (∀ t : ℝ≥0, ¬ ContinuousAt g t →
        ∃ l : Fin N, Tendsto g (𝓝[<] t) (𝓝 l) ∧
          (((g t).1 : ℤ) - l.1 = 1 ∨ ((g t).1 : ℤ) - l.1 = -1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, |scaledState (g t.toNNReal) - f t| < ε) := by
  let N : ℕ := ⌊2 / ε⌋₊ + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2N : 2 / (N : ℝ) < ε := by
    have hlt : 2 / ε < (N : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (2 / ε)
    exact (div_lt_iff₀ hNp).mpr (((div_lt_iff₀ hε).mp hlt).trans_eq (mul_comm _ _))
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · let g : ℝ≥0 → Fin N := fun _ ↦ gridIdx N hN (f 0)
    let τ : Fin 2 → ℝ≥0 := fun i ↦ (i.1 : ℝ≥0)
    have hτ_mono : StrictMono τ := fun a b hab ↦ Nat.cast_lt.mpr hab
    have hτ0 : τ 0 = 0 := by simp [τ]
    have hconst_Ico : ∀ j : Fin 1, ∀ t ∈ Set.Ico (τ j.castSucc) (τ j.succ),
        g t = g (τ j.castSucc) := fun _ _ _ ↦ rfl
    have hconst_tail : ∀ t : ℝ≥0, τ (Fin.last 1) ≤ t → g t = g (τ (Fin.last 1)) := fun _ _ ↦ rfl
    have hstep : ∀ j : Fin 1, Int.natAbs (((g (τ j.succ)).1 : ℤ) - (g (τ j.castSucc)).1) ≤ 1 :=
      fun _ ↦ by simp [g]
    obtain ⟨hfin, hpm⟩ := finite_not_continuousAt_and_pm_one le_rfl hτ_mono hτ0
      hconst_Ico hconst_tail hstep
    refine ⟨N, hN, g, 1, τ, le_rfl, hτ_mono, hτ0, by simp [τ], isRightConstantPath_const _,
      hconst_Ico, hconst_tail, hstep, hfin, hpm, fun t ht ↦ ?_⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    have h1 := abs_scaledState_gridIdx_sub_le hN (hf_mem 0 ⟨le_rfl, le_rfl⟩)
    have h12 : 1 / (N : ℝ) < 2 / (N : ℝ) := by gcongr; norm_num
    exact h1.trans_lt (h12.trans h2N)
  · obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf_cont) (1 / (N : ℝ)) (by positivity)
    let M : ℕ := ⌊T / δ⌋₊ + 1
    have hM : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hTM : T / (M : ℝ) < δ := by
      have hlt : T / δ < (M : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (T / δ)
      exact (div_lt_iff₀ hMp).mpr (((div_lt_iff₀ hδ).mp hlt).trans_eq (mul_comm _ _))
    let h : ℝ≥0 := ⟨T, hT⟩ / (M : ℝ≥0)
    have hh_pos : 0 < h := div_pos hTpos (Nat.cast_pos.mpr hM)
    have hh_posR : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh_pos
    have hh_coe : (h : ℝ) = T / (M : ℝ) := by rfl
    have hMh : (M : ℝ) * (h : ℝ) = T := mul_div_cancel₀ T hMp.ne'
    let g : ℝ≥0 → Fin N := fun t ↦ gridIdx N hN (f (min T ((⌊(t : ℝ) / h⌋₊ : ℝ) * h)))
    let K : ℕ := M + 1
    have hK : 1 ≤ K := Nat.le_add_left 1 M
    let τ : Fin (K + 1) → ℝ≥0 := fun i ↦ (i.1 : ℝ≥0) * h
    have hτ_mono : StrictMono τ :=
      fun a b hab ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hh_pos
    have hτ0 : τ 0 = 0 := by simp [τ]
    have hτ_last : T < (τ (Fin.last K) : ℝ) := by
      change T < ((M + 1 : ℕ) : ℝ) * (h : ℝ)
      push_cast; rw [add_mul, one_mul, hMh]; linarith [hh_posR]
    have hg_of_T_le : ∀ {t : ℝ≥0}, T ≤ (t : ℝ) → g t = gridIdx N hN (f T) := fun {t} ht ↦ by
      have hdiv : (M : ℝ) ≤ (t : ℝ) / h := (le_div_iff₀ hh_posR).mpr (by rw [hMh]; exact ht)
      have hfl : M ≤ ⌊(t : ℝ) / h⌋₊ := Nat.le_floor hdiv
      have hprod : T ≤ (⌊(t : ℝ) / h⌋₊ : ℝ) * h := by
        rw [← hMh]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfl) hh_posR.le
      dsimp only [g]; rw [min_eq_left hprod]
    have hg_of_Ico : ∀ {j : ℕ}, j < M → ∀ {t : ℝ≥0},
        (j : ℝ≥0) * h ≤ t → t < ((j + 1 : ℕ) : ℝ≥0) * h →
        g t = gridIdx N hN (f ((j : ℝ) * h)) := fun {j} hj {t} ht1 ht2 ↦ by
      have hdiv1 : (j : ℝ) ≤ (t : ℝ) / h :=
        (le_div_iff₀ hh_posR).mpr (by simpa using NNReal.coe_le_coe.mpr ht1)
      have hdiv2 : (t : ℝ) / h < (j : ℝ) + 1 :=
        (div_lt_iff₀ hh_posR).mpr (by
          have h2' := NNReal.coe_lt_coe.mpr ht2; push_cast at h2' ⊢; exact h2')
      have hfl : ⌊(t : ℝ) / h⌋₊ = j :=
        (Nat.floor_eq_iff (div_nonneg t.coe_nonneg hh_posR.le)).mpr ⟨hdiv1, hdiv2⟩
      have hjT : (j : ℝ) * (h : ℝ) ≤ T := by
        rw [← hMh]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hh_posR.le
      dsimp only [g]; rw [hfl, min_eq_right hjT]
    have hconst_Ico : ∀ j : Fin K, ∀ t ∈ Set.Ico (τ j.castSucc) (τ j.succ),
        g t = g (τ j.castSucc) := fun j t ht ↦ by
      rcases lt_or_ge j.1 M with hjM | hjM
      · have hgt := hg_of_Ico hjM ht.1 ht.2
        have hg0 := hg_of_Ico hjM le_rfl (hτ_mono j.castSucc_lt_succ)
        exact hgt.trans hg0.symm
      · have hj_eq : j.1 = M := by have := j.isLt; omega
        have hT1 : T ≤ (t : ℝ) := by
          have : ((M : ℕ) : ℝ) * h ≤ t := by
            simpa [τ, hj_eq] using NNReal.coe_le_coe.mpr ht.1
          linarith [hMh]
        have hT2 : T ≤ (τ j.castSucc : ℝ) := by
          simp [τ, hj_eq, hMh]
        exact (hg_of_T_le hT1).trans (hg_of_T_le hT2).symm
    have hconst_tail : ∀ t : ℝ≥0, τ (Fin.last K) ≤ t → g t = g (τ (Fin.last K)) := fun t ht ↦
      (hg_of_T_le (hτ_last.le.trans (NNReal.coe_le_coe.mpr ht))).trans
        (hg_of_T_le hτ_last.le).symm
    have hrc : IsRightConstantPath g := fun t ↦ by
      rcases lt_or_ge t (τ (Fin.last K)) with hlt_last | hge_last
      · rcases lt_or_ge (t : ℝ) T with htT | htT
        · have hm_lt : ⌊(t : ℝ) / h⌋₊ < M :=
            (Nat.floor_lt (div_nonneg t.coe_nonneg hh_posR.le)).mpr
              ((div_lt_iff₀ hh_posR).mpr (by rw [hMh]; exact htT))
          let j : Fin K := ⟨⌊(t : ℝ) / h⌋₊, Nat.lt_succ_of_lt hm_lt⟩
          have ht1 : τ j.castSucc ≤ t := by
            rw [← NNReal.coe_le_coe]; change ((⌊(t : ℝ) / h⌋₊ : ℕ) : ℝ) * h ≤ t
            exact (le_div_iff₀ hh_posR).mp (Nat.floor_le (div_nonneg t.coe_nonneg hh_posR.le))
          have ht2 : t < τ j.succ := by
            rw [← NNReal.coe_lt_coe]; change (t : ℝ) < ((⌊(t : ℝ) / h⌋₊ + 1 : ℕ) : ℝ) * h
            push_cast; exact (div_lt_iff₀ hh_posR).mp (Nat.lt_floor_add_one ((t : ℝ) / h))
          refine ⟨τ j.succ - t, tsub_pos_of_lt ht2, fun s hs ↦ ?_⟩
          have hs_mem : s ∈ Set.Ico (τ j.castSucc) (τ j.succ) :=
            ⟨ht1.trans hs.1, hs.2.trans_le (add_tsub_cancel_of_le ht2.le).le⟩
          exact (hconst_Ico j s hs_mem).trans (hconst_Ico j t ⟨ht1, ht2⟩).symm
        · refine ⟨1, one_pos, fun s hs ↦ ?_⟩
          have hsT : T ≤ (s : ℝ) := htT.trans (NNReal.coe_le_coe.mpr hs.1)
          exact (hg_of_T_le hsT).trans (hg_of_T_le htT).symm
      · refine ⟨1, one_pos, fun s hs ↦ ?_⟩
        exact (hconst_tail s (hge_last.trans hs.1)).trans (hconst_tail t hge_last).symm
    have hstep : ∀ j : Fin K,
        Int.natAbs (((g (τ j.succ)).1 : ℤ) - (g (τ j.castSucc)).1) ≤ 1 := fun j ↦ by
      rcases lt_or_ge j.1 M with hjM | hjM
      · have hj1_le : j.1 + 1 ≤ M := hjM
        have hx_mem : (τ j.castSucc : ℝ) ∈ Set.Icc (0 : ℝ) T := by
          refine ⟨(τ j.castSucc).coe_nonneg, ?_⟩
          change ((j.1 : ℕ) : ℝ) * h ≤ T; rw [← hMh]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjM.le) hh_posR.le
        have hy_mem : (τ j.succ : ℝ) ∈ Set.Icc (0 : ℝ) T := by
          refine ⟨(τ j.succ).coe_nonneg, ?_⟩
          change ((j.1 + 1 : ℕ) : ℝ) * h ≤ T; rw [← hMh]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj1_le) hh_posR.le
        have hdist : dist (τ j.succ : ℝ) (τ j.castSucc : ℝ) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
            (hτ_mono j.castSucc_lt_succ).le))]
          have : (τ j.succ : ℝ) - (τ j.castSucc : ℝ) = (h : ℝ) := by
            change ((j.1 + 1 : ℕ) : ℝ) * h - ((j.1 : ℕ) : ℝ) * h = h; push_cast; ring
          rw [this, hh_coe]; exact hTM
        have hf_dist := huc (τ j.succ : ℝ) hy_mem (τ j.castSucc : ℝ) hx_mem hdist
        rw [Real.dist_eq] at hf_dist
        have hg1 : g (τ j.castSucc) = gridIdx N hN (f (τ j.castSucc : ℝ)) :=
          hg_of_Ico hjM le_rfl (hτ_mono j.castSucc_lt_succ)
        have hg2 : g (τ j.succ) = gridIdx N hN (f (τ j.succ : ℝ)) := by
          rcases eq_or_lt_of_le hj1_le with hj_eq | hj_lt
          · have hT_eq : (τ j.succ : ℝ) = T := by
              change ((j.1 + 1 : ℕ) : ℝ) * h = T; rw [hj_eq, hMh]
            rw [hT_eq]; exact hg_of_T_le hT_eq.ge
          · exact hg_of_Ico hj_lt le_rfl
              (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) hh_pos)
        rw [hg1, hg2]
        exact natAbs_gridIdx_sub_le_one hN (hf_mem _ hy_mem).1 (hf_mem _ hx_mem).1 hf_dist
      · have hj_eq : j.1 = M := by have := j.isLt; omega
        have hT1 : T ≤ (τ j.castSucc : ℝ) := by simp [τ, hj_eq, hMh]
        have hT2 : T ≤ (τ j.succ : ℝ) := hT1.trans (NNReal.coe_le_coe.mpr
          (hτ_mono j.castSucc_lt_succ).le)
        rw [hg_of_T_le hT2, hg_of_T_le hT1]; simp
    obtain ⟨hfin, hpm⟩ := finite_not_continuousAt_and_pm_one hK hτ_mono hτ0
      hconst_Ico hconst_tail hstep
    refine ⟨N, hN, g, K, τ, hK, hτ_mono, hτ0, hτ_last, hrc, hconst_Ico, hconst_tail,
      hstep, hfin, hpm, fun t ht ↦ ?_⟩
    let t₀ : ℝ := min T ((⌊t / (h : ℝ)⌋₊ : ℝ) * (h : ℝ))
    have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) T :=
      ⟨le_min hT (mul_nonneg (Nat.cast_nonneg _) hh_posR.le), min_le_left _ _⟩
    have hg_eq : g t.toNNReal = gridIdx N hN (f t₀) := by
      dsimp only [g, t₀]; rw [Real.coe_toNNReal t ht.1]
    have hdist_t : dist t₀ t < δ := by
      rw [Real.dist_eq]
      rcases eq_or_lt_of_le ht.2 with ht_eq | htT
      · have hfl : ⌊t / (h : ℝ)⌋₊ = M := by
          rw [ht_eq, ← hMh, mul_div_cancel_right₀ _ hh_posR.ne', Nat.floor_natCast]
        have ht₀_eq : t₀ = T := by dsimp only [t₀]; rw [hfl, hMh, min_self]
        rw [ht₀_eq, ht_eq, sub_self, abs_zero]; exact hδ
      · have hfl_le : (⌊t / (h : ℝ)⌋₊ : ℝ) * h ≤ t :=
          (le_div_iff₀ hh_posR).mp (Nat.floor_le (div_nonneg ht.1 hh_posR.le))
        have ht₀_eq : t₀ = (⌊t / (h : ℝ)⌋₊ : ℝ) * h := min_eq_right (hfl_le.trans htT.le)
        have hlt_sub : t - t₀ < (h : ℝ) := by
          rw [ht₀_eq]
          have h1 : t < ((⌊t / (h : ℝ)⌋₊ : ℝ) + 1) * h :=
            (div_lt_iff₀ hh_posR).mp (Nat.lt_floor_add_one (t / (h : ℝ)))
          linarith
        rw [abs_of_nonpos (sub_nonpos.mpr (ht₀_eq ▸ hfl_le)), neg_sub]
        exact hlt_sub.trans (hh_coe ▸ hTM)
    have hf_dist := huc t₀ ht₀_mem t ht hdist_t
    rw [Real.dist_eq] at hf_dist
    have hgrid_dist := abs_scaledState_gridIdx_sub_le hN (hf_mem t₀ ht₀_mem)
    rw [← hg_eq] at hgrid_dist
    calc |scaledState (g t.toNNReal) - f t|
        ≤ |scaledState (g t.toNNReal) - f t₀| + |f t₀ - f t| := abs_sub_le _ _ _
      _ < 1 / (N : ℝ) + 1 / (N : ℝ) := add_lt_add_of_le_of_lt hgrid_dist hf_dist
      _ = 2 / (N : ℝ) := by ring
      _ < ε := h2N

/-! ### 2. Uniformized Coupling, Two-Sided Reflection, and Single-Point LLN (`\label{7.1}`) -/

private def stepProb (N : ℕ) (m : Fin N) : ℝ := ((m.1 + 1 : ℕ) : ℝ) / (2 * (N : ℝ))

private lemma stepProb_bounds {N : ℕ} (hN : 1 ≤ N) (m : Fin N) :
    0 < stepProb N m ∧ stepProb N m ≤ 1 / 2 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨by dsimp only [stepProb]; positivity, ?_⟩
  rw [stepProb, div_le_div_iff₀ (by positivity) two_pos]
  linarith [(Nat.cast_le (α := ℝ)).mpr m.isLt]

private def stepState (N : ℕ) (m : Fin N) (u : ℝ) : Fin N :=
  if u < stepProb N m then (if h : m.1 + 1 < N then ⟨m.1 + 1, h⟩ else m)
  else if 1 / 2 ≤ u ∧ u < 1 / 2 + stepProb N m then
    (if _h : 0 < m.1 then ⟨m.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ else m)
  else m

private def stepIncrement (N : ℕ) (m : Fin N) (u : ℝ) : ℝ :=
  if u < stepProb N m then 1 else if 1 / 2 ≤ u ∧ u < 1 / 2 + stepProb N m then -1 else 0

private lemma measurable_stepState_single (N : ℕ) (m : Fin N) : Measurable (stepState N m) :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ico measurable_const measurable_const)

private lemma measurable_stepIncrement_single (N : ℕ) (m : Fin N) :
    Measurable (stepIncrement N m) :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ico measurable_const measurable_const)

private def coupledChainAux (N : ℕ) (m₀ : Fin N) : ∀ n : ℕ, (Fin n → ℝ) → Fin N
  | 0, _ => m₀
  | n + 1, v => stepState N (coupledChainAux N m₀ n (fun i ↦ v i.castSucc)) (v (Fin.last n))

private def coupledWalkAux (N : ℕ) (m₀ : Fin N) : ∀ n : ℕ, (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, v => coupledWalkAux N m₀ n (fun i ↦ v i.castSucc) +
      stepIncrement N (coupledChainAux N m₀ n (fun i ↦ v i.castSucc)) (v (Fin.last n))

private def prefixProj (n : ℕ) (u : ℕ → ℝ) (i : Fin n) : ℝ := u i.1
private def coupledChain (N : ℕ) (m₀ : Fin N) (n : ℕ) (u : ℕ → ℝ) : Fin N :=
  coupledChainAux N m₀ n (prefixProj n u)
private def coupledWalk (N : ℕ) (m₀ : Fin N) (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  coupledWalkAux N m₀ n (prefixProj n u)

private lemma measurable_prefixProj (n : ℕ) : Measurable (prefixProj n) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

private lemma measurable_coupledChainAux (N : ℕ) (m₀ : Fin N) :
    ∀ n : ℕ, Measurable (coupledChainAux N m₀ n)
  | 0 => measurable_const
  | n + 1 => (measurable_from_prod_countable_right (f := Function.uncurry (stepState N))
      (measurable_stepState_single N)).comp (((measurable_coupledChainAux N m₀ n).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)).prodMk
          (measurable_pi_apply (Fin.last n)))

private lemma measurable_coupledWalkAux (N : ℕ) (m₀ : Fin N) :
    ∀ n : ℕ, Measurable (coupledWalkAux N m₀ n)
  | 0 => measurable_const
  | n + 1 => ((measurable_coupledWalkAux N m₀ n).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)).add
      ((measurable_from_prod_countable_right (f := Function.uncurry (stepIncrement N))
        (measurable_stepIncrement_single N)).comp (((measurable_coupledChainAux N m₀ n).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)).prodMk
            (measurable_pi_apply (Fin.last n))))

private lemma coupledChain_reflection {N : ℕ} (hN : 1 ≤ N) (m₀ : Fin N) (u : ℕ → ℝ) :
    ∀ k : ℕ, (∃ j₁ ≤ k, ((coupledChain N m₀ k u).1 : ℝ) - m₀.1 ≤
          coupledWalk N m₀ k u - coupledWalk N m₀ j₁ u) ∧
        (∃ j₂ ≤ k, (m₀.1 : ℝ) - (coupledChain N m₀ k u).1 ≤
          coupledWalk N m₀ j₂ u - coupledWalk N m₀ k u)
  | 0 => ⟨⟨0, le_rfl, by simp [coupledChain, coupledWalk, coupledChainAux, coupledWalkAux]⟩,
      ⟨0, le_rfl, by simp [coupledChain, coupledWalk, coupledChainAux, coupledWalkAux]⟩⟩
  | k + 1 => by
      obtain ⟨⟨j₁, hj₁, hup⟩, ⟨j₂, hj₂, hdn⟩⟩ := coupledChain_reflection hN m₀ u k
      let m := coupledChain N m₀ k u; let x := u k
      have hcw : coupledWalk N m₀ (k + 1) u = coupledWalk N m₀ k u + stepIncrement N m x := rfl
      change (∃ j₁ ≤ k + 1, ((stepState N m x).1 : ℝ) - m₀.1 ≤ _) ∧
        (∃ j₂ ≤ k + 1, (m₀.1 : ℝ) - (stepState N m x).1 ≤ _)
      dsimp only [stepState, stepIncrement] at hcw ⊢
      split_ifs with hx1 hm hx2 hm0
      · have hcw1 : coupledWalk N m₀ (k + 1) u = coupledWalk N m₀ k u + 1 := by simp [hcw, hx1]
        push_cast
        exact ⟨⟨j₁, hj₁.trans (Nat.le_succ k), by rw [hcw1]; linarith⟩,
          ⟨j₂, hj₂.trans (Nat.le_succ k), by rw [hcw1]; linarith⟩⟩
      · have hle : (m₀.1 : ℝ) ≤ m.1 := by
          exact_mod_cast (by have := m₀.isLt; omega : m₀.1 ≤ m.1)
        exact ⟨⟨j₁, hj₁.trans (Nat.le_succ k), by simp only [hcw, hx1, ↓reduceIte]; linarith⟩,
          ⟨k + 1, le_rfl, by rw [sub_self]; linarith⟩⟩
      · have hcw1 : coupledWalk N m₀ (k + 1) u = coupledWalk N m₀ k u - 1 := by
          rw [hcw, ite_eq_right_iff.mpr fun h ↦ absurd h hx1,
            ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]; ring
        have hcast : ((m.1 - 1 : ℕ) : ℝ) = (m.1 : ℝ) - 1 := by rw [Nat.cast_sub hm0, Nat.cast_one]
        rw [hcast]
        exact ⟨⟨j₁, hj₁.trans (Nat.le_succ k), by rw [hcw1]; linarith⟩,
          ⟨j₂, hj₂.trans (Nat.le_succ k), by rw [hcw1]; linarith⟩⟩
      · have hm' : (m.1 : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos hm0
        have hcw1 : coupledWalk N m₀ (k + 1) u = coupledWalk N m₀ k u - 1 := by
          rw [hcw, ite_eq_right_iff.mpr fun h ↦ absurd h hx1,
            ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]; ring
        rw [hm']
        exact ⟨⟨k + 1, le_rfl, by rw [sub_self]; linarith [Nat.cast_nonneg (α := ℝ) m₀.1]⟩,
          ⟨j₂, hj₂.trans (Nat.le_succ k), by rw [hcw1]; linarith⟩⟩
      · have hcw1 : coupledWalk N m₀ (k + 1) u = coupledWalk N m₀ k u := by
          rw [hcw, ite_eq_right_iff.mpr fun h ↦ absurd h hx1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hx2, add_zero]
        exact ⟨⟨j₁, hj₁.trans (Nat.le_succ k), by rw [hcw1]; linarith⟩,
          ⟨j₂, hj₂.trans (Nat.le_succ k), by rw [hcw1]; linarith⟩⟩

private lemma abs_coupledChain_sub_le {N : ℕ} (hN : 1 ≤ N) (m₀ : Fin N) (u : ℕ → ℝ) (k : ℕ) :
    |((coupledChain N m₀ k u).1 : ℝ) - (m₀.1 : ℝ)| ≤
      2 * partialSups (fun r v ↦ |coupledWalk N m₀ r v|) k u := by
  obtain ⟨⟨j₁, hj₁, hup⟩, ⟨j₂, hj₂, hdn⟩⟩ := coupledChain_reflection hN m₀ u k
  have hle (j : ℕ) (hj : j ≤ k) : |coupledWalk N m₀ j u| ≤
      partialSups (fun r v ↦ |coupledWalk N m₀ r v|) k u :=
    (le_partialSups (fun r v ↦ |coupledWalk N m₀ r v|) j u).trans
      ((partialSups (fun r v ↦ |coupledWalk N m₀ r v|)).monotone hj u)
  have h1 := hle k le_rfl; have h2 := hle j₁ hj₁; have h3 := hle j₂ hj₂
  have h4 := le_abs_self (coupledWalk N m₀ j₂ u); have h5 := neg_abs_le (coupledWalk N m₀ k u)
  have h6 := le_abs_self (coupledWalk N m₀ k u); have h7 := neg_abs_le (coupledWalk N m₀ j₁ u)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def unifSpaceMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)

private lemma uniformMeasure_Ico_zero_one {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Ico a b) = ENNReal.ofReal (b - a) := by
  have hvol : volume (Set.Ico a b ∩ Set.Ioc 0 1) = ENNReal.ofReal (b - a) := by
    refine le_antisymm ((measure_mono Set.inter_subset_left).trans_eq Real.volume_Ico) ?_
    rw [← Real.volume_Ioo]
    exact measure_mono fun x hx ↦ ⟨⟨hx.1.le, hx.2⟩, ha.trans_lt hx.1, hx.2.le.trans hb⟩
  rw [TauCeti.Probability.uniformMeasure_apply, hvol]; simp

private lemma stepState_eq_iff {N : ℕ} (hN : 1 ≤ N) {m a : Fin N} (ham : a ≠ m) (x : ℝ) :
    stepState N m x = a ↔
      (a.1 = m.1 + 1 ∧ x < stepProb N m) ∨
        (m.1 = a.1 + 1 ∧ 1 / 2 ≤ x ∧ x < 1 / 2 + stepProb N m) := by
  have hp := (stepProb_bounds hN m).2
  have := a.isLt; have := m.isLt; dsimp only [stepState]
  split_ifs with hx1 hm hx2 hm0
  · rw [Fin.ext_iff]; exact ⟨fun h ↦ Or.inl ⟨h.symm, hx1⟩, fun h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨_, h2, _⟩
      · exact h1.symm
      · linarith⟩
  · exact ⟨fun h ↦ absurd h ham.symm, fun h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨_, h2, _⟩
      · omega
      · linarith⟩
  · rw [Fin.ext_iff]; dsimp only
    exact ⟨fun h ↦ Or.inr ⟨by omega, hx2⟩, fun h ↦ by
      rcases h with ⟨_, h1⟩ | ⟨h2, _⟩
      · exact absurd h1 hx1
      · omega⟩
  · exact ⟨fun h ↦ absurd h ham.symm, fun h ↦ by
      rcases h with ⟨_, h1⟩ | ⟨h2, _⟩
      · exact absurd h1 hx1
      · omega⟩
  · exact ⟨fun h ↦ absurd h ham.symm, fun h ↦ by
      rcases h with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact absurd h1 hx1
      · exact absurd h2 hx2⟩

private lemma uniformMeasure_stepState_eq {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    (m j : Fin N) :
    TauCeti.Probability.uniformMeasure 0 1 {x : ℝ | stepState N m x = j} =
      ENNReal.ofReal (Matrix.uniformizedChain (birthDeathQ N lam) (2 * lam * N) m j) := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΛ : 0 < 2 * lam * (N : ℝ) := by positivity
  have hne (a : Fin N) (ham : a ≠ m) : μ {x : ℝ | stepState N m x = a} =
      ENNReal.ofReal (Matrix.uniformizedChain (birthDeathQ N lam) (2 * lam * N) m a) := by
    obtain ⟨_, hp⟩ := stepProb_bounds hN m
    rw [Matrix.uniformizedChain_of_ne _ _ ham.symm, birthDeathQ_apply_ne lam ham.symm,
      birthDeathRate_apply]
    by_cases ha1 : a.1 = m.1 + 1
    · have hset : {x : ℝ | stepState N m x = a} = Set.Iio (stepProb N m) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iio, stepState_eq_iff hN ham x]
        exact ⟨fun h ↦ h.elim And.right fun h2 ↦ absurd ha1 (by omega), fun h ↦ Or.inl ⟨ha1, h⟩⟩
      rw [hset, TauCeti.Probability.uniformMeasure_Iio zero_lt_one (by linarith),
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ha1) h, stepProb]
      congr 1; field_simp [hlam.ne', hNp.ne']; ring
    · by_cases ha2 : m.1 = a.1 + 1
      · have hset : {x : ℝ | stepState N m x = a} = Set.Ico (1 / 2) (1 / 2 + stepProb N m) := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ico, stepState_eq_iff hN ham x]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 ha1) And.right,
            fun h ↦ Or.inr ⟨ha2, h⟩⟩
        rw [hset, uniformMeasure_Ico_zero_one (by norm_num) (by linarith) (by linarith),
          add_sub_cancel_left, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ha2) h, stepProb]
        congr 1; field_simp [hlam.ne', hNp.ne']
      · have hset : {x : ℝ | stepState N m x = a} = ∅ := by
          ext x; simp [stepState_eq_iff hN ham x, ha1, ha2]
        rw [hset, measure_empty, ite_eq_right_iff.mpr fun h ↦ absurd h (by tauto), mul_zero,
          ENNReal.ofReal_zero]
  by_cases hjm : j = m
  · subst hjm
    have hU : (∑ a : Fin N, μ {x : ℝ | stepState N j x = a}) = 1 := by
      let S : Fin N → Set ℝ := fun a ↦ {x : ℝ | stepState N j x = a}
      change (∑ a : Fin N, μ (S a)) = 1
      rw [← measure_biUnion_finset (s := (Finset.univ : Finset (Fin N))) (f := S)
          (fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ (ha : stepState N j _ = _)
            (hb : stepState N j _ = _) ↦ hab (ha.symm.trans hb)) fun a _ ↦
          (measurable_stepState_single N j) (measurableSet_singleton a),
        (by ext; simp [S] : (⋃ a ∈ (Finset.univ : Finset (Fin N)), S a) = Set.univ),
        measure_univ]
    have hstoch := Matrix.isStochasticMatrix_uniformizedChain
      (isMarkovGenerator_birthDeathQ hlam.le) hΛ (departureRate_birthDeathQ_le hlam.le)
    have hM : (∑ a : Fin N,
        ENNReal.ofReal (Matrix.uniformizedChain (birthDeathQ N lam) (2 * lam * N) j a)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hstoch.nonneg j a), hstoch.row_sum j,
        ENNReal.ofReal_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hU hM
    rw [Finset.sum_congr rfl fun a ha ↦ hne a (Finset.ne_of_mem_erase ha)] at hU
    have hfin : ∑ a ∈ Finset.univ.erase j, ENNReal.ofReal
        (Matrix.uniformizedChain (birthDeathQ N lam) (2 * lam * N) j a) ≠ ⊤ :=
      ((hM ▸ le_add_self : _ ≤ (1 : ℝ≥0∞)).trans_lt ENNReal.one_lt_top).ne
    exact (ENNReal.eq_sub_of_add_eq hfin hU).trans (ENNReal.eq_sub_of_add_eq hfin hM).symm
  · exact hne j hjm

private lemma integral_stepIncrement_eq_zero {N : ℕ} (hN : 1 ≤ N) (m : Fin N) :
    ∫ x, stepIncrement N m x ∂TauCeti.Probability.uniformMeasure 0 1 = 0 := by
  obtain ⟨hpp, hp⟩ := stepProb_bounds hN m
  have heq : stepIncrement N m = fun x ↦
      (Set.Iio (stepProb N m)).indicator (fun _ ↦ (1 : ℝ)) x +
        (Set.Ico (1 / 2) (1 / 2 + stepProb N m)).indicator (fun _ ↦ (-1 : ℝ)) x := by
    ext x; simp only [stepIncrement, Set.indicator_apply, Set.mem_Iio, Set.mem_Ico]
    split_ifs <;> linarith
  rw [heq, integral_add ((integrable_const _).indicator measurableSet_Iio)
      ((integrable_const _).indicator measurableSet_Ico),
    integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ico,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, measureReal_def,
    measureReal_def, TauCeti.Probability.uniformMeasure_Iio zero_lt_one (by linarith),
    uniformMeasure_Ico_zero_one (by norm_num) (by linarith) (by linarith)]
  simp [ENNReal.toReal_ofReal, hpp.le]

private lemma indepFun_prefixProj_eval (n : ℕ) :
    IndepFun (prefixProj n) (fun u : ℕ → ℝ ↦ u n) unifSpaceMeasure := by
  have hi := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)
    (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id).indepFun_set
    (Set.Iio n) {n} (by simp) fun i ↦ measurable_pi_apply i
  exact hi.comp (φ := fun (x : Set.Iio n → ℝ) (i : Fin n) ↦ x ⟨i.1, i.2⟩)
    (ψ := fun x : ({n} : Set ℕ) → ℝ ↦ x ⟨n, Set.mem_singleton n⟩)
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, i.2⟩ : Set.Iio n))
    (measurable_pi_apply (⟨n, Set.mem_singleton n⟩ : ({n} : Set ℕ)))

private lemma hasLaw_eval_unifSpace (n : ℕ) :
    HasLaw (fun u : ℕ → ℝ ↦ u n) (TauCeti.Probability.uniformMeasure 0 1) unifSpaceMeasure :=
  ⟨(measurable_pi_apply n).aemeasurable, by rw [unifSpaceMeasure, Measure.infinitePi_map_eval]⟩

private lemma hasLaw_coupledChain {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (m₀ : Fin N) :
    HasLaw (fun u n ↦ coupledChain N m₀ n u)
      (TauCeti.Probability.markovChainLaw (Measure.dirac m₀)
        (Matrix.rowStochastic.toKernel (Matrix.uniformizedRowStochastic
          (isMarkovGenerator_birthDeathQ hlam.le)
          (by have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity : 0 < 2 * lam * N)
          (departureRate_birthDeathQ_le hlam.le))))
      unifSpaceMeasure := by
  have : IsProbabilityMeasure unifSpaceMeasure := by dsimp only [unifSpaceMeasure]; infer_instance
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let κ := Matrix.rowStochastic.toKernel (Matrix.uniformizedRowStochastic
    (isMarkovGenerator_birthDeathQ hlam.le) (by positivity : 0 < 2 * lam * N)
    (departureRate_birthDeathQ_le hlam.le))
  have hm (n : ℕ) : Measurable (coupledChain N m₀ n) :=
    (measurable_coupledChainAux N m₀ n).comp (measurable_prefixProj n)
  refine (TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton (Measure.dirac m₀) κ
    fun n ↦ (hm n).aemeasurable).mpr fun n w ↦ ?_
  rw [TauCeti.Probability.prefixLaw_singleton_eq_measure fun n ↦ (hm n).aemeasurable]
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, mul_one]
    have hset : {u : ℕ → ℝ | ∀ i : Fin 1, coupledChain N m₀ i.1 u = w i} =
        if m₀ = w 0 then Set.univ else ∅ := by
      ext u; simp only [Fin.forall_fin_one, coupledChain, coupledChainAux]
      split_ifs with h <;> simp [h]
    rw [hset, Measure.dirac_apply' _ (measurableSet_singleton _)]; split_ifs with h <;> simp [h]
  | succ n ih =>
    let A : Set (ℕ → ℝ) := {u | ∀ i : Fin (n + 1), coupledChain N m₀ i.1 u = w i.castSucc}
    let m := w (Fin.last n).castSucc; let j := w (Fin.last (n + 1))
    let B : Set (ℕ → ℝ) := {u | stepState N m (u n) = j}
    have hAB : {u : ℕ → ℝ | ∀ i : Fin (n + 2), coupledChain N m₀ i.1 u = w i} = A ∩ B := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A, B]
      refine ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, ?_⟩, fun ⟨hA, hB⟩ i ↦ ?_⟩
      · have hn := h (Fin.last n).castSucc; have hn1 := h (Fin.last (n + 1))
        simp only [Fin.val_castSucc, Fin.val_last] at hn hn1
        change stepState N (coupledChain N m₀ n u) (u n) = j at hn1; rwa [hn] at hn1
      · refine Fin.lastCases ?_ (fun k ↦ hA k) i
        have hn := hA (Fin.last n); simp only [Fin.val_last] at hn
        change stepState N (coupledChain N m₀ n u) (u n) = j; rwa [hn]
    let SA : Set (Fin n → ℝ) := {v | ∀ i : Fin (n + 1), coupledChainAux N m₀ i.1
      (fun k : Fin i.1 ↦ v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp i.isLt)⟩) =
      w i.castSucc}
    have hSA : MeasurableSet SA := by
      rw [show SA = ⋂ i : Fin (n + 1), (fun v : Fin n → ℝ ↦ coupledChainAux N m₀ i.1
          (fun k : Fin i.1 ↦ v ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp i.isLt)⟩)) ⁻¹'
          {w i.castSucc} by ext; simp [SA]]
      exact MeasurableSet.iInter fun i ↦ ((measurable_coupledChainAux N m₀ i.1).comp
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply
          (⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.lt_succ_iff.mp i.isLt)⟩ : Fin n)))
        (measurableSet_singleton _)
    have hSB : MeasurableSet {x : ℝ | stepState N m x = j} :=
      (measurable_stepState_single N m) (measurableSet_singleton j)
    have hB_law : unifSpaceMeasure B = κ m {j} := by
      change unifSpaceMeasure ((fun u : ℕ → ℝ ↦ u n) ⁻¹' {x | stepState N m x = j}) = _
      rw [← Measure.map_apply (measurable_pi_apply n) hSB, (hasLaw_eval_unifSpace n).map_eq,
        uniformMeasure_stepState_eq hN hlam m j, Matrix.rowStochastic.toKernel_apply_singleton,
        ← Matrix.uniformizedRowStochastic_val_apply, ENNReal.ofReal_coe_nnreal]
    rw [hAB, show A = prefixProj n ⁻¹' SA by ext; rfl,
      show B = (fun u : ℕ → ℝ ↦ u n) ⁻¹' {x | stepState N m x = j} by rfl,
      (indepFun_prefixProj_eval n).measure_inter_preimage_eq_mul SA _ hSA hSB,
      show prefixProj n ⁻¹' SA = A by ext; rfl,
      show (fun u : ℕ → ℝ ↦ u n) ⁻¹' {x | stepState N m x = j} = B by rfl,
      ih (fun i ↦ w i.castSucc), hB_law, Fin.prod_univ_castSucc, ← mul_assoc]; rfl

private def unifFiltration : Filtration ℕ (@MeasurableSpace.pi _ (fun _ : ℕ ↦ ℝ) _) where
  seq n := MeasurableSpace.comap (prefixProj n) MeasurableSpace.pi
  mono' _ _ hmn s hs := by
    rcases hs with ⟨t, ht, rfl⟩
    exact ⟨(fun v : Fin _ → ℝ ↦ fun i : Fin _ ↦ v (Fin.castLE hmn i)) ⁻¹' t,
      ht.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _), rfl⟩
  le' _ _ hs := by rcases hs with ⟨_, ht, hst⟩; exact hst ▸ ht.preimage (measurable_prefixProj _)

private lemma abs_coupledWalk_le (N : ℕ) (m₀ : Fin N) (u : ℕ → ℝ) :
    ∀ n : ℕ, |coupledWalk N m₀ n u| ≤ n
  | 0 => by simp [coupledWalk, coupledWalkAux]
  | n + 1 => by
      have hinc : |stepIncrement N (coupledChain N m₀ n u) (u n)| ≤ 1 := by
        dsimp only [stepIncrement]; split_ifs <;> norm_num
      have hcw : coupledWalk N m₀ (n + 1) u =
          coupledWalk N m₀ n u + stepIncrement N (coupledChain N m₀ n u) (u n) := rfl
      rw [hcw, Nat.cast_succ]
      linarith [abs_add_le (coupledWalk N m₀ n u) (stepIncrement N (coupledChain N m₀ n u) (u n)),
        abs_coupledWalk_le N m₀ u n]

private lemma memLp_coupledWalk_two (N : ℕ) (m₀ : Fin N) (n : ℕ) :
    MemLp (coupledWalk N m₀ n) 2 unifSpaceMeasure := by
  have : IsProbabilityMeasure unifSpaceMeasure := by dsimp only [unifSpaceMeasure]; infer_instance
  exact MemLp.of_bound
    ((measurable_coupledWalkAux N m₀ n).comp (measurable_prefixProj n)).aestronglyMeasurable n
    (Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using abs_coupledWalk_le N m₀ u n)

private lemma integral_prefix_mul_stepIncrement {N : ℕ} (hN : 1 ≤ N) (m₀ : Fin N) (n : ℕ)
    {φ : (Fin n → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ v, |φ v| ≤ C) :
    ∫ u, φ (prefixProj n u) * stepIncrement N (coupledChain N m₀ n u) (u n) ∂unifSpaceMeasure =
      0 := by
  have : IsProbabilityMeasure unifSpaceMeasure := by dsimp only [unifSpaceMeasure]; infer_instance
  obtain ⟨C, hC⟩ := hφ_bdd
  have hmC (m : Fin N) u :
      |if coupledChainAux N m₀ n (prefixProj n u) = m then φ (prefixProj n u) else 0| ≤
        max C 0 := by
    split_ifs
    · exact (hC _).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have hint (m : Fin N) : Integrable (fun u ↦
      (if coupledChainAux N m₀ n (prefixProj n u) = m then φ (prefixProj n u) else 0) *
        stepIncrement N m (u n)) unifSpaceMeasure := Integrable.of_bound
    (((Measurable.ite ((measurable_coupledChainAux N m₀ n) (measurableSet_singleton m))
      hφ_meas measurable_const).comp (measurable_prefixProj n)).mul
      ((measurable_stepIncrement_single N m).comp (measurable_pi_apply n))).aestronglyMeasurable
    (max C 0) (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h2 : |stepIncrement N m (u n)| ≤ 1 := by
        dsimp only [stepIncrement]; split_ifs <;> norm_num
      exact (mul_le_mul (hmC m u) h2 (abs_nonneg _) (le_max_right _ _)).trans_eq (mul_one _))
  have hsum (m : Fin N) :
      ∫ u, (if coupledChainAux N m₀ n (prefixProj n u) = m then φ (prefixProj n u) else 0) *
          stepIncrement N m (u n) ∂unifSpaceMeasure = 0 := by
    let f : (Fin n → ℝ) → ℝ := fun v ↦ if coupledChainAux N m₀ n v = m then φ v else 0
    have hf_meas : Measurable f :=
      Measurable.ite ((measurable_coupledChainAux N m₀ n) (measurableSet_singleton m))
        hφ_meas measurable_const
    have hf_int : Integrable (fun u ↦ f (prefixProj n u)) unifSpaceMeasure := Integrable.of_bound
      (hf_meas.comp (measurable_prefixProj n)).aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs, f] using hmC m u)
    have hg_meas := measurable_stepIncrement_single N m
    have hg_int : Integrable (fun u ↦ stepIncrement N m (u n)) unifSpaceMeasure :=
      Integrable.of_bound (hg_meas.comp (measurable_pi_apply n)).aestronglyMeasurable 1
        (Eventually.of_forall fun u ↦ by dsimp only [stepIncrement]; split_ifs <;> norm_num)
    have h0 : ∫ u : ℕ → ℝ, stepIncrement N m (u n) ∂unifSpaceMeasure = 0 := by
      rw [← integral_map (measurable_pi_apply n).aemeasurable hg_meas.aestronglyMeasurable,
        (hasLaw_eval_unifSpace n).map_eq, integral_stepIncrement_eq_zero hN m]
    change ∫ u : ℕ → ℝ, ((f ∘ prefixProj n) * (stepIncrement N m ∘ fun u : ℕ → ℝ ↦ u n)) u
      ∂unifSpaceMeasure = 0
    rw [((indepFun_prefixProj_eval n).comp hf_meas hg_meas).integral_mul_eq_mul_integral
        hf_int.aestronglyMeasurable hg_int.aestronglyMeasurable]
    change _ * ∫ u : ℕ → ℝ, stepIncrement N m (u n) ∂unifSpaceMeasure = 0; rw [h0, mul_zero]
  have hdecomp : (fun u ↦ φ (prefixProj n u) * stepIncrement N (coupledChain N m₀ n u) (u n)) =
      fun u ↦ ∑ m : Fin N,
        (if coupledChainAux N m₀ n (prefixProj n u) = m then φ (prefixProj n u) else 0) *
          stepIncrement N m (u n) := by
    ext u; rw [Finset.sum_eq_single (coupledChain N m₀ n u)]
    · change _ = (if coupledChain N m₀ n u = coupledChain N m₀ n u then _ else _) * _; simp
    · intro b _ hb; change (if coupledChain N m₀ n u = b then _ else _) * _ = 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hdecomp, integral_finsetSum Finset.univ (f := fun m u ↦
      (if coupledChainAux N m₀ n (prefixProj n u) = m then φ (prefixProj n u) else 0) *
        stepIncrement N m (u n)) fun m _ ↦ hint m]
  exact Finset.sum_eq_zero fun m _ ↦ hsum m

private lemma martingale_coupledWalk {N : ℕ} (hN : 1 ≤ N) (m₀ : Fin N) :
    Martingale (coupledWalk N m₀) unifFiltration unifSpaceMeasure := by
  classical
  have : IsProbabilityMeasure unifSpaceMeasure := by dsimp only [unifSpaceMeasure]; infer_instance
  refine martingale_of_setIntegral_eq_succ
    (fun n ↦ (measurable_coupledWalkAux N m₀ n).stronglyMeasurable.comp_measurable
      (comap_measurable (prefixProj n) :
        @Measurable (ℕ → ℝ) (Fin n → ℝ) (unifFiltration n) _ (prefixProj n)))
    (fun n ↦ (memLp_coupledWalk_two N m₀ n).integrable one_le_two) fun n s hs ↦ ?_
  change ∃ S, MeasurableSet S ∧ prefixProj n ⁻¹' S = s at hs
  rcases hs with ⟨S, hS, rfl⟩
  have hdiff : ∫ u in prefixProj n ⁻¹' S, coupledWalk N m₀ (n + 1) u ∂unifSpaceMeasure -
      ∫ u in prefixProj n ⁻¹' S, coupledWalk N m₀ n u ∂unifSpaceMeasure = 0 := by
    rw [← integral_sub ((memLp_coupledWalk_two N m₀ (n + 1)).integrable one_le_two).integrableOn
      ((memLp_coupledWalk_two N m₀ n).integrable one_le_two).integrableOn,
      ← integral_indicator (hS.preimage (measurable_prefixProj n)),
      show (prefixProj n ⁻¹' S).indicator
          (fun u ↦ coupledWalk N m₀ (n + 1) u - coupledWalk N m₀ n u) = fun u ↦
          S.indicator (fun _ ↦ (1 : ℝ)) (prefixProj n u) *
            stepIncrement N (coupledChain N m₀ n u) (u n) by
        ext u; rw [Set.indicator_apply, Set.mem_preimage]; split_ifs with hu
        · rw [Set.indicator_of_mem hu, one_mul]
          change (coupledWalk N m₀ n u + stepIncrement N (coupledChain N m₀ n u) (u n)) -
            coupledWalk N m₀ n u = _; ring
        · rw [Set.indicator_of_notMem hu, zero_mul]]
    exact integral_prefix_mul_stepIncrement hN m₀ n (measurable_const.indicator hS)
      ⟨1, fun v ↦ by rw [Set.indicator_apply]; split_ifs <;> norm_num⟩
  linarith

private lemma integral_sq_coupledWalk_le {N : ℕ} (hN : 1 ≤ N) (m₀ : Fin N) :
    ∀ n : ℕ, ∫ u, coupledWalk N m₀ n u ^ 2 ∂unifSpaceMeasure ≤ n
  | 0 => by simp [coupledWalk, coupledWalkAux]
  | n + 1 => by
      have : IsProbabilityMeasure unifSpaceMeasure := by
        dsimp only [unifSpaceMeasure]; infer_instance
      have ih := integral_sq_coupledWalk_le hN m₀ n
      have hW := (measurable_coupledWalkAux N m₀ n).comp (measurable_prefixProj n)
      have hinc : Measurable (fun u ↦ stepIncrement N (coupledChain N m₀ n u) (u n)) :=
        (measurable_from_prod_countable_right (f := Function.uncurry (stepIncrement N))
          (measurable_stepIncrement_single N)).comp (((measurable_coupledChainAux N m₀ n).comp
            (measurable_prefixProj n)).prodMk (measurable_pi_apply n))
      have hinc_le (u : ℕ → ℝ) : |stepIncrement N (coupledChain N m₀ n u) (u n)| ≤ 1 := by
        dsimp only [stepIncrement]; split_ifs <;> norm_num
      have hcross_int : Integrable
          (fun u ↦ 2 * (coupledWalk N m₀ n u * stepIncrement N (coupledChain N m₀ n u) (u n)))
          unifSpaceMeasure := Integrable.of_bound
        (measurable_const.mul (hW.mul hinc)).aestronglyMeasurable (2 * n)
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg two_pos.le]
          nlinarith [abs_coupledWalk_le N m₀ u n, hinc_le u, abs_nonneg (coupledWalk N m₀ n u),
            abs_nonneg (stepIncrement N (coupledChain N m₀ n u) (u n))])
      have hinc2_int : Integrable (fun u ↦ stepIncrement N (coupledChain N m₀ n u) (u n) ^ 2)
          unifSpaceMeasure :=
        Integrable.of_bound (hinc.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun u ↦
          by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hinc_le u))
      have hcross_zero :
          ∫ u, 2 * (coupledWalk N m₀ n u * stepIncrement N (coupledChain N m₀ n u) (u n))
            ∂unifSpaceMeasure = 0 := by
        rw [integral_const_mul]
        change 2 * ∫ u, coupledWalkAux N m₀ n (prefixProj n u) *
          stepIncrement N (coupledChain N m₀ n u) (u n) ∂unifSpaceMeasure = 0
        rw [integral_prefix_mul_stepIncrement hN m₀ n (measurable_coupledWalkAux N m₀ n)
          ⟨n, fun v ↦ by
            have : ∃ u, prefixProj n u = v := ⟨fun i ↦ if hi : i < n then v ⟨i, hi⟩ else 0,
              funext fun i ↦ by simp [prefixProj, i.isLt]⟩
            rcases this with ⟨u, rfl⟩; exact abs_coupledWalk_le N m₀ u n⟩, mul_zero]
      have hinc2_le :
          ∫ u, stepIncrement N (coupledChain N m₀ n u) (u n) ^ 2 ∂unifSpaceMeasure ≤ 1 :=
        (integral_mono hinc2_int (integrable_const 1) fun u ↦ by
          nlinarith [hinc_le u, abs_nonneg (stepIncrement N (coupledChain N m₀ n u) (u n)),
            sq_abs (stepIncrement N (coupledChain N m₀ n u) (u n))]).trans_eq (by simp)
      have hexp : (fun u ↦ coupledWalk N m₀ (n + 1) u ^ 2) = fun u ↦
          (coupledWalk N m₀ n u ^ 2 +
            2 * (coupledWalk N m₀ n u * stepIncrement N (coupledChain N m₀ n u) (u n))) +
            stepIncrement N (coupledChain N m₀ n u) (u n) ^ 2 := funext fun u ↦ by
        change (coupledWalk N m₀ n u + stepIncrement N (coupledChain N m₀ n u) (u n)) ^ 2 = _; ring
      have hadd1 : Integrable (fun u ↦ coupledWalk N m₀ n u ^ 2 +
          2 * (coupledWalk N m₀ n u * stepIncrement N (coupledChain N m₀ n u) (u n)))
          unifSpaceMeasure := (memLp_coupledWalk_two N m₀ n).integrable_sq.add hcross_int
      rw [hexp, integral_add hadd1 hinc2_int,
        integral_add (memLp_coupledWalk_two N m₀ n).integrable_sq hcross_int,
        hcross_zero, add_zero, Nat.cast_succ]; linarith

private def coupledJumpProcess (N : ℕ) (m₀ : Fin N) (t : ℝ≥0) (ω : (ℕ → ℝ) × (ℕ → ℝ)) :
    Fin N :=
  uniformizedJumpProcess (fun n ω ↦ coupledChain N m₀ n ω.2)
    (TauCeti.Probability.renewalCountNat (fun n ω ↦ Real.toNNReal (ω.1 n))) t ω

private lemma isMarkovJumpProcess_coupledJumpProcess {N : ℕ} (hN : 1 ≤ N) {lam : ℝ}
    (hlam : 0 < lam) (m₀ : Fin N) :
    IsMarkovJumpProcess
      ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure (2 * lam * N))).prod unifSpaceMeasure)
      (coupledJumpProcess N m₀) (Measure.dirac m₀) (birthDeathQ N lam) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΛ : 0 < 2 * lam * (N : ℝ) := by positivity
  have : IsProbabilityMeasure (expMeasure (2 * lam * N)) := isProbabilityMeasure_expMeasure hΛ
  have : IsProbabilityMeasure unifSpaceMeasure := by dsimp only [unifSpaceMeasure]; infer_instance
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure (2 * lam * N))
  obtain ⟨hE_indep, hE_law⟩ := exp_infinitePi_prod_props (Ω₂ := ℕ → ℝ) (μ₂ := unifSpaceMeasure) hΛ
  change IsMarkovJumpProcess (μE.prod unifSpaceMeasure) (coupledJumpProcess N m₀) _ _
  exact isMarkovJumpProcess_uniformized_of_expMeasure (Q := birthDeathQ N lam)
    (isMarkovGenerator_birthDeathQ hlam.le) inferInstance hΛ (departureRate_birthDeathQ_le hlam.le)
    (fun n ↦ ((measurable_coupledChainAux N m₀ n).comp (measurable_prefixProj n)).comp
      measurable_snd)
    ((hasLaw_coupledChain hN hlam m₀).comp
      (measurePreserving_snd (μ := μE) (ν := unifSpaceMeasure)).hasLaw)
    (fun n ↦ measurable_real_toNNReal.comp ((measurable_pi_apply n).comp measurable_fst))
    hE_indep hE_law (indepFun_prod
      (measurable_pi_iff.mpr fun n ↦ measurable_real_toNNReal.comp (measurable_pi_apply n))
      (measurable_pi_iff.mpr fun n ↦ (measurable_coupledChainAux N m₀ n).comp
        (measurable_prefixProj n)))

private lemma measurable_partialSups_abs_coupledWalk {N : ℕ} (m₀ : Fin N) :
    ∀ n : ℕ, Measurable (partialSups (fun r v ↦ |coupledWalk N m₀ r v|) n)
  | 0 => by
    rw [partialSups_zero]; exact continuous_abs.measurable.comp
      ((measurable_coupledWalkAux N m₀ 0).comp (measurable_prefixProj 0))
  | n + 1 => by
    rw [← Order.succ_eq_add_one, partialSups_succ]
    exact (measurable_partialSups_abs_coupledWalk m₀ n).sup (continuous_abs.measurable.comp
      ((measurable_coupledWalkAux N m₀ (n + 1)).comp (measurable_prefixProj (n + 1))))

private lemma partialSups_abs_coupledWalk_le {N : ℕ} (m₀ : Fin N) (u : ℕ → ℝ) :
    ∀ n : ℕ, partialSups (fun r v ↦ |coupledWalk N m₀ r v|) n u ≤ n
  | 0 => by simpa [partialSups_zero] using abs_coupledWalk_le N m₀ u 0
  | n + 1 => by
    rw [← Order.succ_eq_add_one, partialSups_succ]
    exact sup_le ((partialSups_abs_coupledWalk_le m₀ u n).trans (by exact_mod_cast Nat.le_succ n))
      (abs_coupledWalk_le N m₀ u (n + 1))

private lemma coupledJumpProcess_exit_prob_le {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    (m₀ : Fin N) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure (2 * lam * N))).prod unifSpaceMeasure).real
        {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
          ε ≤ |scaledState (coupledJumpProcess N m₀ t ω) - scaledState m₀|} ≤
      32 * lam * (T : ℝ) / (ε ^ 2 * N) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΛ : 0 < 2 * lam * (N : ℝ) := by positivity
  have : IsProbabilityMeasure (expMeasure (2 * lam * N)) := isProbabilityMeasure_expMeasure hΛ
  have : IsProbabilityMeasure unifSpaceMeasure := by dsimp only [unifSpaceMeasure]; infer_instance
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure (2 * lam * N))
  let unifCount (s : ℝ≥0) (w : ℕ → ℝ) : ℕ :=
    TauCeti.Probability.renewalCountNat (fun n (v : ℕ → ℝ) ↦ Real.toNNReal (v n)) s w
  let c : ℝ := ε * (N : ℝ) / 2
  have hc : 0 < c := by positivity
  let F_M : ℕ → (ℕ → ℝ) → ℝ := fun r v ↦ |coupledWalk N m₀ r v|
  let M (n : ℕ) (u : ℕ → ℝ) : ℝ := partialSups F_M n u
  let B (n : ℕ) : Set (ℕ → ℝ) := {u | c ≤ M n u}
  have hB_meas (n : ℕ) : MeasurableSet (B n) :=
    (measurable_partialSups_abs_coupledWalk m₀ n) measurableSet_Ici
  have hB_le (n : ℕ) : unifSpaceMeasure (B n) ≤
      ENNReal.ofReal (16 / (ε ^ 2 * (N : ℝ) ^ 2)) * (n : ℝ≥0∞) := by
    have hM0 (u : ℕ → ℝ) : 0 ≤ M n u := (abs_nonneg _).trans
      ((le_partialSups F_M 0 u).trans ((partialSups F_M).monotone (Nat.zero_le n) u))
    have hM2_int : Integrable (fun u ↦ M n u ^ 2) unifSpaceMeasure := Integrable.of_bound
      ((measurable_partialSups_abs_coupledWalk m₀ n).pow_const 2).aestronglyMeasurable
      ((n : ℝ) ^ 2) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_sq]
        exact pow_le_pow_left₀ (hM0 u) (partialSups_abs_coupledWalk_le m₀ u n) 2)
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun u ↦ sq_nonneg (M n u)) hM2_int (c ^ 2)
    have hdoob := MeasureTheory.Martingale.integral_sq_partialSups_norm_le
      (martingale_coupledWalk hN m₀) n (memLp_coupledWalk_two N m₀ n)
    have hW2 : ∫ u, ‖coupledWalk N m₀ n u‖ ^ 2 ∂unifSpaceMeasure ≤ n := by
      simpa only [Real.norm_eq_abs, sq_abs] using integral_sq_coupledWalk_le hN m₀ n
    have hreal : c ^ 2 * unifSpaceMeasure.real (B n) ≤ 4 * (n : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left (measureReal_mono (μ := unifSpaceMeasure)
        (s₁ := B n) (s₂ := {u | c ^ 2 ≤ M n u ^ 2})
        (fun u (hu : c ≤ M n u) ↦ pow_le_pow_left₀ hc.le hu 2) (measure_ne_top _ _))
        (sq_nonneg c)
      change ∫ ω, M n ω ^ 2 ∂unifSpaceMeasure ≤ _ at hdoob
      exact hm1.trans (hmark.trans (hdoob.trans (by linarith)))
    have hdiv : unifSpaceMeasure.real (B n) ≤ (16 / (ε ^ 2 * (N : ℝ) ^ 2)) * (n : ℝ) := by
      refine ((le_div_iff₀' (sq_pos_of_pos hc)).mpr hreal).trans_eq ?_
      dsimp only [c]; field_simp [hε.ne', hNp.ne']; ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top unifSpaceMeasure (B n)), ← measureReal_def]
    exact (ENNReal.ofReal_le_ofReal hdiv).trans_eq
      (by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast])
  have hNT_meas : Measurable (unifCount T) := TauCeti.Probability.measurable_renewalCountNat
    (fun n ↦ measurable_real_toNNReal.comp (measurable_pi_apply n)) T
  have hsub : {ω : (ℕ → ℝ) × (ℕ → ℝ) | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
        ε ≤ |scaledState (coupledJumpProcess N m₀ t ω) - scaledState m₀|} ⊆
      ⋃ n : ℕ, ({w : ℕ → ℝ | unifCount T w = n} ×ˢ B n) := by
    rintro ⟨w, u⟩ ⟨t, ht, hge⟩; refine Set.mem_iUnion.mpr ⟨unifCount T w, rfl, ?_⟩
    have hkn : unifCount t w ≤ unifCount T w :=
      TauCeti.Probability.monotone_renewalCountNat _ w ht.2
    have hct (s : ℝ≥0) :
        TauCeti.Probability.renewalCountNat (fun n ω ↦ Real.toNNReal (ω.1 n)) s (w, u) =
          unifCount s w :=
      TauCeti.Probability.renewalCountNat_comp (fun n (v : ℕ → ℝ) ↦ Real.toNNReal (v n))
        (fun ω : (ℕ → ℝ) × (ℕ → ℝ) ↦ ω.1) s (w, u)
    have hdiff : |scaledState (coupledJumpProcess N m₀ t (w, u)) - scaledState m₀| =
        |((coupledChain N m₀ (unifCount t w) u).1 : ℝ) - (m₀.1 : ℝ)| / (N : ℝ) := by
      simp only [coupledJumpProcess, uniformizedJumpProcess_apply, hct, scaledState_apply]
      rw [← sub_div, abs_div, abs_of_pos hNp]; congr 2; push_cast; ring
    have hM := (abs_coupledChain_sub_le hN m₀ u (unifCount t w)).trans
      (mul_le_mul_of_nonneg_left ((partialSups F_M).monotone hkn u) two_pos.le)
    rw [hdiff, le_div_iff₀ hNp] at hge
    change c ≤ M (unifCount T w) u
    dsimp only [M, c]; linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      {w : ℕ → ℝ | unifCount T w = n} ×ˢ B n) := fun m n hmn ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    rintro ⟨w, u⟩ ⟨hm, _⟩ ⟨hn, _⟩; exact hmn (hm.symm.trans hn)
  have hsum : (μE.prod unifSpaceMeasure) {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
        ε ≤ |scaledState (coupledJumpProcess N m₀ t ω) - scaledState m₀|} ≤
      ENNReal.ofReal (16 / (ε ^ 2 * (N : ℝ) ^ 2)) * ∫⁻ w, (unifCount T w : ℝ≥0∞) ∂μE := by
    refine (measure_mono hsub).trans ?_
    rw [measure_iUnion hdisj fun n ↦ (hNT_meas (measurableSet_singleton n)).prod (hB_meas n)]
    calc ∑' n : ℕ, (μE.prod unifSpaceMeasure) ({w | unifCount T w = n} ×ˢ B n)
        = ∑' n : ℕ, μE {w | unifCount T w = n} * unifSpaceMeasure (B n) := by
          simp_rw [Measure.prod_prod]
      _ ≤ ∑' n : ℕ, μE {w | unifCount T w = n} *
            (ENNReal.ofReal (16 / (ε ^ 2 * (N : ℝ) ^ 2)) * (n : ℝ≥0∞)) :=
          tsum_le_tsum fun n ↦ mul_le_mul_right (hB_le n) _
      _ = ENNReal.ofReal (16 / (ε ^ 2 * (N : ℝ) ^ 2)) *
            ∑' n : ℕ, (n : ℝ≥0∞) * μE {w | unifCount T w = n} := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun n ↦ by ring
      _ = ENNReal.ofReal (16 / (ε ^ 2 * (N : ℝ) ^ 2)) * ∫⁻ w, (unifCount T w : ℝ≥0∞) ∂μE := by
          congr 1
          have hdec : (fun w : ℕ → ℝ ↦ (unifCount T w : ℝ≥0∞)) =
              fun w ↦ ∑' n : ℕ, (unifCount T ⁻¹' {n}).indicator (fun _ ↦ (n : ℝ≥0∞)) w := by
            ext w; symm
            exact (tsum_eq_single (unifCount T w) fun n hn ↦
              Set.indicator_of_notMem (by simp [Ne.symm hn]) _).trans (Set.indicator_of_mem rfl _)
          conv_rhs => rw [hdec]
          rw [lintegral_tsum fun n ↦ (measurable_const.indicator
            (hNT_meas (measurableSet_singleton n))).aemeasurable]
          exact tsum_congr fun n ↦ by
            rw [lintegral_indicator (hNT_meas (measurableSet_singleton n)), setLIntegral_const,
              show (unifCount T ⁻¹' {n}) = {w | unifCount T w = n} from rfl]
  obtain ⟨hE_indep, hE_law⟩ := exp_infinitePi_props hΛ
  have hlin : ∫⁻ w, (unifCount T w : ℝ≥0∞) ∂μE ≤ (Real.toNNReal (2 * lam * N) : ℝ≥0∞) * T :=
    (lintegral_mono fun w ↦ TauCeti.Probability.natCast_renewalCountNat_le
      (fun n (v : ℕ → ℝ) ↦ Real.toNNReal (v n)) T w).trans_eq
      (TauCeti.Probability.lintegral_renewalCount_of_expMeasure hE_indep
        (fun n ↦ by simpa [Function.comp_def, Real.coe_toNNReal _ hΛ.le] using hE_law n) T)
  rw [measureReal_def]
  refine (ENNReal.toReal_mono (by finiteness) (hsum.trans (mul_le_mul_right hlin _))).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.coe_toReal, ENNReal.coe_toReal, Real.coe_toNNReal _ hΛ.le]
  field_simp [hε.ne', hNp.ne']; ring

private def dyadicGrid (T : ℝ≥0) (k : ℕ) (i : Fin (2 ^ k + 1)) : ℝ≥0 :=
  ((i : ℕ) : ℝ≥0) * (T / (2 ^ k : ℝ≥0))

private def dyadicExitEvent {Ω : Type*} {N : ℕ} (X : ℝ≥0 → Ω → Fin N)
    (m₀ : Fin N) (T : ℝ≥0) (ε : ℝ) (k : ℕ) : Set Ω :=
  {ω | ∃ i : Fin (2 ^ k + 1), ε ≤ |scaledState (X (dyadicGrid T k i) ω) - scaledState m₀|}

private lemma measurableSet_dyadicExitEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {X : ℝ≥0 → Ω → Fin N} {ν : Measure (Fin N)} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hX : IsMarkovJumpProcess P X ν Q) (m₀ : Fin N) (T : ℝ≥0) (ε : ℝ) (k : ℕ) :
    MeasurableSet (dyadicExitEvent X m₀ T ε k) := by
  rw [show dyadicExitEvent X m₀ T ε k = ⋃ i : Fin (2 ^ k + 1),
      (fun ω ↦ |scaledState (X (dyadicGrid T k i) ω) - scaledState m₀|) ⁻¹' Set.Ici ε by
    ext; simp [dyadicExitEvent]]
  exact MeasurableSet.iUnion fun i ↦ (continuous_abs.measurable.comp
    ((Measurable.of_discrete.comp (hX.measurable_eval _)).sub measurable_const)) measurableSet_Ici

private lemma dyadicExitEvent_compl_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {X : ℝ≥0 → Ω → Fin N} {ν : Measure (Fin N)} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hX : IsMarkovJumpProcess P X ν Q) (m₀ : Fin N) (T : ℝ≥0) (ε : ℝ) (k : ℕ) :
    P (dyadicExitEvent X m₀ T ε k)ᶜ =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (2 ^ k + 1) → Fin N ↦
          ∀ i, |scaledState (s i) - scaledState m₀| < ε),
        ctmcCylinderMass ν Q (dyadicGrid T k) s := by
  classical
  let FGood : Finset (Fin (2 ^ k + 1) → Fin N) :=
    Finset.univ.filter fun s ↦ ∀ i, |scaledState (s i) - scaledState m₀| < ε
  have heq : (dyadicExitEvent X m₀ T ε k)ᶜ =
      ⋃ s ∈ FGood, {ω | ∀ i, X (dyadicGrid T k i) ω = s i} := by
    ext ω; simp only [Set.mem_compl_iff, dyadicExitEvent, not_exists, not_le, Set.mem_iUnion,
      Set.mem_ofPred_eq, FGood, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨fun i ↦ X (dyadicGrid T k i) ω, h, fun _ ↦ rfl⟩,
      fun ⟨s, hs, hω⟩ i ↦ by rw [hω i]; exact hs i⟩
  rw [heq, measure_biUnion_finset (s := FGood) (fun s₁ _ s₂ _ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (funext fun i ↦ (h1 i).symm.trans (h2 i)))
      fun s _ ↦ by
    rw [show {ω | ∀ i, X (dyadicGrid T k i) ω = s i} =
        ⋂ i, X (dyadicGrid T k i) ⁻¹' {s i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ (hX.measurable_eval _) (measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun s _ ↦ hX.prob_cylinder_eq _ (dyadicGrid T k)
    (fun _ _ hij ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le) s

private lemma prob_dyadicExitEvent_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {N : ℕ} {X₁ : ℝ≥0 → Ω₁ → Fin N}
    {X₂ : ℝ≥0 → Ω₂ → Fin N} {ν : Measure (Fin N)} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hX₁ : IsMarkovJumpProcess P₁ X₁ ν Q) (hX₂ : IsMarkovJumpProcess P₂ X₂ ν Q)
    (m₀ : Fin N) (T : ℝ≥0) (ε : ℝ) (k : ℕ) :
    P₁ (dyadicExitEvent X₁ m₀ T ε k) = P₂ (dyadicExitEvent X₂ m₀ T ε k) := by
  have : IsProbabilityMeasure P₁ := hX₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hX₂.isProbabilityMeasure
  have heqc : P₁ (dyadicExitEvent X₁ m₀ T ε k)ᶜ = P₂ (dyadicExitEvent X₂ m₀ T ε k)ᶜ :=
    (dyadicExitEvent_compl_eq hX₁ m₀ T ε k).trans (dyadicExitEvent_compl_eq hX₂ m₀ T ε k).symm
  rw [← ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one (μ := P₁)),
    ← prob_compl_eq_one_sub (measurableSet_dyadicExitEvent hX₁ m₀ T ε k), heqc,
    prob_compl_eq_one_sub (measurableSet_dyadicExitEvent hX₂ m₀ T ε k),
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one (μ := P₂))]

private lemma exitEvent_ae_eq_iUnion_dyadic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {X : ℝ≥0 → Ω → Fin N} {ν : Measure (Fin N)} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hX : IsMarkovJumpProcess P X ν Q) (m₀ : Fin N) {T : ℝ≥0} (hT : 0 < T) (ε : ℝ) :
    {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε ≤ |scaledState (X t ω) - scaledState m₀|} =ᵐ[P]
      ⋃ k : ℕ, dyadicExitEvent X m₀ T ε k := by
  filter_upwards [hX.ae_isRightConstantPath] with ω hrc
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨t, ht, hge⟩
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact Set.mem_iUnion.mpr ⟨0, ⟨1, by simpa [dyadicGrid] using hge⟩⟩
    · obtain ⟨δ, hδ, hconst⟩ := hrc t
      have htend : Tendsto (fun k : ℕ ↦ T / (2 ^ k : ℝ≥0)) atTop (𝓝 0) := by
        simpa only [mul_zero, div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ≥0) ≤ 2⁻¹) (by norm_num))
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
      set h : ℝ≥0 := T / (2 ^ k : ℝ≥0); have hhpos : 0 < h := div_pos hT (by positivity)
      have hm_lt : ⌊t / h⌋₊ < 2 ^ k := (Nat.floor_lt zero_le).mpr <| by
        rw [div_lt_iff₀ hhpos, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ T (by positivity)]
        exact hlt
      have hmem : dyadicGrid T k ⟨⌊t / h⌋₊ + 1, Nat.add_lt_add_right hm_lt 1⟩ ∈
          Set.Ico t (t + δ) := by
        refine ⟨(div_le_iff₀ hhpos).mp (by exact_mod_cast (Nat.lt_floor_add_one (t / h)).le), ?_⟩
        dsimp only [dyadicGrid]; push_cast; rw [add_mul, one_mul]
        exact (add_le_add_left ((le_div_iff₀ hhpos).mp (Nat.floor_le zero_le)) h).trans_lt
          (add_lt_add_right hk t)
      dsimp only at hconst
      exact Set.mem_iUnion.mpr ⟨k, ⟨⌊t / h⌋₊ + 1, Nat.add_lt_add_right hm_lt 1⟩,
        by rwa [hconst _ hmem]⟩
  · obtain ⟨k, i, hi⟩ := Set.mem_iUnion.mp h
    refine ⟨dyadicGrid T k i, ⟨zero_le, ?_⟩, hi⟩
    dsimp only [dyadicGrid]
    calc ((i : ℕ) : ℝ≥0) * (T / (2 ^ k : ℝ≥0))
        ≤ ((2 ^ k : ℕ) : ℝ≥0) * (T / (2 ^ k : ℝ≥0)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) zero_le
      _ = T := by push_cast; exact mul_div_cancel₀ T (by positivity)

private lemma monotone_dyadicExitEvent {Ω' : Type*} {N : ℕ} (X' : ℝ≥0 → Ω' → Fin N)
    (m₀ : Fin N) (T : ℝ≥0) (ε : ℝ) : Monotone (dyadicExitEvent X' m₀ T ε) := by
  intro m n hmn ω ⟨i, hi⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hk_lt : 2 ^ d * (i : ℕ) < 2 ^ (m + d) + 1 := by
    have hk := Nat.lt_succ_iff.mp i.isLt; rw [pow_add, mul_comm (2 ^ m)]
    nlinarith [Nat.one_le_pow d 2 (by decide)]
  refine ⟨⟨2 ^ d * (i : ℕ), hk_lt⟩, ?_⟩
  have hgrid : dyadicGrid T (m + d) ⟨2 ^ d * (i : ℕ), hk_lt⟩ = dyadicGrid T m i := by
    dsimp only [dyadicGrid]; push_cast
    rw [pow_add, mul_comm ((2 : ℝ≥0) ^ m) ((2 : ℝ≥0) ^ d)]
    have : (2 : ℝ≥0) ^ d ≠ 0 := by positivity
    have : (2 : ℝ≥0) ^ m ≠ 0 := by positivity
    field_simp
  rwa [hgrid]

/-- Finite-horizon uniform deviation bound for any birth-death Markov jump process started at
`m₀`. -/
theorem probReal_uniformDeviation_init_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) {m₀ : Fin N}
    {X : ℝ≥0 → Ω → Fin N} (hX : IsMarkovJumpProcess P X (Measure.dirac m₀) (birthDeathQ N lam))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε ≤ |scaledState (X t ω) - scaledState m₀|} ≤
      32 * lam * (T : ℝ) / (ε ^ 2 * N) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT
  · have h1 : P (X 0 ⁻¹' {m₀}) = 1 := by
      rw [show X 0 ⁻¹' {m₀} = {ω | X 0 ω = m₀} from rfl, hX.prob_eval_zero_eq_init m₀,
        Measure.dirac_apply' _ (measurableSet_singleton m₀)]; simp
    have hnull0 : P (X 0 ⁻¹' {m₀})ᶜ = 0 := by
      rw [measure_compl ((hX.measurable_eval 0) (measurableSet_singleton m₀)) (measure_ne_top _ _),
        measure_univ, h1, tsub_self]
    have h0 : P {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) 0, ε ≤ |scaledState (X t ω) - scaledState m₀|} =
        0 := measure_mono_null (fun ω ⟨t, ht, hge⟩ ↦ by
      by_contra hxm
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      have : X 0 ω = m₀ := by simpa using hxm
      simp [this] at hge; linarith) hnull0
    rw [measureReal_def, h0]; simp
  · rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have hQ0 : birthDeathQ N 0 = 0 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [birthDeathQ_apply_diag, birthDeathRate_apply]
        · simp [birthDeathQ_apply_ne 0 hij, birthDeathRate_apply]
      have hae_dyad (k : ℕ) : P (dyadicExitEvent X m₀ T ε k) = 0 := by
        have hall : ∀ᵐ ω ∂P, ∀ i : Fin (2 ^ k + 1), X (dyadicGrid T k i) ω = m₀ :=
          ae_all_iff.mpr fun i ↦ by
            have hp1 : P.real {ω | X (dyadicGrid T k i) ω = m₀} = 1 := by
              rw [hX.probReal_eval_eq, hQ0, smul_zero, NormedSpace.exp_zero,
                Finset.sum_eq_single m₀]
              · simp [measureReal_def]
              · intro b _ hb; simp [Matrix.one_apply_ne hb]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            have hp : P {ω | X (dyadicGrid T k i) ω = m₀} = 1 :=
              (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) ENNReal.one_ne_top).mp
                (by simpa [← measureReal_def] using hp1)
            rw [ae_iff, show {ω | ¬X (dyadicGrid T k i) ω = m₀} =
                (X (dyadicGrid T k i) ⁻¹' {m₀})ᶜ by rfl,
              measure_compl ((hX.measurable_eval _) (measurableSet_singleton _))
                (measure_ne_top _ _), measure_univ,
              show P (X (dyadicGrid T k i) ⁻¹' {m₀}) = 1 from hp, tsub_self]
        exact measure_mono_null (s := dyadicExitEvent X m₀ T ε k)
          (t := {ω | ¬∀ i : Fin (2 ^ k + 1), X (dyadicGrid T k i) ω = m₀})
          (fun ω ⟨i, hi⟩ hmem ↦ by simp [hmem i] at hi; linarith) (by rwa [ae_iff] at hall)
      rw [measureReal_def, measure_congr (exitEvent_ae_eq_iUnion_dyadic hX m₀ hT ε),
        measure_iUnion_null_iff.mpr hae_dyad]; simp
    · have hcoupled := isMarkovJumpProcess_coupledJumpProcess hN hlam_pos m₀
      let μ := (Measure.infinitePi (fun _ : ℕ ↦ expMeasure (2 * lam * N))).prod unifSpaceMeasure
      have heq : P {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε ≤ |scaledState (X t ω) - scaledState m₀|} =
          μ {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
            ε ≤ |scaledState (coupledJumpProcess N m₀ t ω) - scaledState m₀|} := by
        rw [measure_congr (exitEvent_ae_eq_iUnion_dyadic hX m₀ hT ε),
          measure_congr (exitEvent_ae_eq_iUnion_dyadic hcoupled m₀ hT ε),
          (monotone_dyadicExitEvent X m₀ T ε).measure_iUnion,
          (monotone_dyadicExitEvent (coupledJumpProcess N m₀) m₀ T ε).measure_iUnion]
        exact iSup_congr fun k ↦ prob_dyadicExitEvent_eq hX hcoupled m₀ T ε k
      rw [measureReal_def, heq, ← measureReal_def]
      exact coupledJumpProcess_exit_prob_le hN hlam_pos m₀ T hε

/-- Single-point Law of Large Numbers (Theorem 4.1, `\label{7.1}`): if `scaledState (m₀ N) → γ`,
then the uniform deviation on `[0, T]` from `γ` tends to `0` in probability. -/
theorem tendsto_singlePoint_lln {lam : ℝ} (hlam : 0 ≤ lam) (T : ℝ≥0) {γ : ℝ}
    (_hγ : γ ∈ Set.Icc (0 : ℝ) 1) {m₀ : (N : ℕ) → Fin (N + 1)}
    (hm₀ : Tendsto (fun N ↦ scaledState (m₀ N)) atTop (𝓝 γ))
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    {X : ∀ N, ℝ≥0 → Ω N → Fin (N + 1)}
    (hX : ∀ N, IsMarkovJumpProcess (P N) (X N) (Measure.dirac (m₀ N)) (birthDeathQ (N + 1) lam))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      ε ≤ |scaledState (X N t ω) - γ|}) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hbound : Tendsto (fun N : ℕ ↦ 32 * lam * (T : ℝ) / ((ε / 2) ^ 2 * ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := 32 * lam * (T : ℝ) / (ε / 2) ^ 2)).mul hinv using 1
    · ext N; ring
    · rw [mul_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound
  filter_upwards [Metric.tendsto_nhds.mp hm₀ (ε / 2) (half_pos hε)] with N hN_close
  have : IsProbabilityMeasure (P N) := (hX N).isProbabilityMeasure
  refine (measureReal_mono
    (s₁ := {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε ≤ |scaledState (X N t ω) - γ|})
    (s₂ := {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      ε / 2 ≤ |scaledState (X N t ω) - scaledState (m₀ N)|})
    (fun ω ⟨t, ht, hge⟩ ↦ ⟨t, ht, by
      have := abs_sub_le (scaledState (X N t ω)) (scaledState (m₀ N)) γ
      rw [Real.dist_eq] at hN_close; linarith⟩) (measure_ne_top _ _)).trans
    (probReal_uniformDeviation_init_le (Nat.succ_pos N) hlam (hX N) T (half_pos hε))

/-- Single-point Law of Large Numbers in literal `sSup` form (Theorem 4.1, `\label{7.1}`). -/
theorem tendsto_singlePoint_lln_sSup {lam : ℝ} (hlam : 0 ≤ lam) (T : ℝ≥0) {γ : ℝ}
    (_hγ : γ ∈ Set.Icc (0 : ℝ) 1) {m₀ : (N : ℕ) → Fin (N + 1)}
    (hm₀ : Tendsto (fun N ↦ scaledState (m₀ N)) atTop (𝓝 γ))
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    {X : ∀ N, ℝ≥0 → Ω N → Fin (N + 1)}
    (hX : ∀ N, IsMarkovJumpProcess (P N) (X N) (Measure.dirac (m₀ N))
      (birthDeathQ (N + 1) lam))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ sSup ((fun t : ℝ≥0 ↦
      |scaledState (X N t ω) - γ|) '' Set.Icc 0 T)}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun N ↦ ?_) (tendsto_singlePoint_lln hlam T _hγ hm₀ hX (half_pos hε))
  have : IsProbabilityMeasure (P N) := (hX N).isProbabilityMeasure
  refine measureReal_mono
    (s₁ := {ω | ε ≤ sSup ((fun t : ℝ≥0 ↦ |scaledState (X N t ω) - γ|) '' Set.Icc 0 T)})
    (s₂ := {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε / 2 ≤ |scaledState (X N t ω) - γ|})
    (fun ω hω ↦ ?_) (measure_ne_top _ _)
  have hne : ((fun t : ℝ≥0 ↦ |scaledState (X N t ω) - γ|) '' Set.Icc 0 T).Nonempty :=
    ⟨|scaledState (X N 0 ω) - γ|, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hlt : ε / 2 < sSup ((fun t : ℝ≥0 ↦ |scaledState (X N t ω) - γ|) '' Set.Icc 0 T) :=
    (half_lt_self hε).trans_le hω
  obtain ⟨y, ⟨t, ht, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨t, ht, hy.le⟩

/-- Concrete `N = 4, lam = 1` counterexample to the Section 4.1 remark `\mathbb{E}(J^N(T)) \le N T`:
the interior departure rate at state `3` (`⟨2, _⟩`) is `6 > 4`, exceeding the boundary rate `4` at
state `4` (`⟨3, _⟩`). -/
theorem birthDeathQ_departureRate_four :
    Matrix.departureRate (birthDeathQ 4 1) ⟨2, by decide⟩ = 6 ∧
      4 < Matrix.departureRate (birthDeathQ 4 1) ⟨2, by decide⟩ ∧
      Matrix.departureRate (birthDeathQ 4 1) ⟨3, by decide⟩ = 4 := by
  have h2 : Matrix.departureRate (birthDeathQ 4 1) ⟨2, by decide⟩ = 6 := by
    rw [departureRate_birthDeathQ]; norm_num
  have h3 : Matrix.departureRate (birthDeathQ 4 1) ⟨3, by decide⟩ = 4 := by
    rw [departureRate_birthDeathQ]; norm_num
  exact ⟨h2, by linarith, h3⟩

/-- General counterexample (`3 ≤ N`, `0 < lam`) to the Section 4.1 remark that the jump intensity
is maximal at the upper boundary `N`: `departureRate (birthDeathQ N lam) ⟨N - 1, _⟩ = lam * N`
whereas `departureRate (birthDeathQ N lam) ⟨N - 2, _⟩ = 2 * lam * (N - 1) > lam * N`. -/
theorem birthDeathQ_departureRate_gt_N {N : ℕ} (hN : 3 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    Matrix.departureRate (birthDeathQ N lam) ⟨N - 1, by omega⟩ = lam * N ∧
      Matrix.departureRate (birthDeathQ N lam) ⟨N - 2, by omega⟩ = 2 * lam * ((N : ℝ) - 1) ∧
      Matrix.departureRate (birthDeathQ N lam) ⟨N - 1, by omega⟩ <
        Matrix.departureRate (birthDeathQ N lam) ⟨N - 2, by omega⟩ := by
  have hN1 : ¬ (N - 1 + 1 < N) := by omega
  have hN1_pos : 0 < N - 1 := by omega
  have htop : Matrix.departureRate (birthDeathQ N lam) ⟨N - 1, by omega⟩ = lam * N := by
    rw [departureRate_birthDeathQ]
    simp only [hN1, ↓reduceIte, hN1_pos, zero_add]
    have hcast : ((N - 1 + 1 : ℕ) : ℝ) = N := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    rw [hcast]
  have hN2_lt : N - 2 + 1 < N := by omega
  have hN2_pos : 0 < N - 2 := by omega
  have hmid : Matrix.departureRate (birthDeathQ N lam) ⟨N - 2, by omega⟩ =
      2 * lam * ((N : ℝ) - 1) := by
    rw [departureRate_birthDeathQ]
    simp only [hN2_lt, ↓reduceIte, hN2_pos]
    have hcast : ((N - 2 + 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have : N - 2 + 1 = N - 1 := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]; ring
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨htop, hmid, ?_⟩
  rw [htop, hmid]
  nlinarith

end Papers.arxiv_2212_01975

end
