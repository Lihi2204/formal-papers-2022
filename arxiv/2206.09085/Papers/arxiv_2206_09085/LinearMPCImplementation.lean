module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09085.LinearMPCCosts

import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Offline Pre-Computation and Online Convex MPC Equivalence

This module formalizes Section 4.3 (lines 955–991) of Wu–Villanueva–Houska (`arXiv:2206.09085`)
under standard Lean axioms:

1. **Offline pre-computed error sets and distributions**:
   `centralErrorSet` ($Z_k = \bigoplus_{i=0}^{k-1} M^i W_{\mathrm{c}}$), compactness
   `isCompact_centralErrorSet`, convexity `convex_centralErrorSet`, `offsetFreeErrorMeasure`
   ($q_k$), support localization `ae_mem_centralErrorSet_offsetFreeErrorMeasure`, and iterated
   Markovian recursion `integral_offsetFreeErrorMeasure_succ`.
2. **Pre-computed convex stage and terminal costs**:
   `precomputedStageCost` ($S_k$) and `precomputedTerminalCost` ($S_N$) together with joint
   convexity proofs `convexOn_precomputedStageCost` and `convexOn_precomputedTerminalCost`.
3. **Exact online convex MPC equivalence**:
   `nominalStateTraj`, `onlineLinearMPCObjective`, `onlineLinearMPCValue`, and the exact identity
   `onlineLinearMPCValue_eq_mpcValue` equating `\eqref{eq::MPCimplementation}` to `\eqref{eq::MPC}`
   under forward invariance of `X`.

## Main declarations

- `Papers.«arxiv-2206.09085».centralErrorSet`,
  `Papers.«arxiv-2206.09085».offsetFreeErrorMeasure`,
  `Papers.«arxiv-2206.09085».precomputedStageCost`,
  `Papers.«arxiv-2206.09085».precomputedTerminalCost`,
  `Papers.«arxiv-2206.09085».convexOn_precomputedStageCost`,
  `Papers.«arxiv-2206.09085».convexOn_precomputedTerminalCost`,
  `Papers.«arxiv-2206.09085».nominalStateTraj`,
  `Papers.«arxiv-2206.09085».onlineLinearMPCObjective`,
  `Papers.«arxiv-2206.09085».onlineLinearMPCValue`,
  `Papers.«arxiv-2206.09085».onlineLinearMPCValue_eq_mpcValue`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`), Section 4.3 (lines 955–991):
  $Z_{k+1}$, $q_k$, $S_k$, $S_N$, convexity of $S_k, S_N$, and `\eqref{eq::MPCimplementation}`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2206_09085

section OfflinePrecomputationAndOnlineMPC

/-- Central error reachable sets $Z_0 = \{0\}$, $Z_{k+1} = \bigoplus_{i=0}^k M^i W_{\mathrm{c}}$. -/
@[expose] def centralErrorSet {nx : ℕ} (M : Matrix (Fin nx) (Fin nx) ℝ)
    (Wc : EuclideanDomain nx) : ℕ → Set (EuclideanSpace ℝ (Fin nx))
  | 0 => {0}
  | k + 1 =>
    {z | ∃ zk ∈ centralErrorSet M Wc k, ∃ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      z = zk + WithLp.toLp 2 ((M ^ k) *ᵥ wc.ofLp)}

@[simp]
theorem centralErrorSet_zero {nx : ℕ} (M : Matrix (Fin nx) (Fin nx) ℝ)
    (Wc : EuclideanDomain nx) : centralErrorSet M Wc 0 = {0} := rfl

@[simp]
theorem mem_centralErrorSet_succ_iff {nx : ℕ} (M : Matrix (Fin nx) (Fin nx) ℝ)
    (Wc : EuclideanDomain nx) (k : ℕ) (z : EuclideanSpace ℝ (Fin nx)) :
    z ∈ centralErrorSet M Wc (k + 1) ↔
      ∃ zk ∈ centralErrorSet M Wc k, ∃ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
        z = zk + WithLp.toLp 2 ((M ^ k) *ᵥ wc.ofLp) := Iff.rfl

/-- Alternative forward-step characterization $Z_{k+1} = M Z_k \oplus W_{\mathrm{c}}$. -/
theorem centralErrorSet_succ_eq_step {nx : ℕ} (M : Matrix (Fin nx) (Fin nx) ℝ)
    (Wc : EuclideanDomain nx) (k : ℕ) :
    centralErrorSet M Wc (k + 1) =
      {z | ∃ zk ∈ centralErrorSet M Wc k, ∃ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
        z = WithLp.toLp 2 (M *ᵥ zk.ofLp) + wc} := by
  induction k with
  | zero =>
    ext z; simp only [centralErrorSet_zero, mem_centralErrorSet_succ_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, exists_eq_left, pow_zero, Matrix.one_mulVec, WithLp.toLp_ofLp,
      zero_add, WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero]
  | succ k ih =>
    ext z
    simp only [Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · intro hz
      rw [mem_centralErrorSet_succ_iff] at hz
      rcases hz with ⟨zk1, hzk1, wc2, hwc2, rfl⟩
      rw [ih] at hzk1
      simp only [Set.mem_ofPred_eq] at hzk1
      rcases hzk1 with ⟨zk, hzk, wc1, hwc1, rfl⟩
      refine ⟨zk + WithLp.toLp 2 ((M ^ k) *ᵥ wc2.ofLp),
        (mem_centralErrorSet_succ_iff M Wc k _).2 ⟨zk, hzk, wc2, hwc2, rfl⟩,
        wc1, hwc1, ?_⟩
      ext i
      simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec_add, pow_succ',
        Matrix.mulVec_mulVec]
      ring
    · rintro ⟨zk1, hzk1, wc1, hwc1, rfl⟩
      rw [mem_centralErrorSet_succ_iff] at hzk1
      rcases hzk1 with ⟨zk, hzk, wc2, hwc2, rfl⟩
      rw [mem_centralErrorSet_succ_iff]
      refine ⟨WithLp.toLp 2 (M *ᵥ zk.ofLp) + wc1, ?_, wc2, hwc2, ?_⟩
      · rw [ih]; exact ⟨zk, hzk, wc1, hwc1, rfl⟩
      · ext i
        simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec_add, pow_succ',
          Matrix.mulVec_mulVec]
        ring

/-- Nonemptiness of `centralErrorSet M Wc k`. -/
theorem nonempty_centralErrorSet {nx : ℕ} (M : Matrix (Fin nx) (Fin nx) ℝ)
    (Wc : EuclideanDomain nx) (k : ℕ) : (centralErrorSet M Wc k).Nonempty := by
  induction k with
  | zero => exact Set.singleton_nonempty 0
  | succ k ih =>
    obtain ⟨zk, hzk⟩ := ih
    obtain ⟨wc, hwc⟩ := Wc.nonempty
    exact ⟨zk + WithLp.toLp 2 ((M ^ k) *ᵥ wc.ofLp),
      (mem_centralErrorSet_succ_iff M Wc k _).2 ⟨zk, hzk, wc, hwc, rfl⟩⟩

/-- Compactness of `centralErrorSet M Wc k`. -/
theorem isCompact_centralErrorSet {nx : ℕ} (M : Matrix (Fin nx) (Fin nx) ℝ)
    (Wc : EuclideanDomain nx) (k : ℕ) : IsCompact (centralErrorSet M Wc k) := by
  induction k with
  | zero => exact isCompact_singleton
  | succ k ih =>
    have himg : centralErrorSet M Wc (k + 1) =
        (fun p : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nx) ↦
          p.1 + WithLp.toLp 2 ((M ^ k) *ᵥ p.2.ofLp)) ''
          (centralErrorSet M Wc k ×ˢ (Wc : Set (EuclideanSpace ℝ (Fin nx)))) := by
      ext z
      simp only [mem_centralErrorSet_succ_iff, Set.mem_image, Set.mem_prod, SetLike.mem_coe,
        Prod.exists]
      refine ⟨fun ⟨zk, hzk, wc, hwc, h⟩ ↦ ⟨zk, wc, ⟨hzk, hwc⟩, h.symm⟩,
        fun ⟨zk, wc, ⟨hzk, hwc⟩, h⟩ ↦ ⟨zk, hzk, wc, hwc, h.symm⟩⟩
    rw [himg]
    refine (ih.prod Wc.isCompact).image ?_
    exact continuous_fst.add
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ k)).continuous.comp continuous_snd)

/-- Convexity of `centralErrorSet M Wc k` when `Wc` is convex. -/
theorem convex_centralErrorSet {nx : ℕ} (M : Matrix (Fin nx) (Fin nx) ℝ)
    {Wc : EuclideanDomain nx} (hWc : Convex ℝ (Wc : Set (EuclideanSpace ℝ (Fin nx))))
    (k : ℕ) : Convex ℝ (centralErrorSet M Wc k) := by
  induction k with
  | zero => exact convex_singleton 0
  | succ k ih =>
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rw [mem_centralErrorSet_succ_iff] at hz₁ hz₂ ⊢
    rcases hz₁ with ⟨zk₁, hzk₁, wc₁, hwc₁, rfl⟩
    rcases hz₂ with ⟨zk₂, hzk₂, wc₂, hwc₂, rfl⟩
    refine ⟨a • zk₁ + b • zk₂, ih hzk₁ hzk₂ ha hb hab,
      a • wc₁ + b • wc₂, hWc hwc₁ hwc₂ ha hb hab, ?_⟩
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul]
    ring

/-- Offset-free error distributions $q_0 = \delta_0$ and
$q_{k+1} = (M \cdot + \overline{w})_\# (q_k \otimes \overline{\omega})$. -/
@[expose] def offsetFreeErrorMeasure {nx : ℕ} (M : Matrix (Fin nx) (Fin nx) ℝ)
    {Wbar : EuclideanDomain nx} (wbar_law : ProbSpace ↥Wbar) :
    ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin nx))
  | 0 => ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  | k + 1 =>
    let step : EuclideanSpace ℝ (Fin nx) × ↥Wbar → EuclideanSpace ℝ (Fin nx) :=
      fun xw ↦ WithLp.toLp 2 (M *ᵥ xw.1.ofLp) + xw.2.1
    have hcont : Continuous step :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)
    have hprob : IsProbabilityMeasure
        (((offsetFreeErrorMeasure M wbar_law k : Measure (EuclideanSpace ℝ (Fin nx))).prod
          ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)).map step) :=
      (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 inferInstance
    ⟨_, hprob⟩

@[simp]
theorem toMeasure_offsetFreeErrorMeasure_zero {nx : ℕ} (M : Matrix (Fin nx) (Fin nx) ℝ)
    {Wbar : EuclideanDomain nx} (wbar_law : ProbSpace ↥Wbar) :
    ((offsetFreeErrorMeasure M wbar_law 0 : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx))) :
      Measure (EuclideanSpace ℝ (Fin nx))) = Measure.dirac 0 := rfl

@[simp]
theorem toMeasure_offsetFreeErrorMeasure_succ {nx : ℕ} (M : Matrix (Fin nx) (Fin nx) ℝ)
    {Wbar : EuclideanDomain nx} (wbar_law : ProbSpace ↥Wbar) (k : ℕ) :
    ((offsetFreeErrorMeasure M wbar_law (k + 1) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin nx))) :
      Measure (EuclideanSpace ℝ (Fin nx))) =
      (((offsetFreeErrorMeasure M wbar_law k : Measure (EuclideanSpace ℝ (Fin nx))).prod
        ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)).map
        (fun xw : EuclideanSpace ℝ (Fin nx) × ↥Wbar ↦
          WithLp.toLp 2 (M *ᵥ xw.1.ofLp) + xw.2.1)) := rfl

/-- `offsetFreeErrorMeasure M wbar_law k` is supported on `centralErrorSet M Wbar k`. -/
theorem ae_mem_centralErrorSet_offsetFreeErrorMeasure {nx : ℕ}
    (M : Matrix (Fin nx) (Fin nx) ℝ) {Wbar : EuclideanDomain nx} (wbar_law : ProbSpace ↥Wbar)
    (k : ℕ) :
    ∀ᵐ z ∂(offsetFreeErrorMeasure M wbar_law k : Measure (EuclideanSpace ℝ (Fin nx))),
      z ∈ centralErrorSet M Wbar k := by
  induction k with
  | zero =>
    rw [toMeasure_offsetFreeErrorMeasure_zero, ae_dirac_iff (by simp)]
    exact Set.mem_singleton 0
  | succ k ih =>
    let step : EuclideanSpace ℝ (Fin nx) × ↥Wbar → EuclideanSpace ℝ (Fin nx) :=
      fun xw ↦ WithLp.toLp 2 (M *ᵥ xw.1.ofLp) + xw.2.1
    have hcont : Continuous step :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)
    rw [toMeasure_offsetFreeErrorMeasure_succ]
    change ∀ᵐ z ∂(((offsetFreeErrorMeasure M wbar_law k :
        Measure (EuclideanSpace ℝ (Fin nx))).prod
        ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)).map step),
      z ∈ centralErrorSet M Wbar (k + 1)
    refine (ae_map_iff hcont.measurable.aemeasurable
      (isCompact_centralErrorSet M Wbar (k + 1)).isClosed.measurableSet).2 ?_
    have hprod : ∀ᵐ xw ∂((offsetFreeErrorMeasure M wbar_law k :
        Measure (EuclideanSpace ℝ (Fin nx))).prod
        ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)),
        xw.1 ∈ centralErrorSet M Wbar k :=
      Measure.quasiMeasurePreserving_fst.ae ih
    filter_upwards [hprod] with xw hxw
    change step xw ∈ centralErrorSet M Wbar (k + 1)
    rw [centralErrorSet_succ_eq_step]
    exact ⟨xw.1, hxw, xw.2.1, xw.2.2, rfl⟩

/-- Integrability of any continuous function on `ℝ^{nx}` against `offsetFreeErrorMeasure`. -/
theorem integrable_of_continuous_offsetFreeErrorMeasure {nx : ℕ}
    (M : Matrix (Fin nx) (Fin nx) ℝ) {Wbar : EuclideanDomain nx} (wbar_law : ProbSpace ↥Wbar)
    (k : ℕ) {φ : EuclideanSpace ℝ (Fin nx) → ℝ} (hφ : Continuous φ) :
    Integrable φ (offsetFreeErrorMeasure M wbar_law k : Measure (EuclideanSpace ℝ (Fin nx))) := by
  obtain ⟨z₀, hz₀⟩ := nonempty_centralErrorSet M Wbar k
  obtain ⟨m₀, _, hm₀⟩ := (isCompact_centralErrorSet M Wbar k).exists_isMaxOn ⟨z₀, hz₀⟩
    hφ.norm.continuousOn
  refine Integrable.of_bound hφ.aestronglyMeasurable ‖φ m₀‖ ?_
  filter_upwards [ae_mem_centralErrorSet_offsetFreeErrorMeasure M wbar_law k] with z hz
  exact hm₀ hz

/-- Iterated expectation identity for `offsetFreeErrorMeasure M wbar_law (k + 1)`. -/
theorem integral_offsetFreeErrorMeasure_succ {nx : ℕ}
    (M : Matrix (Fin nx) (Fin nx) ℝ) {Wbar : EuclideanDomain nx} (wbar_law : ProbSpace ↥Wbar)
    (k : ℕ) {φ : EuclideanSpace ℝ (Fin nx) → ℝ} (hφ : Continuous φ) :
    ∫ z, φ z ∂(offsetFreeErrorMeasure M wbar_law (k + 1) :
      Measure (EuclideanSpace ℝ (Fin nx))) =
      ∫ z, (∫ wbar : ↥Wbar, φ (WithLp.toLp 2 (M *ᵥ z.ofLp) + wbar.1)
        ∂((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar))
        ∂(offsetFreeErrorMeasure M wbar_law k : Measure (EuclideanSpace ℝ (Fin nx))) := by
  let step : EuclideanSpace ℝ (Fin nx) × ↥Wbar → EuclideanSpace ℝ (Fin nx) :=
    fun xw ↦ WithLp.toLp 2 (M *ᵥ xw.1.ofLp) + xw.2.1
  have hcont : Continuous step :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  obtain ⟨z₀, hz₀⟩ := nonempty_centralErrorSet M Wbar (k + 1)
  obtain ⟨m₀, _, hm₀⟩ := (isCompact_centralErrorSet M Wbar (k + 1)).exists_isMaxOn ⟨z₀, hz₀⟩
    hφ.norm.continuousOn
  have hae : ∀ᵐ xw ∂((offsetFreeErrorMeasure M wbar_law k :
      Measure (EuclideanSpace ℝ (Fin nx))).prod
      ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)),
      ‖φ (step xw)‖ ≤ ‖φ m₀‖ := by
    have hprod : ∀ᵐ xw ∂((offsetFreeErrorMeasure M wbar_law k :
        Measure (EuclideanSpace ℝ (Fin nx))).prod
        ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)),
        xw.1 ∈ centralErrorSet M Wbar k :=
      Measure.quasiMeasurePreserving_fst.ae
        (ae_mem_centralErrorSet_offsetFreeErrorMeasure M wbar_law k)
    filter_upwards [hprod] with xw hxw
    refine hm₀ ?_
    rw [centralErrorSet_succ_eq_step]
    exact ⟨xw.1, hxw, xw.2.1, xw.2.2, rfl⟩
  have hint_prod : Integrable (fun xw ↦ φ (step xw))
      ((offsetFreeErrorMeasure M wbar_law k : Measure (EuclideanSpace ℝ (Fin nx))).prod
        ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)) :=
    Integrable.of_bound (hφ.comp hcont).aestronglyMeasurable ‖φ m₀‖ hae
  rw [toMeasure_offsetFreeErrorMeasure_succ]
  change ∫ z, φ z ∂(((offsetFreeErrorMeasure M wbar_law k :
      Measure (EuclideanSpace ℝ (Fin nx))).prod
      ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)).map step) = _
  rw [integral_map hcont.measurable.aemeasurable hφ.aestronglyMeasurable]
  exact MeasureTheory.integral_prod (fun xw ↦ φ (step xw)) hint_prod

/-- Offline pre-computed stage cost
$S_k(z, u) = \max_{z_{\mathrm{c}} \in Z_k} \int \Theta(z + z_{\mathrm{c}} + \overline{z}, u)\,
q_k(\mathrm{d}\overline{z})$. -/
@[expose] def precomputedStageCost {nx nu : ℕ}
    (Θ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (Zk : Set (EuclideanSpace ℝ (Fin nx)))
    (qk : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx)))
    (z : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)) : ℝ :=
  sSup ((fun zc : EuclideanSpace ℝ (Fin nx) ↦
    ∫ zbar, Θ (z + zc + zbar) u ∂(qk : Measure (EuclideanSpace ℝ (Fin nx)))) '' Zk)

theorem precomputedStageCost_def {nx nu : ℕ}
    (Θ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (Zk : Set (EuclideanSpace ℝ (Fin nx)))
    (qk : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx))) :
    precomputedStageCost Θ Zk qk = fun z u ↦
      sSup ((fun zc : EuclideanSpace ℝ (Fin nx) ↦
        ∫ zbar, Θ (z + zc + zbar) u ∂(qk : Measure (EuclideanSpace ℝ (Fin nx)))) '' Zk) := rfl

/-- Offline pre-computed terminal cost
$S_N(z) = \max_{z_{\mathrm{c}} \in Z_N} \int \Pi(z + z_{\mathrm{c}} + \overline{z})\,
q_N(\mathrm{d}\overline{z})$. -/
@[expose] def precomputedTerminalCost {nx : ℕ}
    (piFun : EuclideanSpace ℝ (Fin nx) → ℝ)
    (ZN : Set (EuclideanSpace ℝ (Fin nx)))
    (qN : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx)))
    (z : EuclideanSpace ℝ (Fin nx)) : ℝ :=
  sSup ((fun zc : EuclideanSpace ℝ (Fin nx) ↦
    ∫ zbar, piFun (z + zc + zbar) ∂(qN : Measure (EuclideanSpace ℝ (Fin nx)))) '' ZN)

theorem precomputedTerminalCost_def {nx : ℕ}
    (piFun : EuclideanSpace ℝ (Fin nx) → ℝ)
    (ZN : Set (EuclideanSpace ℝ (Fin nx)))
    (qN : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx))) :
    precomputedTerminalCost piFun ZN qN = fun z ↦
      sSup ((fun zc : EuclideanSpace ℝ (Fin nx) ↦
        ∫ zbar, piFun (z + zc + zbar) ∂(qN : Measure (EuclideanSpace ℝ (Fin nx)))) '' ZN) := rfl

/-- Joint convexity of `precomputedStageCost Θ Zk qk` in `(z, u)` when `Θ` is jointly convex. -/
theorem convexOn_precomputedStageCost {nx nu : ℕ}
    {Θ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ}
    (hΘ_cont : Continuous (Function.uncurry Θ))
    (hΘ_conv : ConvexOn ℝ Set.univ
      (fun zu : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦ Θ zu.1 zu.2))
    {Zk Ek : Set (EuclideanSpace ℝ (Fin nx))}
    (hZk_ne : Zk.Nonempty) (hZk_cpt : IsCompact Zk)
    (hEk_cpt : IsCompact Ek)
    {qk : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx))}
    (hqk_supp : ∀ᵐ zbar ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))), zbar ∈ Ek) :
    ConvexOn ℝ Set.univ
      (fun zu : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) ↦
        precomputedStageCost Θ Zk qk zu.1 zu.2) := by
  have hint_supp : ∀ (z : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
      (zc : EuclideanSpace ℝ (Fin nx)),
      Integrable (fun zbar ↦ Θ (z + zc + zbar) u)
        (qk : Measure (EuclideanSpace ℝ (Fin nx))) := by
    intro z u zc
    have hc : Continuous fun zbar ↦ Θ (z + zc + zbar) u :=
      hΘ_cont.comp (((continuous_const.add continuous_id).prodMk continuous_const))
    rcases Ek.eq_empty_or_nonempty with rfl | hEk_ne
    · have hm0 : (qk : Measure (EuclideanSpace ℝ (Fin nx))) Set.univ = 0 := by
        simp [ae_iff] at hqk_supp
      have h1 : (qk : Measure (EuclideanSpace ℝ (Fin nx))) Set.univ = 1 := measure_univ
      exact absurd (hm0.symm.trans h1) zero_ne_one
    · obtain ⟨m₀, _, hm₀⟩ := hEk_cpt.exists_isMaxOn hEk_ne hc.norm.continuousOn
      refine Integrable.of_bound hc.aestronglyMeasurable ‖Θ (z + zc + m₀) u‖ ?_
      filter_upwards [hqk_supp] with zbar hzbar
      exact hm₀ hzbar
  have hzc_cont : ∀ (z : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu)),
      ContinuousOn (fun zc : EuclideanSpace ℝ (Fin nx) ↦
        ∫ zbar, Θ (z + zc + zbar) u ∂(qk : Measure (EuclideanSpace ℝ (Fin nx)))) Zk := by
    intro z u
    rcases Ek.eq_empty_or_nonempty with rfl | hEk_ne
    · have hm0 : (qk : Measure (EuclideanSpace ℝ (Fin nx))) Set.univ = 0 := by
        simp [ae_iff] at hqk_supp
      have h1 : (qk : Measure (EuclideanSpace ℝ (Fin nx))) Set.univ = 1 := measure_univ
      exact absurd (hm0.symm.trans h1) zero_ne_one
    · intro zc₀ hzc₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let K_prod := (Metric.closedBall zc₀ 1) ×ˢ Ek
      have hK_cpt : IsCompact K_prod := (isCompact_closedBall zc₀ 1).prod hEk_cpt
      let G : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nx) → ℝ :=
        fun p ↦ Θ (z + p.1 + p.2) u
      have hG_cont : Continuous G :=
        hΘ_cont.comp (((continuous_const.add continuous_fst).add continuous_snd).prodMk
          continuous_const)
      have hG_uc : UniformContinuousOn G K_prod :=
        hK_cpt.uniformContinuousOn_of_continuous hG_cont.continuousOn
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 hG_uc (ε / 2) (half_pos hε)
      refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun zc _ hdist ↦ ?_⟩
      rw [Real.dist_eq, ← integral_sub (hint_supp z u zc) (hint_supp z u zc₀)]
      have hbd_ae : ∀ᵐ zbar ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))),
          |Θ (z + zc + zbar) u - Θ (z + zc₀ + zbar) u| ≤ ε / 2 := by
        filter_upwards [hqk_supp] with zbar hzbar
        have hp1 : (zc, zbar) ∈ K_prod :=
          ⟨Metric.mem_closedBall.2 (hdist.trans_le (min_le_right _ _)).le, hzbar⟩
        have hp2 : (zc₀, zbar) ∈ K_prod := ⟨Metric.mem_closedBall_self zero_le_one, hzbar⟩
        have hd_pair : dist (zc, zbar) (zc₀, zbar) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hdist.trans_le (min_le_left _ _)
        simpa [G, Real.dist_eq] using (hδ (zc, zbar) hp1 (zc₀, zbar) hp2 hd_pair).le
      calc |∫ zbar, (Θ (z + zc + zbar) u - Θ (z + zc₀ + zbar) u)
              ∂(qk : Measure (EuclideanSpace ℝ (Fin nx)))|
          ≤ ∫ zbar, |Θ (z + zc + zbar) u - Θ (z + zc₀ + zbar) u|
              ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (μ := (qk : Measure (EuclideanSpace ℝ (Fin nx))))
                (fun zbar ↦ Θ (z + zc + zbar) u - Θ (z + zc₀ + zbar) u)
        _ ≤ ∫ _ : EuclideanSpace ℝ (Fin nx), (ε / 2)
              ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) :=
            integral_mono_ae ((hint_supp z u zc).sub (hint_supp z u zc₀)).abs
              (integrable_const _) hbd_ae
        _ = ε / 2 := by simp [integral_const]
        _ < ε := half_lt_self hε
  refine ⟨convex_univ, fun zu₁ _ zu₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨zc_opt, hzc_opt, hmax⟩ := hZk_cpt.exists_isMaxOn hZk_ne
    (hzc_cont (a • zu₁.1 + b • zu₂.1) (a • zu₁.2 + b • zu₂.2))
  have hsup_eq : precomputedStageCost Θ Zk qk (a • zu₁.1 + b • zu₂.1) (a • zu₁.2 + b • zu₂.2) =
      ∫ zbar, Θ ((a • zu₁.1 + b • zu₂.1) + zc_opt + zbar) (a • zu₁.2 + b • zu₂.2)
        ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt (hZk_ne.image _)
      (by rintro _ ⟨zc, hzc, rfl⟩; exact hmax hzc) fun w hw ↦ ⟨_, ⟨zc_opt, hzc_opt, rfl⟩, hw⟩
  dsimp only
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
  rw [hsup_eq]
  have hpt : ∀ zbar : EuclideanSpace ℝ (Fin nx),
      Θ ((a • zu₁.1 + b • zu₂.1) + zc_opt + zbar) (a • zu₁.2 + b • zu₂.2) ≤
        a * Θ (zu₁.1 + zc_opt + zbar) zu₁.2 + b * Θ (zu₂.1 + zc_opt + zbar) zu₂.2 := fun zbar ↦ by
    have hlin : ((a • zu₁.1 + b • zu₂.1) + zc_opt + zbar, a • zu₁.2 + b • zu₂.2) =
        a • (zu₁.1 + zc_opt + zbar, zu₁.2) + b • (zu₂.1 + zc_opt + zbar, zu₂.2) := by
      refine Prod.ext (by
        ext i
        simp only [Prod.fst_add, Prod.smul_fst, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        linear_combination (zc_opt.ofLp i + zbar.ofLp i) * hab.symm)
        (by ext i; simp [smul_add])
    have hc := hΘ_conv.2 (Set.mem_univ (zu₁.1 + zc_opt + zbar, zu₁.2))
      (Set.mem_univ (zu₂.1 + zc_opt + zbar, zu₂.2)) ha hb hab
    dsimp only at hc
    rw [← hlin] at hc
    simpa only [smul_eq_mul] using hc
  have hint_conv :
      ∫ zbar, Θ ((a • zu₁.1 + b • zu₂.1) + zc_opt + zbar) (a • zu₁.2 + b • zu₂.2)
        ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) ≤
        a * ∫ zbar, Θ (zu₁.1 + zc_opt + zbar) zu₁.2 ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) +
          b * ∫ zbar, Θ (zu₂.1 + zc_opt + zbar) zu₂.2
            ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) := by
    have hsum : Integrable (fun zbar ↦ a * Θ (zu₁.1 + zc_opt + zbar) zu₁.2 +
        b * Θ (zu₂.1 + zc_opt + zbar) zu₂.2)
        (qk : Measure (EuclideanSpace ℝ (Fin nx))) :=
      ((hint_supp zu₁.1 zu₁.2 zc_opt).const_mul a).add
        ((hint_supp zu₂.1 zu₂.2 zc_opt).const_mul b)
    have h1 := integral_mono (hint_supp _ _ zc_opt) hsum hpt
    rw [integral_add ((hint_supp zu₁.1 zu₁.2 zc_opt).const_mul a)
        ((hint_supp zu₂.1 zu₂.2 zc_opt).const_mul b),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hbdd₁ : BddAbove ((fun zc ↦ ∫ zbar, Θ (zu₁.1 + zc + zbar) zu₁.2
      ∂(qk : Measure (EuclideanSpace ℝ (Fin nx)))) '' Zk) :=
    (hZk_cpt.image_of_continuousOn (hzc_cont zu₁.1 zu₁.2)).bddAbove
  have hbdd₂ : BddAbove ((fun zc ↦ ∫ zbar, Θ (zu₂.1 + zc + zbar) zu₂.2
      ∂(qk : Measure (EuclideanSpace ℝ (Fin nx)))) '' Zk) :=
    (hZk_cpt.image_of_continuousOn (hzc_cont zu₂.1 zu₂.2)).bddAbove
  have hs₁ : ∫ zbar, Θ (zu₁.1 + zc_opt + zbar) zu₁.2 ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) ≤
      precomputedStageCost Θ Zk qk zu₁.1 zu₁.2 :=
    le_csSup hbdd₁ ⟨zc_opt, hzc_opt, rfl⟩
  have hs₂ : ∫ zbar, Θ (zu₂.1 + zc_opt + zbar) zu₂.2 ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) ≤
      precomputedStageCost Θ Zk qk zu₂.1 zu₂.2 :=
    le_csSup hbdd₂ ⟨zc_opt, hzc_opt, rfl⟩
  exact hint_conv.trans (add_le_add (mul_le_mul_of_nonneg_left hs₁ ha)
    (mul_le_mul_of_nonneg_left hs₂ hb))

/-- Convexity of `precomputedTerminalCost piFun ZN qN` when `piFun` is convex. -/
theorem convexOn_precomputedTerminalCost {nx : ℕ}
    {piFun : EuclideanSpace ℝ (Fin nx) → ℝ}
    (hPi_cont : Continuous piFun) (hPi_conv : ConvexOn ℝ Set.univ piFun)
    {ZN EN : Set (EuclideanSpace ℝ (Fin nx))}
    (hZN_ne : ZN.Nonempty) (hZN_cpt : IsCompact ZN)
    (hEN_cpt : IsCompact EN)
    {qN : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx))}
    (hqN_supp : ∀ᵐ zbar ∂(qN : Measure (EuclideanSpace ℝ (Fin nx))), zbar ∈ EN) :
    ConvexOn ℝ Set.univ (precomputedTerminalCost piFun ZN qN) := by
  let Θ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin 0) → ℝ := fun x _ ↦ piFun x
  have hΘ_cont : Continuous (Function.uncurry Θ) := hPi_cont.comp continuous_fst
  have hΘ_conv : ConvexOn ℝ Set.univ
      (fun zu : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin 0) ↦ Θ zu.1 zu.2) :=
    ⟨convex_univ, fun zu₁ _ zu₂ _ a b ha hb hab ↦ hPi_conv.2 (Set.mem_univ _) (Set.mem_univ _)
      ha hb hab⟩
  have h := convexOn_precomputedStageCost hΘ_cont hΘ_conv hZN_ne hZN_cpt hEN_cpt hqN_supp
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have h0 := h.2 (Set.mem_univ (z₁, (0 : EuclideanSpace ℝ (Fin 0))))
    (Set.mem_univ (z₂, (0 : EuclideanSpace ℝ (Fin 0)))) ha hb hab
  simpa [precomputedStageCost, precomputedTerminalCost, Θ] using h0

/-- Nominal state trajectory $z_0 = y$, $z_{k+1} = A z_k + B v_k$. -/
@[expose] def nominalStateTraj {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (y : EuclideanSpace ℝ (Fin nx)) :
    {N : ℕ} → (Fin N → EuclideanSpace ℝ (Fin nu)) → Fin (N + 1) → EuclideanSpace ℝ (Fin nx)
  | 0, _ => fun _ ↦ y
  | N + 1, v => Fin.snoc
      (nominalStateTraj A B y (Fin.init v))
      (WithLp.toLp 2 (A *ᵥ (nominalStateTraj A B y (Fin.init v) (Fin.last N)).ofLp +
        B *ᵥ (v (Fin.last N)).ofLp))

@[simp]
theorem nominalStateTraj_zero {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (y : EuclideanSpace ℝ (Fin nx)) {N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin nu)) :
    nominalStateTraj A B y v 0 = y := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold nominalStateTraj
    rw [show (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc from rfl, Fin.snoc_castSucc]
    exact ih (Fin.init v)

@[simp]
theorem nominalStateTraj_succ {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (y : EuclideanSpace ℝ (Fin nx)) {N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin nu))
    (k : Fin N) :
    nominalStateTraj A B y v k.succ =
      WithLp.toLp 2 (A *ᵥ (nominalStateTraj A B y v k.castSucc).ofLp + B *ᵥ (v k).ofLp) := by
  induction N with
  | zero => exact k.elim0
  | succ N ih =>
    have hcast : ∀ j : Fin (N + 1),
        nominalStateTraj A B y v j.castSucc = nominalStateTraj A B y (Fin.init v) j := fun j ↦ by
      conv_lhs => unfold nominalStateTraj
      exact Fin.snoc_castSucc _ _ j
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · conv_lhs => unfold nominalStateTraj
      rw [show (Fin.last N).succ = Fin.last (N + 1) from Fin.succ_last N, Fin.snoc_last,
        hcast (Fin.last N)]
    · rw [← Fin.castSucc_succ i, hcast i.succ, ih (Fin.init v) i, hcast i.castSucc]
      rfl

/-- Online convex MPC objective $\sum_{k=0}^{N-1} S_k(z_k, v_k - K z_k) + S_N(z_N)$. -/
@[expose] def onlineLinearMPCObjective {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Wc : EuclideanDomain nx)
    {Wbar : EuclideanDomain nx} (wbar_law : ProbSpace ↥Wbar)
    (Θ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (piFun : EuclideanSpace ℝ (Fin nx) → ℝ)
    (N : ℕ) (y : EuclideanSpace ℝ (Fin nx))
    (v : Fin N → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  let M := A + B * K
  let z := nominalStateTraj A B y v
  (∑ k : Fin N, precomputedStageCost Θ (centralErrorSet M Wc k)
    (offsetFreeErrorMeasure M wbar_law k) (z k.castSucc)
    (v k - WithLp.toLp 2 (K *ᵥ (z k.castSucc).ofLp))) +
    precomputedTerminalCost piFun (centralErrorSet M Wc N)
      (offsetFreeErrorMeasure M wbar_law N) (z (Fin.last N))

/-- Optimal value function of the online convex MPC problem over control sequences
`v : Fin N → EuclideanSpace ℝ (Fin nu)` satisfying `v_k - K z_k ∈ Uc`. -/
@[expose] def onlineLinearMPCValue {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (Wc : EuclideanDomain nx) {Wbar : EuclideanDomain nx} (wbar_law : ProbSpace ↥Wbar)
    (Θ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ)
    (piFun : EuclideanSpace ℝ (Fin nx) → ℝ)
    (N : ℕ) (y : EuclideanSpace ℝ (Fin nx)) : ℝ :=
  sInf (onlineLinearMPCObjective A B K Wc wbar_law Θ piFun N y ''
    {v : Fin N → EuclideanSpace ℝ (Fin nu) |
      ∀ k : Fin N, v k - WithLp.toLp 2 (K *ᵥ (nominalStateTraj A B y v k.castSucc).ofLp) ∈
        (Uc : Set (EuclideanSpace ℝ (Fin nu)))})

private def shiftedErrorProb {nx : ℕ} (X : EuclideanDomain nx)
    (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (qk : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx)))
    (z zc : EuclideanSpace ℝ (Fin nx)) : ProbSpace ↥X :=
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : Nonempty ↥X := X.nonempty.to_subtype
  let embed : EuclideanSpace ℝ (Fin nx) → ↥X :=
    fun zbar ↦ projEuclideanDomain X hX (z + zc + zbar)
  have hcont : Continuous embed :=
    (lipschitzWith_one_projEuclideanDomain X hX).continuous.comp
      (continuous_const.add continuous_id)
  have hprob : IsProbabilityMeasure
      ((qk : Measure (EuclideanSpace ℝ (Fin nx))).map embed) :=
    (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 inferInstance
  let pm : ProbabilityMeasure ↥X := ⟨_, hprob⟩
  TauCeti.WassersteinSpace.mk pm (TauCeti.hasFiniteMoment_of_boundedSpace (pm : Measure ↥X))

private theorem toMeasure_shiftedErrorProb {nx : ℕ} (X : EuclideanDomain nx)
    (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (qk : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx)))
    (z zc : EuclideanSpace ℝ (Fin nx)) :
    ((shiftedErrorProb X hX qk z zc : ProbabilityMeasure ↥X) : Measure ↥X) =
      (qk : Measure (EuclideanSpace ℝ (Fin nx))).map
        (fun zbar ↦ projEuclideanDomain X hX (z + zc + zbar)) :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

private theorem integral_shiftedErrorProb {nx : ℕ} (X : EuclideanDomain nx)
    (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    {Ek : Set (EuclideanSpace ℝ (Fin nx))}
    {qk : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx))}
    (hqk_supp : ∀ᵐ zbar ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))), zbar ∈ Ek)
    (z zc : EuclideanSpace ℝ (Fin nx))
    (hz_mem : ∀ zbar ∈ Ek, z + zc + zbar ∈ (X : Set (EuclideanSpace ℝ (Fin nx))))
    {φ : EuclideanSpace ℝ (Fin nx) → ℝ} (hφ : Continuous φ) :
    ∫ x : ↥X, φ x.1 ∂((shiftedErrorProb X hX qk z zc : ProbabilityMeasure ↥X) : Measure ↥X) =
      ∫ zbar, φ (z + zc + zbar) ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) := by
  let embed : EuclideanSpace ℝ (Fin nx) → ↥X :=
    fun zbar ↦ projEuclideanDomain X hX (z + zc + zbar)
  have hcont : Continuous embed :=
    (lipschitzWith_one_projEuclideanDomain X hX).continuous.comp
      (continuous_const.add continuous_id)
  rw [toMeasure_shiftedErrorProb]
  change ∫ x : ↥X, (φ ∘ Subtype.val) x
      ∂((qk : Measure (EuclideanSpace ℝ (Fin nx))).map embed) = _
  rw [integral_map hcont.measurable.aemeasurable
    (hφ.comp continuous_subtype_val).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hqk_supp] with zbar hzbar
  dsimp only [embed, Function.comp_apply]
  rw [projEuclideanDomain_of_mem X hX (hz_mem zbar hzbar)]

private theorem integral_shiftedErrorProb_on_domain {nx : ℕ} (X : EuclideanDomain nx)
    (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    {Ek : Set (EuclideanSpace ℝ (Fin nx))}
    {qk : ProbabilityMeasure (EuclideanSpace ℝ (Fin nx))}
    (hqk_supp : ∀ᵐ zbar ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))), zbar ∈ Ek)
    (z zc : EuclideanSpace ℝ (Fin nx))
    (hz_mem : ∀ zbar ∈ Ek, z + zc + zbar ∈ (X : Set (EuclideanSpace ℝ (Fin nx))))
    {φ : EuclideanSpace ℝ (Fin nx) → ℝ}
    (hφ : Continuous fun x : ↥X ↦ φ x.1) :
    ∫ x : ↥X, φ x.1 ∂((shiftedErrorProb X hX qk z zc : ProbabilityMeasure ↥X) : Measure ↥X) =
      ∫ zbar, φ (z + zc + zbar) ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) := by
  let φ' : EuclideanSpace ℝ (Fin nx) → ℝ := fun x ↦ φ (projEuclideanDomain X hX x).1
  have hφ' : Continuous φ' := hφ.comp (lipschitzWith_one_projEuclideanDomain X hX).continuous
  have hlhs :
      ∫ x : ↥X, φ x.1 ∂((shiftedErrorProb X hX qk z zc : ProbabilityMeasure ↥X) : Measure ↥X) =
        ∫ x : ↥X, φ' x.1
          ∂((shiftedErrorProb X hX qk z zc : ProbabilityMeasure ↥X) : Measure ↥X) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [φ']
  have hrhs :
      ∫ zbar, φ' (z + zc + zbar) ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) =
        ∫ zbar, φ (z + zc + zbar) ∂(qk : Measure (EuclideanSpace ℝ (Fin nx))) := by
    refine integral_congr_ae ?_
    filter_upwards [hqk_supp] with zbar hzbar
    simp [φ', projEuclideanDomain_of_mem X hX (hz_mem zbar hzbar)]
  rw [hlhs, ← hrhs]
  exact integral_shiftedErrorProb X hX hqk_supp z zc hz_mem hφ'

private def nominalTrajFromOffsets {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (y : EuclideanSpace ℝ (Fin nx)) :
    {N : ℕ} → (Fin N → EuclideanSpace ℝ (Fin nu)) → Fin (N + 1) → EuclideanSpace ℝ (Fin nx)
  | 0, _ => fun _ ↦ y
  | N + 1, uc => Fin.snoc
      (nominalTrajFromOffsets A B K y (Fin.init uc))
      (WithLp.toLp 2 ((A + B * K) *ᵥ
        (nominalTrajFromOffsets A B K y (Fin.init uc) (Fin.last N)).ofLp +
        B *ᵥ (uc (Fin.last N)).ofLp))

private theorem nominalTrajFromOffsets_zero {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (y : EuclideanSpace ℝ (Fin nx))
    {N : ℕ} (uc : Fin N → EuclideanSpace ℝ (Fin nu)) :
    nominalTrajFromOffsets A B K y uc 0 = y := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold nominalTrajFromOffsets
    rw [show (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc from rfl, Fin.snoc_castSucc]
    exact ih (Fin.init uc)

private theorem nominalTrajFromOffsets_succ {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (y : EuclideanSpace ℝ (Fin nx))
    {N : ℕ} (uc : Fin N → EuclideanSpace ℝ (Fin nu)) (k : Fin N) :
    nominalTrajFromOffsets A B K y uc k.succ =
      WithLp.toLp 2 ((A + B * K) *ᵥ (nominalTrajFromOffsets A B K y uc k.castSucc).ofLp +
        B *ᵥ (uc k).ofLp) := by
  induction N with
  | zero => exact k.elim0
  | succ N ih =>
    have hcast : ∀ j : Fin (N + 1),
        nominalTrajFromOffsets A B K y uc j.castSucc =
          nominalTrajFromOffsets A B K y (Fin.init uc) j := fun j ↦ by
      conv_lhs => unfold nominalTrajFromOffsets
      exact Fin.snoc_castSucc _ _ j
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · conv_lhs => unfold nominalTrajFromOffsets
      rw [show (Fin.last N).succ = Fin.last (N + 1) from Fin.succ_last N, Fin.snoc_last,
        hcast (Fin.last N)]
    · rw [← Fin.castSucc_succ i, hcast i.succ, ih (Fin.init uc) i, hcast i.castSucc]
      rfl

private theorem nominalStateTraj_eq_nominalTrajFromOffsets {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (y : EuclideanSpace ℝ (Fin nx))
    {N : ℕ} (uc : Fin N → EuclideanSpace ℝ (Fin nu)) (k : Fin (N + 1)) :
    nominalStateTraj A B y
      (fun j ↦ WithLp.toLp 2 ((uc j).ofLp +
        K *ᵥ (nominalTrajFromOffsets A B K y uc j.castSucc).ofLp)) k =
      nominalTrajFromOffsets A B K y uc k := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) k
  · simp [nominalTrajFromOffsets_zero]
  · rw [nominalStateTraj_succ, nominalTrajFromOffsets_succ, ih]
    ext i
    simp only [Pi.add_apply, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    ring

/-- Exact equivalence between the online convex MPC optimization problem and the ambiguity tube
MPC problem under forward invariance of `X`. -/
theorem onlineLinearMPCValue_eq_mpcValue {nx nu : ℕ}
    (X : EuclideanDomain nx) (hX : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    (U : EuclideanDomain nu)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (K : Matrix (Fin nu) (Fin nx) ℝ) (Uc : EuclideanDomain nu)
    (Wc Wbar W : EuclideanDomain nx)
    (hW_add : ∀ wc ∈ (Wc : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ wbar ∈ (Wbar : Set (EuclideanSpace ℝ (Fin nx))),
        wc + wbar ∈ (W : Set (EuclideanSpace ℝ (Fin nx))))
    (wbar_law : ProbSpace ↥Wbar)
    (hUc_mem : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp) ∈ (U : Set (EuclideanSpace ℝ (Fin nu))))
    (hinv : ∀ x ∈ (X : Set (EuclideanSpace ℝ (Fin nx))),
      ∀ uc ∈ (Uc : Set (EuclideanSpace ℝ (Fin nu))),
        ∀ w ∈ (W : Set (EuclideanSpace ℝ (Fin nx))),
          linearNominalStep A B x (WithLp.toLp 2 (uc.ofLp + K *ᵥ x.ofLp)) w ∈
            (X : Set (EuclideanSpace ℝ (Fin nx))))
    (ℱ : AncillaryFamily X U)
    (hℱ_eq : ℱ.carrier = parametricAffinePolicySet X U K Uc hUc_mem)
    {K_Θ K_pi : ℝ≥0}
    {Θ : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) → ℝ}
    (hΘ_lip : LipschitzWith K_Θ
      (fun p : WithLp 1 (↥X × ↥Uc) ↦ Θ p.ofLp.1.1 p.ofLp.2.1))
    {piFun : EuclideanSpace ℝ (Fin nx) → ℝ}
    (hPi_lip : LipschitzWith K_pi (fun x : ↥X ↦ piFun x.1))
    (N : ℕ) (y : ↥X) :
    onlineLinearMPCValue A B K Uc Wc wbar_law Θ piFun N y.1 =
      mpcValue (linearProjStep X hX A B) (lipschitzWith_linearProjStep X hX A B)
        ℱ (shiftedDisturbanceSet Wbar Wc W hW_add wbar_law) N
        (linearStageCost K (fun x u ↦ Θ x.1 u)) (linearTerminalCost (fun x ↦ piFun x.1)) y := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  have : CompactSpace ↥Uc := isCompact_iff_compactSpace.1 Uc.isCompact
  have : Nonempty ↥Uc := Uc.nonempty.to_subtype
  set M := A + B * K
  set f := linearProjStep X hX A B
  set hf := lipschitzWith_linearProjStep X hX A B
  set Ω := shiftedDisturbanceSet Wbar Wc W hW_add wbar_law
  set L := linearStageCost K (fun x u ↦ Θ x.1 u)
  set M_cost := linearTerminalCost (fun x ↦ piFun x.1)
  have hprop := lemma3_properStageTerminalCost K Uc ℱ
    (fun μ hμ ↦ by
      rw [hℱ_eq] at hμ
      rcases hμ with ⟨uc, rfl⟩
      rw [affineOffsetOf_parametricAffinePolicy]
      exact uc.2)
    (Θ := fun (x : ↥X) u ↦ Θ x.1 u) (piFun := fun x : ↥X ↦ piFun x.1)
    hΘ_lip hPi_lip
  rw [mpcValue_eq_iInf_forwardAmbiguityTube hf ℱ Ω N hprop.continuous_stage
    hprop.continuous_terminal (fun μ hμ {_ _} hPQ ↦ (hprop.proper_stage μ hμ).mono hPQ)
    (fun {_ _} hPQ ↦ hprop.proper_terminal.mono hPQ) y]
  have htube_char : ∀ (uc : Fin N → ↥Uc) (k : Fin (N + 1)),
      let z := nominalTrajFromOffsets A B K y.1 (fun j ↦ (uc j).1)
      let μ : Fin N → LipPolicy X U := fun j ↦ parametricAffinePolicy X U K Uc hUc_mem (uc j)
      (∀ zc ∈ centralErrorSet M Wc k, ∀ zbar ∈ centralErrorSet M Wbar k,
        z k + zc + zbar ∈ (X : Set (EuclideanSpace ℝ (Fin nx)))) ∧
      (∀ p : ProbSpace ↥X,
        p ∈ (forwardAmbiguityTube f hf Ω (diracAmbiguity y) μ k : Set (ProbSpace ↥X)) ↔
          ∃ zc ∈ centralErrorSet M Wc k,
            p = shiftedErrorProb X hX (offsetFreeErrorMeasure M wbar_law k) (z k) zc) := by
    intro uc k
    refine Fin.induction ?_ (fun j ih ↦ ?_) k
    · dsimp only
      rw [forwardAmbiguityTube_zero, nominalTrajFromOffsets_zero]
      refine ⟨?_, ?_⟩
      · intro zc hzc zbar hzbar
        rw [Fin.val_zero, centralErrorSet_zero, Set.mem_singleton_iff] at hzc hzbar
        subst hzc; subst hzbar
        simp
      · intro p
        rw [coe_diracAmbiguity, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro rfl
          refine ⟨0, Set.mem_singleton 0, ?_⟩
          apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
          rw [Fin.val_zero, toMeasure_diracProb, toMeasure_shiftedErrorProb,
            toMeasure_offsetFreeErrorMeasure_zero, Measure.map_dirac]
          congr 1
          ext1; simp
        · rintro ⟨zc, hzc, rfl⟩
          rw [Fin.val_zero, centralErrorSet_zero, Set.mem_singleton_iff] at hzc; subst hzc
          apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
          rw [Fin.val_zero, toMeasure_diracProb, toMeasure_shiftedErrorProb,
            toMeasure_offsetFreeErrorMeasure_zero, Measure.map_dirac]
          congr 1
          ext1; simp
    · dsimp only at ih ⊢
      rcases ih with ⟨ih_mem, ih_prob⟩
      set z := nominalTrajFromOffsets A B K y.1 (fun i ↦ (uc i).1)
      set μ : Fin N → LipPolicy X U := fun i ↦ parametricAffinePolicy X U K Uc hUc_mem (uc i)
      have hstep_alg : ∀ (zk zc zbar : EuclideanSpace ℝ (Fin nx))
          (uc_j : EuclideanSpace ℝ (Fin nu)) (wc wbar : EuclideanSpace ℝ (Fin nx)),
          linearNominalStep A B (zk + zc + zbar)
            (WithLp.toLp 2 (uc_j.ofLp + K *ᵥ (zk + zc + zbar).ofLp)) (wc + wbar) =
            WithLp.toLp 2 (M *ᵥ zk.ofLp + B *ᵥ uc_j.ofLp) +
              (WithLp.toLp 2 (M *ᵥ zc.ofLp) + wc) +
              (WithLp.toLp 2 (M *ᵥ zbar.ofLp) + wbar) := by
        intro zk zc zbar uc_j wc wbar
        ext i
        simp only [M, linearNominalStep_apply, WithLp.ofLp_add, Pi.add_apply,
          Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
        ring
      have hmem_succ : ∀ zc' ∈ centralErrorSet M Wc (j.val + 1),
          ∀ zbar' ∈ centralErrorSet M Wbar (j.val + 1),
            z j.succ + zc' + zbar' ∈ (X : Set (EuclideanSpace ℝ (Fin nx))) := by
        intro zc' hzc' zbar' hzbar'
        rw [centralErrorSet_succ_eq_step] at hzc' hzbar'
        rcases hzc' with ⟨zc, hzc, wc, hwc, rfl⟩
        rcases hzbar' with ⟨zbar, hzbar, wbar, hwbar, rfl⟩
        rw [show z j.succ = WithLp.toLp 2 (M *ᵥ (z j.castSucc).ofLp + B *ᵥ (uc j).1.ofLp) from
          nominalTrajFromOffsets_succ A B K y.1 (fun i ↦ (uc i).1) j, ← hstep_alg]
        exact hinv (z j.castSucc + zc + zbar) (ih_mem zc hzc zbar hzbar)
          (uc j).1 (uc j).2 (wc + wbar) (hW_add wc hwc wbar hwbar)
      refine ⟨hmem_succ, fun p' ↦ ?_⟩
      rw [forwardAmbiguityTube_succ, SetLike.mem_coe, mem_ambiguityTransition_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨p, hp, ω, hω, rfl⟩
        rw [ih_prob] at hp
        rw [SetLike.mem_coe, mem_shiftedDisturbanceSet_iff] at hω
        rcases hp with ⟨zc, hzc, rfl⟩
        rcases hω with ⟨wc, rfl⟩
        refine ⟨WithLp.toLp 2 (M *ᵥ zc.ofLp) + wc.1, ?_, ?_⟩
        · rw [Fin.val_succ, centralErrorSet_succ_eq_step]; exact ⟨zc, hzc, wc.1, wc.2, rfl⟩
        · apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
          rw [toMeasure_transitionPhi, toMeasure_shiftedErrorProb, toMeasure_shiftedErrorProb,
            Fin.val_succ, toMeasure_offsetFreeErrorMeasure_succ, toMeasure_shiftedDisturbance,
            Fin.val_castSucc]
          let m₁ : EuclideanSpace ℝ (Fin nx) → ↥X :=
            fun zbar ↦ projEuclideanDomain X hX (z j.castSucc + zc + zbar)
          let m₂ : ↥Wbar → ↥W :=
            fun wbar ↦ ⟨wc.1 + wbar.1, hW_add wc.1 wc.2 wbar.1 wbar.2⟩
          have hm₁ : Measurable m₁ :=
            ((lipschitzWith_one_projEuclideanDomain X hX).continuous.comp
              (continuous_const.add continuous_id)).measurable
          have hm₂ : Measurable m₂ := (continuous_shiftWbarMap Wbar Wc W hW_add wc).measurable
          have hdyn_m : Measurable (fun xw : ↥X × ↥W ↦ f xw.1 (μ j xw.1) xw.2) :=
            measurable_uncurry_f_prod (continuous_of_lipschitzWith_triple hf)
              (μ j).continuous.measurable
          have hstep_m : Measurable (fun zw : EuclideanSpace ℝ (Fin nx) × ↥Wbar ↦
              WithLp.toLp 2 (M *ᵥ zw.1.ofLp) + zw.2.1) :=
            (((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp continuous_fst).add
              (continuous_subtype_val.comp continuous_snd)).measurable
          have hemb_m : Measurable (fun zbar' : EuclideanSpace ℝ (Fin nx) ↦
              projEuclideanDomain X hX
                (z j.succ + (WithLp.toLp 2 (M *ᵥ zc.ofLp) + wc.1) + zbar')) :=
            ((lipschitzWith_one_projEuclideanDomain X hX).continuous.comp
              (continuous_const.add continuous_id)).measurable
          change (Measure.map (fun xw : ↥X × ↥W ↦ f xw.1 (μ j xw.1) xw.2)
              ((Measure.map m₁ (offsetFreeErrorMeasure M wbar_law j :
                  Measure (EuclideanSpace ℝ (Fin nx)))).prod
                (Measure.map m₂ ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)))) =
            Measure.map (fun zbar' : EuclideanSpace ℝ (Fin nx) ↦
                projEuclideanDomain X hX (z j.succ + (WithLp.toLp 2 (M *ᵥ zc.ofLp) + wc.1) + zbar'))
              (Measure.map (fun zw : EuclideanSpace ℝ (Fin nx) × ↥Wbar ↦
                  WithLp.toLp 2 (M *ᵥ zw.1.ofLp) + zw.2.1)
                ((offsetFreeErrorMeasure M wbar_law j :
                    Measure (EuclideanSpace ℝ (Fin nx))).prod
                  ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)))
          rw [Measure.map_prod_map _ _ hm₁ hm₂,
            Measure.map_map hdyn_m (hm₁.prodMap hm₂),
            Measure.map_map hemb_m hstep_m]
          refine Measure.map_congr ?_
          have hprod : ∀ᵐ zw ∂((offsetFreeErrorMeasure M wbar_law j :
              Measure (EuclideanSpace ℝ (Fin nx))).prod
              ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)),
              zw.1 ∈ centralErrorSet M Wbar j :=
            Measure.quasiMeasurePreserving_fst.ae
              (ae_mem_centralErrorSet_offsetFreeErrorMeasure M wbar_law j)
          filter_upwards [hprod] with zw hzw
          dsimp only [Function.comp_apply, Prod.map, m₁, m₂]
          have hproj_in :
              (projEuclideanDomain X hX (z j.castSucc + zc + zw.1)).1 =
                z j.castSucc + zc + zw.1 :=
            projEuclideanDomain_of_mem X hX (ih_mem zc hzc zw.1 hzw)
          have hf_eq : (f (projEuclideanDomain X hX (z j.castSucc + zc + zw.1))
              (μ j (projEuclideanDomain X hX (z j.castSucc + zc + zw.1)))
              ⟨wc.1 + zw.2.1, hW_add wc.1 wc.2 zw.2.1 zw.2.2⟩).1 =
              z j.succ + (WithLp.toLp 2 (M *ᵥ zc.ofLp) + wc.1) +
                (WithLp.toLp 2 (M *ᵥ zw.1.ofLp) + zw.2.1) := by
            dsimp only [f, μ, z]
            rw [linearProjStep_parametricAffine_eq_of_invariant X hX U W A B K Uc hUc_mem hinv,
              hproj_in, nominalTrajFromOffsets_succ]
            exact hstep_alg (z j.castSucc) zc zw.1 (uc j).1 wc.1 zw.2.1
          ext1
          rw [hf_eq]
          symm
          refine projEuclideanDomain_of_mem X hX (hmem_succ _ ?_ _ ?_)
          · rw [centralErrorSet_succ_eq_step]; exact ⟨zc, hzc, wc.1, wc.2, rfl⟩
          · rw [centralErrorSet_succ_eq_step]; exact ⟨zw.1, hzw, zw.2.1, zw.2.2, rfl⟩
      · rintro ⟨zc', hzc', rfl⟩
        rw [Fin.val_succ, centralErrorSet_succ_eq_step] at hzc'
        rcases hzc' with ⟨zc, hzc, wc, hwc, rfl⟩
        refine ⟨shiftedErrorProb X hX (offsetFreeErrorMeasure M wbar_law j) (z j.castSucc) zc,
          SetLike.mem_coe.2 ((ih_prob _).2 ⟨zc, hzc, rfl⟩),
          shiftedDisturbance Wbar Wc W hW_add wbar_law ⟨wc, hwc⟩,
          SetLike.mem_coe.2 ((mem_shiftedDisturbanceSet_iff Wbar Wc W hW_add wbar_law _).2
            ⟨⟨wc, hwc⟩, rfl⟩), ?_⟩
        apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
        rw [toMeasure_transitionPhi, toMeasure_shiftedErrorProb, toMeasure_shiftedErrorProb,
          Fin.val_succ, toMeasure_offsetFreeErrorMeasure_succ, toMeasure_shiftedDisturbance]
        let m₁ : EuclideanSpace ℝ (Fin nx) → ↥X :=
          fun zbar ↦ projEuclideanDomain X hX (z j.castSucc + zc + zbar)
        let m₂ : ↥Wbar → ↥W :=
          fun wbar ↦ ⟨wc + wbar.1, hW_add wc hwc wbar.1 wbar.2⟩
        have hm₁ : Measurable m₁ :=
          ((lipschitzWith_one_projEuclideanDomain X hX).continuous.comp
            (continuous_const.add continuous_id)).measurable
        have hm₂ : Measurable m₂ :=
          (continuous_shiftWbarMap Wbar Wc W hW_add ⟨wc, hwc⟩).measurable
        have hdyn_m : Measurable (fun xw : ↥X × ↥W ↦ f xw.1 (μ j xw.1) xw.2) :=
          measurable_uncurry_f_prod (continuous_of_lipschitzWith_triple hf)
            (μ j).continuous.measurable
        have hstep_m : Measurable (fun zw : EuclideanSpace ℝ (Fin nx) × ↥Wbar ↦
            WithLp.toLp 2 (M *ᵥ zw.1.ofLp) + zw.2.1) :=
          (((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp continuous_fst).add
            (continuous_subtype_val.comp continuous_snd)).measurable
        have hemb_m : Measurable (fun zbar' : EuclideanSpace ℝ (Fin nx) ↦
            projEuclideanDomain X hX (z j.succ + (WithLp.toLp 2 (M *ᵥ zc.ofLp) + wc) + zbar')) :=
          ((lipschitzWith_one_projEuclideanDomain X hX).continuous.comp
            (continuous_const.add continuous_id)).measurable
        change Measure.map (fun xw : ↥X × ↥W ↦ f xw.1 (μ j xw.1) xw.2)
            ((Measure.map m₁ (offsetFreeErrorMeasure M wbar_law j :
                Measure (EuclideanSpace ℝ (Fin nx)))).prod
              (Measure.map m₂ ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar))) =
          Measure.map (fun zbar' : EuclideanSpace ℝ (Fin nx) ↦
              projEuclideanDomain X hX (z j.succ + (WithLp.toLp 2 (M *ᵥ zc.ofLp) + wc) + zbar'))
            (Measure.map (fun zw : EuclideanSpace ℝ (Fin nx) × ↥Wbar ↦
                WithLp.toLp 2 (M *ᵥ zw.1.ofLp) + zw.2.1)
              ((offsetFreeErrorMeasure M wbar_law j :
                  Measure (EuclideanSpace ℝ (Fin nx))).prod
                ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)))
        rw [Measure.map_prod_map _ _ hm₁ hm₂,
          Measure.map_map hdyn_m (hm₁.prodMap hm₂),
          Measure.map_map hemb_m hstep_m]
        refine Measure.map_congr ?_
        have hprod : ∀ᵐ zw ∂((offsetFreeErrorMeasure M wbar_law j :
            Measure (EuclideanSpace ℝ (Fin nx))).prod
            ((wbar_law : ProbabilityMeasure ↥Wbar) : Measure ↥Wbar)),
            zw.1 ∈ centralErrorSet M Wbar j :=
          Measure.quasiMeasurePreserving_fst.ae
            (ae_mem_centralErrorSet_offsetFreeErrorMeasure M wbar_law j)
        filter_upwards [hprod] with zw hzw
        dsimp only [Function.comp_apply, Prod.map, m₁, m₂]
        have hproj_in :
            (projEuclideanDomain X hX (z j.castSucc + zc + zw.1)).1 =
              z j.castSucc + zc + zw.1 :=
          projEuclideanDomain_of_mem X hX (ih_mem zc hzc zw.1 hzw)
        have hf_eq : (f (projEuclideanDomain X hX (z j.castSucc + zc + zw.1))
            (μ j (projEuclideanDomain X hX (z j.castSucc + zc + zw.1)))
            ⟨wc + zw.2.1, hW_add wc hwc zw.2.1 zw.2.2⟩).1 =
            z j.succ + (WithLp.toLp 2 (M *ᵥ zc.ofLp) + wc) +
              (WithLp.toLp 2 (M *ᵥ zw.1.ofLp) + zw.2.1) := by
          dsimp only [f, μ, z]
          rw [linearProjStep_parametricAffine_eq_of_invariant X hX U W A B K Uc hUc_mem hinv,
            hproj_in, nominalTrajFromOffsets_succ]
          exact hstep_alg (z j.castSucc) zc zw.1 (uc j).1 wc zw.2.1
        ext1
        rw [hf_eq]
        symm
        refine projEuclideanDomain_of_mem X hX (hmem_succ _ ?_ _ ?_)
        · rw [centralErrorSet_succ_eq_step]; exact ⟨zc, hzc, wc, hwc, rfl⟩
        · rw [centralErrorSet_succ_eq_step]; exact ⟨zw.1, hzw, zw.2.1, zw.2.2, rfl⟩
  have hobj_eq : ∀ uc : Fin N → ↥Uc,
      let z := nominalTrajFromOffsets A B K y.1 (fun j ↦ (uc j).1)
      let v : Fin N → EuclideanSpace ℝ (Fin nu) :=
        fun j ↦ WithLp.toLp 2 ((uc j).1.ofLp + K *ᵥ (z j.castSucc).ofLp)
      let μ : Fin N → ↥ℱ.carrier := fun j ↦
        ⟨parametricAffinePolicy X U K Uc hUc_mem (uc j), hℱ_eq ▸ ⟨uc j, rfl⟩⟩
      onlineLinearMPCObjective A B K Wc wbar_law Θ piFun N y.1 v =
        mpcObjective L M_cost (forwardAmbiguityTube f hf Ω (diracAmbiguity y)
          (fun j ↦ (μ j).1), μ) := by
    intro uc z v μ
    have hz_eq : nominalStateTraj A B y.1 v = z :=
      funext (nominalStateTraj_eq_nominalTrajFromOffsets A B K y.1 (fun j ↦ (uc j).1))
    simp only [onlineLinearMPCObjective, mpcObjective_apply]
    rw [hz_eq]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hv_k : v k - WithLp.toLp 2 (K *ᵥ (z k.castSucc).ofLp) = (uc k).1 := by
        ext i; simp [v]
      have hΘ_cont : Continuous fun x : ↥X ↦ Θ x.1 (uc k).1 :=
        hΘ_lip.continuous.comp ((continuous_toLp_one_prod ↥X ↥Uc).comp
          (continuous_id.prodMk (continuous_const (y := uc k))))
      have hz_mem_k : ∀ zc ∈ centralErrorSet M Wc k, ∀ zbar ∈ centralErrorSet M Wbar k,
          z k.castSucc + zc + zbar ∈ (X : Set (EuclideanSpace ℝ (Fin nx))) := by
        intro zc hzc zbar hzbar
        exact (htube_char uc k.castSucc).1 zc (by simpa [Fin.val_castSucc] using hzc)
          zbar (by simpa [Fin.val_castSucc] using hzbar)
      rw [hv_k, precomputedStageCost_def]
      dsimp only
      dsimp only [L]
      rw [show (μ k).1 = parametricAffinePolicy X U K Uc hUc_mem (uc k) from rfl,
        linearStageCost_parametricAffine, worstCasePerformance_def]
      congr 1; ext r
      simp only [Set.mem_image, SetLike.mem_coe]
      refine ⟨?_, ?_⟩
      · rintro ⟨zc, hzc, rfl⟩
        refine ⟨shiftedErrorProb X hX (offsetFreeErrorMeasure M wbar_law k) (z k.castSucc) zc,
          ((htube_char uc k.castSucc).2 _).2 ⟨zc, by simpa [Fin.val_castSucc] using hzc, rfl⟩,
          ?_⟩
        exact integral_shiftedErrorProb_on_domain X hX
          (ae_mem_centralErrorSet_offsetFreeErrorMeasure M wbar_law k)
          (z k.castSucc) zc (hz_mem_k zc hzc) (φ := fun x ↦ Θ x (uc k).1) hΘ_cont
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨zc, hzc, rfl⟩ := ((htube_char uc k.castSucc).2 p).1 hp
        have hzc' : zc ∈ centralErrorSet M Wc k := by simpa [Fin.val_castSucc] using hzc
        refine ⟨zc, hzc', ?_⟩
        simpa [Fin.val_castSucc] using
          (integral_shiftedErrorProb_on_domain X hX
            (ae_mem_centralErrorSet_offsetFreeErrorMeasure M wbar_law k)
            (z k.castSucc) zc (hz_mem_k zc hzc') (φ := fun x ↦ Θ x (uc k).1) hΘ_cont).symm
    · have hz_mem_N : ∀ zc ∈ centralErrorSet M Wc N, ∀ zbar ∈ centralErrorSet M Wbar N,
          z (Fin.last N) + zc + zbar ∈ (X : Set (EuclideanSpace ℝ (Fin nx))) := by
        intro zc hzc zbar hzbar
        exact (htube_char uc (Fin.last N)).1 zc (by simpa [Fin.val_last] using hzc)
          zbar (by simpa [Fin.val_last] using hzbar)
      rw [precomputedTerminalCost_def]
      dsimp only
      dsimp only [M_cost]
      rw [linearTerminalCost_apply, worstCasePerformance_def]
      congr 1; ext r
      simp only [Set.mem_image, SetLike.mem_coe]
      refine ⟨?_, ?_⟩
      · rintro ⟨zc, hzc, rfl⟩
        refine ⟨shiftedErrorProb X hX (offsetFreeErrorMeasure M wbar_law N) (z (Fin.last N)) zc,
          ((htube_char uc (Fin.last N)).2 _).2 ⟨zc, by simpa [Fin.val_last] using hzc, rfl⟩,
          ?_⟩
        exact integral_shiftedErrorProb_on_domain X hX
          (ae_mem_centralErrorSet_offsetFreeErrorMeasure M wbar_law N)
          (z (Fin.last N)) zc (hz_mem_N zc hzc) hPi_lip.continuous
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨zc, hzc, rfl⟩ := ((htube_char uc (Fin.last N)).2 p).1 hp
        have hzc' : zc ∈ centralErrorSet M Wc N := by simpa [Fin.val_last] using hzc
        refine ⟨zc, hzc', ?_⟩
        simpa [Fin.val_last] using
          (integral_shiftedErrorProb_on_domain X hX
            (ae_mem_centralErrorSet_offsetFreeErrorMeasure M wbar_law N)
            (z (Fin.last N)) zc (hz_mem_N zc hzc') hPi_lip.continuous).symm
  let S_v : Set (Fin N → EuclideanSpace ℝ (Fin nu)) :=
    {v | ∀ k : Fin N, v k - WithLp.toLp 2 (K *ᵥ (nominalStateTraj A B y.1 v k.castSucc).ofLp) ∈
      (Uc : Set (EuclideanSpace ℝ (Fin nu)))}
  let g : (Fin N → ↥ℱ.carrier) → ℝ := fun μ ↦
    mpcObjective L M_cost (forwardAmbiguityTube f hf Ω (diracAmbiguity y) (fun j ↦ (μ j).1), μ)
  have himg : onlineLinearMPCObjective A B K Wc wbar_law Θ piFun N y.1 '' S_v = Set.range g := by
    ext r
    simp only [Set.mem_image, Set.mem_range, S_v, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      let uc : Fin N → ↥Uc := fun j ↦
        ⟨v j - WithLp.toLp 2 (K *ᵥ (nominalStateTraj A B y.1 v j.castSucc).ofLp), hv j⟩
      let z := nominalTrajFromOffsets A B K y.1 (fun j ↦ (uc j).1)
      have hz_v : ∀ j : Fin (N + 1), z j = nominalStateTraj A B y.1 v j := fun j ↦ by
        refine Fin.induction ?_ (fun i ih ↦ ?_) j
        · dsimp only [z]; rw [nominalTrajFromOffsets_zero, nominalStateTraj_zero]
        · dsimp only [z]; dsimp only [z] at ih
          rw [nominalTrajFromOffsets_succ, nominalStateTraj_succ, ih]
          ext c
          simp only [uc, WithLp.ofLp_sub, Pi.sub_apply, Matrix.add_mulVec,
            Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.add_apply]
          ring
      have hv_eq : v = fun j ↦ WithLp.toLp 2 ((uc j).1.ofLp + K *ᵥ (z j.castSucc).ofLp) := by
        ext j c; simp [uc, hz_v j.castSucc]
      let μ : Fin N → ↥ℱ.carrier := fun j ↦
        ⟨parametricAffinePolicy X U K Uc hUc_mem (uc j), hℱ_eq ▸ ⟨uc j, rfl⟩⟩
      refine ⟨μ, ?_⟩
      rw [hv_eq]
      exact (hobj_eq uc).symm
    · rintro ⟨μ, rfl⟩
      have h_ex : ∀ j : Fin N, ∃ uc_j : ↥Uc,
          parametricAffinePolicy X U K Uc hUc_mem uc_j = (μ j).1 := fun j ↦ by
        have hmj := (μ j).2
        simp only [hℱ_eq] at hmj
        exact hmj
      let uc : Fin N → ↥Uc := fun j ↦ (h_ex j).choose
      have hμ_eq : μ = fun j ↦
          ⟨parametricAffinePolicy X U K Uc hUc_mem (uc j), hℱ_eq ▸ ⟨uc j, rfl⟩⟩ :=
        funext fun j ↦ Subtype.ext (h_ex j).choose_spec.symm
      let z := nominalTrajFromOffsets A B K y.1 (fun j ↦ (uc j).1)
      let v : Fin N → EuclideanSpace ℝ (Fin nu) :=
        fun j ↦ WithLp.toLp 2 ((uc j).1.ofLp + K *ᵥ (z j.castSucc).ofLp)
      have hv_mem : ∀ k : Fin N,
          v k - WithLp.toLp 2 (K *ᵥ (nominalStateTraj A B y.1 v k.castSucc).ofLp) ∈
            (Uc : Set (EuclideanSpace ℝ (Fin nu))) := fun k ↦ by
        have hz_eq : nominalStateTraj A B y.1 v = z :=
          funext (nominalStateTraj_eq_nominalTrajFromOffsets A B K y.1 (fun j ↦ (uc j).1))
        have hv_k : v k - WithLp.toLp 2 (K *ᵥ (nominalStateTraj A B y.1 v k.castSucc).ofLp) =
            (uc k).1 := by
          rw [hz_eq]; ext i; simp [v]
        rw [hv_k]
        exact (uc k).2
      refine ⟨v, hv_mem, ?_⟩
      rw [hμ_eq]
      exact hobj_eq uc
  change sInf (onlineLinearMPCObjective A B K Wc wbar_law Θ piFun N y.1 '' S_v) = ⨅ μ, g μ
  rw [himg, sInf_range]

end OfflinePrecomputationAndOnlineMPC

end Papers.arxiv_2206_09085

end
