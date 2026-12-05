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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Papers.arxiv_2206_09085.AmbiguityTube

import Mathlib.Topology.MetricSpace.Polish

/-!
# Ambiguity Tube MPC Problem Formulation and Weierstrass Existence

This module formalizes the Lebesgue density remark, the open-loop forward ambiguity tube recursion,
and the finite-horizon ambiguity tube MPC optimization problem of Wu–Villanueva–Houska
(`arXiv:2206.09085`):

1. **Lebesgue density and Radon–Nikodym representation**:
   `measureReal_withDensity_eq_setIntegral` and `rnDeriv_withDensity_ofReal` establish the
   equivalence $\int_S 1\, \mathrm{d}p = p(S) = \int_S \rho(w)\, \mathrm{d}w$ and
   $\mathrm{d}p / \mathrm{d}w = \rho$ almost everywhere.
2. **Forward ambiguity tube recursion and MPC problem**:
   `forwardAmbiguityTube`, `MPCDecision`, `mpcObjective`, `mpcFeasibleSet`, `mpcValue`,
   `isCompact_mpcFeasibleSet`, `upperHemicontinuous_mpcFeasibleSet`, `exists_mpcMinimizer`
   (Weierstrass existence of optimal tube-policy pairs), and `lowerSemicontinuous_mpcValue`.
3. **Polish and Borel structure on decision spaces**:
   `AncillaryFamily.metricSpaceCarrier`, `AncillaryFamily.polishSpaceCarrier`,
   `polishSpace_ambiguitySet`, and `polishSpace_mpcDecision`.

## Main declarations

- `Papers.«arxiv-2206.09085».measureReal_withDensity_eq_setIntegral`,
  `Papers.«arxiv-2206.09085».rnDeriv_withDensity_ofReal`.
- `Papers.«arxiv-2206.09085».forwardAmbiguityTube`,
  `Papers.«arxiv-2206.09085».MPCDecision`, `Papers.«arxiv-2206.09085».mpcObjective`,
  `Papers.«arxiv-2206.09085».mpcFeasibleSet`, `Papers.«arxiv-2206.09085».mpcValue`,
  `Papers.«arxiv-2206.09085».isCompact_mpcFeasibleSet`,
  `Papers.«arxiv-2206.09085».upperHemicontinuous_mpcFeasibleSet`,
  `Papers.«arxiv-2206.09085».exists_mpcMinimizer`,
  `Papers.«arxiv-2206.09085».lowerSemicontinuous_mpcValue`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`):
  - Introduction Remark on Lebesgue densities and Radon–Nikodym derivatives.
  - Section 2.5 (`\label{sec::ambiguityMPC}`): `\eqref{eq::MPC}` and minimizer existence in
    Theorem 1 (`\label{thm::existence}`).

## Formalization notes

See `README.md#formalization-notes` for `AncillaryFamily` in Corollary 1 and the enclosure
monotonicity requirement for continuity of `mpcValue` in `MPCFeedback.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_09085

/-! ### 1. Lebesgue density and Radon–Nikodym representation -/

section DensityRemark

/-- For any nonnegative Lebesgue-integrable density `ρ : EuclideanSpace ℝ (Fin n) → ℝ` and Borel set
`S`, the induced measure `p = volume.withDensity (ENNReal.ofReal ∘ ρ)` satisfies the equivalence
$\int_S 1\, \mathrm{d}p = p(S) = \int_S \rho(w)\, \mathrm{d}w$. -/
theorem measureReal_withDensity_eq_setIntegral {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ_nonneg : ∀ w, 0 ≤ ρ w)
    (hρ_int : Integrable ρ (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    let p := (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun w ↦ ENNReal.ofReal (ρ w))
    (∫ _ in S, (1 : ℝ) ∂p) = p.real S ∧
      p.real S = ∫ w in S, ρ w ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  intro p
  have hlt : ∫⁻ w, ENNReal.ofReal (ρ w) ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun w ↦ ?_) hρ_int.2
    rw [Real.eNorm_eq_ofReal (hρ_nonneg w)]
  have hp_fin : IsFiniteMeasure p := isFiniteMeasure_withDensity hlt.ne
  refine ⟨by simp, ?_⟩
  rw [measureReal_def, withDensity_apply _ hS,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w ↦ hρ_nonneg w)
      hρ_int.aestronglyMeasurable.restrict]

/-- The Radon–Nikodym derivative $\mathrm{d}p / \mathrm{d}w$ of
`volume.withDensity (ENNReal.ofReal ∘ ρ)` with respect to Lebesgue measure recovers a Borel
density `ρ` almost everywhere. -/
theorem rnDeriv_withDensity_ofReal {n : ℕ} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_meas : Measurable ρ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      (fun w ↦ ENNReal.ofReal (ρ w))).rnDeriv volume =ᵐ[volume]
      fun w ↦ ENNReal.ofReal (ρ w) :=
  Measure.rnDeriv_withDensity volume hρ_meas.ennreal_ofReal

end DensityRemark

/-! ### 2. Forward ambiguity tube recursion and MPC optimization problem -/

section MPCProblem

/-- Open-loop forward ambiguity tube $\mathfrak{P}_0[Q] = Q$,
$\mathfrak{P}_{k+1}[Q] = F(\mathfrak{P}_k[Q], \mu_k)$ generated from an initial ambiguity set `Q`
by an ancillary policy sequence `μ : Fin N → LipPolicy X U`. -/
def forwardAmbiguityTube {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (Q : AmbiguitySet ↥X) :
    {N : ℕ} → (Fin N → LipPolicy X U) → Fin (N + 1) → AmbiguitySet ↥X
  | 0, _ => fun _ ↦ Q
  | N + 1, μ => Fin.snoc
      (forwardAmbiguityTube f hf Ω Q (Fin.init μ))
      (ambiguityTransition f hf Ω
        (forwardAmbiguityTube f hf Ω Q (Fin.init μ) (Fin.last N)) (μ (Fin.last N)))

@[simp]
theorem forwardAmbiguityTube_zero {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (Q : AmbiguitySet ↥X) {N : ℕ} (μ : Fin N → LipPolicy X U) :
    forwardAmbiguityTube f hf Ω Q μ 0 = Q := by
  induction N with
  | zero => unfold forwardAmbiguityTube; rfl
  | succ N ih =>
    unfold forwardAmbiguityTube
    rw [show (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc from rfl, Fin.snoc_castSucc]
    exact ih (Fin.init μ)

@[simp]
theorem forwardAmbiguityTube_succ {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (Q : AmbiguitySet ↥X) {N : ℕ} (μ : Fin N → LipPolicy X U)
    (k : Fin N) :
    forwardAmbiguityTube f hf Ω Q μ k.succ =
      ambiguityTransition f hf Ω (forwardAmbiguityTube f hf Ω Q μ k.castSucc) (μ k) := by
  induction N with
  | zero => exact k.elim0
  | succ N ih =>
    have hcast : ∀ j : Fin (N + 1),
        forwardAmbiguityTube f hf Ω Q μ j.castSucc =
          forwardAmbiguityTube f hf Ω Q (Fin.init μ) j := fun j ↦ by
      conv_lhs => unfold forwardAmbiguityTube
      exact Fin.snoc_castSucc _ _ j
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · conv_lhs => unfold forwardAmbiguityTube
      rw [show (Fin.last N).succ = Fin.last (N + 1) from Fin.succ_last N, Fin.snoc_last,
        hcast (Fin.last N)]
    · rw [← Fin.castSucc_succ i, hcast i.succ, ih (Fin.init μ) i, hcast i.castSucc]
      rfl

/-- `forwardAmbiguityTube` forms a valid ambiguity tube. -/
theorem isAmbiguityTube_forwardAmbiguityTube {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (Q : AmbiguitySet ↥X) {N : ℕ} (μ : Fin N → LipPolicy X U) :
    IsAmbiguityTube f hf Ω (forwardAmbiguityTube f hf Ω Q μ) μ := fun k ↦ by
  rw [forwardAmbiguityTube_succ]
  exact ambiguityEnclosed_refl _

/-- Monotonicity of `forwardAmbiguityTube` with respect to enclosure: if `(P, μ)` is an ambiguity
tube with $Q \preceq P_0$, then $\mathfrak{P}_k[Q] \preceq P_k$ for all $k \in \{0, \ldots, N\}$. -/
theorem forwardAmbiguityTube_enclosed_of_tube {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) {Q : AmbiguitySet ↥X} {N : ℕ} {P : Fin (N + 1) → AmbiguitySet ↥X}
    {μ : Fin N → LipPolicy X U} (hQ : AmbiguityEnclosed Q (P 0))
    (htube : IsAmbiguityTube f hf Ω P μ) :
    ∀ k : Fin (N + 1), AmbiguityEnclosed (forwardAmbiguityTube f hf Ω Q μ k) (P k) := by
  refine Fin.induction ?_ (fun k ih ↦ ?_)
  · simpa using hQ
  · rw [forwardAmbiguityTube_succ]
    exact (ambiguityTransition_mono hf Ω ih (μ k)).trans (htube k)

/-- Continuity of `forwardAmbiguityTube` jointly in `(Q, μ)` on
`AmbiguitySet ↥X × (Fin N → ↥ℱ.carrier)`. -/
theorem continuous_forwardAmbiguityTube {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (k : Fin (N + 1)) :
    Continuous (fun qμ : AmbiguitySet ↥X × (Fin N → ↥ℱ.carrier) ↦
      forwardAmbiguityTube f hf Ω qμ.1 (fun i ↦ (qμ.2 i).1) k) := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) k
  · simpa only [forwardAmbiguityTube_zero] using continuous_fst
  · simp only [forwardAmbiguityTube_succ]
    exact (continuous_ambiguityTransition hf ℱ Ω).comp
      (ih.prodMk ((continuous_apply j).comp continuous_snd))

/-- Decision-variable carrier $\mathcal{K}(X)^{N+1} \times \mathcal{U}^N$ for horizon-$N$ ambiguity
tube MPC. -/
abbrev MPCDecision {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (ℱ : AncillaryFamily X U) (N : ℕ) :=
  (Fin (N + 1) → AmbiguitySet ↥X) × (Fin N → ↥ℱ.carrier)

/-- Finite-horizon MPC objective $\sum_{k=0}^{N-1} L(P_k, \mu_k) + M(P_N)$. -/
def mpcObjective {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {ℱ : AncillaryFamily X U} {N : ℕ} (L : AmbiguitySet ↥X → LipPolicy X U → ℝ)
    (M : AmbiguitySet ↥X → ℝ) (z : MPCDecision X U ℱ N) : ℝ :=
  (∑ k : Fin N, L (z.1 k.castSucc) (z.2 k).1) + M (z.1 (Fin.last N))

/-- Definitional formula for `mpcObjective`. -/
theorem mpcObjective_def {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {ℱ : AncillaryFamily X U} {N : ℕ} (L : AmbiguitySet ↥X → LipPolicy X U → ℝ)
    (M : AmbiguitySet ↥X → ℝ) :
    mpcObjective (ℱ := ℱ) (N := N) L M = fun z ↦
      (∑ k : Fin N, L (z.1 k.castSucc) (z.2 k).1) + M (z.1 (Fin.last N)) := by
  unfold mpcObjective; rfl

@[simp]
theorem mpcObjective_apply {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {ℱ : AncillaryFamily X U} {N : ℕ} (L : AmbiguitySet ↥X → LipPolicy X U → ℝ)
    (M : AmbiguitySet ↥X → ℝ) (P : Fin (N + 1) → AmbiguitySet ↥X) (μ : Fin N → ↥ℱ.carrier) :
    mpcObjective L M (P, μ) =
      (∑ k : Fin N, L (P k.castSucc) (μ k).1) + M (P (Fin.last N)) := by
  unfold mpcObjective; rfl

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Continuity of `mpcObjective` on `MPCDecision X U ℱ N` when `L` and `M` are continuous. -/
theorem continuous_mpcObjective {nx nu : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {ℱ : AncillaryFamily X U} {N : ℕ} {L : AmbiguitySet ↥X → LipPolicy X U → ℝ}
    {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) :
    Continuous (mpcObjective (ℱ := ℱ) (N := N) L M) := by
  rw [mpcObjective_def]
  refine (continuous_finset_sum_real _ fun k _ ↦ ?_).add
    (hM.comp ((continuous_apply (Fin.last N)).comp continuous_fst))
  exact hL.comp (Continuous.prodMk (f := fun z : MPCDecision X U ℱ N ↦ z.1 k.castSucc)
    (g := fun z : MPCDecision X U ℱ N ↦ z.2 k)
    ((continuous_apply k.castSucc).comp continuous_fst)
    ((continuous_apply k).comp continuous_snd))

/-- Feasible correspondence of the horizon-$N$ ambiguity tube MPC problem at state `y : ↥X`:
$\delta_y \in P_0$ and $F(P_k, \mu_k) \preceq P_{k+1}$ for all $k \in \{0, \ldots, N-1\}$. -/
def mpcFeasibleSet {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (y : ↥X) :
    Set (MPCDecision X U ℱ N) :=
  {z | diracProb y ∈ (z.1 0 : Set (ProbSpace ↥X)) ∧
    IsAmbiguityTube f hf Ω z.1 (fun k ↦ (z.2 k).1)}

/-- Definitional formula for `mpcFeasibleSet`. -/
theorem mpcFeasibleSet_def {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (y : ↥X) :
    mpcFeasibleSet f hf ℱ Ω N y =
      {z | diracProb y ∈ (z.1 0 : Set (ProbSpace ↥X)) ∧
        IsAmbiguityTube f hf Ω z.1 (fun k ↦ (z.2 k).1)} := by
  unfold mpcFeasibleSet; rfl

@[simp]
theorem mem_mpcFeasibleSet_iff {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (y : ↥X)
    (z : MPCDecision X U ℱ N) :
    z ∈ mpcFeasibleSet f hf ℱ Ω N y ↔
      diracProb y ∈ (z.1 0 : Set (ProbSpace ↥X)) ∧
        IsAmbiguityTube f hf Ω z.1 (fun k ↦ (z.2 k).1) := by
  unfold mpcFeasibleSet; rfl

/-- `T0Space` property on `↥ℱ.carrier` from `AncillaryFamily.eq_of_hilbertSobolevDist_eq_zero`. -/
scoped instance instT0SpaceAncillaryCarrier {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U) : T0Space ↥ℱ.carrier :=
  (t0Space_iff_inseparable ↥ℱ.carrier).2 fun μ ν h ↦ by
    ext1
    have hd0 : dist μ ν = 0 := Metric.inseparable_iff.1 h
    exact ℱ.eq_of_hilbertSobolevDist_eq_zero μ.2 ν.2
      (by simpa [Subtype.dist_eq, dist_lipPolicy_eq_hilbertSobolevDist] using hd0)

/-- `MetricSpace` upgrade on `↥ℱ.carrier` induced by `instT0SpaceAncillaryCarrier`, sharing the
exact Hilbert–Sobolev `PseudoMetricSpace` topology and distance. -/
scoped instance instMetricSpaceAncillaryCarrier {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U) : MetricSpace ↥ℱ.carrier :=
  MetricSpace.ofT0PseudoMetricSpace ↥ℱ.carrier

/-- `CompactSpace` instance on `↥ℱ.carrier` from `ℱ.isCompact_hilbertSobolev`. -/
theorem AncillaryFamily.compactSpaceCarrier {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U) : CompactSpace ↥ℱ.carrier :=
  isCompact_iff_compactSpace.1 ℱ.isCompact_hilbertSobolev

/-- `PolishSpace` instance on `↥ℱ.carrier` induced by `instMetricSpaceAncillaryCarrier` and
compactness. -/
theorem AncillaryFamily.polishSpaceCarrier {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U) : PolishSpace ↥ℱ.carrier := by
  have : CompactSpace ↥ℱ.carrier := ℱ.compactSpaceCarrier
  exact inferInstance

/-- Canonical Borel measurable space on `↥ℱ.carrier`. -/
scoped instance instMeasurableSpaceAncillaryCarrier {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U) : MeasurableSpace ↥ℱ.carrier :=
  borel ↥ℱ.carrier

/-- Canonical `BorelSpace` instance on `↥ℱ.carrier`. -/
scoped instance instBorelSpaceAncillaryCarrier {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (ℱ : AncillaryFamily X U) : BorelSpace ↥ℱ.carrier :=
  ⟨rfl⟩

/-- `CompactSpace` instance on `AmbiguitySet ↥X` for `X : EuclideanDomain nx`. -/
theorem compactSpace_ambiguitySet {nx : ℕ} (X : EuclideanDomain nx) :
    CompactSpace (AmbiguitySet ↥X) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace (ProbSpace ↥X) := compactSpace_probSpace
  exact inferInstance

/-- `PolishSpace` instance on `AmbiguitySet ↥X` for `X : EuclideanDomain nx`. -/
theorem polishSpace_ambiguitySet {nx : ℕ} (X : EuclideanDomain nx) :
    PolishSpace (AmbiguitySet ↥X) := by
  have : CompactSpace (AmbiguitySet ↥X) := compactSpace_ambiguitySet X
  exact inferInstance

/-- Canonical Borel measurable space on `AmbiguitySet ↥X`. -/
scoped instance instMeasurableSpaceAmbiguitySet {nx : ℕ} (X : EuclideanDomain nx) :
    MeasurableSpace (AmbiguitySet ↥X) :=
  borel (AmbiguitySet ↥X)

/-- Canonical `BorelSpace` instance on `AmbiguitySet ↥X`. -/
scoped instance instBorelSpaceAmbiguitySet {nx : ℕ} (X : EuclideanDomain nx) :
    BorelSpace (AmbiguitySet ↥X) :=
  ⟨rfl⟩

/-- `CompactSpace` instance on `MPCDecision X U ℱ N`. -/
theorem compactSpace_mpcDecision {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (ℱ : AncillaryFamily X U) (N : ℕ) : CompactSpace (MPCDecision X U ℱ N) := by
  have : CompactSpace (AmbiguitySet ↥X) := compactSpace_ambiguitySet X
  have : CompactSpace ↥ℱ.carrier := ℱ.compactSpaceCarrier
  exact inferInstance

/-- `PolishSpace` instance on `MPCDecision X U ℱ N`. -/
theorem polishSpace_mpcDecision {nx nu : ℕ} (X : EuclideanDomain nx) (U : EuclideanDomain nu)
    (ℱ : AncillaryFamily X U) (N : ℕ) : PolishSpace (MPCDecision X U ℱ N) := by
  have : PolishSpace (AmbiguitySet ↥X) := polishSpace_ambiguitySet X
  have : PolishSpace ↥ℱ.carrier := ℱ.polishSpaceCarrier
  exact inferInstance

private theorem continuous_infDist_diracProb {nx : ℕ} (X : EuclideanDomain nx) :
    Continuous (fun yp : ↥X × AmbiguitySet ↥X ↦
      Metric.infDist (diracProb yp.1) (yp.2 : Set (ProbSpace ↥X))) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace (ProbSpace ↥X) := compactSpace_probSpace
  rw [Metric.continuous_iff]
  rintro ⟨y, P⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨y', P'⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : |Metric.infDist (diracProb y') (P' : Set (ProbSpace ↥X)) -
      Metric.infDist (diracProb y) (P' : Set (ProbSpace ↥X))| ≤ dist y' y := by
    have ha := Metric.infDist_le_infDist_add_dist (x := diracProb y') (y := diracProb y)
      (s := (P' : Set (ProbSpace ↥X)))
    have hb := Metric.infDist_le_infDist_add_dist (x := diracProb y) (y := diracProb y')
      (s := (P' : Set (ProbSpace ↥X)))
    rw [dist_diracProb y' y] at ha
    rw [dist_comm (diracProb y) (diracProb y'), dist_diracProb y' y] at hb
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |Metric.infDist (diracProb y) (P' : Set (ProbSpace ↥X)) -
      Metric.infDist (diracProb y) (P : Set (ProbSpace ↥X))| ≤ dist P' P := by
    rw [abs_le]
    constructor
    · obtain ⟨q', hq', hq'_eq⟩ := exists_mem_infDist_eq_dist (diracProb y) P'
      obtain ⟨q, hq, hq_eq⟩ := exists_mem_infDist_eq_dist q' P
      have hqp : Metric.infDist q' (P : Set (ProbSpace ↥X)) ≤ dist P' P := by
        rw [dist_ambiguitySet_eq_hausdorffDist]
        exact Metric.infDist_le_hausdorffDist_of_mem hq' (edist_ne_top P' P)
      have hle : Metric.infDist (diracProb y) (P : Set (ProbSpace ↥X)) ≤
          dist (diracProb y) q' + dist q' q :=
        (Metric.infDist_le_dist_of_mem hq).trans (dist_triangle _ _ _)
      linarith
    · obtain ⟨q, hq, hq_eq⟩ := exists_mem_infDist_eq_dist (diracProb y) P
      obtain ⟨q', hq', hq'_eq⟩ := exists_mem_infDist_eq_dist q P'
      have hqp' : Metric.infDist q (P' : Set (ProbSpace ↥X)) ≤ dist P' P := by
        rw [dist_comm P' P, dist_ambiguitySet_eq_hausdorffDist]
        exact Metric.infDist_le_hausdorffDist_of_mem hq (edist_ne_top P P')
      have hle : Metric.infDist (diracProb y) (P' : Set (ProbSpace ↥X)) ≤
          dist (diracProb y) q + dist q q' :=
        (Metric.infDist_le_dist_of_mem hq').trans (dist_triangle _ _ _)
      linarith
  rw [Real.dist_eq]
  calc |Metric.infDist (diracProb y') (P' : Set (ProbSpace ↥X)) -
          Metric.infDist (diracProb y) (P : Set (ProbSpace ↥X))|
      ≤ |Metric.infDist (diracProb y') (P' : Set (ProbSpace ↥X)) -
          Metric.infDist (diracProb y) (P' : Set (ProbSpace ↥X))| +
        |Metric.infDist (diracProb y) (P' : Set (ProbSpace ↥X)) -
          Metric.infDist (diracProb y) (P : Set (ProbSpace ↥X))| := abs_sub_le _ _ _
    _ ≤ dist y' y + dist P' P := add_le_add h1 h2
    _ < ε / 2 + ε / 2 := add_lt_add hdist.1 hdist.2
    _ = ε := add_halves ε

/-- Nonemptiness of `mpcFeasibleSet` for every state `y : ↥X`. -/
theorem mpcFeasibleSet_nonempty {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (y : ↥X) :
    (mpcFeasibleSet f hf ℱ Ω N y).Nonempty := by
  obtain ⟨μ₀, hμ₀⟩ := ℱ.nonempty
  refine ⟨⟨forwardAmbiguityTube f hf Ω (diracAmbiguity y) (fun _ ↦ μ₀), fun _ ↦ ⟨μ₀, hμ₀⟩⟩, ?_⟩
  rw [mem_mpcFeasibleSet_iff]
  dsimp only
  rw [forwardAmbiguityTube_zero]
  exact ⟨Set.mem_singleton _,
    isAmbiguityTube_forwardAmbiguityTube f hf Ω (diracAmbiguity y) (fun _ ↦ μ₀)⟩

/-- Closedness of the graph of `mpcFeasibleSet` in `↥X × MPCDecision X U ℱ N`. -/
theorem isClosed_graph_mpcFeasibleSet {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) :
    IsClosed {yz : ↥X × MPCDecision X U ℱ N | yz.2 ∈ mpcFeasibleSet f hf ℱ Ω N yz.1} := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace (ProbSpace ↥X) := compactSpace_probSpace
  have heq : {yz : ↥X × MPCDecision X U ℱ N | yz.2 ∈ mpcFeasibleSet f hf ℱ Ω N yz.1} =
      {yz | Metric.infDist (diracProb yz.1) (yz.2.1 0 : Set (ProbSpace ↥X)) = 0} ∩
        ⋂ k : Fin N, {yz | AmbiguityEnclosed
          (ambiguityTransition f hf Ω (yz.2.1 k.castSucc) (yz.2.2 k).1) (yz.2.1 k.succ)} := by
    ext ⟨y, P, μ⟩
    simp only [Set.mem_ofPred_eq, mem_mpcFeasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr ?_ Iff.rfl
    rw [(P 0).isCompact.isClosed.mem_iff_infDist_zero (P 0).nonempty]
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_singleton.preimage ((continuous_infDist_diracProb X).comp
      (Continuous.prodMk (f := fun yz : ↥X × MPCDecision X U ℱ N ↦ yz.1)
        (g := fun yz : ↥X × MPCDecision X U ℱ N ↦ yz.2.1 0) continuous_fst
        ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))))
  · refine isClosed_enclosureSet.preimage (Continuous.prodMk ?_ ?_)
    · exact (continuous_ambiguityTransition hf ℱ Ω).comp
        (Continuous.prodMk (f := fun yz : ↥X × MPCDecision X U ℱ N ↦ yz.2.1 k.castSucc)
          (g := fun yz : ↥X × MPCDecision X U ℱ N ↦ yz.2.2 k)
          ((continuous_apply k.castSucc).comp (continuous_fst.comp continuous_snd))
          ((continuous_apply k).comp (continuous_snd.comp continuous_snd)))
    · exact (continuous_apply k.succ).comp (continuous_fst.comp continuous_snd)

/-- Compactness of `mpcFeasibleSet` for every state `y : ↥X`. -/
theorem isCompact_mpcFeasibleSet {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) (y : ↥X) :
    IsCompact (mpcFeasibleSet f hf ℱ Ω N y) := by
  have : CompactSpace (MPCDecision X U ℱ N) := compactSpace_mpcDecision X U ℱ N
  have hclosed : IsClosed (mpcFeasibleSet f hf ℱ Ω N y) :=
    (isClosed_graph_mpcFeasibleSet hf ℱ Ω N).preimage (continuous_const.prodMk continuous_id)
  exact hclosed.isCompact

/-- Upper hemicontinuity of `mpcFeasibleSet` as a set-valued correspondence on `↥X`. -/
theorem upperHemicontinuous_mpcFeasibleSet {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ) :
    UpperHemicontinuous (mpcFeasibleSet f hf ℱ Ω N) := by
  have : CompactSpace (MPCDecision X U ℱ N) := compactSpace_mpcDecision X U ℱ N
  refine UpperHemicontinuous.of_forall_isOpen fun y O hO hsub ↦ ?_
  let K : Set (↥X × MPCDecision X U ℱ N) :=
    {yz | yz.2 ∈ mpcFeasibleSet f hf ℱ Ω N yz.1} ∩ (Set.univ ×ˢ Oᶜ)
  have hK : IsCompact K :=
    ((isClosed_graph_mpcFeasibleSet hf ℱ Ω N).inter
      (isClosed_univ.prod hO.isClosed_compl)).isCompact
  have hproj_closed : IsClosed (Prod.fst '' K) :=
    (hK.image continuous_fst).isClosed
  have hy_not_mem : y ∉ Prod.fst '' K := by
    rintro ⟨⟨y', z⟩, ⟨hz_feas, _, hzO⟩, rfl⟩
    exact hzO (hsub hz_feas)
  filter_upwards [hproj_closed.isOpen_compl.mem_nhds hy_not_mem] with y' hy' z hz
  by_contra hzO
  exact hy' ⟨⟨y', z⟩, ⟨hz, Set.mem_univ _, hzO⟩, rfl⟩

/-- Optimal value function $\mathcal{V}(y)$ of the finite-horizon ambiguity tube MPC problem. -/
def mpcValue {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ) (y : ↥X) : ℝ :=
  sInf (mpcObjective L M '' mpcFeasibleSet f hf ℱ Ω N y)

/-- Definitional formula for `mpcValue`. -/
theorem mpcValue_def {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ) (y : ↥X) :
    mpcValue f hf ℱ Ω N L M y = sInf (mpcObjective L M '' mpcFeasibleSet f hf ℱ Ω N y) := by
  unfold mpcValue; rfl

/-- Any feasible tube-policy decision upper-bounds `mpcValue` when `L` and `M` are continuous. -/
theorem mpcValue_le_of_mem {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    {hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2)}
    {ℱ : AncillaryFamily X U} {Ω : AmbiguitySet ↥W} {N : ℕ}
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) {y : ↥X} {z : MPCDecision X U ℱ N}
    (hz : z ∈ mpcFeasibleSet f hf ℱ Ω N y) :
    mpcValue f hf ℱ Ω N L M y ≤ mpcObjective L M z := by
  rw [mpcValue_def]
  exact csInf_le ((isCompact_mpcFeasibleSet hf ℱ Ω N y).bddBelow_image
    (continuous_mpcObjective hL hM).continuousOn) (Set.mem_image_of_mem _ hz)

/-- Existence of a minimizer of the ambiguity tube MPC problem for every `y : ↥X` when `f` is
Lipschitz continuous and `L` and `M` are continuous (Weierstrass's theorem). -/
theorem exists_mpcMinimizer {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) (y : ↥X) :
    ∃ z ∈ mpcFeasibleSet f hf ℱ Ω N y,
      IsMinOn (mpcObjective L M) (mpcFeasibleSet f hf ℱ Ω N y) z ∧
      mpcObjective L M z = mpcValue f hf ℱ Ω N L M y := by
  obtain ⟨z, hz_mem, hz_min⟩ := (isCompact_mpcFeasibleSet hf ℱ Ω N y).exists_isMinOn
    (mpcFeasibleSet_nonempty f hf ℱ Ω N y) (continuous_mpcObjective hL hM).continuousOn
  refine ⟨z, hz_mem, hz_min, le_antisymm ?_ (mpcValue_le_of_mem hL hM hz_mem)⟩
  rw [mpcValue_def]
  refine le_csInf ((mpcFeasibleSet_nonempty f hf ℱ Ω N y).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hz_min hw

/-- Lower semicontinuity of `mpcValue` on `↥X` for any continuous `L` and `M`, via upper
hemicontinuity of `mpcFeasibleSet`. -/
theorem lowerSemicontinuous_mpcValue {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (N : ℕ)
    {L : AmbiguitySet ↥X → LipPolicy X U → ℝ} {M : AmbiguitySet ↥X → ℝ}
    (hL : Continuous (fun p : AmbiguitySet ↥X × ↥ℱ.carrier ↦ L p.1 p.2.1))
    (hM : Continuous M) :
    LowerSemicontinuous (mpcValue f hf ℱ Ω N L M) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  rw [isOpen_iff_mem_nhds]
  intro y hy
  simp only [Set.mem_preimage, Set.mem_Ioi] at hy
  let O : Set (MPCDecision X U ℱ N) := (mpcObjective L M) ⁻¹' Set.Ioi c
  have hO : IsOpen O := isOpen_Ioi.preimage (continuous_mpcObjective hL hM)
  have hsub : mpcFeasibleSet f hf ℱ Ω N y ⊆ O := by
    intro z hz
    simp only [O, Set.mem_preimage, Set.mem_Ioi]
    exact hy.trans_le (mpcValue_le_of_mem hL hM hz)
  have huhc := (upperHemicontinuous_mpcFeasibleSet hf ℱ Ω N).forall_isOpen y O hO hsub
  filter_upwards [huhc] with y' hy'
  simp only [Set.mem_preimage, Set.mem_Ioi]
  obtain ⟨z', hz'_mem, _, hz'_eq⟩ := exists_mpcMinimizer hf ℱ Ω N hL hM y'
  rw [← hz'_eq]
  exact hy' hz'_mem

end MPCProblem

end Papers.arxiv_2206_09085

end
