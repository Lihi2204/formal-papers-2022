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

public import Papers.arxiv_2206_09085.ControlSystem

/-!
# Ambiguity Transitions, Tubes, and Proper Ambiguity Measures

This module develops Section 2.3 of Wu–Villanueva–Houska (`arXiv:2206.09085`) on genuine
`Mathlib` and `TauCeti` carriers:

1. **Ambiguity transition map $F$**:
   `ambiguityTransition` maps `(P, μ)` to `{\Phi(p, \mu, \omega) | p \in P, \omega \in \Omega}`
   in `AmbiguitySet ↥X`, with Hausdorff–Wasserstein Lipschitz continuity
   (`dist_ambiguityTransition_le`, `lipschitzWith_ambiguityTransition`), continuity on
   `AmbiguitySet ↥X × ↥ℱ.carrier`, monotonicity wrt `AmbiguityEnclosed`, and singleton-$\Omega$
   affinity wrt `weightedMinkowski`.
2. **Ambiguity tubes and proper ambiguity measures**:
   `IsAmbiguityTube` ($F(P_k, \mu_k) \preceq P_{k+1}$), `IsProperAmbiguityMeasure` (global
   Lipschitz continuity, weighted Minkowski linearity, enclosure monotonicity, and
   $\simeq$-invariance), and the canonical performance and risk examples `worstCasePerformance` and
   `worstCaseRisk`.

## Main declarations

- `Papers.«arxiv-2206.09085».ambiguityTransition`,
  `Papers.«arxiv-2206.09085».lipschitzWith_ambiguityTransition`,
  `Papers.«arxiv-2206.09085».continuous_ambiguityTransition`,
  `Papers.«arxiv-2206.09085».ambiguityTransition_mono`,
  `Papers.«arxiv-2206.09085».ambiguityTransition_weightedMinkowski_singleton`.
- `Papers.«arxiv-2206.09085».IsAmbiguityTube`,
  `Papers.«arxiv-2206.09085».IsProperAmbiguityMeasure`,
  `Papers.«arxiv-2206.09085».worstCasePerformance`,
  `Papers.«arxiv-2206.09085».isProperAmbiguityMeasure_worstCasePerformance`,
  `Papers.«arxiv-2206.09085».worstCaseRisk`,
  `Papers.«arxiv-2206.09085».isProperAmbiguityMeasure_worstCaseRisk`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`), Sections 2.3–2.4:
  - Ambiguity transition $F$ and Corollary 1 (`\eqref{eq::F}`, `\label{cor::Lipschitz}`).
  - Ambiguity tubes (`\label{def::tube}`).
  - Proper ambiguity measures (`\label{def::proper}`), worst-case expected performance
    (`\label{ex::performance}`), and worst-case expected constraint violation at risk
    (`\label{ex::risk}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_09085

section AmbiguityTransitionAndMeasures

/-- Ambiguity transition map $F(P, \mu) = \{\Phi(p, \mu, \omega) \mid p \in P, \omega \in \Omega\}$
for a fixed disturbance ambiguity set `Ω : AmbiguitySet ↥W`. -/
@[expose] def ambiguityTransition {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (P : AmbiguitySet ↥X) (μ : LipPolicy X U) : AmbiguitySet ↥X :=
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  let S : Set (LipPolicy X U) := {μ}
  let ℱ : AncillaryFamily X U := uniformLipFamily S ⟨μ, rfl⟩ isCompact_singleton μ.lipConst
    (fun ν hν ↦ by rw [Set.mem_singleton_iff.1 hν]; exact μ.lipschitzWith_lipConst)
    1 zero_lt_one (fun ν₁ hν₁ ν₂ hν₂ _ ↦ by
      rw [Set.mem_singleton_iff.1 hν₁, Set.mem_singleton_iff.1 hν₂, dist_self]
      exact mul_nonneg zero_le_one (hilbertSobolevDist_nonneg _ _))
  (P ×ˢ Ω).map (fun pω : ProbSpace ↥X × ProbSpace ↥W ↦ transitionPhi f hf pω.1 μ pω.2)
    ((continuous_transitionPhi hf ℱ).comp
      (continuous_fst.prodMk
        (Continuous.prodMk (continuous_const (y := (⟨μ, rfl⟩ : ↥ℱ.carrier))) continuous_snd)))

/-- Membership characterization for `ambiguityTransition`. -/
@[simp]
theorem mem_ambiguityTransition_iff {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) (P : AmbiguitySet ↥X) (μ : LipPolicy X U) (q : ProbSpace ↥X) :
    q ∈ ambiguityTransition f hf Ω P μ ↔
      ∃ p ∈ (P : Set (ProbSpace ↥X)), ∃ ω ∈ (Ω : Set (ProbSpace ↥W)),
        transitionPhi f hf p μ ω = q := by
  change q ∈ (fun pω : ProbSpace ↥X × ProbSpace ↥W ↦ transitionPhi f hf pω.1 μ pω.2) ''
    ((P : Set (ProbSpace ↥X)) ×ˢ (Ω : Set (ProbSpace ↥W))) ↔ _
  simp [Prod.exists, and_assoc]

/-- Componentwise Hausdorff–Wasserstein Lipschitz bound for `ambiguityTransition` on any
`AncillaryFamily X U`. -/
theorem dist_ambiguityTransition_le {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) (P Q : AmbiguitySet ↥X)
    {μ ν : LipPolicy X U} (hμ : μ ∈ ℱ.carrier) (hν : ν ∈ ℱ.carrier) :
    dist (ambiguityTransition f hf Ω P μ) (ambiguityTransition f hf Ω Q ν) ≤
      (K_f : ℝ) * (1 + (ℱ.lipBound : ℝ)) * dist P Q +
        (K_f : ℝ) * ℱ.domConst * hilbertSobolevDist μ ν := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  have hr : 0 ≤ (K_f : ℝ) * (1 + (ℱ.lipBound : ℝ)) * dist P Q +
      (K_f : ℝ) * ℱ.domConst * hilbertSobolevDist μ ν :=
    add_nonneg (mul_nonneg (mul_nonneg K_f.coe_nonneg (by positivity)) dist_nonneg)
      (mul_nonneg (mul_nonneg K_f.coe_nonneg ℱ.domConst_pos.le) (hilbertSobolevDist_nonneg _ _))
  have hdir : ∀ A B : AmbiguitySet ↥X, ∀ η₁ ∈ ℱ.carrier, ∀ η₂ ∈ ℱ.carrier,
      ∀ q₁ ∈ (ambiguityTransition f hf Ω A η₁ : Set (ProbSpace ↥X)),
      ∃ q₂ ∈ (ambiguityTransition f hf Ω B η₂ : Set (ProbSpace ↥X)),
        dist q₁ q₂ ≤ (K_f : ℝ) * (1 + (ℱ.lipBound : ℝ)) * dist A B +
          (K_f : ℝ) * ℱ.domConst * hilbertSobolevDist η₁ η₂ := by
    intro A B η₁ hη₁ η₂ hη₂ q₁ hq₁
    rw [SetLike.mem_coe, mem_ambiguityTransition_iff] at hq₁
    obtain ⟨p₁, hp₁, ω, hω, rfl⟩ := hq₁
    obtain ⟨p₂, hp₂, hp_min⟩ := exists_mem_infDist_eq_dist p₁ B
    have hp_le : dist p₁ p₂ ≤ dist A B := by
      rw [← hp_min, dist_ambiguitySet_eq_hausdorffDist]
      exact Metric.infDist_le_hausdorffDist_of_mem hp₁ (edist_ne_top A B)
    refine ⟨transitionPhi f hf p₂ η₂ ω,
      SetLike.mem_coe.2 ((mem_ambiguityTransition_iff f hf Ω B η₂ _).2 ⟨p₂, hp₂, ω, hω, rfl⟩), ?_⟩
    have hΦ := dist_transitionPhi_le hf ℱ p₁ p₂ hη₁ hη₂ ω ω
    rw [dist_self, mul_zero, add_zero] at hΦ
    exact hΦ.trans (add_le_add
      (mul_le_mul_of_nonneg_left hp_le (mul_nonneg K_f.coe_nonneg (by positivity))) le_rfl)
  rw [dist_ambiguitySet_eq_hausdorffDist]
  refine Metric.hausdorffDist_le_of_mem_dist hr (hdir P Q μ hμ ν hν) fun q₂ hq₂ ↦ ?_
  obtain ⟨q₁, hq₁, hle⟩ := hdir Q P ν hν μ hμ q₂ hq₂
  rw [dist_comm Q P, hilbertSobolevDist_comm] at hle
  exact ⟨q₁, hq₁, hle⟩

/-- On any `AncillaryFamily X U`, `ambiguityTransition` is Lipschitz continuous on
`WithLp 1 (AmbiguitySet ↥X × ↥ℱ.carrier)` with Lipschitz constant
`transitionPhiLipConst K_f ℱ`. -/
theorem lipschitzWith_ambiguityTransition {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) :
    LipschitzWith (transitionPhiLipConst K_f ℱ)
      (fun z : WithLp 1 (AmbiguitySet ↥X × ↥ℱ.carrier) ↦
        ambiguityTransition f hf Ω z.ofLp.1 z.ofLp.2.1) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [show dist a b = dist a.ofLp.1 b.ofLp.1 + dist a.ofLp.2 b.ofLp.2 from
    dist_toLp_one_prod a.ofLp.1 b.ofLp.1 a.ofLp.2 b.ofLp.2]
  have hbd := dist_ambiguityTransition_le hf ℱ Ω a.ofLp.1 b.ofLp.1 a.ofLp.2.2 b.ofLp.2.2
  have hsub : dist a.ofLp.2 b.ofLp.2 = hilbertSobolevDist a.ofLp.2.1 b.ofLp.2.1 := by
    rw [Subtype.dist_eq, dist_lipPolicy_eq_hilbertSobolevDist]
  rw [← hsub] at hbd
  set C := transitionPhiLipConst K_f ℱ
  have hC1 : (K_f : ℝ) * (1 + (ℱ.lipBound : ℝ)) ≤ C := by
    have : K_f * (1 + ℱ.lipBound) ≤ C := le_max_left _ _
    exact_mod_cast this
  have hC3 : (K_f : ℝ) * ℱ.domConst ≤ C := by
    have : K_f * ⟨ℱ.domConst, ℱ.domConst_pos.le⟩ ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact_mod_cast this
  calc dist (ambiguityTransition f hf Ω a.ofLp.1 a.ofLp.2.1)
        (ambiguityTransition f hf Ω b.ofLp.1 b.ofLp.2.1)
      ≤ (K_f : ℝ) * (1 + (ℱ.lipBound : ℝ)) * dist a.ofLp.1 b.ofLp.1 +
          (K_f : ℝ) * ℱ.domConst * dist a.ofLp.2 b.ofLp.2 := hbd
    _ ≤ (C : ℝ) * dist a.ofLp.1 b.ofLp.1 + (C : ℝ) * dist a.ofLp.2 b.ofLp.2 := by gcongr
    _ = (C : ℝ) * (dist a.ofLp.1 b.ofLp.1 + dist a.ofLp.2 b.ofLp.2) := by ring

/-- Continuity of `ambiguityTransition` on `AmbiguitySet ↥X × ↥ℱ.carrier`. -/
@[continuity, fun_prop]
theorem continuous_ambiguityTransition {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W) :
    Continuous (fun z : AmbiguitySet ↥X × ↥ℱ.carrier ↦ ambiguityTransition f hf Ω z.1 z.2.1) := by
  have hcomp : (fun z : AmbiguitySet ↥X × ↥ℱ.carrier ↦ ambiguityTransition f hf Ω z.1 z.2.1) =
      (fun z : WithLp 1 (AmbiguitySet ↥X × ↥ℱ.carrier) ↦
        ambiguityTransition f hf Ω z.ofLp.1 z.ofLp.2.1) ∘
        (WithLp.equiv 1 (AmbiguitySet ↥X × ↥ℱ.carrier)).symm := rfl
  rw [hcomp]
  exact (lipschitzWith_ambiguityTransition hf ℱ Ω).continuous.comp (continuous_toLp_one_prod _ _)

/-- Monotonicity of `ambiguityTransition` in its first argument with respect to the enclosure
preorder `AmbiguityEnclosed` ($P \preceq Q \implies F(P, \mu) \preceq F(Q, \mu)$). -/
theorem ambiguityTransition_mono {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) {P Q : AmbiguitySet ↥X} (hPQ : AmbiguityEnclosed P Q)
    (μ : LipPolicy X U) :
    AmbiguityEnclosed (ambiguityTransition f hf Ω P μ) (ambiguityTransition f hf Ω Q μ) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  rw [ambiguityEnclosed_iff_forall_lip1]
  intro φ
  rw [ambiguitySupport_le_iff]
  intro r hr
  rw [SetLike.mem_coe, mem_ambiguityTransition_iff] at hr
  obtain ⟨p, hp, ω, hω, rfl⟩ := hr
  let ψ : ↥X → ℝ :=
    fun x ↦ ∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)
  have hψ_lip : LipschitzWith (K_f * (1 + μ.lipConst)) ψ := by
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    have hcw : ∀ y : ↥X, Continuous fun w ↦ φ.1 (f y (μ y) w) := fun y ↦
      φ.2.continuous.comp ((continuous_of_lipschitzWith_triple hf).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    rw [Real.dist_eq, ← integral_sub (integrable_of_continuous_probSpace (hcw x) ω)
      (integrable_of_continuous_probSpace (hcw x') ω)]
    calc |∫ w, (φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w))
            ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)|
        ≤ ∫ w, |φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w)|
            ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := ((ω : ProbabilityMeasure ↥W) : Measure ↥W))
              (fun w ↦ φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w))
      _ ≤ ∫ _ : ↥W, ((K_f * (1 + μ.lipConst) : ℝ≥0) : ℝ) * dist x x'
            ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun w ↦ ?_)
          have hφ1 := φ.2.dist_le_mul (f x (μ x) w) (f x' (μ x') w)
          rw [NNReal.coe_one, one_mul, Real.dist_eq] at hφ1
          have hcl := dist_closedLoopDynamics_le hf μ.lipschitzWith_lipConst x x' w w
          simp only [dist_self, add_zero] at hcl
          calc |φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w)|
              ≤ dist (f x (μ x) w) (f x' (μ x') w) := hφ1
            _ ≤ (K_f : ℝ) * ((1 + (μ.lipConst : ℝ)) * dist x x') := hcl
            _ = ((K_f * (1 + μ.lipConst) : ℝ≥0) : ℝ) * dist x x' := by push_cast; ring
      _ = ((K_f * (1 + μ.lipConst) : ℝ≥0) : ℝ) * dist x x' := by simp [integral_const]
  have hsup := (ambiguityEnclosed_iff_forall_lipschitz P Q).1 hPQ (K_f * (1 + μ.lipConst)) ψ hψ_lip
  have hp_le : ∫ x, ψ x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) ≤
      sSup ((fun q : ProbSpace ↥X ↦ ∫ x, ψ x ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)) ''
        (Q : Set (ProbSpace ↥X))) := by
    have hPbdd : BddAbove ((fun p : ProbSpace ↥X ↦
        ∫ x, ψ x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X)) ''
        (P : Set (ProbSpace ↥X))) :=
      (P.isCompact.image (continuous_integral_probSpace hψ_lip.continuous)).bddAbove
    exact (le_csSup hPbdd ⟨p, hp, rfl⟩).trans hsup
  have hQcont : Continuous fun q : ProbSpace ↥X ↦
      ∫ x, ψ x ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) :=
    continuous_integral_probSpace hψ_lip.continuous
  obtain ⟨q₀, hq₀, hmax⟩ := Q.isCompact.exists_isMaxOn Q.nonempty hQcont.continuousOn
  have hQ_eq : sSup ((fun q : ProbSpace ↥X ↦
      ∫ x, ψ x ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)) ''
      (Q : Set (ProbSpace ↥X))) =
      ∫ x, ψ x ∂((q₀ : ProbabilityMeasure ↥X) : Measure ↥X) :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt (Q.nonempty.image _)
      (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq) fun w hw ↦ ⟨_, ⟨q₀, hq₀, rfl⟩, hw⟩
  rw [integral_transitionPhi f hf p μ ω φ.2.continuous]
  calc ∫ x, ψ x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X)
      ≤ ∫ x, ψ x ∂((q₀ : ProbabilityMeasure ↥X) : Measure ↥X) := hQ_eq ▸ hp_le
    _ = ∫ y, φ.1 y ∂((transitionPhi f hf q₀ μ ω : ProbabilityMeasure ↥X) : Measure ↥X) :=
        (integral_transitionPhi f hf q₀ μ ω φ.2.continuous).symm
    _ ≤ ambiguitySupport (ambiguityTransition f hf Ω Q μ) φ :=
        integral_le_ambiguitySupport
          (SetLike.mem_coe.2 ((mem_ambiguityTransition_iff f hf Ω Q μ _).2 ⟨q₀, hq₀, ω, hω, rfl⟩))
          φ

/-- For a singleton disturbance ambiguity set `Ω = singletonAmbiguity ω`, `ambiguityTransition` is
affine linear with respect to `weightedMinkowski`. -/
@[simp]
theorem ambiguityTransition_weightedMinkowski_singleton {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ω : ProbSpace ↥W) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (P Q : AmbiguitySet ↥X) (μ : LipPolicy X U) :
    ambiguityTransition f hf (singletonAmbiguity ω) (weightedMinkowski θ hθ0 hθ1 P Q) μ =
      weightedMinkowski θ hθ0 hθ1 (ambiguityTransition f hf (singletonAmbiguity ω) P μ)
        (ambiguityTransition f hf (singletonAmbiguity ω) Q μ) := by
  ext r
  simp only [mem_ambiguityTransition_iff, mem_weightedMinkowski_iff,
    mem_singletonAmbiguity, SetLike.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, ω', hω', rfl⟩
    rw [hω']
    exact ⟨transitionPhi f hf p μ ω, ⟨p, hp, ω, rfl, rfl⟩,
      transitionPhi f hf q μ ω, ⟨q, hq, ω, rfl, rfl⟩,
      (transitionPhi_convexCombProb f hf θ hθ0 hθ1 p q μ ω).symm⟩
  · rintro ⟨_, ⟨p, hp, ω₁, hω₁, rfl⟩, _, ⟨q, hq, ω₂, hω₂, rfl⟩, rfl⟩
    rw [hω₁, hω₂]
    exact ⟨convexCombProb θ hθ0 hθ1 p q, ⟨p, hp, q, hq, rfl⟩, ω, rfl,
      transitionPhi_convexCombProb f hf θ hθ0 hθ1 p q μ ω⟩

/-- An ambiguity tube `(P₀, …, P_N)` associated with ancillary policies `(μ₀, …, μ_{N-1})`
satisfies `F(P_k, μ_k) ⪯ P_{k+1}` at every horizon step `k : Fin N`. -/
@[expose] def IsAmbiguityTube {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) {N : ℕ} (P : Fin (N + 1) → AmbiguitySet ↥X)
    (μ : Fin N → LipPolicy X U) : Prop :=
  ∀ k : Fin N, AmbiguityEnclosed (ambiguityTransition f hf Ω (P k.castSucc) (μ k)) (P k.succ)

/-- Proper ambiguity measure `ℓ : AmbiguitySet ↥X → ℝ`: Lipschitz continuous, linear with
respect to weighted Minkowski sums, and monotone with respect to `AmbiguityEnclosed`. -/
structure IsProperAmbiguityMeasure {nx : ℕ} {X : EuclideanDomain nx}
    (ℓ : AmbiguitySet ↥X → ℝ) : Prop where
  /-- Global Lipschitz continuity in the Hausdorff–Wasserstein metric. -/
  exists_lipschitzWith : ∃ K : ℝ≥0, LipschitzWith K ℓ
  /-- Exact linearity under weighted Minkowski sums `θ P ⊕ (1 - θ) Q`. -/
  map_weightedMinkowski : ∀ (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (P Q : AmbiguitySet ↥X),
    ℓ (weightedMinkowski θ hθ0 hθ1 P Q) = θ * ℓ P + (1 - θ) * ℓ Q
  /-- Monotonicity with respect to the enclosure preorder `P ⪯ Q`. -/
  mono : ∀ {P Q : AmbiguitySet ↥X}, AmbiguityEnclosed P Q → ℓ P ≤ ℓ Q

/-- Every proper ambiguity measure is continuous on `AmbiguitySet ↥X`. -/
theorem IsProperAmbiguityMeasure.continuous {nx : ℕ} {X : EuclideanDomain nx}
    {ℓ : AmbiguitySet ↥X → ℝ} (hℓ : IsProperAmbiguityMeasure ℓ) : Continuous ℓ :=
  let ⟨_, hK⟩ := hℓ.exists_lipschitzWith
  hK.continuous

/-- Every proper ambiguity measure is invariant under mutual equivalence `P ≃ Q`. -/
theorem IsProperAmbiguityMeasure.eq_of_ambiguityEquiv {nx : ℕ} {X : EuclideanDomain nx}
    {ℓ : AmbiguitySet ↥X → ℝ} (hℓ : IsProperAmbiguityMeasure ℓ)
    {P Q : AmbiguitySet ↥X} (hPQ : AmbiguityEquiv P Q) : ℓ P = ℓ Q :=
  le_antisymm (hℓ.mono hPQ.1) (hℓ.mono hPQ.2)

/-- The constant zero functional is a proper ambiguity measure. -/
theorem isProperAmbiguityMeasure_zero {nx : ℕ} (X : EuclideanDomain nx) :
    IsProperAmbiguityMeasure (fun _ : AmbiguitySet ↥X ↦ (0 : ℝ)) where
  exists_lipschitzWith := ⟨0, LipschitzWith.const 0⟩
  map_weightedMinkowski _ _ _ _ _ := by ring
  mono _ := le_rfl

/-- Worst-case expected performance measure $\ell(P) = \max_{p \in P} \int l(x)\, p(\mathrm{d}x)$
for a real function `l : ↥X → ℝ`. -/
@[expose] def worstCasePerformance {nx : ℕ} {X : EuclideanDomain nx}
    (l : ↥X → ℝ) (P : AmbiguitySet ↥X) : ℝ :=
  sSup ((fun p : ProbSpace ↥X ↦ ∫ x, l x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X)) ''
    (P : Set (ProbSpace ↥X)))

/-- Definitional formula for `worstCasePerformance`. -/
theorem worstCasePerformance_def {nx : ℕ} {X : EuclideanDomain nx}
    (l : ↥X → ℝ) (P : AmbiguitySet ↥X) :
    worstCasePerformance l P =
      sSup ((fun p : ProbSpace ↥X ↦ ∫ x, l x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X)) ''
        (P : Set (ProbSpace ↥X))) := rfl

/-- When `l` is `1`-Lipschitz, `worstCasePerformance l` equals `ambiguitySupport`. -/
theorem worstCasePerformance_eq_ambiguitySupport {nx : ℕ} {X : EuclideanDomain nx}
    (φ : Lip1 ↥X) (P : AmbiguitySet ↥X) :
    worstCasePerformance φ.1 P = ambiguitySupport P φ := rfl

/-- Scaling identity for `worstCasePerformance`. -/
theorem worstCasePerformance_smul_pos {nx : ℕ} {X : EuclideanDomain nx}
    {c : ℝ} (hc : 0 < c) (l : ↥X → ℝ) (hl : Continuous l) (P : AmbiguitySet ↥X) :
    worstCasePerformance (fun x ↦ c * l x) P = c * worstCasePerformance l P := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have hcont : Continuous fun p : ProbSpace ↥X ↦
      ∫ x, l x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) := continuous_integral_probSpace hl
  obtain ⟨p, hp, hmax⟩ := P.isCompact.exists_isMaxOn P.nonempty hcont.continuousOn
  have hP : worstCasePerformance l P =
      ∫ x, l x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt (P.nonempty.image _)
      (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq) fun w hw ↦ ⟨_, ⟨p, hp, rfl⟩, hw⟩
  have hPc : worstCasePerformance (fun x ↦ c * l x) P =
      c * ∫ x, l x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (P.nonempty.image _) ?_ fun w hw ↦ ?_
    · rintro _ ⟨q, hq, rfl⟩
      dsimp only
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hmax hq) hc.le
    · refine ⟨_, ⟨p, hp, ?_⟩, hw⟩
      dsimp only
      rw [integral_const_mul]
  rw [hP, hPc]

/-- Attainment of `worstCasePerformance l P` for any continuous function `l : ↥X → ℝ`. -/
theorem exists_mem_worstCasePerformance_eq {nx : ℕ} {X : EuclideanDomain nx}
    {l : ↥X → ℝ} (hl : Continuous l) (P : AmbiguitySet ↥X) :
    ∃ p ∈ (P : Set (ProbSpace ↥X)),
      ∫ x, l x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) = worstCasePerformance l P := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have hcont := continuous_integral_probSpace hl
  obtain ⟨p, hp, hmax⟩ := P.isCompact.exists_isMaxOn P.nonempty hcont.continuousOn
  have hP : worstCasePerformance l P =
      ∫ x, l x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt (P.nonempty.image _)
      (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq) fun w hw ↦ ⟨_, ⟨p, hp, rfl⟩, hw⟩
  exact ⟨p, hp, hP.symm⟩

/-- Every `p ∈ P` has expectation at most `worstCasePerformance l P` when `l` is continuous. -/
theorem integral_le_worstCasePerformance {nx : ℕ} {X : EuclideanDomain nx}
    {l : ↥X → ℝ} (hl : Continuous l) {P : AmbiguitySet ↥X} {p : ProbSpace ↥X}
    (hp : p ∈ (P : Set (ProbSpace ↥X))) :
    ∫ x, l x ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) ≤ worstCasePerformance l P := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have hbdd : BddAbove ((fun q : ProbSpace ↥X ↦
      ∫ x, l x ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)) '' (P : Set (ProbSpace ↥X))) :=
    (P.isCompact.image (continuous_integral_probSpace hl)).bddAbove
  exact le_csSup hbdd ⟨p, hp, rfl⟩

/-- `worstCasePerformance l` is nonnegative whenever `l` is continuous and nonnegative. -/
theorem worstCasePerformance_nonneg {nx : ℕ} {X : EuclideanDomain nx}
    {l : ↥X → ℝ} (hl : Continuous l) (hl0 : ∀ x, 0 ≤ l x) (P : AmbiguitySet ↥X) :
    0 ≤ worstCasePerformance l P := by
  obtain ⟨p, _, heq⟩ := exists_mem_worstCasePerformance_eq hl P
  rw [← heq]
  exact integral_nonneg hl0

/-- For any Lipschitz cost `l : ↥X → ℝ`, `worstCasePerformance l` is a proper ambiguity measure.
-/
theorem isProperAmbiguityMeasure_worstCasePerformance {nx : ℕ} {X : EuclideanDomain nx}
    {K_l : ℝ≥0} {l : ↥X → ℝ} (hl : LipschitzWith K_l l) :
    IsProperAmbiguityMeasure (worstCasePerformance l) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  rcases eq_or_ne K_l 0 with rfl | hK_ne
  · obtain ⟨x₀⟩ := X.nonempty.to_subtype
    have hc : ∀ x : ↥X, l x = l x₀ := fun x ↦ dist_le_zero.1 (by simpa using hl.dist_le_mul x x₀)
    have hconst : ∀ P : AmbiguitySet ↥X, worstCasePerformance l P = l x₀ := fun P ↦ by
      obtain ⟨p, _, heq⟩ := exists_mem_worstCasePerformance_eq hl.continuous P
      rw [← heq]; simp [hc, integral_const]
    exact ⟨⟨0, LipschitzWith.of_dist_le_mul fun P Q ↦ by simp [hconst]⟩,
      fun θ _ _ P Q ↦ by simp only [hconst]; ring, fun {P Q} _ ↦ by simp [hconst]⟩
  · have hK : (0 : ℝ) < K_l := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK_ne)
    let φ : Lip1 ↥X := ⟨fun x ↦ (K_l : ℝ)⁻¹ * l x, by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq,
        show (K_l : ℝ)⁻¹ * l x - (K_l : ℝ)⁻¹ * l y = (K_l : ℝ)⁻¹ * (l x - l y) by ring,
        abs_mul, abs_of_pos (inv_pos.2 hK), ← Real.dist_eq]
      exact (mul_le_mul_of_nonneg_left (hl.dist_le_mul x y) (inv_nonneg.2 hK.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul])⟩
    have hscaled : ∀ P : AmbiguitySet ↥X, worstCasePerformance l P =
        (K_l : ℝ) * ambiguitySupport P φ := fun P ↦ by
      have hl_eq : l = fun x ↦ (K_l : ℝ) * φ.1 x := by
        ext x; simp [φ, mul_inv_cancel_left₀ hK.ne']
      conv_lhs => rw [hl_eq]
      exact worstCasePerformance_smul_pos hK φ.1 φ.2.continuous P
    refine ⟨⟨K_l, LipschitzWith.of_dist_le_mul fun P Q ↦ ?_⟩, ?_, ?_⟩
    · rw [Real.dist_eq, hscaled P, hscaled Q, ← mul_sub, abs_mul, abs_of_nonneg hK.le]
      have hsup := abs_ambiguitySupport_sub_le P Q φ
      exact mul_le_mul_of_nonneg_left hsup hK.le
    · intro θ hθ0 hθ1 P Q
      rw [hscaled _, hscaled P, hscaled Q, ambiguitySupport_weightedMinkowski]
      ring
    · intro P Q hPQ
      rw [hscaled P, hscaled Q]
      exact mul_le_mul_of_nonneg_left ((ambiguityEnclosed_iff_forall_lip1 P Q).1 hPQ φ) hK.le

/-- Worst-case expected constraint violation at risk
$\mathcal{R}(P) = \max_{p \in P} \int \mathrm{dist}_1(x, \mathbb{X})\, p(\mathrm{d}x)$. -/
@[expose] def worstCaseRisk {nx : ℕ} (X Xc : EuclideanDomain nx) (P : AmbiguitySet ↥X) : ℝ :=
  worstCasePerformance (fun x : ↥X ↦ holderDist 1 x.1.ofLp Xc) P

/-- `worstCaseRisk` is nonnegative. -/
theorem worstCaseRisk_nonneg {nx : ℕ} (X Xc : EuclideanDomain nx) (P : AmbiguitySet ↥X) :
    0 ≤ worstCaseRisk X Xc P :=
  worstCasePerformance_nonneg
    ((lipschitzWith_holderDist_euclidean le_rfl Xc).continuous.comp continuous_subtype_val)
    (fun x ↦ holderDist_nonneg 1 x.1.ofLp Xc) P

/-- `worstCaseRisk X Xc` is a proper ambiguity measure. -/
theorem isProperAmbiguityMeasure_worstCaseRisk {nx : ℕ} (X Xc : EuclideanDomain nx) :
    IsProperAmbiguityMeasure (worstCaseRisk X Xc) := by
  have hlip : LipschitzWith (Real.sqrt nx).toNNReal
      (fun x : ↥X ↦ holderDist 1 x.1.ofLp Xc) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    exact (lipschitzWith_holderDist_one Xc).dist_le_mul x.1 y.1
  exact isProperAmbiguityMeasure_worstCasePerformance hlip

end AmbiguityTransitionAndMeasures

end Papers.arxiv_2206_09085

end
