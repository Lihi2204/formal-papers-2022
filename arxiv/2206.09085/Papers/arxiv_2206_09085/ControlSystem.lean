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

public import PaperLib.Probability.Coupling.PseudoMinorization
public import Papers.arxiv_2206_09085.HilbertSobolevPolicy

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Papers.arxiv_2206_09085.PolicyCounterexamples

/-!
# Uncertain Control Systems and Markovian Measure Propagation

This module develops Sections 2.1–2.2 of Wu–Villanueva–Houska (`arXiv:2206.09085`) on genuine
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Euclidean projection and uncertain control systems**:
   `projEuclideanDomain` constructs the `1`-Lipschitz metric projection onto any convex compact
   Euclidean domain; `lipschitzWith_triple_iff` and `lipschitzWith_closedLoopDynamics` model the
   uncertain system $x_{k+1} = f(x_k, u_k, w_k)$ on `WithLp 1 (↥X × WithLp 1 (↥U × ↥W))`.
2. **Parametric Markovian kernel and transition map $\Phi$**:
   `markovKernel`, `markovKernelProb`, `transitionPhi`, `measurableTransitionPhi`, and
   `probMeasureOrbit`, proving the exact kernel integral identity
   $\Phi(p, \mu, \omega)(A) = \int_X \mathcal{N}[x, \mu, \omega](A)\, p(\mathrm{d}x)$,
   `Measure.bind` formula, and affine linearity in $p$.
3. **Repaired Lemma 1, genuine counterexamples, and total variation discontinuity**:
   - `lipschitzWith_transitionPhi` establishes joint Lipschitz continuity of $\Phi$ on any
     `AncillaryFamily X U` (with explicit Lipschitz bound and 1D/affine specializations).
   - `counterexample_transitionPhi_paperBound` refutes the raw $\gamma_2 |X| |W| d_{\mathcal{L}}$
     constant on a 1D constant-control system.
   - `exists_compact_transitionPhi_not_continuous_hilbertSobolev` (using `logSpikePolicy`)
     demonstrates that $d_{\mathcal{L}}$-compactness alone does not make $\Phi$ continuous in 2D.
   - `tvMetric`, `tvMetric_eq_iSup_abs`, and `not_continuous_transitionPhi_tvMetric` prove
     discontinuity of $\kappa \mapsto \Phi(p, \mu_\kappa, \omega)$ under total variation distance.

## Main declarations

- `Papers.«arxiv-2206.09085».projEuclideanDomain`,
  `Papers.«arxiv-2206.09085».lipschitzWith_one_projEuclideanDomain`.
- `Papers.«arxiv-2206.09085».markovKernel`, `Papers.«arxiv-2206.09085».transitionPhi`,
  `Papers.«arxiv-2206.09085».measurableTransitionPhi`,
  `Papers.«arxiv-2206.09085».transitionPhi_apply_eq_lintegral_markovKernel`,
  `Papers.«arxiv-2206.09085».lipschitzWith_transitionPhi`,
  `Papers.«arxiv-2206.09085».counterexample_transitionPhi_paperBound`,
  `Papers.«arxiv-2206.09085».exists_compact_transitionPhi_not_continuous_hilbertSobolev`,
  `Papers.«arxiv-2206.09085».tvMetric`,
  `Papers.«arxiv-2206.09085».not_continuous_transitionPhi_tvMetric`.

## Source correspondence

- `paper.tex` (`arXiv:2206.09085`), Sections 2.1–2.2:
  - Assumption 1 (`\label{ass::fLip}`), projection onto $X$, and Markovian transition
    (`\eqref{eq::PHI}`, `\eqref{eq::ProbSystem}`).
  - Repaired Lemma 1 (`\label{lem::Lipschitz}`) and total variation remark (lines 260–277).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_09085

/-! ### 1. Euclidean metric projection and Lipschitz dynamics -/

section ProjectionAndDynamics

/-- Metric projection onto a nonempty convex compact domain `K : EuclideanDomain n`. -/
@[expose] def projEuclideanDomain {n : ℕ} (K : EuclideanDomain n)
    (hconv : Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n))))
    (u : EuclideanSpace ℝ (Fin n)) : ↥(K : Set (EuclideanSpace ℝ (Fin n))) :=
  let hex := exists_norm_eq_iInf_of_complete_convex K.nonempty K.isCompact.isComplete hconv u
  ⟨hex.choose, hex.choose_spec.1⟩

/-- Norm distance to `projEuclideanDomain K hconv u` attains the infimal distance to `K`. -/
theorem norm_sub_projEuclideanDomain_eq_iInf {n : ℕ} (K : EuclideanDomain n)
    (hconv : Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n))))
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖u - (projEuclideanDomain K hconv u).1‖ =
      ⨅ w : (K : Set (EuclideanSpace ℝ (Fin n))), ‖u - w.1‖ :=
  (exists_norm_eq_iInf_of_complete_convex K.nonempty K.isCompact.isComplete hconv u).choose_spec.2

/-- Variational inner-product characterization of `projEuclideanDomain`. -/
theorem real_inner_sub_projEuclideanDomain_le_zero {n : ℕ} (K : EuclideanDomain n)
    (hconv : Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n))))
    (u : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (K : Set (EuclideanSpace ℝ (Fin n)))) :
    inner ℝ (u - (projEuclideanDomain K hconv u).1) (w - (projEuclideanDomain K hconv u).1) ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hconv (projEuclideanDomain K hconv u).2).1
    (norm_sub_projEuclideanDomain_eq_iInf K hconv u) w hw

/-- `projEuclideanDomain` acts as the identity on points already in `K`. -/
@[simp]
theorem projEuclideanDomain_of_mem {n : ℕ} (K : EuclideanDomain n)
    (hconv : Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n))))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (projEuclideanDomain K hconv u).1 = u := by
  have hbdd :
      BddBelow (Set.range fun w : (K : Set (EuclideanSpace ℝ (Fin n))) ↦ ‖u - w.1‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hle : ‖u - (projEuclideanDomain K hconv u).1‖ ≤ ‖u - u‖ := by
    rw [norm_sub_projEuclideanDomain_eq_iInf K hconv u]
    exact ciInf_le hbdd ⟨u, hu⟩
  rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

/-- `projEuclideanDomain K hconv` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_one_projEuclideanDomain {n : ℕ} (K : EuclideanDomain n)
    (hconv : Convex ℝ (K : Set (EuclideanSpace ℝ (Fin n)))) :
    LipschitzWith 1 (projEuclideanDomain K hconv) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  set pu := (projEuclideanDomain K hconv u).1
  set pv := (projEuclideanDomain K hconv v).1
  have h1 := real_inner_sub_projEuclideanDomain_le_zero K hconv u (projEuclideanDomain K hconv v).2
  have h2 := real_inner_sub_projEuclideanDomain_le_zero K hconv v (projEuclideanDomain K hconv u).2
  have hsub : (u - v) - (pu - pv) = (u - pu) - (v - pv) := by abel
  have hexp : inner ℝ (u - v) (pu - pv) - inner ℝ (pu - pv) (pu - pv) =
      inner ℝ (u - pu) (pu - pv) - inner ℝ (v - pv) (pu - pv) := by
    rw [← @inner_sub_left ℝ, hsub, @inner_sub_left ℝ]
  have hs1 : inner ℝ (u - pu) (pu - pv) = -inner ℝ (u - pu) (pv - pu) := by
    rw [show pu - pv = -(pv - pu) by abel, inner_neg_right]
  have h1' : inner ℝ (u - pu) (pv - pu) ≤ 0 := h1
  have h2' : inner ℝ (v - pv) (pu - pv) ≤ 0 := h2
  have hadd : inner ℝ (pu - pv) (pu - pv) ≤ inner ℝ (u - v) (pu - pv) := by
    linarith [hexp, hs1, h1', h2']
  have hsq : ‖pu - pv‖ ^ 2 ≤ ‖u - v‖ * ‖pu - pv‖ := by
    calc ‖pu - pv‖ ^ 2 = inner ℝ (pu - pv) (pu - pv) := (real_inner_self_eq_norm_sq _).symm
      _ ≤ inner ℝ (u - v) (pu - pv) := hadd
      _ ≤ ‖u - v‖ * ‖pu - pv‖ := real_inner_le_norm _ _
  by_cases h0 : ‖pu - pv‖ = 0
  · simp [h0]
  · have hp : 0 < ‖pu - pv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private lemma dist_withLp_one_pair {R₁ R₂ : Type*} [PseudoMetricSpace R₁] [PseudoMetricSpace R₂]
    (a b : WithLp 1 (R₁ × R₂)) :
    dist a b = dist a.ofLp.1 b.ofLp.1 + dist a.ofLp.2 b.ofLp.2 :=
  dist_toLp_one_prod a.ofLp.1 b.ofLp.1 a.ofLp.2 b.ofLp.2

private lemma dist_withLp_one_triple {R₁ R₂ R₃ : Type*}
    [PseudoMetricSpace R₁] [PseudoMetricSpace R₂] [PseudoMetricSpace R₃]
    (a b : WithLp 1 (R₁ × WithLp 1 (R₂ × R₃))) :
    dist a b = dist a.ofLp.1 b.ofLp.1 +
      (dist a.ofLp.2.ofLp.1 b.ofLp.2.ofLp.1 + dist a.ofLp.2.ofLp.2 b.ofLp.2.ofLp.2) :=
  (dist_withLp_one_pair a b).trans
    (congrArg (dist a.ofLp.1 b.ofLp.1 + ·) (dist_withLp_one_pair a.ofLp.2 b.ofLp.2))

/-- Characterization of joint Lipschitz continuity for `f : ↥X → ↥U → ↥W → ↥X` with respect to
the additive triple metric on `WithLp 1 (↥X × WithLp 1 (↥U × ↥W))`. -/
theorem lipschitzWith_triple_iff {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (K_f : ℝ≥0)
    (f : ↥X → ↥U → ↥W → ↥X) :
    LipschitzWith K_f
        (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2) ↔
      ∀ x x' u u' w w', dist (f x u w) (f x' u' w') ≤
        (K_f : ℝ) * (dist x x' + dist u u' + dist w w') := by
  refine ⟨fun hf x x' u u' w w' ↦ ?_, fun h ↦ LipschitzWith.of_dist_le_mul fun z z' ↦ ?_⟩
  · have hle := hf.dist_le_mul (WithLp.toLp 1 (x, WithLp.toLp 1 (u, w)))
      (WithLp.toLp 1 (x', WithLp.toLp 1 (u', w')))
    simpa [dist_toLp_one_prod, add_assoc] using hle
  · rw [dist_withLp_one_triple z z', ← add_assoc]
    exact h z.ofLp.1 z'.ofLp.1 z.ofLp.2.ofLp.1 z'.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2 z'.ofLp.2.ofLp.2

/-- Continuity of `WithLp.toLp 1` on any product of pseudometric spaces. -/
@[continuity, fun_prop]
theorem continuous_toLp_one_prod (R₁ R₂ : Type*) [PseudoMetricSpace R₁] [PseudoMetricSpace R₂] :
    Continuous (WithLp.toLp 1 : R₁ × R₂ → WithLp 1 (R₁ × R₂)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun a b ↦ ?_).continuous
  rw [NNReal.coe_ofNat, dist_toLp_one_prod, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- Joint Lipschitz continuity on `WithLp 1 (↥X × WithLp 1 (↥U × ↥W))` implies continuity on the
ordinary product `↥X × ↥U × ↥W`. -/
theorem continuous_of_lipschitzWith_triple {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {K_f : ℝ≥0}
    {f : ↥X → ↥U → ↥W → ↥X}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2)) :
    Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2) := by
  have hcomp : (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2) =
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2) ∘
        (fun z : ↥X × ↥U × ↥W ↦ WithLp.toLp 1 (z.1, WithLp.toLp 1 (z.2.1, z.2.2))) := rfl
  rw [hcomp]
  refine hf.continuous.comp ?_
  have hto1 : Continuous (WithLp.toLp 1 : ↥X × WithLp 1 (↥U × ↥W) →
      WithLp 1 (↥X × WithLp 1 (↥U × ↥W))) := continuous_toLp_one_prod _ _
  have hto2 : Continuous (WithLp.toLp 1 : ↥U × ↥W → WithLp 1 (↥U × ↥W)) :=
    continuous_toLp_one_prod _ _
  exact hto1.comp (continuous_fst.prodMk (hto2.comp continuous_snd))

/-- Projecting a globally Lipschitz map `f_raw : ↥X → ↥U → ↥W → ℝ^{nx}` onto convex `X` gives a
system `f : ↥X → ↥U → ↥W → ↥X` with the same Lipschitz constant. -/
theorem lipschitzWith_projEuclideanDomain_comp {nx nu nw : ℕ} (X : EuclideanDomain nx)
    (hconv : Convex ℝ (X : Set (EuclideanSpace ℝ (Fin nx))))
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {K_f : ℝ≥0}
    {fRaw : ↥X → ↥U → ↥W → EuclideanSpace ℝ (Fin nx)}
    (hf : LipschitzWith K_f (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦
      fRaw z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2)) :
    LipschitzWith K_f (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦
      projEuclideanDomain X hconv (fRaw z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2)) := by
  have hc := (lipschitzWith_one_projEuclideanDomain X hconv).comp hf
  rw [one_mul] at hc
  exact hc

/-- Closed-loop dynamics `(x, w) ↦ f x (μ x) w` under a policy `μ : ↥X → ↥U`. -/
@[expose] def closedLoopDynamics {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X)
    (μ : ↥X → ↥U) (x : ↥X) (w : ↥W) : ↥X :=
  f x (μ x) w

/-- Pointwise evaluation of `closedLoopDynamics`. -/
@[simp]
theorem closedLoopDynamics_apply {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X)
    (μ : ↥X → ↥U) (x : ↥X) (w : ↥W) :
    closedLoopDynamics f μ x w = f x (μ x) w := rfl

/-- Closed-loop Lipschitz bound: for `μ` with `LipschitzWith Lμ μ` and `f` with `LipschitzWith Kf`,
`dist (f x (μ x) w) (f x' (μ x') w') ≤ Kf * ((1 + Lμ) * dist x x' + dist w w')`. -/
theorem dist_closedLoopDynamics_le {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {K_f Lμ : ℝ≥0}
    {f : ↥X → ↥U → ↥W → ↥X}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    {μ : ↥X → ↥U} (hμ : LipschitzWith Lμ μ) (x x' : ↥X) (w w' : ↥W) :
    dist (closedLoopDynamics f μ x w) (closedLoopDynamics f μ x' w') ≤
      (K_f : ℝ) * ((1 + (Lμ : ℝ)) * dist x x' + dist w w') := by
  have hf_pt := (lipschitzWith_triple_iff K_f f).1 hf x x' (μ x) (μ x') w w'
  have hμ_pt : dist (μ x) (μ x') ≤ (Lμ : ℝ) * dist x x' := hμ.dist_le_mul x x'
  have hK : (0 : ℝ) ≤ K_f := K_f.coe_nonneg
  calc dist (closedLoopDynamics f μ x w) (closedLoopDynamics f μ x' w')
      ≤ (K_f : ℝ) * (dist x x' + dist (μ x) (μ x') + dist w w') := hf_pt
    _ ≤ (K_f : ℝ) * (dist x x' + (Lμ : ℝ) * dist x x' + dist w w') := by gcongr
    _ = (K_f : ℝ) * ((1 + (Lμ : ℝ)) * dist x x' + dist w w') := by ring

/-- Joint `WithLp 1` Lipschitz continuity of `closedLoopDynamics f μ` for any `LipPolicy`. -/
theorem lipschitzWith_closedLoopDynamics {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {K_f : ℝ≥0}
    {f : ↥X → ↥U → ↥W → ↥X}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (μ : LipPolicy X U) :
    LipschitzWith (K_f * (1 + μ.lipConst))
      (fun p : WithLp 1 (↥X × ↥W) ↦ closedLoopDynamics f μ p.ofLp.1 p.ofLp.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [dist_withLp_one_pair p q]
  have h := dist_closedLoopDynamics_le hf μ.lipschitzWith_lipConst
    p.ofLp.1 q.ofLp.1 p.ofLp.2 q.ofLp.2
  have hK : (0 : ℝ) ≤ K_f := K_f.coe_nonneg
  have h1 : (1 : ℝ) ≤ 1 + (μ.lipConst : ℝ) := by linarith [μ.lipConst.coe_nonneg]
  calc dist (closedLoopDynamics f μ p.ofLp.1 p.ofLp.2)
        (closedLoopDynamics f μ q.ofLp.1 q.ofLp.2)
      ≤ (K_f : ℝ) * ((1 + (μ.lipConst : ℝ)) * dist p.ofLp.1 q.ofLp.1 + dist p.ofLp.2 q.ofLp.2) :=
        h
    _ ≤ (K_f : ℝ) * ((1 + (μ.lipConst : ℝ)) * dist p.ofLp.1 q.ofLp.1 +
          (1 + (μ.lipConst : ℝ)) * dist p.ofLp.2 q.ofLp.2) := by
        gcongr; exact le_mul_of_one_le_left dist_nonneg h1
    _ = ((K_f * (1 + μ.lipConst) : ℝ≥0) : ℝ) * (dist p.ofLp.1 q.ofLp.1 + dist p.ofLp.2 q.ofLp.2) :=
        by push_cast; ring

end ProjectionAndDynamics

/-! ### 2. Parametric Markovian kernel and transition map $\Phi$ -/

section MarkovianPropagation

/-- Joint measurability of closed-loop dynamics `(x, w) ↦ f x (μ x) w` when `f` is jointly
continuous and `μ` is measurable. -/
theorem measurable_uncurry_f_prod {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X}
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    {μ : ↥X → ↥U} (hμ : Measurable μ) :
    Measurable (fun xw : ↥X × ↥W ↦ f xw.1 (μ xw.1) xw.2) := by
  have hf_m : Measurable (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2) := hf.measurable
  exact hf_m.comp (measurable_fst.prodMk ((hμ.comp measurable_fst).prodMk measurable_snd))

/-- Parametric Markovian kernel $\mathcal{N}[x, \mu, \omega]$ mapping $x \in X$ to the
pushforward of $\omega$ under $w \mapsto f(x, \mu(x), w)$. -/
@[expose] def markovKernel {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) (μ : ↥X → ↥U) (ω : ProbSpace ↥W)
    (x : ↥X) : Measure ↥X :=
  ((ω : ProbabilityMeasure ↥W) : Measure ↥W).map (fun w ↦ f x (μ x) w)

/-- Definitional formula for `markovKernel`. -/
theorem markovKernel_def {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) (μ : ↥X → ↥U) (ω : ProbSpace ↥W)
    (x : ↥X) :
    markovKernel f μ ω x =
      ((ω : ProbabilityMeasure ↥W) : Measure ↥W).map (fun w ↦ f x (μ x) w) := rfl

/-- Setwise evaluation
$\mathcal{N}[x, \mu, \omega](X^+) = \omega(\{w \mid f(x, \mu(x), w) \in X^+\})$
for measurable $X^+ \subseteq X$. -/
theorem markovKernel_apply {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X}
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    (μ : ↥X → ↥U) (ω : ProbSpace ↥W) (x : ↥X) {s : Set ↥X} (hs : MeasurableSet s) :
    markovKernel f μ ω x s =
      ((ω : ProbabilityMeasure ↥W) : Measure ↥W) {w : ↥W | f x (μ x) w ∈ s} := by
  have hm : Measurable (fun w : ↥W ↦ f x (μ x) w) :=
    (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
  rw [markovKernel_def, Measure.map_apply hm hs]; rfl

/-- Every fiber of `markovKernel` is a probability measure when `f` is jointly continuous. -/
theorem isProbabilityMeasure_markovKernel {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X}
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    (μ : ↥X → ↥U) (ω : ProbSpace ↥W) (x : ↥X) :
    IsProbabilityMeasure (markovKernel f μ ω x) := by
  have hm : Measurable (fun w : ↥W ↦ f x (μ x) w) :=
    (hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

/-- `markovKernel` as a `ProbSpace ↥X`-valued map. -/
@[expose] def markovKernelProb {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X}
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    (μ : ↥X → ↥U) (ω : ProbSpace ↥W) (x : ↥X) : ProbSpace ↥X :=
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : Nonempty ↥X := X.nonempty.to_subtype
  have hprob : IsProbabilityMeasure (markovKernel f μ ω x) :=
    isProbabilityMeasure_markovKernel hf μ ω x
  let pm : ProbabilityMeasure ↥X := ⟨markovKernel f μ ω x, hprob⟩
  TauCeti.WassersteinSpace.mk pm (TauCeti.hasFiniteMoment_of_boundedSpace (pm : Measure ↥X))

/-- Underlying `Measure` of `markovKernelProb`. -/
@[simp]
theorem toMeasure_markovKernelProb {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X}
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    (μ : ↥X → ↥U) (ω : ProbSpace ↥W) (x : ↥X) :
    ((markovKernelProb hf μ ω x : ProbabilityMeasure ↥X) : Measure ↥X) =
      markovKernel f μ ω x :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- `markovKernel` is measurable in `x` whenever `μ` is Borel measurable, bundling cleanly as a
Markov kernel `ProbabilityTheory.Kernel ↥X ↥X`. -/
@[expose] def markovKernelFun {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X}
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    {μ : ↥X → ↥U} (hμ : Measurable μ) (ω : ProbSpace ↥W) :
    ProbabilityTheory.Kernel ↥X ↥X where
  toFun x := markovKernel f μ ω x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [markovKernel_apply hf μ ω _ hs]
    have hm : Measurable (fun xw : ↥X × ↥W ↦ f xw.1 (μ xw.1) xw.2) :=
      measurable_uncurry_f_prod hf hμ
    have hset : MeasurableSet ((fun xw : ↥X × ↥W ↦ f xw.1 (μ xw.1) xw.2) ⁻¹' s) := hs.preimage hm
    exact measurable_measure_prodMk_left hset

/-- Transition map $\Phi(p, \mu, \omega)$ for any Borel measurable policy `μ : ↥X → ↥U`,
defined as the pushforward of $p \otimes \omega$ under $(x, w) \mapsto f(x, \mu(x), w)$. -/
@[expose] def measurableTransitionPhi {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X)
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    (p : ProbSpace ↥X) (μ : ↥X → ↥U) (hμ : Measurable μ) (ω : ProbSpace ↥W) : ProbSpace ↥X :=
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : Nonempty ↥X := X.nonempty.to_subtype
  let m : Measure ↥X :=
    (((p : ProbabilityMeasure ↥X) : Measure ↥X).prod
      ((ω : ProbabilityMeasure ↥W) : Measure ↥W)).map
      (fun xw : ↥X × ↥W ↦ f xw.1 (μ xw.1) xw.2)
  have hprob : IsProbabilityMeasure m :=
    (Measure.isProbabilityMeasure_map_iff (measurable_uncurry_f_prod hf hμ).aemeasurable).2
      inferInstance
  let pm : ProbabilityMeasure ↥X := ⟨m, hprob⟩
  TauCeti.WassersteinSpace.mk pm (TauCeti.hasFiniteMoment_of_boundedSpace (pm : Measure ↥X))

/-- Underlying `Measure` of `measurableTransitionPhi`. -/
@[simp]
theorem toMeasure_measurableTransitionPhi {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X)
    (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    (p : ProbSpace ↥X) (μ : ↥X → ↥U) (hμ : Measurable μ) (ω : ProbSpace ↥W) :
    ((measurableTransitionPhi f hf p μ hμ ω : ProbabilityMeasure ↥X) : Measure ↥X) =
      (((p : ProbabilityMeasure ↥X) : Measure ↥X).prod
        ((ω : ProbabilityMeasure ↥W) : Measure ↥W)).map
        (fun xw : ↥X × ↥W ↦ f xw.1 (μ xw.1) xw.2) :=
  (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
    (ProbabilityMeasure.coe_mk _ _)

/-- Transition map $\Phi(p, \mu, \omega)$ for a Lipschitz policy `μ : LipPolicy X U` and jointly
Lipschitz dynamics `f`. -/
@[expose] def transitionPhi {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (p : ProbSpace ↥X) (μ : LipPolicy X U) (ω : ProbSpace ↥W) : ProbSpace ↥X :=
  measurableTransitionPhi f (continuous_of_lipschitzWith_triple hf) p μ μ.continuous.measurable ω

/-- `transitionPhi` agrees definitionally with `measurableTransitionPhi`. -/
theorem transitionPhi_eq_measurableTransitionPhi {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (p : ProbSpace ↥X) (μ : LipPolicy X U) (ω : ProbSpace ↥W) :
    transitionPhi f hf p μ ω =
      measurableTransitionPhi f (continuous_of_lipschitzWith_triple hf) p μ
        μ.continuous.measurable ω := rfl

/-- Underlying `Measure` of `transitionPhi`. -/
@[simp]
theorem toMeasure_transitionPhi {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (p : ProbSpace ↥X) (μ : LipPolicy X U) (ω : ProbSpace ↥W) :
    ((transitionPhi f hf p μ ω : ProbabilityMeasure ↥X) : Measure ↥X) =
      (((p : ProbabilityMeasure ↥X) : Measure ↥X).prod
        ((ω : ProbabilityMeasure ↥W) : Measure ↥W)).map
        (fun xw : ↥X × ↥W ↦ f xw.1 (μ xw.1) xw.2) :=
  toMeasure_measurableTransitionPhi _ _ _ _ _ _

/-- Equivalence between `measurableTransitionPhi` and the kernel integral
$\Phi(p, \mu, \omega)(X^+) = \int_X \mathcal{N}[x, \mu, \omega](X^+)\, p(\mathrm{d}x)$. -/
theorem measurableTransitionPhi_apply_eq_lintegral_markovKernel {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    (p : ProbSpace ↥X) (μ : ↥X → ↥U) (hμ : Measurable μ) (ω : ProbSpace ↥W)
    {s : Set ↥X} (hs : MeasurableSet s) :
    ((measurableTransitionPhi f hf p μ hμ ω : ProbabilityMeasure ↥X) : Measure ↥X) s =
      ∫⁻ x, markovKernel f μ ω x s ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) := by
  have hm : Measurable (fun xw : ↥X × ↥W ↦ f xw.1 (μ xw.1) xw.2) :=
    measurable_uncurry_f_prod hf hμ
  rw [toMeasure_measurableTransitionPhi, Measure.map_apply hm hs,
    Measure.prod_apply (hs.preimage hm)]
  refine lintegral_congr fun x ↦ ?_
  rw [markovKernel_apply hf μ ω x hs]; rfl

/-- Specialization of `measurableTransitionPhi_apply_eq_lintegral_markovKernel` to
`transitionPhi`. -/
theorem transitionPhi_apply_eq_lintegral_markovKernel {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (p : ProbSpace ↥X) (μ : LipPolicy X U) (ω : ProbSpace ↥W)
    {s : Set ↥X} (hs : MeasurableSet s) :
    ((transitionPhi f hf p μ ω : ProbabilityMeasure ↥X) : Measure ↥X) s =
      ∫⁻ x, markovKernel f μ ω x s ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) :=
  measurableTransitionPhi_apply_eq_lintegral_markovKernel f
    (continuous_of_lipschitzWith_triple hf) p μ μ.continuous.measurable ω hs

/-- `measurableTransitionPhi` coincides with `Measure.bind` of `markovKernel`. -/
theorem toMeasure_measurableTransitionPhi_eq_bind {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    (p : ProbSpace ↥X) (μ : ↥X → ↥U) (hμ : Measurable μ) (ω : ProbSpace ↥W) :
    ((measurableTransitionPhi f hf p μ hμ ω : ProbabilityMeasure ↥X) : Measure ↥X) =
      ((p : ProbabilityMeasure ↥X) : Measure ↥X).bind (markovKernel f μ ω) := by
  ext s hs
  have hm : Measurable (markovKernel f μ ω) := (markovKernelFun hf hμ ω).measurable
  rw [measurableTransitionPhi_apply_eq_lintegral_markovKernel f hf p μ hμ ω hs,
    Measure.bind_apply hs hm.aemeasurable]

/-- Iterated Bochner integral formula against `measurableTransitionPhi` for bounded measurable
functions (in particular continuous functions on compact `↥X`). -/
theorem integral_measurableTransitionPhi {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) (hf : Continuous (fun z : ↥X × ↥U × ↥W ↦ f z.1 z.2.1 z.2.2))
    (p : ProbSpace ↥X) (μ : ↥X → ↥U) (hμ : Measurable μ) (ω : ProbSpace ↥W)
    {φ : ↥X → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ x, ‖φ x‖ ≤ C) :
    ∫ y, φ y ∂((measurableTransitionPhi f hf p μ hμ ω : ProbabilityMeasure ↥X) : Measure ↥X) =
      ∫ x, (∫ w, φ (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W))
        ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) := by
  obtain ⟨C, hC⟩ := hφ_bdd
  have hm : Measurable (fun xw : ↥X × ↥W ↦ f xw.1 (μ xw.1) xw.2) :=
    measurable_uncurry_f_prod hf hμ
  have hint_prod : Integrable (fun xw : ↥X × ↥W ↦ φ (f xw.1 (μ xw.1) xw.2))
      (((p : ProbabilityMeasure ↥X) : Measure ↥X).prod
        ((ω : ProbabilityMeasure ↥W) : Measure ↥W)) :=
    Integrable.of_bound (hφ_meas.comp hm).aestronglyMeasurable C
      (Eventually.of_forall fun _ ↦ hC _)
  rw [toMeasure_measurableTransitionPhi,
    integral_map hm.aemeasurable (hφ_meas.aestronglyMeasurable)]
  exact MeasureTheory.integral_prod _ hint_prod

/-- Iterated Bochner integral formula against `transitionPhi` for continuous functions `φ`. -/
theorem integral_transitionPhi {nx nu nw : ℕ}
    {X : EuclideanDomain nx} {U : EuclideanDomain nu} {W : EuclideanDomain nw}
    (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (p : ProbSpace ↥X) (μ : LipPolicy X U) (ω : ProbSpace ↥W)
    {φ : ↥X → ℝ} (hφ : Continuous φ) :
    ∫ y, φ y ∂((transitionPhi f hf p μ ω : ProbabilityMeasure ↥X) : Measure ↥X) =
      ∫ x, (∫ w, φ (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W))
        ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  obtain ⟨x₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨_, Set.mem_univ (Classical.arbitrary ↥X)⟩
    hφ.norm.continuousOn
  exact integral_measurableTransitionPhi f (continuous_of_lipschitzWith_triple hf) p μ
    μ.continuous.measurable ω hφ.measurable ⟨‖φ x₀‖, fun x ↦ hmax (Set.mem_univ x)⟩

/-- Evaluation of `transitionPhi` at a Dirac initial distribution equals `markovKernelProb`. -/
@[simp]
theorem transitionPhi_diracProb {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (x : ↥X) (μ : LipPolicy X U) (ω : ProbSpace ↥W) :
    transitionPhi f hf (diracProb x) μ ω =
      markovKernelProb (continuous_of_lipschitzWith_triple hf) μ ω x := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have hm_eval : Measurable (fun x : ↥X ↦ markovKernel f μ ω x s) :=
    (Measure.measurable_coe hs).comp
      (markovKernelFun (continuous_of_lipschitzWith_triple hf) μ.continuous.measurable ω).measurable
  rw [transitionPhi_apply_eq_lintegral_markovKernel f hf _ μ ω hs, toMeasure_diracProb,
    lintegral_dirac' _ hm_eval, toMeasure_markovKernelProb]

/-- Affine linearity of `transitionPhi` in its first argument with respect to `convexCombProb`. -/
@[simp]
theorem transitionPhi_convexCombProb {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p q : ProbSpace ↥X)
    (μ : LipPolicy X U) (ω : ProbSpace ↥W) :
    transitionPhi f hf (convexCombProb θ hθ0 hθ1 p q) μ ω =
      convexCombProb θ hθ0 hθ1 (transitionPhi f hf p μ ω) (transitionPhi f hf q μ ω) := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have hm : Measurable (markovKernel f μ ω) :=
    (markovKernelFun (continuous_of_lipschitzWith_triple hf) μ.continuous.measurable ω).measurable
  rw [transitionPhi_apply_eq_lintegral_markovKernel f hf _ μ ω hs, toMeasure_convexCombProb,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    toMeasure_convexCombProb, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    transitionPhi_apply_eq_lintegral_markovKernel f hf p μ ω hs,
    transitionPhi_apply_eq_lintegral_markovKernel f hf q μ ω hs]
  simp only [smul_eq_mul]

/-- Probability-measure recursion $p_{k+1} = \Phi(p_k, \mu, \omega_k)$ from $p_0$. -/
@[expose] def probMeasureOrbit {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (p₀ : ProbSpace ↥X) (μ : LipPolicy X U) (ω : ℕ → ProbSpace ↥W) : ℕ → ProbSpace ↥X
  | 0 => p₀
  | k + 1 => transitionPhi f hf (probMeasureOrbit f hf p₀ μ ω k) μ (ω k)

@[simp]
theorem probMeasureOrbit_zero {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (p₀ : ProbSpace ↥X) (μ : LipPolicy X U) (ω : ℕ → ProbSpace ↥W) :
    probMeasureOrbit f hf p₀ μ ω 0 = p₀ := rfl

@[simp]
theorem probMeasureOrbit_succ {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (p₀ : ProbSpace ↥X) (μ : LipPolicy X U) (ω : ℕ → ProbSpace ↥W) (k : ℕ) :
    probMeasureOrbit f hf p₀ μ ω (k + 1) =
      transitionPhi f hf (probMeasureOrbit f hf p₀ μ ω k) μ (ω k) := rfl

end MarkovianPropagation

/-! ### 3. Joint Lipschitz continuity of $\Phi$, counterexamples, and TV discontinuity -/

section TransitionLipschitzAndCounterexamples

/-- Componentwise Lipschitz bound for `transitionPhi` on an `AncillaryFamily X U`. -/
theorem dist_transitionPhi_le {nx nu nw : ℕ} {X : EuclideanDomain nx} {U : EuclideanDomain nu}
    {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) (p q : ProbSpace ↥X) {μ ν : LipPolicy X U}
    (hμ : μ ∈ ℱ.carrier) (hν : ν ∈ ℱ.carrier) (ω ξ : ProbSpace ↥W) :
    dist (transitionPhi f hf p μ ω) (transitionPhi f hf q ν ξ) ≤
      (K_f : ℝ) * (1 + (ℱ.lipBound : ℝ)) * dist p q +
        (K_f : ℝ) * dist ω ξ +
        (K_f : ℝ) * ℱ.domConst * hilbertSobolevDist μ ν := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.1 X.isCompact
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 W.isCompact
  have : Nonempty (Lip1 ↥X) := nonempty_lip1 ↥X
  rw [dist_probSpace_eq_kantorovich]
  refine ciSup_le fun φ ↦ ?_
  have hL : LipschitzWith (K_f * (1 + ℱ.lipBound))
      (fun xw : WithLp 1 (↥X × ↥W) ↦ φ.1 (f xw.ofLp.1 (μ xw.ofLp.1) xw.ofLp.2)) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_withLp_one_pair a b]
    have hφ1 := φ.2.dist_le_mul (f a.ofLp.1 (μ a.ofLp.1) a.ofLp.2)
      (f b.ofLp.1 (μ b.ofLp.1) b.ofLp.2)
    rw [NNReal.coe_one, one_mul] at hφ1
    have hcl := dist_closedLoopDynamics_le hf (ℱ.lipschitzWith μ hμ)
      a.ofLp.1 b.ofLp.1 a.ofLp.2 b.ofLp.2
    have hK : (0 : ℝ) ≤ K_f := K_f.coe_nonneg
    have h1 : (1 : ℝ) ≤ 1 + (ℱ.lipBound : ℝ) := by linarith [ℱ.lipBound.coe_nonneg]
    calc dist (φ.1 (f a.ofLp.1 (μ a.ofLp.1) a.ofLp.2))
          (φ.1 (f b.ofLp.1 (μ b.ofLp.1) b.ofLp.2))
        ≤ dist (f a.ofLp.1 (μ a.ofLp.1) a.ofLp.2) (f b.ofLp.1 (μ b.ofLp.1) b.ofLp.2) := hφ1
      _ ≤ (K_f : ℝ) * ((1 + (ℱ.lipBound : ℝ)) * dist a.ofLp.1 b.ofLp.1 +
            dist a.ofLp.2 b.ofLp.2) := hcl
      _ ≤ (K_f : ℝ) * ((1 + (ℱ.lipBound : ℝ)) * dist a.ofLp.1 b.ofLp.1 +
            (1 + (ℱ.lipBound : ℝ)) * dist a.ofLp.2 b.ofLp.2) := by
          gcongr; exact le_mul_of_one_le_left dist_nonneg h1
      _ = ((K_f * (1 + ℱ.lipBound) : ℝ≥0) : ℝ) *
            (dist a.ofLp.1 b.ofLp.1 + dist a.ofLp.2 b.ofLp.2) := by
          push_cast; ring
  have h1 : |∫ x, (∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W))
        ∂((p : ProbabilityMeasure ↥X) : Measure ↥X) -
      ∫ x, (∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W))
        ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)| ≤
      (K_f : ℝ) * (1 + (ℱ.lipBound : ℝ)) * dist p q := by
    let ψ : ↥X → ℝ :=
      fun x ↦ ∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)
    have hψ : LipschitzWith (K_f * (1 + ℱ.lipBound)) ψ := by
      refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
      have hcont1 : Continuous fun w ↦ φ.1 (f x (μ x) w) :=
        φ.2.continuous.comp ((continuous_of_lipschitzWith_triple hf).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      have hcont2 : Continuous fun w ↦ φ.1 (f x' (μ x') w) :=
        φ.2.continuous.comp ((continuous_of_lipschitzWith_triple hf).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      have hi1 := integrable_of_continuous_probSpace hcont1 ω
      have hi2 := integrable_of_continuous_probSpace hcont2 ω
      rw [Real.dist_eq, ← integral_sub hi1 hi2]
      calc |∫ w, (φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w))
              ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)|
          ≤ ∫ w, |φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w)|
              ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := ((ω : ProbabilityMeasure ↥W) : Measure ↥W))
                (fun w ↦ φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w))
        _ ≤ ∫ _ : ↥W, ((K_f * (1 + ℱ.lipBound) : ℝ≥0) : ℝ) * dist x x'
              ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const _) (ae_of_all _ fun w ↦ ?_)
            have hpt := hL.dist_le_mul (WithLp.toLp 1 (x, w)) (WithLp.toLp 1 (x', w))
            simpa [dist_toLp_one_prod, Real.dist_eq] using hpt
        _ = ((K_f * (1 + ℱ.lipBound) : ℝ≥0) : ℝ) * dist x x' := by simp [integral_const]
    have habs := abs_integral_sub_integral_le_mul_dist hψ p q
    push_cast at habs
    exact habs
  have h2 : |∫ x, (∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W))
        ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) -
      ∫ x, (∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
        ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)| ≤
      (K_f : ℝ) * dist ω ξ := by
    have hcont_w : ∀ x : ↥X, Continuous fun w ↦ φ.1 (f x (μ x) w) := fun x ↦
      φ.2.continuous.comp ((continuous_of_lipschitzWith_triple hf).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    have hcont_x1 : Continuous fun x : ↥X ↦
        ∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) := by
      have hlip_x : LipschitzWith (K_f * (1 + ℱ.lipBound))
          (fun x : ↥X ↦ ∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)) := by
        refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
        rw [Real.dist_eq, ← integral_sub (integrable_of_continuous_probSpace (hcont_w x) ω)
          (integrable_of_continuous_probSpace (hcont_w x') ω)]
        calc |∫ w, (φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w))
                ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)|
            ≤ ∫ w, |φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w)|
                ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := ((ω : ProbabilityMeasure ↥W) : Measure ↥W))
                  (fun w ↦ φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w))
          _ ≤ ∫ _ : ↥W, ((K_f * (1 + ℱ.lipBound) : ℝ≥0) : ℝ) * dist x x'
                ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (integrable_const _) (ae_of_all _ fun w ↦ ?_)
              have hpt := hL.dist_le_mul (WithLp.toLp 1 (x, w)) (WithLp.toLp 1 (x', w))
              simpa [dist_toLp_one_prod, Real.dist_eq] using hpt
          _ = ((K_f * (1 + ℱ.lipBound) : ℝ≥0) : ℝ) * dist x x' := by simp [integral_const]
      exact hlip_x.continuous
    have hcont_x2 : Continuous fun x : ↥X ↦
        ∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W) := by
      have hlip_x : LipschitzWith (K_f * (1 + ℱ.lipBound))
          (fun x : ↥X ↦ ∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W)) := by
        refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
        rw [Real.dist_eq, ← integral_sub (integrable_of_continuous_probSpace (hcont_w x) ξ)
          (integrable_of_continuous_probSpace (hcont_w x') ξ)]
        calc |∫ w, (φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w))
                ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W)|
            ≤ ∫ w, |φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w)|
                ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W) := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := ((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
                  (fun w ↦ φ.1 (f x (μ x) w) - φ.1 (f x' (μ x') w))
          _ ≤ ∫ _ : ↥W, ((K_f * (1 + ℱ.lipBound) : ℝ≥0) : ℝ) * dist x x'
                ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (integrable_const _) (ae_of_all _ fun w ↦ ?_)
              have hpt := hL.dist_le_mul (WithLp.toLp 1 (x, w)) (WithLp.toLp 1 (x', w))
              simpa [dist_toLp_one_prod, Real.dist_eq] using hpt
          _ = ((K_f * (1 + ℱ.lipBound) : ℝ≥0) : ℝ) * dist x x' := by simp [integral_const]
      exact hlip_x.continuous
    have hi1 := integrable_of_continuous_probSpace hcont_x1 q
    have hi2 := integrable_of_continuous_probSpace hcont_x2 q
    rw [← integral_sub hi1 hi2]
    calc |∫ x, ((∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)) -
            ∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
            ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)|
        ≤ ∫ x, |(∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)) -
            ∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W)|
            ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := ((q : ProbabilityMeasure ↥X) : Measure ↥X))
              (fun x ↦ (∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W)) -
                ∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
      _ ≤ ∫ _ : ↥X, (K_f : ℝ) * dist ω ξ
            ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun x ↦ ?_)
          have hlip_w : LipschitzWith K_f (fun w : ↥W ↦ φ.1 (f x (μ x) w)) := by
            refine LipschitzWith.of_dist_le_mul fun w w' ↦ ?_
            have hφ1 := φ.2.dist_le_mul (f x (μ x) w) (f x (μ x) w')
            rw [NNReal.coe_one, one_mul] at hφ1
            have hpt := (lipschitzWith_triple_iff K_f f).1 hf x x (μ x) (μ x) w w'
            simp only [dist_self, add_zero, zero_add] at hpt
            exact hφ1.trans hpt
          exact abs_integral_sub_integral_le_mul_dist hlip_w ω ξ
      _ = (K_f : ℝ) * dist ω ξ := by simp [integral_const]
  have h3 : |∫ x, (∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
        ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) -
      ∫ x, (∫ w, φ.1 (f x (ν x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
        ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)| ≤
      (K_f : ℝ) * ℱ.domConst * hilbertSobolevDist μ ν := by
    have hcont_w : ∀ (η : LipPolicy X U) (x : ↥X), Continuous fun w ↦ φ.1 (f x (η x) w) :=
      fun η x ↦ φ.2.continuous.comp ((continuous_of_lipschitzWith_triple hf).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    have hcont_x : ∀ (η : LipPolicy X U), η ∈ ℱ.carrier → Continuous fun x : ↥X ↦
        ∫ w, φ.1 (f x (η x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W) := fun η hη ↦ by
      have hlip_x : LipschitzWith (K_f * (1 + ℱ.lipBound))
          (fun x : ↥X ↦ ∫ w, φ.1 (f x (η x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W)) := by
        refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
        rw [Real.dist_eq, ← integral_sub (integrable_of_continuous_probSpace (hcont_w η x) ξ)
          (integrable_of_continuous_probSpace (hcont_w η x') ξ)]
        calc |∫ w, (φ.1 (f x (η x) w) - φ.1 (f x' (η x') w))
                ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W)|
            ≤ ∫ w, |φ.1 (f x (η x) w) - φ.1 (f x' (η x') w)|
                ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W) := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := ((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
                  (fun w ↦ φ.1 (f x (η x) w) - φ.1 (f x' (η x') w))
          _ ≤ ∫ _ : ↥W, ((K_f * (1 + ℱ.lipBound) : ℝ≥0) : ℝ) * dist x x'
                ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (integrable_const _) (ae_of_all _ fun w ↦ ?_)
              have hφ1 := φ.2.dist_le_mul (f x (η x) w) (f x' (η x') w)
              rw [NNReal.coe_one, one_mul, Real.dist_eq] at hφ1
              have hcl := dist_closedLoopDynamics_le hf (ℱ.lipschitzWith η hη) x x' w w
              simp only [dist_self, add_zero] at hcl
              calc |φ.1 (f x (η x) w) - φ.1 (f x' (η x') w)|
                  ≤ dist (f x (η x) w) (f x' (η x') w) := hφ1
                _ ≤ (K_f : ℝ) * ((1 + (ℱ.lipBound : ℝ)) * dist x x') := hcl
                _ = ((K_f * (1 + ℱ.lipBound) : ℝ≥0) : ℝ) * dist x x' := by push_cast; ring
          _ = ((K_f * (1 + ℱ.lipBound) : ℝ≥0) : ℝ) * dist x x' := by simp [integral_const]
      exact hlip_x.continuous
    have hi1 := integrable_of_continuous_probSpace (hcont_x μ hμ) q
    have hi2 := integrable_of_continuous_probSpace (hcont_x ν hν) q
    rw [← integral_sub hi1 hi2]
    calc |∫ x, ((∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W)) -
            ∫ w, φ.1 (f x (ν x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
            ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)|
        ≤ ∫ x, |(∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W)) -
            ∫ w, φ.1 (f x (ν x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W)|
            ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := ((q : ProbabilityMeasure ↥X) : Measure ↥X))
              (fun x ↦ (∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W)) -
                ∫ w, φ.1 (f x (ν x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
      _ ≤ ∫ _ : ↥X, (K_f : ℝ) * ℱ.domConst * hilbertSobolevDist μ ν
            ∂((q : ProbabilityMeasure ↥X) : Measure ↥X) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [← integral_sub (integrable_of_continuous_probSpace (hcont_w μ x) ξ)
            (integrable_of_continuous_probSpace (hcont_w ν x) ξ)]
          calc |∫ w, (φ.1 (f x (μ x) w) - φ.1 (f x (ν x) w))
                  ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W)|
              ≤ ∫ w, |φ.1 (f x (μ x) w) - φ.1 (f x (ν x) w)|
                  ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W) := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (μ := ((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
                    (fun w ↦ φ.1 (f x (μ x) w) - φ.1 (f x (ν x) w))
            _ ≤ ∫ _ : ↥W, (K_f : ℝ) * ℱ.domConst * hilbertSobolevDist μ ν
                  ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W) := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                  (integrable_const _) (ae_of_all _ fun w ↦ ?_)
                have hφ1 := φ.2.dist_le_mul (f x (μ x) w) (f x (ν x) w)
                rw [NNReal.coe_one, one_mul, Real.dist_eq] at hφ1
                have hpt := (lipschitzWith_triple_iff K_f f).1 hf x x (μ x) (ν x) w w
                simp only [dist_self, zero_add, add_zero] at hpt
                have hdom := ℱ.dist_le_domConst_mul μ hμ ν hν x
                calc |φ.1 (f x (μ x) w) - φ.1 (f x (ν x) w)|
                    ≤ dist (f x (μ x) w) (f x (ν x) w) := hφ1
                  _ ≤ (K_f : ℝ) * dist (μ x) (ν x) := hpt
                  _ ≤ (K_f : ℝ) * (ℱ.domConst * hilbertSobolevDist μ ν) :=
                      mul_le_mul_of_nonneg_left hdom K_f.coe_nonneg
                  _ = (K_f : ℝ) * ℱ.domConst * hilbertSobolevDist μ ν := by ring
            _ = (K_f : ℝ) * ℱ.domConst * hilbertSobolevDist μ ν := by simp [integral_const]
      _ = (K_f : ℝ) * ℱ.domConst * hilbertSobolevDist μ ν := by simp [integral_const]
  rw [integral_transitionPhi f hf p μ ω φ.2.continuous,
    integral_transitionPhi f hf q ν ξ φ.2.continuous]
  set A := ∫ x, (∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W))
    ∂((p : ProbabilityMeasure ↥X) : Measure ↥X)
  set B := ∫ x, (∫ w, φ.1 (f x (μ x) w) ∂((ω : ProbabilityMeasure ↥W) : Measure ↥W))
    ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)
  set C := ∫ x, (∫ w, φ.1 (f x (μ x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
    ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)
  set D := ∫ x, (∫ w, φ.1 (f x (ν x) w) ∂((ξ : ProbabilityMeasure ↥W) : Measure ↥W))
    ∂((q : ProbabilityMeasure ↥X) : Measure ↥X)
  have htri : |A - D| ≤ |A - B| + |B - C| + |C - D| := by
    calc |A - D| = |(A - B) + (B - C + (C - D))| := by ring_nf
      _ ≤ |A - B| + |B - C + (C - D)| := abs_add_le _ _
      _ ≤ |A - B| + (|B - C| + |C - D|) := add_le_add le_rfl (abs_add_le _ _)
      _ = |A - B| + |B - C| + |C - D| := by ring
  linarith

/-- Explicit joint Lipschitz constant of `transitionPhi` on `AncillaryFamily X U`. -/
@[expose] def transitionPhiLipConst {nx nu : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} (K_f : ℝ≥0) (ℱ : AncillaryFamily X U) : ℝ≥0 :=
  max (K_f * (1 + ℱ.lipBound))
    (max K_f (K_f * ⟨ℱ.domConst, ℱ.domConst_pos.le⟩))

/-- On any `AncillaryFamily X U`, `transitionPhi` is jointly Lipschitz continuous with respect to
the additive product metric `WithLp 1 (ProbSpace ↥X × WithLp 1 (↥ℱ.carrier × ProbSpace ↥W))`. -/
theorem lipschitzWith_transitionPhi {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) :
    LipschitzWith (transitionPhiLipConst K_f ℱ)
      (fun z : WithLp 1 (ProbSpace ↥X × WithLp 1 (↥ℱ.carrier × ProbSpace ↥W)) ↦
        transitionPhi f hf z.ofLp.1 z.ofLp.2.ofLp.1.1 z.ofLp.2.ofLp.2) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [dist_withLp_one_triple a b]
  have hbd := dist_transitionPhi_le hf ℱ a.ofLp.1 b.ofLp.1
    a.ofLp.2.ofLp.1.2 b.ofLp.2.ofLp.1.2 a.ofLp.2.ofLp.2 b.ofLp.2.ofLp.2
  have hsub : dist a.ofLp.2.ofLp.1 b.ofLp.2.ofLp.1 =
      hilbertSobolevDist a.ofLp.2.ofLp.1.1 b.ofLp.2.ofLp.1.1 := by
    rw [Subtype.dist_eq, dist_lipPolicy_eq_hilbertSobolevDist]
  rw [← hsub] at hbd
  set C := transitionPhiLipConst K_f ℱ
  have hC1 : (K_f : ℝ) * (1 + (ℱ.lipBound : ℝ)) ≤ C := by
    have : K_f * (1 + ℱ.lipBound) ≤ C := le_max_left _ _
    exact_mod_cast this
  have hC2 : (K_f : ℝ) ≤ C := by
    have : K_f ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact_mod_cast this
  have hC3 : (K_f : ℝ) * ℱ.domConst ≤ C := by
    have : K_f * ⟨ℱ.domConst, ℱ.domConst_pos.le⟩ ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact_mod_cast this
  calc dist (transitionPhi f hf a.ofLp.1 a.ofLp.2.ofLp.1.1 a.ofLp.2.ofLp.2)
        (transitionPhi f hf b.ofLp.1 b.ofLp.2.ofLp.1.1 b.ofLp.2.ofLp.2)
      ≤ (K_f : ℝ) * (1 + (ℱ.lipBound : ℝ)) * dist a.ofLp.1 b.ofLp.1 +
          (K_f : ℝ) * dist a.ofLp.2.ofLp.2 b.ofLp.2.ofLp.2 +
          (K_f : ℝ) * ℱ.domConst * dist a.ofLp.2.ofLp.1 b.ofLp.2.ofLp.1 := hbd
    _ ≤ (C : ℝ) * dist a.ofLp.1 b.ofLp.1 + (C : ℝ) * dist a.ofLp.2.ofLp.2 b.ofLp.2.ofLp.2 +
          (C : ℝ) * dist a.ofLp.2.ofLp.1 b.ofLp.2.ofLp.1 := by gcongr
    _ = (C : ℝ) * (dist a.ofLp.1 b.ofLp.1 +
          (dist a.ofLp.2.ofLp.1 b.ofLp.2.ofLp.1 + dist a.ofLp.2.ofLp.2 b.ofLp.2.ofLp.2)) := by
        ring

/-- Continuity of `transitionPhi` on the ordinary product `ProbSpace ↥X × ↥ℱ.carrier × ProbSpace ↥W`
for any `AncillaryFamily X U`. -/
@[continuity, fun_prop]
theorem continuous_transitionPhi {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (ℱ : AncillaryFamily X U) :
    Continuous (fun z : ProbSpace ↥X × ↥ℱ.carrier × ProbSpace ↥W ↦
      transitionPhi f hf z.1 z.2.1.1 z.2.2) := by
  have hcomp : (fun z : ProbSpace ↥X × ↥ℱ.carrier × ProbSpace ↥W ↦
        transitionPhi f hf z.1 z.2.1.1 z.2.2) =
      (fun z : WithLp 1 (ProbSpace ↥X × WithLp 1 (↥ℱ.carrier × ProbSpace ↥W)) ↦
        transitionPhi f hf z.ofLp.1 z.ofLp.2.ofLp.1.1 z.ofLp.2.ofLp.2) ∘
      (fun z : ProbSpace ↥X × ↥ℱ.carrier × ProbSpace ↥W ↦
        WithLp.toLp 1 (z.1, WithLp.toLp 1 (z.2.1, z.2.2))) := rfl
  rw [hcomp]
  refine (lipschitzWith_transitionPhi hf ℱ).continuous.comp ?_
  have hto1 : Continuous (WithLp.toLp 1 : ProbSpace ↥X × WithLp 1 (↥ℱ.carrier × ProbSpace ↥W) →
      WithLp 1 (ProbSpace ↥X × WithLp 1 (↥ℱ.carrier × ProbSpace ↥W))) :=
    continuous_toLp_one_prod _ _
  have hto2 : Continuous (WithLp.toLp 1 : ↥ℱ.carrier × ProbSpace ↥W →
      WithLp 1 (↥ℱ.carrier × ProbSpace ↥W)) :=
    continuous_toLp_one_prod _ _
  exact hto1.comp (continuous_fst.prodMk (hto2.comp continuous_snd))

/-- Joint Lipschitz continuity of `transitionPhi` on any 1D interval domain
`intervalDomain a b hab` ($a < b$) with uniformly Lipschitz compact policy set `S`. -/
theorem lipschitzWith_transitionPhi_sobolev1D {nu nw : ℕ} {a b : ℝ} (hab : a < b)
    (U : EuclideanDomain nu) (W : EuclideanDomain nw)
    {f : ↥(intervalDomain a b hab) → ↥U → ↥W → ↥(intervalDomain a b hab)} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f (fun z : WithLp 1 (↥(intervalDomain a b hab) ×
      WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (S : Set (LipPolicy (intervalDomain a b hab) U)) (hne : S.Nonempty) (hcomp : IsCompact S)
    (L : ℝ≥0) (hlip : ∀ μ ∈ S, LipschitzWith L μ) :
    ∃ K_Φ : ℝ≥0, LipschitzWith K_Φ
      (fun z : WithLp 1 (ProbSpace ↥(intervalDomain a b hab) ×
        WithLp 1 (↥(sobolev1DFamily hab U S hne hcomp L hlip).carrier × ProbSpace ↥W)) ↦
        transitionPhi f hf z.ofLp.1 z.ofLp.2.ofLp.1.1 z.ofLp.2.ofLp.2) :=
  ⟨transitionPhiLipConst K_f (sobolev1DFamily hab U S hne hcomp L hlip),
    lipschitzWith_transitionPhi hf _⟩

/-- Joint Lipschitz continuity of `transitionPhi` for affine policy families on full-interior
domains `X`. -/
theorem lipschitzWith_transitionPhi_affine {nx nu nw : ℕ} (X : EuclideanDomain nx)
    (U : EuclideanDomain nu) (W : EuclideanDomain nw)
    {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (L : ℝ≥0) (c : EuclideanSpace ℝ (Fin nx)) (r : ℝ) (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ interior (X : Set (EuclideanSpace ℝ (Fin nx)))) :
    ∃ K_Φ : ℝ≥0, LipschitzWith K_Φ
      (fun z : WithLp 1 (ProbSpace ↥X ×
        WithLp 1 (↥(affineUniformFamily X U L c r hr hball).carrier × ProbSpace ↥W)) ↦
        transitionPhi f hf z.ofLp.1 z.ofLp.2.ofLp.1.1 z.ofLp.2.ofLp.2) :=
  ⟨transitionPhiLipConst K_f (affineUniformFamily X U L c r hr hball),
    lipschitzWith_transitionPhi hf _⟩

private def clampScalar (a b t : ℝ) : ℝ := max a (min b t)

private lemma lipschitzWith_one_clampScalar (a b : ℝ) : LipschitzWith 1 (clampScalar a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have h1 : |min b x - min b y| ≤ |x - y| := by
    rw [← Real.dist_eq, ← Real.dist_eq]
    simpa using (LipschitzWith.const b |>.min LipschitzWith.id).dist_le_mul x y
  have h2 : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
    rw [← Real.dist_eq, ← Real.dist_eq]
    simpa using (LipschitzWith.const a |>.max LipschitzWith.id).dist_le_mul (min b x) (min b y)
  exact h2.trans h1

private lemma volume_real_intervalHalf_eq_half :
    volume.real (intervalDomain 0 (1 / 2) (by norm_num) : Set (EuclideanSpace ℝ (Fin 1))) =
      1 / 2 := by
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e1 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
      (volume_preserving_funUnique (Fin 1) ℝ)
  have heq : (intervalDomain 0 (1 / 2) (by norm_num) : Set (EuclideanSpace ℝ (Fin 1))) =
      e1 ⁻¹' Set.Icc (0 : ℝ) (1 / 2) := by
    ext x
    rw [SetLike.mem_coe, mem_intervalDomain]
    rfl
  rw [heq, measureReal_def, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]

private lemma transitionPhi_dirac_const {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} {f : ↥X → ↥U → ↥W → ↥X} {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (x₀ y₀ : ↥X) (μ : LipPolicy X U) (ω : ProbSpace ↥W)
    (hconst : ∀ w : ↥W, f x₀ (μ x₀) w = y₀) :
    transitionPhi f hf (diracProb x₀) μ ω = diracProb y₀ := by
  classical
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  have hm_eval : Measurable (fun x : ↥X ↦ markovKernel f μ ω x s) :=
    (Measure.measurable_coe hs).comp (markovKernelFun (continuous_of_lipschitzWith_triple hf)
      μ.continuous.measurable ω).measurable
  rw [transitionPhi_apply_eq_lintegral_markovKernel f hf _ μ ω hs, toMeasure_diracProb,
    lintegral_dirac' _ hm_eval,
    markovKernel_apply (continuous_of_lipschitzWith_triple hf) μ ω _ hs,
    toMeasure_diracProb, Measure.dirac_apply' _ hs]
  simp_rw [hconst]
  by_cases hy : y₀ ∈ s <;> simp [hy]

/-- Counterexample refuting the constant `γ₂ * diam X * diam W * d_L(μ, ν)` on
`X = [0, 1/2], W = [0, 1/2], U = [0, 1], f(x, u, w) = u`: with `μ₀ = 0, μ₁ = 1`, we have
`d_W(Φ(δ₀, μ₁, δ₀), Φ(δ₀, μ₀, δ₀)) = 1/2 > √(1/2) / 4 = 1 * diam X * diam W * d_L(μ₁, μ₀)`. -/
theorem counterexample_transitionPhi_paperBound :
    ∃ (X : EuclideanDomain 1) (U : EuclideanDomain 1) (W : EuclideanDomain 1)
      (f : ↥X → ↥U → ↥W → ↥X)
      (hf : LipschitzWith 1 (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦
        f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
      (p : ProbSpace ↥X) (ω : ProbSpace ↥W) (μ ν : LipPolicy X U),
      hilbertSobolevDist μ ν = √(1 / 2 : ℝ) ∧
      Metric.diam (X : Set (EuclideanSpace ℝ (Fin 1))) = 1 / 2 ∧
      Metric.diam (W : Set (EuclideanSpace ℝ (Fin 1))) = 1 / 2 ∧
      dist (transitionPhi f hf p μ ω) (transitionPhi f hf p ν ω) >
        1 * Metric.diam (X : Set (EuclideanSpace ℝ (Fin 1))) *
          Metric.diam (W : Set (EuclideanSpace ℝ (Fin 1))) * hilbertSobolevDist μ ν := by
  let X : EuclideanDomain 1 := intervalDomain 0 (1 / 2) (by norm_num)
  let U : EuclideanDomain 1 := intervalDomain 0 1 zero_lt_one
  let W : EuclideanDomain 1 := intervalDomain 0 (1 / 2) (by norm_num)
  have hmem : ∀ u : ↥U, (WithLp.toLp 2 ![clampScalar 0 (1 / 2) (u.1 0)] :
      EuclideanSpace ℝ (Fin 1)) ∈ (X : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro u
    rw [SetLike.mem_coe, mem_intervalDomain, Set.mem_Icc]
    simp [clampScalar]
  let f : ↥X → ↥U → ↥W → ↥X := fun _ u _ ↦
    ⟨WithLp.toLp 2 ![clampScalar 0 (1 / 2) (u.1 0)], hmem u⟩
  have hf : LipschitzWith 1
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦
        f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_withLp_one_triple a b]
    have hcl : dist (f a.ofLp.1 a.ofLp.2.ofLp.1 a.ofLp.2.ofLp.2)
        (f b.ofLp.1 b.ofLp.2.ofLp.1 b.ofLp.2.ofLp.2) ≤ dist a.ofLp.2.ofLp.1 b.ofLp.2.ofLp.1 := by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
        EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      have hcc := (lipschitzWith_one_clampScalar 0 (1 / 2)).dist_le_mul
        (a.ofLp.2.ofLp.1.1 0) (b.ofLp.2.ofLp.1.1 0)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hcc
      dsimp only [f]
      simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, Matrix.cons_val_zero,
        PiLp.sub_apply]
      exact hcc
    linarith [dist_nonneg (x := a.ofLp.1) (y := b.ofLp.1),
      dist_nonneg (x := a.ofLp.2.ofLp.2) (y := b.ofLp.2.ofLp.2)]
  have hx0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (X : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, mem_intervalDomain]; norm_num
  have hu0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (U : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, mem_intervalDomain]; norm_num
  have hu1 : (WithLp.toLp 2 ![(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈
      (U : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, mem_intervalDomain]; norm_num
  let p : ProbSpace ↥X := diracProb ⟨0, hx0⟩
  let ω : ProbSpace ↥W := diracProb ⟨0, hx0⟩
  let μ : LipPolicy X U := constPolicy X ⟨WithLp.toLp 2 ![(1 : ℝ)], hu1⟩
  let ν : LipPolicy X U := constPolicy X ⟨0, hu0⟩
  have hdiam : Metric.diam (X : Set (EuclideanSpace ℝ (Fin 1))) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
      rw [SetLike.mem_coe, mem_intervalDomain, Set.mem_Icc] at hx hy
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rw [abs_le]
      have hxy : (x - y) 0 = x 0 - y 0 := rfl
      rw [hxy]
      constructor <;> linarith
    · have hhalf : (WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈
          (X : Set (EuclideanSpace ℝ (Fin 1))) := by
        rw [SetLike.mem_coe, mem_intervalDomain]; norm_num
      have hle := Metric.dist_le_diam_of_mem X.isCompact.isBounded hhalf hx0
      refine le_trans ?_ hle
      rw [dist_eq_norm, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp
  have hjac_const : ∀ u₀ : ↥U,
      weakJacobian (constPolicy X u₀) =ᵐ[volume.restrict (X : Set (EuclideanSpace ℝ (Fin 1)))]
        0 := fun u₀ ↦ by
    have heq : Set.EqOn (fun _ : EuclideanSpace ℝ (Fin 1) ↦ u₀.1)
        (policyExtendZero (constPolicy X u₀)) (X : Set (EuclideanSpace ℝ (Fin 1))) :=
      fun x hx ↦ by rw [policyExtendZero_of_mem _ hx, constPolicy_apply]
    have hd : ∀ᵐ x ∂(volume.restrict (X : Set (EuclideanSpace ℝ (Fin 1)))),
        DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ u₀.1) x :=
      Eventually.of_forall fun x ↦ (hasFDerivAt_const u₀.1 x).differentiableAt
    filter_upwards [weakJacobian_ae_eq_of_eqOn (constPolicy X u₀) heq hd] with x hx
    rw [hx, show (fun _ : EuclideanSpace ℝ (Fin 1) ↦ u₀.1) = Function.const _ u₀.1 from rfl,
      fderiv_const]
    simp
  have hdL : hilbertSobolevDist μ ν = √(1 / 2 : ℝ) := by
    have hsq : hilbertSobolevDist μ ν ^ 2 = 1 / 2 := by
      rw [hilbertSobolevDist_sq_eq_integral]
      have hgrad0 : ∫ x in (X : Set (EuclideanSpace ℝ (Fin 1))),
          ‖weakJacobian μ x - weakJacobian ν x‖ ^ 2 = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hjac_const ⟨WithLp.toLp 2 ![(1 : ℝ)], hu1⟩,
          hjac_const ⟨0, hu0⟩] with x hx1 hx0'
        simp [μ, ν, hx1, hx0']
      have hval : ∫ x in (X : Set (EuclideanSpace ℝ (Fin 1))),
          ‖policyExtendZero μ x - policyExtendZero ν x‖ ^ 2 = 1 / 2 := by
        have hcon : Set.EqOn (fun x ↦ ‖policyExtendZero μ x - policyExtendZero ν x‖ ^ 2)
            (fun _ ↦ (1 : ℝ)) (X : Set (EuclideanSpace ℝ (Fin 1))) := fun x hx ↦ by
          dsimp only
          rw [policyExtendZero_of_mem μ hx, policyExtendZero_of_mem ν hx]
          simp only [μ, ν, constPolicy_apply]
          rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          simp
        rw [setIntegral_congr_fun X.isCompact.isClosed.measurableSet hcon,
          setIntegral_const, smul_eq_mul, mul_one]
        exact volume_real_intervalHalf_eq_half
      rw [hval, hgrad0, add_zero]
    have hnonneg : 0 ≤ hilbertSobolevDist μ ν := hilbertSobolevDist_nonneg _ _
    calc hilbertSobolevDist μ ν = √(hilbertSobolevDist μ ν ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ = √(1 / 2 : ℝ) := by rw [hsq]
  have hx12 : (WithLp.toLp 2 ![(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1)) ∈
      (X : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, mem_intervalDomain]; norm_num
  have hΦ_dist : dist (transitionPhi f hf p μ ω) (transitionPhi f hf p ν ω) = 1 / 2 := by
    have hp1 : transitionPhi f hf p μ ω = diracProb ⟨WithLp.toLp 2 ![(1 / 2 : ℝ)], hx12⟩ :=
      transitionPhi_dirac_const hf _ _ μ ω fun _ ↦ by
        ext i; rw [Fin.eq_zero i]; simp [f, μ, clampScalar]; norm_num
    have hp2 : transitionPhi f hf p ν ω = diracProb ⟨0, hx0⟩ :=
      transitionPhi_dirac_const hf _ _ ν ω fun _ ↦ by
        ext i; rw [Fin.eq_zero i]; simp [f, ν, clampScalar]
    rw [hp1, hp2, dist_diracProb, Subtype.dist_eq, dist_eq_norm, sub_zero,
      EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp
  refine ⟨X, U, W, f, hf, p, ω, μ, ν, hdL, hdiam, hdiam, ?_⟩
  rw [hΦ_dist, hdiam, hdL]
  have hsqrt : √(1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

/-- Discontinuity counterexample in 2D (`X = [0, 1]^2, U = [0, 1], W = [0, 1]`): there exists a
`d_L`-compact subset `𝒰` of `LipPolicy X U` (built from `logSpikePolicy`) on which `transitionPhi`
is not continuous (nor Lipschitz) with respect to `hilbertSobolevDist`. -/
theorem exists_compact_transitionPhi_not_continuous_hilbertSobolev :
    ∃ (X : EuclideanDomain 2) (U : EuclideanDomain 1) (W : EuclideanDomain 1)
      (f : ↥X → ↥U → ↥W → ↥X)
      (hf : LipschitzWith 1 (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦
        f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
      (𝒰 : Set (LipPolicy X U)) (_ : IsCompact 𝒰)
      (p : ProbSpace ↥X) (ω : ProbSpace ↥W) (μs : ℕ → LipPolicy X U) (μ₀ : LipPolicy X U),
      (∀ n, μs n ∈ 𝒰) ∧ μ₀ ∈ 𝒰 ∧
      Tendsto (fun n ↦ hilbertSobolevDist (μs n) μ₀) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ transitionPhi f hf p (μs n) ω) atTop (𝓝 (transitionPhi f hf p μ₀ ω)) := by
  let X := unitBoxDomain 2
  let U := unitBoxDomain 1
  let W := unitBoxDomain 1
  have hmem : ∀ u : ↥U, (WithLp.toLp 2 ![u.1 0, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      (X : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro u
    rw [SetLike.mem_coe, mem_unitBoxDomain]
    intro i; fin_cases i
    · exact (mem_unitBoxDomain u.1).1 u.2 0
    · exact ⟨le_rfl, zero_le_one⟩
  let f : ↥X → ↥U → ↥W → ↥X := fun _ u _ ↦ ⟨WithLp.toLp 2 ![u.1 0, 0], hmem u⟩
  have hf : LipschitzWith 1
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦
        f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_withLp_one_triple a b]
    have hu : dist (f a.ofLp.1 a.ofLp.2.ofLp.1 a.ofLp.2.ofLp.2)
        (f b.ofLp.1 b.ofLp.2.ofLp.1 b.ofLp.2.ofLp.2) ≤ dist a.ofLp.2.ofLp.1 b.ofLp.2.ofLp.1 := by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
        EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [f, Real.norm_eq_abs, sq_abs]
    linarith [dist_nonneg (x := a.ofLp.1) (y := b.ofLp.1),
      dist_nonneg (x := a.ofLp.2.ofLp.2) (y := b.ofLp.2.ofLp.2)]
  have hcenter : center2D ∈ (X : Set (EuclideanSpace ℝ (Fin 2))) := center2D_mem_unitBox
  have hw0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (W : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, mem_unitBoxDomain]; intro _; norm_num
  let p : ProbSpace ↥X := diracProb ⟨center2D, hcenter⟩
  let ω : ProbSpace ↥W := diracProb ⟨0, hw0⟩
  have hzero_val : (WithLp.toLp 2 ![((zeroPolicy2D ⟨center2D, hcenter⟩).1 0), 0] :
      EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    fin_cases i
    · exact tendsto_logSpikePolicy_center_ne_zero.2.1
    · simp
  have hPhi_eq : ∀ μ : LipPolicy X U,
      transitionPhi f hf p μ ω =
        diracProb ⟨WithLp.toLp 2 ![(μ ⟨center2D, hcenter⟩).1 0, 0], hmem (μ ⟨center2D, hcenter⟩)⟩ :=
    fun μ ↦ transitionPhi_dirac_const hf _ _ μ ω fun _ ↦ rfl
  refine ⟨X, U, W, f, hf, insert zeroPolicy2D (Set.range logSpikePolicy),
    isCompact_logSpikePolicySet, p, ω, logSpikePolicy, zeroPolicy2D,
    fun n ↦ Set.mem_insert_of_mem _ ⟨n, rfl⟩, Set.mem_insert _ _,
    tendsto_hilbertSobolevDist_logSpikePolicy, ?_⟩
  intro htend
  have hdist_tend := (tendsto_iff_dist_tendsto_zero.1 htend)
  have heval := tendsto_logSpikePolicy_center_ne_zero
  have hzero_sub : (⟨WithLp.toLp 2 ![((zeroPolicy2D ⟨center2D, hcenter⟩).1 0), 0],
      hmem (zeroPolicy2D ⟨center2D, hcenter⟩)⟩ : ↥X).1 = 0 := hzero_val
  have hdist_eq : ∀ n : ℕ,
      dist (transitionPhi f hf p (logSpikePolicy n) ω)
        (transitionPhi f hf p zeroPolicy2D ω) =
      |(logSpikePolicy n ⟨center2D, hcenter⟩).1 0| := fun n ↦ by
    rw [hPhi_eq (logSpikePolicy n), hPhi_eq zeroPolicy2D, dist_diracProb, Subtype.dist_eq,
      dist_eq_norm, hzero_sub, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    rw [Real.sqrt_sq_eq_abs]
  simp_rw [hdist_eq] at hdist_tend
  have hlim_zero : Tendsto (fun n ↦ (logSpikePolicy n ⟨center2D, hcenter⟩).1 0) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hdist_tend
  exact one_ne_zero (tendsto_nhds_unique heval.1 hlim_zero)

/-- Probability-scale total variation distance $d_{\mathrm{TV}}(p, q) =
\sup_{A \in \mathcal{B}(X)} |p(A) - q(A)|$ on `ProbSpace ↥X`. -/
@[expose] def tvMetric {nx : ℕ} {X : EuclideanDomain nx} (p q : ProbSpace ↥X) : ℝ :=
  MeasureTheory.tvDist ((p : ProbabilityMeasure ↥X) : Measure ↥X)
    ((q : ProbabilityMeasure ↥X) : Measure ↥X) / 2

/-- Definitional formula for `tvMetric`. -/
theorem tvMetric_def {nx : ℕ} {X : EuclideanDomain nx} (p q : ProbSpace ↥X) :
    tvMetric p q =
      MeasureTheory.tvDist ((p : ProbabilityMeasure ↥X) : Measure ↥X)
        ((q : ProbabilityMeasure ↥X) : Measure ↥X) / 2 := rfl

/-- Exact eventwise-supremum formula
$d_{\mathrm{TV}}(p, q) = \sup_{A \in \mathcal{B}(X)} |p(A) - q(A)|$. -/
theorem tvMetric_eq_iSup_abs {nx : ℕ} {X : EuclideanDomain nx} (p q : ProbSpace ↥X) :
    tvMetric p q = ⨆ (A : Set ↥X) (_ : MeasurableSet A),
      |((p : ProbabilityMeasure ↥X) : Measure ↥X).real A -
        ((q : ProbabilityMeasure ↥X) : Measure ↥X).real A| :=
  tvDist_div_two_eq_iSup_abs (by simp)

/-- Total variation distance between distinct Dirac measures equals `if x = y then 0 else 1`. -/
@[simp]
theorem tvMetric_diracProb {nx : ℕ} {X : EuclideanDomain nx} (x y : ↥X) :
    tvMetric (diracProb x) (diracProb y) = if x = y then 0 else 1 := by
  by_cases hxy : x = y
  · subst hxy
    simp [tvMetric_def]
  · rw [ite_eq_right_iff.2 fun h ↦ (hxy h).elim, tvMetric_eq_iSup_abs]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun A ↦ ?_
      by_cases hA : MeasurableSet A
      · have : Nonempty (MeasurableSet A) := ⟨hA⟩
        refine ciSup_le fun _ ↦ ?_
        rw [measureReal_def, measureReal_def, toMeasure_diracProb, toMeasure_diracProb,
          Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
        by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;> simp [hxA, hyA]
      · simp [hA]
    · have hbdd : BddAbove (Set.range fun A : Set ↥X ↦ ⨆ (_ : MeasurableSet A),
          |((diracProb x : ProbabilityMeasure ↥X) : Measure ↥X).real A -
            ((diracProb y : ProbabilityMeasure ↥X) : Measure ↥X).real A|) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨A, rfl⟩
        by_cases hA : MeasurableSet A
        · have : Nonempty (MeasurableSet A) := ⟨hA⟩
          refine ciSup_le fun _ ↦ ?_
          rw [measureReal_def, measureReal_def, toMeasure_diracProb, toMeasure_diracProb,
            Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
          by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;> simp [hxA, hyA]
        · simp [hA]
      have hx : MeasurableSet ({x} : Set ↥X) := measurableSet_singleton x
      have hval : |((diracProb x : ProbabilityMeasure ↥X) : Measure ↥X).real {x} -
          ((diracProb y : ProbabilityMeasure ↥X) : Measure ↥X).real {x}| = 1 := by
        rw [measureReal_def, measureReal_def, toMeasure_diracProb, toMeasure_diracProb,
          Measure.dirac_apply' _ hx, Measure.dirac_apply' _ hx]
        simp [Ne.symm hxy]
      exact hval ▸ (by simpa [hx] using le_ciSup hbdd {x})

/-- Scalar discontinuity example: for $X = U = [-1, 1], W = \{0\}, f(x, u, w) = u$ and constant
policies $\mu_\kappa(x) = \kappa$, `tvMetric (Φ(p, μ_κ, ω)) (Φ(p, μ_{κ'}, ω))` equals
`if κ = κ' then 0 else 1`, so $\Phi$ is neither Lipschitz nor continuous with respect to
total variation distance. -/
theorem not_continuous_transitionPhi_tvMetric :
    ∃ (X : EuclideanDomain 1) (U : EuclideanDomain 1) (W : EuclideanDomain 1)
      (f : ↥X → ↥U → ↥W → ↥X)
      (hf : LipschitzWith 1 (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦
        f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
      (p : ProbSpace ↥X) (ω : ProbSpace ↥W)
      (μ : Set.Icc (-1 : ℝ) 1 → LipPolicy X U),
      (∀ κ κ' : Set.Icc (-1 : ℝ) 1,
        tvMetric (transitionPhi f hf p (μ κ) ω) (transitionPhi f hf p (μ κ') ω) =
          if κ = κ' then 0 else 1) ∧
      (∀ (L : ℝ), ∃ κ κ' : Set.Icc (-1 : ℝ) 1,
        L * hilbertSobolevDist (μ κ) (μ κ') <
          tvMetric (transitionPhi f hf p (μ κ) ω) (transitionPhi f hf p (μ κ') ω)) := by
  let X := intervalDomain (-1) 1 (by norm_num)
  let U := intervalDomain (-1) 1 (by norm_num)
  let Wpt : EuclideanDomain 1 :=
    { carrier := {0}, isCompact' := isCompact_singleton, nonempty' := ⟨0, rfl⟩ }
  let f : ↥X → ↥U → ↥Wpt → ↥X := fun _ u _ ↦ u
  have hf : LipschitzWith 1
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥Wpt)) ↦
        f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_withLp_one_triple a b]
    change dist a.ofLp.2.ofLp.1 b.ofLp.2.ofLp.1 ≤ _
    linarith [dist_nonneg (x := a.ofLp.1) (y := b.ofLp.1),
      dist_nonneg (x := a.ofLp.2.ofLp.2) (y := b.ofLp.2.ofLp.2)]
  have hx0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (X : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [SetLike.mem_coe, mem_intervalDomain]; norm_num
  let p : ProbSpace ↥X := diracProb ⟨0, hx0⟩
  let ω : ProbSpace ↥Wpt := diracProb ⟨0, rfl⟩
  let ptU : Set.Icc (-1 : ℝ) 1 → ↥U := fun κ ↦ ⟨WithLp.toLp 2 ![κ.1],
    (mem_intervalDomain (WithLp.toLp 2 ![κ.1])).2 (by simp [κ.2])⟩
  let μ : Set.Icc (-1 : ℝ) 1 → LipPolicy X U := fun κ ↦ constPolicy X (ptU κ)
  have hPhi : ∀ κ : Set.Icc (-1 : ℝ) 1, transitionPhi f hf p (μ κ) ω = diracProb (ptU κ) :=
    fun κ ↦ transitionPhi_dirac_const hf _ _ (μ κ) ω fun _ ↦ rfl
  have hptU_inj : Function.Injective ptU := fun κ₁ κ₂ h ↦ by
    apply Subtype.ext
    have h0 := congrArg (fun u : ↥U ↦ u.1 0) h
    simpa [ptU] using h0
  refine ⟨X, U, Wpt, f, hf, p, ω, μ, fun κ κ' ↦ ?_, fun L ↦ ?_⟩
  · rw [hPhi κ, hPhi κ', tvMetric_diracProb]
    simp [hptU_inj.eq_iff]
  · have hjac_const : ∀ u₀ : ↥U,
        weakJacobian (constPolicy X u₀) =ᵐ[volume.restrict (X : Set (EuclideanSpace ℝ (Fin 1)))]
          0 := fun u₀ ↦ by
      have heq : Set.EqOn (fun _ : EuclideanSpace ℝ (Fin 1) ↦ u₀.1)
          (policyExtendZero (constPolicy X u₀)) (X : Set (EuclideanSpace ℝ (Fin 1))) :=
        fun x hx ↦ by rw [policyExtendZero_of_mem _ hx, constPolicy_apply]
      have hd : ∀ᵐ x ∂(volume.restrict (X : Set (EuclideanSpace ℝ (Fin 1)))),
          DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ u₀.1) x :=
        Eventually.of_forall fun x ↦ (hasFDerivAt_const u₀.1 x).differentiableAt
      filter_upwards [weakJacobian_ae_eq_of_eqOn (constPolicy X u₀) heq hd] with x hx
      rw [hx, show (fun _ : EuclideanSpace ℝ (Fin 1) ↦ u₀.1) = Function.const _ u₀.1 from rfl,
        fderiv_const]
      simp
    have hvol_eq : volume.real (X : Set (EuclideanSpace ℝ (Fin 1))) = 2 := by
      let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      have hmp : MeasurePreserving e1 volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
          (volume_preserving_funUnique (Fin 1) ℝ)
      have heq : (X : Set (EuclideanSpace ℝ (Fin 1))) = e1 ⁻¹' Set.Icc (-1 : ℝ) 1 := by
        ext x; rw [SetLike.mem_coe, mem_intervalDomain]; rfl
      rw [heq, measureReal_def, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc, sub_neg_eq_add, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hdL_const : ∀ κ : Set.Icc (-1 : ℝ) 1,
        hilbertSobolevDist (μ κ) (μ ⟨0, by norm_num⟩) = √2 * |κ.1| := fun κ ↦ by
      have hsq : hilbertSobolevDist (μ κ) (μ ⟨0, by norm_num⟩) ^ 2 = 2 * |κ.1| ^ 2 := by
        rw [hilbertSobolevDist_sq_eq_integral]
        have hgrad0 : ∫ x in (X : Set (EuclideanSpace ℝ (Fin 1))),
            ‖weakJacobian (μ κ) x -
              weakJacobian (μ ⟨0, by norm_num⟩) x‖ ^ 2 = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hjac_const (ptU κ), hjac_const (ptU ⟨0, by norm_num⟩)] with x hx1 hx0'
          simp [μ, hx1, hx0']
        have hval : ∫ x in (X : Set (EuclideanSpace ℝ (Fin 1))),
            ‖policyExtendZero (μ κ) x - policyExtendZero (μ ⟨0, by norm_num⟩) x‖ ^ 2 =
            2 * |κ.1| ^ 2 := by
          have hcon : Set.EqOn
              (fun x ↦ ‖policyExtendZero (μ κ) x -
                policyExtendZero (μ ⟨0, by norm_num⟩) x‖ ^ 2)
              (fun _ ↦ |κ.1| ^ 2) (X : Set (EuclideanSpace ℝ (Fin 1))) := fun x hx ↦ by
            dsimp only
            rw [policyExtendZero_of_mem (μ κ) hx, policyExtendZero_of_mem (μ ⟨0, by norm_num⟩) hx]
            simp only [μ, constPolicy_apply]
            have h0 : (ptU ⟨0, by norm_num⟩).1 = 0 := by
              ext i; rw [Fin.eq_zero i]; simp [ptU]
            rw [h0, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
            simp [ptU, Real.norm_eq_abs]
          rw [setIntegral_congr_fun X.isCompact.isClosed.measurableSet hcon,
            setIntegral_const, smul_eq_mul, hvol_eq]
        rw [hval, hgrad0, add_zero]
      have hnn : 0 ≤ hilbertSobolevDist (μ κ) (μ ⟨0, by norm_num⟩) :=
        hilbertSobolevDist_nonneg _ _
      calc hilbertSobolevDist (μ κ) (μ ⟨0, by norm_num⟩)
          = √(hilbertSobolevDist (μ κ) (μ ⟨0, by norm_num⟩) ^ 2) :=
            (Real.sqrt_sq hnn).symm
        _ = √(2 * |κ.1| ^ 2) := by rw [hsq]
        _ = √2 * |κ.1| := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg _)]
    let δ : ℝ := min (1 / 2) (1 / (2 * (|L| * √2 + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let κ₁ : Set.Icc (-1 : ℝ) 1 := ⟨δ, by linarith, hδ_le⟩
    let κ₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
    have hne : κ₁ ≠ κ₀ := fun h ↦ hδ_pos.ne' (congrArg Subtype.val h)
    refine ⟨κ₁, κ₀, ?_⟩
    have htv1 : tvMetric (transitionPhi f hf p (μ κ₁) ω)
        (transitionPhi f hf p (μ κ₀) ω) = 1 := by
      rw [hPhi κ₁, hPhi κ₀, tvMetric_diracProb,
        ite_eq_right_iff.2 fun h ↦ False.elim (hne (hptU_inj h))]
    rw [htv1, hdL_const κ₁]
    have hκ1 : |κ₁.1| = δ := abs_of_pos hδ_pos
    rw [hκ1]
    have hmul : L * (√2 * δ) ≤ |L| * √2 * δ := by
      have hLle : L ≤ |L| := le_abs_self L
      have hpos : 0 ≤ √2 * δ := by positivity
      calc L * (√2 * δ) ≤ |L| * (√2 * δ) := mul_le_mul_of_nonneg_right hLle hpos
        _ = |L| * √2 * δ := by ring
    have hbound : |L| * √2 * δ ≤ (|L| * √2) * (1 / (2 * (|L| * √2 + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have hlt : (|L| * √2) * (1 / (2 * (|L| * √2 + 1))) < 1 := by
      have hnn : 0 ≤ |L| * √2 := by positivity
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    exact (hmul.trans hbound).trans_lt hlt

end TransitionLipschitzAndCounterexamples

end Papers.arxiv_2206_09085

end
