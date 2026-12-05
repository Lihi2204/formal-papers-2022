module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tu Anh-Nguyen, César A. Uribe, "On
   Distributed Exact Sparse Linear Regression over Networks", arXiv:2204.00529 (v1),
   https://arxiv.org/abs/2204.00529. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00529.ProblemFormulation
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Dual Properties, Distributed Subgradient Ascent, and Consensus Convergence

Formalizes the concavity, continuity, supergradient characterization, and Danskin Fréchet
differentiability of the Lagrangian dual function $\phi(y)$, the distributed dual-ascent
algorithm (Algorithm 1), global convergence of diminishing-step-size subgradient ascent on
finite-dimensional inner product spaces, and primal consensus convergence from Section 2 and
Section 4 of Tu Anh-Nguyen and César A. Uribe, *On Distributed Exact Sparse Linear Regression over
Networks* (`arXiv:2204.00529v1`).

## Main declarations

* `Papers.arxiv_2204_00529.dualFunc_concaveOn`, `Papers.arxiv_2204_00529.dualFunc_continuous`:
  global concavity and continuity of the Lagrangian dual function $\phi(y)$.
* `Papers.arxiv_2204_00529.hasSupergradient_dualFunc`: supergradient characterization
  $[L\hat{v}^1; \dots; L\hat{v}^p] \in \partial(-\phi)(y)$ at any inner Lagrangian minimizer.
* `Papers.arxiv_2204_00529.dualGradCLM`,
  `Papers.arxiv_2204_00529.hasFDerivAt_dualFunc_of_unique_minimizer`: Danskin Fréchet
  differentiability of $\phi$ when the inner Lagrangian minimizer is unique.
* `Papers.arxiv_2204_00529.dualFromLocal`, `Papers.arxiv_2204_00529.localFromDual`,
  `Papers.arxiv_2204_00529.agentDualTerm`, `Papers.arxiv_2204_00529.agentLocalObj`,
  `Papers.arxiv_2204_00529.agentLaplacianStep`, `Papers.arxiv_2204_00529.IsDeslrTraj`:
  decentralized multiplier rearrangement, agent-level Lagrangian decomposition, and distributed
  exact sparse linear regression trajectory predicate.
* `Papers.arxiv_2204_00529.subgradient_ascent_tendsto_argmax`: convergence of non-summable
  square-summable subgradient ascent iterates to a global maximizer of a concave function on a
  finite-dimensional real inner product space.
* `Papers.arxiv_2204_00529.eventually_sparsity_eq_of_isDeslrTraj`,
  `Papers.arxiv_2204_00529.tendsto_primal_of_isDeslrTraj`,
  `Papers.arxiv_2204_00529.eventually_avgEdgeDiff_le_of_isDeslrTraj`,
  `Papers.arxiv_2204_00529.cauchySeq_agent_of_isDeslrTraj`: eventual support identification,
  primal convergence $w^t \to \hat{w}$, network edge consensus error convergence, and agent-wise
  Cauchy convergence.

## Source correspondence

* `root.tex`, Proposition `\ref{prop_grad}` (lines 245–260):
  `dualFunc_concaveOn`, `dualFunc_continuous`, `hasSupergradient_dualFunc`, `dualGradCLM`,
  `hasFDerivAt_dualFunc_of_unique_minimizer`.
* `root.tex`, Algorithm `\ref{algo: deslr}` (lines 265–289):
  `dualFromLocal`, `localFromDual`, `agentDualTerm`, `agentLocalObj`, `agentLaplacianStep`,
  `IsDeslrTraj`, `exists_isDeslrTraj`, `isDeslrTraj_dual_step`.
* `root.tex`, Theorem `\ref{thm: main}` (lines 299–351) and
  Remark 1 (lines 558–563): `subgradient_ascent_tendsto_argmax`,
  `eventually_sparsity_eq_of_isDeslrTraj`, `tendsto_primal_of_isDeslrTraj`,
  `eventually_avgEdgeDiff_le_of_isDeslrTraj`, `cauchySeq_agent_of_isDeslrTraj`.

## Formalization Notes

* Proposition `\ref{prop_grad}` (`root.tex:245-260`) states that $\phi(y)$ is differentiable with
  gradient $[L\hat{v}^1; \dots; L\hat{v}^p]$. Because the inner minimization over $(S^p_k)^N$ can
  have multiple optimal solutions, $\phi$ is in general nonsmooth with
  $[L\hat{v}^1; \dots; L\hat{v}^p]$ as a supergradient (`hasSupergradient_dualFunc`) and is
  Fréchet differentiable when the minimizer is unique
  (`hasFDerivAt_dualFunc_of_unique_minimizer`).
* Theorem `\ref{thm: main}` (`root.tex:299-351`) omits the zero-duality-gap hypothesis
  $\max_y \phi(y) = z_{\mathrm{QIP}}$, requires uniqueness of the Lagrangian minimizer at dual
  optima when $\phi$ is nonsmooth (`root.tex:340`), and divides by $\|E(\mathcal{G})\|$ in
  `\eqref{eq: error}` (`root.tex:312`), which requires $E(\mathcal{G}) \neq \emptyset$.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix SimpleGraph Topology

namespace Papers.arxiv_2204_00529

/-! ### Euclidean Embedding of Dual Multipliers -/

section DualEmbedding

/-- Embed dual multipliers `Fin p → Fin N → ℝ` into `EuclideanSpace ℝ (Fin p × Fin N)` equipped
with the Frobenius inner product. -/
def dualToEuclid {N p : ℕ} (y : Fin p → Fin N → ℝ) : EuclideanSpace ℝ (Fin p × Fin N) :=
  WithLp.toLp 2 (fun q : Fin p × Fin N ↦ y q.1 q.2)

lemma dualToEuclid_def {N p : ℕ} (y : Fin p → Fin N → ℝ) :
    dualToEuclid y = WithLp.toLp 2 (fun q : Fin p × Fin N ↦ y q.1 q.2) :=
  rfl

/-- Extract `Fin p → Fin N → ℝ` coordinates from `EuclideanSpace ℝ (Fin p × Fin N)`. -/
def euclidToDual {N p : ℕ} (z : EuclideanSpace ℝ (Fin p × Fin N)) : Fin p → Fin N → ℝ :=
  fun j i ↦ z.ofLp (j, i)

lemma euclidToDual_def {N p : ℕ} (z : EuclideanSpace ℝ (Fin p × Fin N)) :
    euclidToDual z = fun j i ↦ z.ofLp (j, i) :=
  rfl

@[simp]
lemma euclidToDual_dualToEuclid {N p : ℕ} (y : Fin p → Fin N → ℝ) :
    euclidToDual (dualToEuclid y) = y :=
  rfl

@[simp]
lemma dualToEuclid_euclidToDual {N p : ℕ} (z : EuclideanSpace ℝ (Fin p × Fin N)) :
    dualToEuclid (euclidToDual z) = z :=
  rfl

/-- Linear equivalence between `Fin p → Fin N → ℝ` and `EuclideanSpace ℝ (Fin p × Fin N)`. -/
def dualEuclidLinearEquiv (N p : ℕ) :
    (Fin p → Fin N → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p × Fin N) where
  toFun := dualToEuclid
  invFun := euclidToDual
  left_inv := euclidToDual_dualToEuclid
  right_inv := dualToEuclid_euclidToDual
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma inner_dualToEuclid {N p : ℕ} (y₁ y₂ : Fin p → Fin N → ℝ) :
    inner ℝ (dualToEuclid y₁) (dualToEuclid y₂) = ∑ j : Fin p, dotProduct (y₁ j) (y₂ j) := by
  simp only [PiLp.inner_apply, dualToEuclid_def, RCLike.inner_apply,
    conj_trivial, Fintype.sum_prod_type, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma continuous_dualToEuclid (N p : ℕ) :
    Continuous (dualToEuclid : (Fin p → Fin N → ℝ) → EuclideanSpace ℝ (Fin p × Fin N)) :=
  (dualEuclidLinearEquiv N p).toContinuousLinearEquiv.continuous

private lemma continuous_euclidToDual (N p : ℕ) :
    Continuous (euclidToDual : EuclideanSpace ℝ (Fin p × Fin N) → Fin p → Fin N → ℝ) :=
  (dualEuclidLinearEquiv N p).symm.toContinuousLinearEquiv.continuous

end DualEmbedding

/-! ### Concavity, Continuity, Supergradients, and Danskin Differentiability of $\phi$ -/

section DualProperties

private lemma lagrangian_sub_lagrangian {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ)
    (w : Fin N → Fin p → ℝ) (y' y : Fin p → Fin N → ℝ) :
    lagrangian G X Y γ w y' - lagrangian G X Y γ w y =
      ∑ j : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w j) (y' j - y j) := by
  rw [lagrangian_def, lagrangian_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_dotProduct, dotProduct_comm]

private lemma lagrangian_smul_add {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ)
    (w : Fin N → Fin p → ℝ) (y₁ y₂ : Fin p → Fin N → ℝ) {a b : ℝ} (hab : a + b = 1) :
    lagrangian G X Y γ w (a • y₁ + b • y₂) =
      a * lagrangian G X Y γ w y₁ + b * lagrangian G X Y γ w y₂ := by
  rw [lagrangian_def, lagrangian_def, lagrangian_def]
  have hq : qipObj X Y γ w = a * qipObj X Y γ w + b * qipObj X Y γ w := by
    calc
      qipObj X Y γ w = (a + b) * qipObj X Y γ w := by rw [hab, one_mul]
      _ = a * qipObj X Y γ w + b * qipObj X Y γ w := by ring
  have hsum : ∑ j : Fin p, dotProduct ((a • y₁ + b • y₂) j) (G.lapMatrix ℝ *ᵥ featureVec w j) =
      a * ∑ j : Fin p, dotProduct (y₁ j) (G.lapMatrix ℝ *ᵥ featureVec w j) +
        b * ∑ j : Fin p, dotProduct (y₂ j) (G.lapMatrix ℝ *ᵥ featureVec w j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_dotProduct, smul_dotProduct]
  linarith

/-- Global concavity of the Lagrangian dual function $\phi(y)$ as a pointwise infimum of affine
functions of $y$. -/
theorem dualFunc_concaveOn {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    ConcaveOn ℝ Set.univ (dualFunc G X Y γ M k) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨w, s, hmem, hmin⟩ := exists_minimizer_dualFunc G X Y γ hM k (a • y₁ + b • y₂)
  have h1 := dualFunc_le_lagrangian G X Y γ M k hmem y₁
  have h2 := dualFunc_le_lagrangian G X Y γ M k hmem y₂
  have hlin := lagrangian_smul_add G X Y γ w y₁ y₂ hab
  simp only [smul_eq_mul]
  nlinarith

/-- Global continuity of the finite-valued concave Lagrangian dual function $\phi(y)$ on the
finite-dimensional space $\mathbb{R}^{p \times N}$. -/
theorem dualFunc_continuous {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    Continuous (dualFunc G X Y γ M k) :=
  continuousOn_univ.1 ((dualFunc_concaveOn G X Y γ hM k).continuousOn isOpen_univ)

/-- Supergradient property of the Lagrangian dual function $\phi$: for any dual multiplier $y$ and
any minimizer $(\hat{w}, \hat{s})$ of $f(\cdot, y)$ over the big-M sparsity domain, the tuple
$(L\hat{v}^1, \dots, L\hat{v}^p)$ is a supergradient of $\phi$ at $y$. -/
theorem hasSupergradient_dualFunc {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ M : ℝ) (k : ℕ)
    {y : Fin p → Fin N → ℝ} {w_hat s_hat : Fin N → Fin p → ℝ}
    (hmem : (w_hat, s_hat) ∈ dualSubproblemSet M k)
    (hmin : lagrangian G X Y γ w_hat y = dualFunc G X Y γ M k y)
    (y' : Fin p → Fin N → ℝ) :
    dualFunc G X Y γ M k y' ≤
      dualFunc G X Y γ M k y +
        ∑ j : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w_hat j) (y' j - y j) := by
  have hle := dualFunc_le_lagrangian G X Y γ M k hmem y'
  have hdiff := lagrangian_sub_lagrangian G X Y γ w_hat y' y
  linarith

/-- Linear functional $dy \mapsto \sum_{j=1}^p \langle L\hat{v}^j, dy^j \rangle$ representing the
Danskin derivative of $\phi$ at a primal minimizer $\hat{w}$. -/
def dualGradCLM {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w_hat : Fin N → Fin p → ℝ) : (Fin p → Fin N → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dy ↦ ∑ j : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w_hat j) (dy j)
      map_add' := fun dy₁ dy₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.add_apply, dotProduct_add]
      map_smul' := fun c dy ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct_smul] }

@[simp]
lemma dualGradCLM_apply {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w_hat : Fin N → Fin p → ℝ) (dy : Fin p → Fin N → ℝ) :
    dualGradCLM G w_hat dy =
      ∑ j : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w_hat j) (dy j) :=
  rfl

private lemma dualGradCLM_sub {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w₁ w₂ : Fin N → Fin p → ℝ) (dy : Fin p → Fin N → ℝ) :
    dualGradCLM G (w₁ - w₂) dy = dualGradCLM G w₁ dy - dualGradCLM G w₂ dy := by
  simp only [dualGradCLM_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hv : featureVec (w₁ - w₂) j = featureVec w₁ j - featureVec w₂ j := rfl
  rw [hv, Matrix.mulVec_sub, sub_dotProduct]

private lemma continuous_dualGradCLM {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Continuous (dualGradCLM G : (Fin N → Fin p → ℝ) → (Fin p → Fin N → ℝ) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := dualGradCLM G
      map_add' := fun w₁ w₂ ↦ by
        ext dy
        simp only [add_apply, dualGradCLM_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hv : featureVec (w₁ + w₂) j = featureVec w₁ j + featureVec w₂ j := rfl
        rw [hv, Matrix.mulVec_add, add_dotProduct]
      map_smul' := fun c w ↦ by
        ext dy
        change dualGradCLM G (c • w) dy = c * dualGradCLM G w dy
        simp only [dualGradCLM_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hv : featureVec (c • w) j = c • featureVec w j := rfl
        rw [hv, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul] } |>.continuous

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_lagrangian {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ)
    {α : Type*} {l : Filter α}
    {w_seq : α → Fin N → Fin p → ℝ} {w_lim : Fin N → Fin p → ℝ}
    {y_seq : α → Fin p → Fin N → ℝ} {y_lim : Fin p → Fin N → ℝ}
    (hw : Tendsto w_seq l (nhds w_lim)) (hy : Tendsto y_seq l (nhds y_lim)) :
    Tendsto (fun a ↦ lagrangian G X Y γ (w_seq a) (y_seq a)) l
      (nhds (lagrangian G X Y γ w_lim y_lim)) := by
  simp_rw [lagrangian_def]
  refine (((continuous_qipObj X Y γ).tendsto w_lim).comp hw).add ?_
  refine tendsto_finset_sum_real Finset.univ fun j _ ↦ ?_
  simp_rw [dotProduct, Matrix.mulVec, dotProduct, featureVec_apply]
  refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
  have hyji : Tendsto (fun a ↦ y_seq a j i) l (nhds (y_lim j i)) :=
    ((continuous_apply i).tendsto (y_lim j)).comp (((continuous_apply j).tendsto y_lim).comp hy)
  refine hyji.mul (tendsto_finset_sum_real Finset.univ fun r _ ↦ ?_)
  have hwrj : Tendsto (fun a ↦ w_seq a r j) l (nhds (w_lim r j)) :=
    ((continuous_apply j).tendsto (w_lim r)).comp (((continuous_apply r).tendsto w_lim).comp hw)
  exact tendsto_const_nhds.mul hwrj

/-- Danskin Fréchet differentiability of the Lagrangian dual function $\phi$: if
$(\hat{w}, \hat{s})$ is the unique minimizer of $f(\cdot, y)$ over the big-M sparsity domain, then
$\phi$ is Fréchet differentiable at $y$ with derivative `dualGradCLM G w_hat`. -/
theorem hasFDerivAt_dualFunc_of_unique_minimizer {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    {y : Fin p → Fin N → ℝ} {w_hat s_hat : Fin N → Fin p → ℝ}
    (hmem : (w_hat, s_hat) ∈ dualSubproblemSet M k)
    (huniq : ∀ (w s : Fin N → Fin p → ℝ), (w, s) ∈ dualSubproblemSet M k →
      lagrangian G X Y γ w y ≤ lagrangian G X Y γ w_hat y → (w, s) = (w_hat, s_hat)) :
    HasFDerivAt (dualFunc G X Y γ M k) (dualGradCLM G w_hat) y := by
  have hmin_hat : lagrangian G X Y γ w_hat y = dualFunc G X Y γ M k y := by
    obtain ⟨w₀, s₀, hmem₀, hmin₀⟩ := exists_minimizer_dualFunc G X Y γ hM k y
    have hle := hmin₀.trans_le (dualFunc_le_lagrangian G X Y γ M k hmem y)
    obtain ⟨rfl, _⟩ := huniq w₀ s₀ hmem₀ hle
    exact hmin₀
  obtain ⟨qSel, hSelMem, hSelMin⟩ :
      ∃ qSel : (Fin p → Fin N → ℝ) → (Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ),
        (∀ y', qSel y' ∈ dualSubproblemSet M k) ∧
        (∀ y', lagrangian G X Y γ (qSel y').1 y' = dualFunc G X Y γ M k y') := by
    have hex : ∀ y', ∃ q : (Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ),
        q ∈ dualSubproblemSet M k ∧ lagrangian G X Y γ q.1 y' = dualFunc G X Y γ M k y' := by
      intro y'
      obtain ⟨w₀, s₀, hmem₀, hmin₀⟩ := exists_minimizer_dualFunc G X Y γ hM k y'
      exact ⟨(w₀, s₀), hmem₀, hmin₀⟩
    exact ⟨fun y' ↦ Classical.choose (hex y'),
      fun y' ↦ (Classical.choose_spec (hex y')).1,
      fun y' ↦ (Classical.choose_spec (hex y')).2⟩
  let wSel : (Fin p → Fin N → ℝ) → Fin N → Fin p → ℝ := fun y' ↦ (qSel y').1
  have hSelTend : Tendsto qSel (𝓝 y) (𝓝 (w_hat, s_hat)) := by
    by_contra hnot
    obtain ⟨U, hU_nhds, hinf⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hnot
    have hex_seq : ∀ m : ℕ, ∃ y_m : Fin p → Fin N → ℝ,
        qSel y_m ∉ U ∧ y_m ∈ Metric.ball y (1 / ((m : ℝ) + 1)) := fun m ↦
      (hinf.and_eventually (Metric.ball_mem_nhds y (by positivity))).exists
    choose seq hseq_nmem hseq_ball using hex_seq
    have hseq : Tendsto seq atTop (𝓝 y) := by
      refine Metric.tendsto_atTop.2 fun ε hε ↦ Filter.eventually_atTop.1 ?_
      have hlow : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      filter_upwards [hlow.eventually (gt_mem_nhds hε)] with m hm
      exact lt_trans (Metric.mem_ball.1 (hseq_ball m)) hm
    obtain ⟨q_bar, hq_bar, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_dualSubproblemSet N p M k).tendsto_subseq
        (x := fun m ↦ qSel (seq m)) (fun m ↦ hSelMem (seq m))
    have hseq_sub : Tendsto (seq ∘ φ) atTop (𝓝 y) := hseq.comp hφ_mono.tendsto_atTop
    have hw_sub : Tendsto (fun m ↦ (qSel (seq (φ m))).1) atTop (𝓝 q_bar.1) :=
      (continuous_fst.tendsto q_bar).comp hφ_tend
    have hlag_lim : Tendsto
        (fun m ↦ lagrangian G X Y γ (qSel (seq (φ m))).1 (seq (φ m))) atTop
        (𝓝 (lagrangian G X Y γ q_bar.1 y)) :=
      tendsto_lagrangian G X Y γ hw_sub hseq_sub
    have hdual_lim : Tendsto
        (fun m ↦ dualFunc G X Y γ M k (seq (φ m))) atTop
        (𝓝 (dualFunc G X Y γ M k y)) :=
      ((dualFunc_continuous G X Y γ hM k).tendsto y).comp hseq_sub
    have heq_seq : (fun m ↦ lagrangian G X Y γ (qSel (seq (φ m))).1 (seq (φ m))) =
        (fun m ↦ dualFunc G X Y γ M k (seq (φ m))) :=
      funext fun m ↦ hSelMin (seq (φ m))
    rw [heq_seq] at hlag_lim
    have hq_eq_val : lagrangian G X Y γ q_bar.1 y = dualFunc G X Y γ M k y :=
      tendsto_nhds_unique hlag_lim hdual_lim
    have hq_eq : q_bar = (w_hat, s_hat) :=
      huniq q_bar.1 q_bar.2 hq_bar (hq_eq_val.trans hmin_hat.symm).le
    rw [hq_eq] at hφ_tend
    obtain ⟨m, hm⟩ := (hφ_tend.eventually hU_nhds).exists
    exact hseq_nmem (φ m) hm
  have hwSelTend : Tendsto wSel (𝓝 y) (𝓝 w_hat) :=
    continuous_fst.continuousAt.tendsto.comp hSelTend
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hclm_tend : Tendsto (fun y' ↦ ‖dualGradCLM G (wSel y' - w_hat)‖) (𝓝 y) (𝓝 0) := by
    have hsub : Tendsto (fun y' ↦ dualGradCLM G (wSel y' - w_hat)) (𝓝 y) (𝓝 0) := by
      have h0 : dualGradCLM G (0 : Fin N → Fin p → ℝ) = 0 := by
        ext dy
        have hf0 : ∀ j : Fin p, featureVec (0 : Fin N → Fin p → ℝ) j = 0 := fun j ↦ by
          ext i; simp [featureVec_apply]
        simp [dualGradCLM_apply, hf0]
      rw [← h0, ← sub_self w_hat]
      exact ((continuous_dualGradCLM G).tendsto _).comp (hwSelTend.sub tendsto_const_nhds)
    simpa only [norm_zero] using hsub.norm
  filter_upwards [hclm_tend.eventually (gt_mem_nhds hε)] with y' hy'
  have hupper : dualFunc G X Y γ M k y' - dualFunc G X Y γ M k y -
      dualGradCLM G w_hat (y' - y) ≤ 0 := by
    have hsg := hasSupergradient_dualFunc G X Y γ M k hmem hmin_hat y'
    rw [dualGradCLM_apply]
    simp only [Pi.sub_apply] at hsg ⊢
    linarith
  have hlower : -(ε * ‖y' - y‖) ≤ dualFunc G X Y γ M k y' - dualFunc G X Y γ M k y -
      dualGradCLM G w_hat (y' - y) := by
    have hsg' := hasSupergradient_dualFunc G X Y γ M k (hSelMem y') (hSelMin y') y
    have hneg_arg : ∑ j : Fin p,
        dotProduct (G.lapMatrix ℝ *ᵥ featureVec (wSel y') j) (y j - y' j) =
        -dualGradCLM G (wSel y') (y' - y) := by
      rw [dualGradCLM_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hy : y j - y' j = -((y' - y) j) := by ext m; simp [Pi.sub_apply]
      rw [hy, dotProduct_neg]
    have hop := ContinuousLinearMap.le_opNorm (dualGradCLM G (wSel y' - w_hat)) (y' - y)
    have habs := abs_le.1 hop
    rw [dualGradCLM_sub] at habs
    have hmul : ‖dualGradCLM G (wSel y' - w_hat)‖ * ‖y' - y‖ ≤ ε * ‖y' - y‖ :=
      mul_le_mul_of_nonneg_right hy'.le (norm_nonneg _)
    linarith [habs.1]
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨hlower, hupper.trans (mul_nonneg hε.le (norm_nonneg _))⟩

end DualProperties

/-! ### Distributed Exact Sparse Linear Regression Algorithm (Algorithm 1) -/

section DistributedAlgorithm

/-- Rearrange agent-indexed local multipliers $\psi \in \mathbb{R}^{N \times p}$ into the
feature-indexed dual multiplier $y \in \mathbb{R}^{p \times N}$ via $y^r_i = \psi^i_r$. -/
def dualFromLocal {N p : ℕ} (ψ : Fin N → Fin p → ℝ) : Fin p → Fin N → ℝ :=
  fun r i ↦ ψ i r

lemma dualFromLocal_def {N p : ℕ} (ψ : Fin N → Fin p → ℝ) :
    dualFromLocal ψ = fun r i ↦ ψ i r :=
  rfl

@[simp]
lemma dualFromLocal_apply {N p : ℕ} (ψ : Fin N → Fin p → ℝ) (r : Fin p) (i : Fin N) :
    dualFromLocal ψ r i = ψ i r :=
  rfl

/-- Rearrange feature-indexed dual multipliers $y \in \mathbb{R}^{p \times N}$ into the
agent-indexed local multipliers $\psi \in \mathbb{R}^{N \times p}$ via $\psi^i_r = y^r_i$. -/
def localFromDual {N p : ℕ} (y : Fin p → Fin N → ℝ) : Fin N → Fin p → ℝ :=
  fun i r ↦ y r i

lemma localFromDual_def {N p : ℕ} (y : Fin p → Fin N → ℝ) :
    localFromDual y = fun i r ↦ y r i :=
  rfl

@[simp]
lemma localFromDual_apply {N p : ℕ} (y : Fin p → Fin N → ℝ) (i : Fin N) (r : Fin p) :
    localFromDual y i r = y r i :=
  rfl

@[simp]
lemma dualFromLocal_localFromDual {N p : ℕ} (y : Fin p → Fin N → ℝ) :
    dualFromLocal (localFromDual y) = y :=
  rfl

@[simp]
lemma localFromDual_dualFromLocal {N p : ℕ} (ψ : Fin N → Fin p → ℝ) :
    localFromDual (dualFromLocal ψ) = ψ :=
  rfl

/-- Neighbor-aggregated dual multiplier
$D^i_r = L_{i,i}\psi^i_r + \sum_{m \in N(i)} L_{i,m}\psi^m_r$ computed by agent $i$ in Step 6 of
Algorithm 1. -/
def agentDualTerm {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ψ : Fin N → Fin p → ℝ) (i : Fin N) : Fin p → ℝ :=
  fun r ↦ G.lapMatrix ℝ i i * ψ i r +
    ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj i m), G.lapMatrix ℝ i m * ψ m r

lemma agentDualTerm_def {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ψ : Fin N → Fin p → ℝ) (i : Fin N) :
    agentDualTerm G ψ i = fun r ↦ G.lapMatrix ℝ i i * ψ i r +
      ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj i m), G.lapMatrix ℝ i m * ψ m r :=
  rfl

private lemma lapMatrix_sum_eq_diag_add_neighbors {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i : Fin N) (u : Fin N → ℝ) :
    (G.lapMatrix ℝ *ᵥ u) i =
      G.lapMatrix ℝ i i * u i +
        ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj i m), G.lapMatrix ℝ i m * u m := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  rw [Finset.sum_filter]
  calc
    ∑ m ∈ Finset.univ.erase i, G.lapMatrix ℝ i m * u m
      = ∑ m ∈ Finset.univ.erase i, if G.Adj i m then G.lapMatrix ℝ i m * u m else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : m ≠ i := (Finset.mem_erase.1 hm).1
        by_cases hadj : G.Adj i m
        · simp [hadj]
        · have hzero : G.lapMatrix ℝ i m = 0 := by
            simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
              hne.symm, hadj]
          simp [hadj, hzero]
    _ = ∑ m : Fin N, if G.Adj i m then G.lapMatrix ℝ i m * u m else 0 := by
        refine Finset.sum_subset (Finset.subset_univ (Finset.univ.erase i)) fun m _ hm ↦ ?_
        have hmi : m = i := by simpa using hm
        subst hmi
        simp

/-- Identity $D^i_r = (L y^r)_i$ linking the neighbor sum in Step 6 of Algorithm 1 to the graph
Laplacian action on the dual multiplier vector $y^r$. -/
theorem agentDualTerm_eq_lapMatrix_mulVec {N p : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ψ : Fin N → Fin p → ℝ) (i : Fin N) (r : Fin p) :
    agentDualTerm G ψ i r = (G.lapMatrix ℝ *ᵥ dualFromLocal ψ r) i :=
  (lapMatrix_sum_eq_diag_add_neighbors G i (dualFromLocal ψ r)).symm

/-- Local objective minimized by agent $i$ in Step 7 of Algorithm 1:
$\frac{1}{2}\|Y^i - X^i w^i\|_2^2 + \frac{1}{\gamma N}\|w^i\|_2^2 + \langle D^i, w^i \rangle$. -/
def agentLocalObj {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ)
    (D : Fin N → Fin p → ℝ) (i : Fin N) (wi : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ wi) r) ^ 2 +
    (1 / (γ * (N : ℝ))) * ∑ r : Fin p, wi r ^ 2 +
    dotProduct (D i) wi

lemma agentLocalObj_def {N p : ℕ} {n : Fin N → ℕ}
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ)
    (D : Fin N → Fin p → ℝ) (i : Fin N) (wi : Fin p → ℝ) :
    agentLocalObj X Y γ D i wi =
      (1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ wi) r) ^ 2 +
        (1 / (γ * (N : ℝ))) * ∑ r : Fin p, wi r ^ 2 +
        dotProduct (D i) wi :=
  rfl

/-- Exact agent-wise decomposition of the global Lagrangian $f(w, y)$ over an undirected graph:
$f(w, y) = \sum_{i=1}^N \left(\frac{1}{2}\|Y^i - X^i w^i\|_2^2 + \frac{1}{\gamma N}\|w^i\|_2^2
+ \langle D^i, w^i \rangle\right)$. -/
theorem lagrangian_eq_sum_agentLocalObj {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ)
    (w : Fin N → Fin p → ℝ) (ψ : Fin N → Fin p → ℝ) :
    lagrangian G X Y γ w (dualFromLocal ψ) =
      ∑ i : Fin N, agentLocalObj X Y γ (agentDualTerm G ψ) i (w i) := by
  rw [lagrangian_def, qipObj_def]
  simp_rw [agentLocalObj_def, Finset.sum_add_distrib]
  congr 1
  have hsymm : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := G.isSymm_lapMatrix ℝ
  calc
    ∑ r : Fin p, dotProduct (dualFromLocal ψ r) (G.lapMatrix ℝ *ᵥ featureVec w r)
      = ∑ r : Fin p, dotProduct ((G.lapMatrix ℝ)ᵀ *ᵥ dualFromLocal ψ r) (featureVec w r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = ∑ r : Fin p, ∑ i : Fin N, agentDualTerm G ψ i r * w i r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hsymm, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← agentDualTerm_eq_lapMatrix_mulVec G ψ i r, featureVec_apply]
    _ = ∑ i : Fin N, dotProduct (agentDualTerm G ψ i) (w i) := by
        rw [Finset.sum_comm]
        rfl

/-- Neighbor-aggregated consensus residual
$L_{i,i} w^i + \sum_{m \in N(i)} L_{i,m} w^m$ computed by agent $i$ in Step 8 of Algorithm 1. -/
def agentLaplacianStep {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w : Fin N → Fin p → ℝ) (i : Fin N) : Fin p → ℝ :=
  fun r ↦ G.lapMatrix ℝ i i * w i r +
    ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj i m), G.lapMatrix ℝ i m * w m r

lemma agentLaplacianStep_def {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w : Fin N → Fin p → ℝ) (i : Fin N) :
    agentLaplacianStep G w i = fun r ↦ G.lapMatrix ℝ i i * w i r +
      ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj i m), G.lapMatrix ℝ i m * w m r :=
  rfl

/-- Identity equating agent $i$'s neighbor consensus residual in Step 8 of Algorithm 1 with the
$i$-th entry of $L v^r$. -/
theorem agentLaplacianStep_eq_lapMatrix_mulVec {N p : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w : Fin N → Fin p → ℝ) (i : Fin N) (r : Fin p) :
    agentLaplacianStep G w i r = (G.lapMatrix ℝ *ᵥ featureVec w r) i :=
  (lapMatrix_sum_eq_diag_add_neighbors G i (featureVec w r)).symm

/-- Trajectory predicate for Algorithm 1: at each iteration $t$, $(w^t, s^t)$ minimizes the
Lagrangian at $\psi^t$ over the big-M sparsity domain and each agent updates its local multiplier
via
$\psi^{i, t+1} = \psi^{i, t} + \alpha_t (L_{i,i} w^{i, t} + \sum_{m \in N(i)} L_{i,m} w^{m, t})$.
-/
def IsDeslrTraj {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ M : ℝ) (k : ℕ)
    (α : ℕ → ℝ) (ψ : ℕ → Fin N → Fin p → ℝ)
    (w s : ℕ → Fin N → Fin p → ℝ) : Prop :=
  ∀ t : ℕ,
    (w t, s t) ∈ dualSubproblemSet M k ∧
    lagrangian G X Y γ (w t) (dualFromLocal (ψ t)) =
      dualFunc G X Y γ M k (dualFromLocal (ψ t)) ∧
    ∀ (i : Fin N) (r : Fin p),
      ψ (t + 1) i r = ψ t i r + α t * agentLaplacianStep G (w t) i r

lemma isDeslrTraj_def {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ M : ℝ) (k : ℕ)
    (α : ℕ → ℝ) (ψ : ℕ → Fin N → Fin p → ℝ)
    (w s : ℕ → Fin N → Fin p → ℝ) :
    IsDeslrTraj G X Y γ M k α ψ w s =
      ∀ t : ℕ,
        (w t, s t) ∈ dualSubproblemSet M k ∧
        lagrangian G X Y γ (w t) (dualFromLocal (ψ t)) =
          dualFunc G X Y γ M k (dualFromLocal (ψ t)) ∧
        ∀ (i : Fin N) (r : Fin p),
          ψ (t + 1) i r = ψ t i r + α t * agentLaplacianStep G (w t) i r :=
  rfl

/-- Existence of a valid Algorithm 1 trajectory starting from any initial local multiplier
assignment $\psi^0 \in \mathbb{R}^{N \times p}$ whenever $M \ge 0$. -/
theorem exists_isDeslrTraj {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ)
    (α : ℕ → ℝ) (ψ₀ : Fin N → Fin p → ℝ) :
    ∃ ψ w s, ψ 0 = ψ₀ ∧ IsDeslrTraj G X Y γ M k α ψ w s := by
  choose wStep sStep hMemStep hMinStep using
    fun ψCur : Fin N → Fin p → ℝ ↦ exists_minimizer_dualFunc G X Y γ hM k (dualFromLocal ψCur)
  let ψ : ℕ → Fin N → Fin p → ℝ :=
    Nat.rec ψ₀ fun t ψCur i r ↦ ψCur i r + α t * agentLaplacianStep G (wStep ψCur) i r
  refine ⟨ψ, fun t ↦ wStep (ψ t), fun t ↦ sStep (ψ t), rfl, fun t ↦ ?_⟩
  exact ⟨hMemStep (ψ t), hMinStep (ψ t), fun _ _ ↦ rfl⟩

/-- Equivalence between the agent-wise multiplier update in Algorithm 1 and global dual
supergradient ascent on $y^t = \mathrm{dualFromLocal}(\psi^t)$. -/
theorem isDeslrTraj_dual_step {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ}
    {Y : ∀ i : Fin N, Fin (n i) → ℝ} {γ M : ℝ} {k : ℕ}
    {α : ℕ → ℝ} {ψ : ℕ → Fin N → Fin p → ℝ}
    {w s : ℕ → Fin N → Fin p → ℝ}
    (htraj : IsDeslrTraj G X Y γ M k α ψ w s) (t : ℕ) :
    dualFromLocal (ψ (t + 1)) =
      dualFromLocal (ψ t) + α t • (fun r ↦ G.lapMatrix ℝ *ᵥ featureVec (w t) r) := by
  ext r i
  simp only [dualFromLocal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [(htraj t).2.2 i r, agentLaplacianStep_eq_lapMatrix_mulVec]

end DistributedAlgorithm

/-! ### Subgradient Ascent Convergence on Finite-Dimensional Inner Product Spaces -/

section SubgradientAscent

private lemma one_step_quasi_fejer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} {y g : ℕ → E} {α : ℕ → ℝ} {B : ℝ}
    (hstep : ∀ t : ℕ, y (t + 1) = y t + α t • g t)
    (hsup : ∀ t : ℕ, ∀ z : E, φ z ≤ φ (y t) + inner ℝ (g t) (z - y t))
    (hbound : ∀ t : ℕ, ‖g t‖ ≤ B)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t) (z : E) (t : ℕ) :
    ‖y (t + 1) - z‖ ^ 2 + 2 * α t * (φ z - φ (y t)) ≤
      ‖y t - z‖ ^ 2 + B ^ 2 * α t ^ 2 := by
  have hdiff : y (t + 1) - z = (y t - z) + α t • g t := by rw [hstep t]; abel
  have hnorm_sq : ‖y (t + 1) - z‖ ^ 2 =
      ‖y t - z‖ ^ 2 + 2 * α t * inner ℝ (g t) (y t - z) + α t ^ 2 * ‖g t‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real, real_inner_smul_right, real_inner_comm (y t - z) (g t),
      norm_smul, Real.norm_of_nonneg (hα_nonneg t), mul_pow]
    ring
  have hsub_rev : z - y t = -(y t - z) := by abel
  have hsg := hsup t z
  rw [hsub_rev, inner_neg_right] at hsg
  have hinner_le : α t * inner ℝ (g t) (y t - z) ≤ -(α t * (φ z - φ (y t))) := by
    have : inner ℝ (g t) (y t - z) ≤ -(φ z - φ (y t)) := by linarith
    nlinarith [hα_nonneg t]
  have hgsq : ‖g t‖ ^ 2 ≤ B ^ 2 := by nlinarith [hbound t, norm_nonneg (g t)]
  have hαgsq : α t ^ 2 * ‖g t‖ ^ 2 ≤ B ^ 2 * α t ^ 2 := by nlinarith [sq_nonneg (α t)]
  linarith

private lemma ico_quasi_fejer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} {y g : ℕ → E} {α : ℕ → ℝ} {B : ℝ}
    (hstep : ∀ t : ℕ, y (t + 1) = y t + α t • g t)
    (hsup : ∀ t : ℕ, ∀ z : E, φ z ≤ φ (y t) + inner ℝ (g t) (z - y t))
    (hbound : ∀ t : ℕ, ‖g t‖ ≤ B)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t) (z : E) {m n : ℕ} (hmn : m ≤ n) :
    ‖y n - z‖ ^ 2 + 2 * ∑ t ∈ Finset.Ico m n, α t * (φ z - φ (y t)) ≤
      ‖y m - z‖ ^ 2 + B ^ 2 * ∑ t ∈ Finset.Ico m n, α t ^ 2 := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, Finset.sum_Ico_succ_top hmk]
    have h1 := one_step_quasi_fejer hstep hsup hbound hα_nonneg z k
    linarith

/-- Convergence of subgradient ascent $y^{t+1} = y^t + \alpha_t g^t$ with bounded supergradients
($\|g^t\| \le B$) and non-summable square-summable step sizes ($\alpha_t \ge 0$,
$\sum_t \alpha_t = \infty$, $\sum_t \alpha_t^2 < \infty$) to a global maximizer of a concave
function on a finite-dimensional real inner product space. -/
theorem subgradient_ascent_tendsto_argmax {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} (hφ : ConcaveOn ℝ Set.univ φ)
    {y g : ℕ → E} {α : ℕ → ℝ} {B : ℝ}
    (hstep : ∀ t : ℕ, y (t + 1) = y t + α t • g t)
    (hsup : ∀ t : ℕ, ∀ z : E, φ z ≤ φ (y t) + inner ℝ (g t) (z - y t))
    (hbound : ∀ t : ℕ, ‖g t‖ ≤ B)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t)
    (hα_not_sum : ¬ Summable α)
    (hα_sq_sum : Summable (fun t : ℕ ↦ α t ^ 2))
    (hex_max : ∃ y_star : E, IsMaxOn φ Set.univ y_star) :
    ∃ y_hat : E, IsMaxOn φ Set.univ y_hat ∧ Tendsto y atTop (nhds y_hat) := by
  obtain ⟨y_star, hmax_star⟩ := hex_max
  have hcont : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  set C : ℝ := ‖y 0 - y_star‖ ^ 2 + B ^ 2 * ∑' t : ℕ, α t ^ 2
  have hrange : ∀ T : ℕ,
      ‖y T - y_star‖ ^ 2 + 2 * ∑ t ∈ Finset.range T, α t * (φ y_star - φ (y t)) ≤ C := by
    intro T
    have h0 := ico_quasi_fejer hstep hsup hbound hα_nonneg y_star (Nat.zero_le T)
    rw [Nat.Ico_zero_eq_range] at h0
    have htsum : ∑ t ∈ Finset.range T, α t ^ 2 ≤ ∑' t : ℕ, α t ^ 2 :=
      hα_sq_sum.sum_le_tsum (Finset.range T) fun t _ ↦ sq_nonneg (α t)
    have hB := mul_le_mul_of_nonneg_left htsum (sq_nonneg B)
    linarith
  have hbdd : ∀ T : ℕ, y T ∈ Metric.closedBall y_star (Real.sqrt C) := by
    intro T
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, α t * (φ y_star - φ (y t)) :=
      Finset.sum_nonneg fun t _ ↦
        mul_nonneg (hα_nonneg t) (sub_nonneg.2 (hmax_star (Set.mem_univ (y t))))
    have hsq : ‖y T - y_star‖ ^ 2 ≤ C := by linarith [hrange T]
    rw [← Real.sqrt_sq (norm_nonneg (y T - y_star))]
    exact Real.sqrt_le_sqrt hsq
  have hgood : ∀ (ε : ℝ) (N : ℕ), 0 < ε → ∃ t : ℕ, N ≤ t ∧ φ y_star - ε < φ (y t) := by
    intro ε N hε
    by_contra hno
    push Not at hno
    have hdiv : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range T, α t) atTop atTop :=
      not_summable_iff_tendsto_nat_atTop_of_nonneg hα_nonneg |>.1 hα_not_sum
    have hico_div : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.Ico N T, α t) atTop atTop := by
      have hev : ∀ᶠ T : ℕ in atTop,
          (∑ t ∈ Finset.range T, α t) - (∑ t ∈ Finset.range N, α t) =
            ∑ t ∈ Finset.Ico N T, α t := by
        filter_upwards [eventually_ge_atTop N] with T hNT
        rw [← Finset.sum_range_add_sum_Ico α hNT]
        ring
      exact (hdiv.atTop_add tendsto_const_nhds).congr' hev
    obtain ⟨T, hNT, hTbig⟩ :=
      (eventually_ge_atTop N |>.and (hico_div (eventually_gt_atTop (C / (2 * ε))))).exists
    have hsum_ge : ε * ∑ t ∈ Finset.Ico N T, α t ≤
        ∑ t ∈ Finset.range T, α t * (φ y_star - φ (y t)) := by
      have hsub_sum : ∑ t ∈ Finset.Ico N T, α t * (φ y_star - φ (y t)) ≤
          ∑ t ∈ Finset.range T, α t * (φ y_star - φ (y t)) := by
        rw [← Finset.sum_range_add_sum_Ico (fun t ↦ α t * (φ y_star - φ (y t))) hNT]
        have hnn : 0 ≤ ∑ t ∈ Finset.range N, α t * (φ y_star - φ (y t)) :=
          Finset.sum_nonneg fun t _ ↦
            mul_nonneg (hα_nonneg t) (sub_nonneg.2 (hmax_star (Set.mem_univ (y t))))
        linarith
      have hterm : ε * ∑ t ∈ Finset.Ico N T, α t ≤
          ∑ t ∈ Finset.Ico N T, α t * (φ y_star - φ (y t)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hεt : ε ≤ φ y_star - φ (y t) := by linarith [hno t (Finset.mem_Ico.1 ht).1]
        nlinarith [hα_nonneg t]
      linarith
    have hmul : C < 2 * (ε * ∑ t ∈ Finset.Ico N T, α t) := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).1 hTbig
      linarith
    linarith [hrange T, norm_nonneg (y T - y_star), sq_nonneg ‖y T - y_star‖]
  choose stepFn hstepGe hstepVal using fun k : ℕ ↦ hgood (1 / ((k : ℝ) + 1))
  let τ : ℕ → ℕ := Nat.rec (stepFn 0 0 (by positivity))
    fun k prev ↦ stepFn (k + 1) (prev + 1) (by positivity)
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hstepGe (k + 1) (τ k + 1) (by positivity))
  have hτ_val : ∀ k : ℕ, φ y_star - 1 / ((k : ℝ) + 1) < φ (y (τ k)) := by
    intro k
    cases k with
    | zero => exact hstepVal 0 0 (by positivity)
    | succ k => exact hstepVal (k + 1) (τ k + 1) (by positivity)
  have hφ_τ_tend : Tendsto (fun k ↦ φ (y (τ k))) atTop (nhds (φ y_star)) := by
    have hlow : Tendsto (fun k : ℕ ↦ φ y_star - 1 / ((k : ℝ) + 1)) atTop (nhds (φ y_star)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := φ y_star)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ (hτ_val k).le) (fun k ↦ hmax_star (Set.mem_univ (y (τ k))))
  obtain ⟨y_hat, _, ψ, hψ_mono, hy_sub_tend⟩ :=
    (isCompact_closedBall y_star (Real.sqrt C)).tendsto_subseq (fun k ↦ hbdd (τ k))
  let σ : ℕ → ℕ := τ ∘ ψ
  have hσ_mono : StrictMono σ := hτ_mono.comp hψ_mono
  have hφ_σ_tend : Tendsto (fun k ↦ φ (y (σ k))) atTop (nhds (φ y_hat)) :=
    (hcont.tendsto y_hat).comp hy_sub_tend
  have hφ_eq : φ y_hat = φ y_star :=
    tendsto_nhds_unique hφ_σ_tend (hφ_τ_tend.comp hψ_mono.tendsto_atTop)
  have hmax_hat : IsMaxOn φ Set.univ y_hat := fun z _ ↦ hφ_eq ▸ hmax_star (Set.mem_univ z)
  refine ⟨y_hat, hmax_hat, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  have hcauchy_sq : CauchySeq fun T : ℕ ↦ ∑ t ∈ Finset.range T, α t ^ 2 :=
    hα_sq_sum.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hcauchy_sq (ε ^ 2 / (2 * (B ^ 2 + 1))) (by positivity)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hy_sub_tend (ε / Real.sqrt 2) (by positivity)
  let k₀ : ℕ := max N₁ K
  have hσ_ge : N₁ ≤ σ k₀ := le_trans (le_max_left N₁ K) (hσ_mono.id_le k₀)
  refine ⟨σ k₀, fun n hn ↦ ?_⟩
  have hfejer := ico_quasi_fejer hstep hsup hbound hα_nonneg y_hat hn
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico (σ k₀) n, α t * (φ y_hat - φ (y t)) :=
    Finset.sum_nonneg fun t _ ↦
      mul_nonneg (hα_nonneg t) (sub_nonneg.2 (hmax_hat (Set.mem_univ (y t))))
  have hico_lt : B ^ 2 * ∑ t ∈ Finset.Ico (σ k₀) n, α t ^ 2 < ε ^ 2 / 2 := by
    have hdist_sq := hN₁ n (le_trans hσ_ge hn) (σ k₀) hσ_ge
    rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico (fun t ↦ α t ^ 2) hn] at hdist_sq
    have hico_nn : 0 ≤ ∑ t ∈ Finset.Ico (σ k₀) n, α t ^ 2 :=
      Finset.sum_nonneg fun t _ ↦ sq_nonneg (α t)
    have hlt_tail : ∑ t ∈ Finset.Ico (σ k₀) n, α t ^ 2 < ε ^ 2 / (2 * (B ^ 2 + 1)) := by
      linarith [(abs_lt.1 hdist_sq).2]
    have hdiv_eq : (B ^ 2 + 1) * (ε ^ 2 / (2 * (B ^ 2 + 1))) = ε ^ 2 / 2 := by
      have hpos : B ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hpos]
    nlinarith [sq_nonneg B]
  have hinit_lt : ‖y (σ k₀) - y_hat‖ ^ 2 < ε ^ 2 / 2 := by
    have hd : ‖y (σ k₀) - y_hat‖ < ε / Real.sqrt 2 := by
      simpa [dist_eq_norm, σ] using hK k₀ (le_max_right N₁ K)
    have hsq : ‖y (σ k₀) - y_hat‖ ^ 2 < (ε / Real.sqrt 2) ^ 2 := by
      nlinarith [norm_nonneg (y (σ k₀) - y_hat)]
    have hsq2 : (ε / Real.sqrt 2) ^ 2 = ε ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hnorm_sq_lt : ‖y n - y_hat‖ ^ 2 < ε ^ 2 := by linarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (y n - y_hat)]

end SubgradientAscent

/-! ### Support Identification, Primal Convergence, Consensus Bound, and Cauchy Property -/

section ConsensusConvergence

private lemma exists_dual_supergrad_bound {N p : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (M : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w s : Fin N → Fin p → ℝ, (w, s) ∈ dualSubproblemSet M k →
      ‖dualToEuclid (fun r ↦ G.lapMatrix ℝ *ᵥ featureVec w r)‖ ≤ B := by
  let f : (Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ) → ℝ :=
    fun q ↦ ‖dualToEuclid (fun r ↦ G.lapMatrix ℝ *ᵥ featureVec q.1 r)‖
  have hf : Continuous f := by
    have hlin : Continuous fun q : (Fin N → Fin p → ℝ) × (Fin N → Fin p → ℝ) ↦
        (fun r ↦ G.lapMatrix ℝ *ᵥ featureVec q.1 r) :=
      continuous_pi fun r ↦ continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, featureVec_apply]
        fun_prop
    exact (continuous_dualToEuclid N p).norm.comp hlin
  obtain ⟨U, hU⟩ := (isCompact_dualSubproblemSet N p M k).bddAbove_image hf.continuousOn
  refine ⟨max U 0, le_max_right U 0, fun w s hmem ↦ ?_⟩
  exact le_trans (hU ⟨(w, s), hmem, rfl⟩) (le_max_left U 0)

private lemma isDeslrTraj_tendsto_argmax {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ}
    {Y : ∀ i : Fin N, Fin (n i) → ℝ} {γ M : ℝ} (hM : 0 ≤ M) {k : ℕ}
    {α : ℕ → ℝ} {ψ : ℕ → Fin N → Fin p → ℝ}
    {w s : ℕ → Fin N → Fin p → ℝ}
    (htraj : IsDeslrTraj G X Y γ M k α ψ w s)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t)
    (hα_not_sum : ¬ Summable α)
    (hα_sq_sum : Summable (fun t : ℕ ↦ α t ^ 2))
    (hgap : ∃ y_star : Fin p → Fin N → ℝ,
      IsMaxOn (dualFunc G X Y γ M k) Set.univ y_star ∧
      dualFunc G X Y γ M k y_star = qipOptVal G X Y γ M k) :
    ∃ y_hat : Fin p → Fin N → ℝ,
      IsMaxOn (dualFunc G X Y γ M k) Set.univ y_hat ∧
      dualFunc G X Y γ M k y_hat = qipOptVal G X Y γ M k ∧
      Tendsto (fun t ↦ dualFromLocal (ψ t)) atTop (nhds y_hat) := by
  let φE : EuclideanSpace ℝ (Fin p × Fin N) → ℝ :=
    fun z ↦ dualFunc G X Y γ M k (euclidToDual z)
  have hφE_conc : ConcaveOn ℝ Set.univ φE := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    exact (dualFunc_concaveOn G X Y γ hM k).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  obtain ⟨B, _, hB⟩ := exists_dual_supergrad_bound G M k
  let yE : ℕ → EuclideanSpace ℝ (Fin p × Fin N) := fun t ↦ dualToEuclid (dualFromLocal (ψ t))
  let gE : ℕ → EuclideanSpace ℝ (Fin p × Fin N) :=
    fun t ↦ dualToEuclid (fun r ↦ G.lapMatrix ℝ *ᵥ featureVec (w t) r)
  have hstepE : ∀ t : ℕ, yE (t + 1) = yE t + α t • gE t := by
    intro t
    have hstep := isDeslrTraj_dual_step htraj t
    ext q
    exact congrFun (congrFun hstep q.1) q.2
  have hsupE : ∀ t : ℕ, ∀ z : EuclideanSpace ℝ (Fin p × Fin N),
      φE z ≤ φE (yE t) + inner ℝ (gE t) (z - yE t) := by
    intro t z
    have hsg := hasSupergradient_dualFunc G X Y γ M k (htraj t).1 (htraj t).2.1 (euclidToDual z)
    have hinner : inner ℝ (gE t) (z - yE t) =
        ∑ r : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec (w t) r)
          (euclidToDual z r - dualFromLocal (ψ t) r) := by
      have hz_sub : z - yE t = dualToEuclid (euclidToDual z - dualFromLocal (ψ t)) := rfl
      rw [hz_sub, inner_dualToEuclid]
      rfl
    simpa only [φE, yE, euclidToDual_dualToEuclid, hinner] using hsg
  obtain ⟨y_star, hmax_star, hval_star⟩ := hgap
  obtain ⟨z_hat, hz_max, hz_tend⟩ := subgradient_ascent_tendsto_argmax hφE_conc hstepE hsupE
    (fun t ↦ hB (w t) (s t) (htraj t).1) hα_nonneg hα_not_sum hα_sq_sum
    ⟨dualToEuclid y_star, fun z _ ↦ hmax_star (Set.mem_univ (euclidToDual z))⟩
  refine ⟨euclidToDual z_hat, ?_, ?_, ?_⟩
  · intro y' _
    change φE (dualToEuclid y') ≤ φE z_hat
    exact hz_max (Set.mem_univ (dualToEuclid y'))
  · have hge : dualFunc G X Y γ M k y_star ≤ dualFunc G X Y γ M k (euclidToDual z_hat) := by
      change φE (dualToEuclid y_star) ≤ φE z_hat
      exact hz_max (Set.mem_univ (dualToEuclid y_star))
    have hle : dualFunc G X Y γ M k (euclidToDual z_hat) ≤ dualFunc G X Y γ M k y_star :=
      hmax_star (Set.mem_univ _)
    linarith [hval_star]
  · simpa only [yE, Function.comp_def, euclidToDual_dualToEuclid] using
      ((continuous_euclidToDual N p).tendsto z_hat).comp hz_tend

private lemma fderiv_eq_zero_of_isMaxOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {y_hat : E} {f' : E →L[ℝ] ℝ}
    (hmax : IsMaxOn φ Set.univ y_hat) (hf' : HasFDerivAt φ f' y_hat) (u : E) :
    f' u = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hunorm : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hlo := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hf')
    have h_le : ∀ (v : E), 0 < ‖v‖ → f' v ≤ 0 := by
      intro v hvnorm
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hlo (div_pos hε hvnorm))
      set t : ℝ := δ / (2 * ‖v‖)
      have htpos : 0 < t := by positivity
      have hmem_ball : y_hat + t • v ∈ Metric.ball y_hat δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg htpos.le]
        have hprod : t * ‖v‖ = δ / 2 := by dsimp only [t]; field_simp [hvnorm.ne']
        linarith
      have hball' : |φ (y_hat + t • v) - φ y_hat - f' ((y_hat + t • v) - y_hat)| ≤
          (ε / ‖v‖) * ‖(y_hat + t • v) - y_hat‖ := hball hmem_ball
      have happrox := abs_le.1 hball'
      rw [add_sub_cancel_left, f'.map_smul, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg htpos.le] at happrox
      have hmax_v : φ (y_hat + t • v) ≤ φ y_hat := hmax (Set.mem_univ _)
      have hdiv_eq : ε / ‖v‖ * (t * ‖v‖) = t * ε := by field_simp [hvnorm.ne']
      have hmul : t * f' v ≤ t * (0 + ε) := by linarith [happrox.1]
      exact le_of_mul_le_mul_left hmul htpos
    have h1 := h_le u hunorm
    have h2 : f' (-u) ≤ 0 := h_le (-u) (by simpa using hunorm)
    rw [map_neg] at h2
    linarith

/-- Whenever $\phi$ is differentiable at a global maximizer $\hat{y}$ and $(\hat{w}, \hat{s})$ is
the unique optimal solution of `\eqref{eq: qip}`, every inner Lagrangian minimizer at $\hat{y}$
coincides with $(\hat{w}, \hat{s})$. -/
theorem dual_minimizer_eq_of_differentiableAt_and_unique_qip {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ}
    {Y : ∀ i : Fin N, Fin (n i) → ℝ} {γ M : ℝ} {k : ℕ}
    {w_hat s_hat : Fin N → Fin p → ℝ}
    (huniq_qip : ∀ w' s', IsQipFeasible G M k w' s' →
      qipObj X Y γ w' ≤ qipOptVal G X Y γ M k → (w', s') = (w_hat, s_hat))
    {y_hat : Fin p → Fin N → ℝ}
    (hmax : IsMaxOn (dualFunc G X Y γ M k) Set.univ y_hat)
    (hgap : dualFunc G X Y γ M k y_hat = qipOptVal G X Y γ M k)
    (hdiff : DifferentiableAt ℝ (dualFunc G X Y γ M k) y_hat)
    {w' s' : Fin N → Fin p → ℝ} (hmem' : (w', s') ∈ dualSubproblemSet M k)
    (hmin' : lagrangian G X Y γ w' y_hat = dualFunc G X Y γ M k y_hat) :
    (w', s') = (w_hat, s_hat) := by
  obtain ⟨f', hf'⟩ := hdiff
  have hlo := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hf')
  have hdir_nonneg : ∀ (u : Fin p → Fin N → ℝ),
      0 ≤ ∑ r : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w' r) (u r) := by
    intro u
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hunorm : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have hfe0 : f' u = 0 := fderiv_eq_zero_of_isMaxOn hmax hf' u
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hlo (div_pos hε hunorm))
      set t : ℝ := δ / (2 * ‖u‖)
      have htpos : 0 < t := by positivity
      have hmem_ball : y_hat + t • u ∈ Metric.ball y_hat δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg htpos.le]
        have hprod : t * ‖u‖ = δ / 2 := by dsimp only [t]; field_simp [hunorm.ne']
        linarith
      have hball' :
          |dualFunc G X Y γ M k (y_hat + t • u) - dualFunc G X Y γ M k y_hat -
            f' ((y_hat + t • u) - y_hat)| ≤
            (ε / ‖u‖) * ‖(y_hat + t • u) - y_hat‖ := hball hmem_ball
      have happrox := abs_le.1 hball'
      rw [add_sub_cancel_left, f'.map_smul, smul_eq_mul, hfe0, mul_zero, sub_zero, norm_smul,
        Real.norm_of_nonneg htpos.le] at happrox
      have hsg := hasSupergradient_dualFunc G X Y γ M k hmem' hmin' (y_hat + t • u)
      have hdot_u : ∑ r : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w' r)
          ((y_hat + t • u) r - y_hat r) =
          t * ∑ r : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w' r) (u r) := by
        have hdiff_r : ∀ r : Fin p, (y_hat + t • u) r - y_hat r = t • u r := fun r ↦ by
          simp [Pi.add_apply, Pi.smul_apply]
        simp_rw [hdiff_r, dotProduct_smul, smul_eq_mul, ← Finset.mul_sum]
      have hdiv_eq : ε / ‖u‖ * (t * ‖u‖) = t * ε := by field_simp [hunorm.ne']
      have hmul : t * 0 ≤ t *
          ((∑ r : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w' r) (u r)) + ε) := by
        linarith [happrox.1, hsg]
      exact le_of_mul_le_mul_left hmul htpos
  have hcons : ∀ j : Fin p, G.lapMatrix ℝ *ᵥ featureVec w' j = 0 := by
    intro j
    ext i
    simp only [Pi.zero_apply]
    let e : Fin p → Fin N → ℝ := fun r m ↦ if r = j ∧ m = i then 1 else 0
    have he1 : ∑ r : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w' r) (e r) =
        (G.lapMatrix ℝ *ᵥ featureVec w' j) i := by
      simp only [dotProduct, e, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro r _ hrj; exact Finset.sum_eq_zero fun m _ ↦ by simp [hrj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h1 := hdir_nonneg e
    have h2 := hdir_nonneg (-e)
    have he2 : ∑ r : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w' r) ((-e) r) =
        -∑ r : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec w' r) (e r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change dotProduct _ (-e r) = _
      rw [dotProduct_neg]
    linarith
  have hfeas' : IsQipFeasible G M k w' s' := ⟨hcons, hmem'.2, hmem'.1⟩
  have hobj' : qipObj X Y γ w' ≤ qipOptVal G X Y γ M k := by
    rw [← lagrangian_eq_qipObj_of_consensus X Y γ hcons y_hat, hmin', hgap]
  exact huniq_qip w' s' hfeas' hobj'

/-- Eventual identification of the optimal sparsity pattern $s^t = \hat{s}$ along Algorithm 1
under zero duality gap and uniqueness of the Lagrangian minimizer at dual optima. -/
theorem eventually_sparsity_eq_of_isDeslrTraj {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ}
    {Y : ∀ i : Fin N, Fin (n i) → ℝ} {γ M : ℝ} (hM : 0 ≤ M) {k : ℕ}
    {α : ℕ → ℝ} {ψ : ℕ → Fin N → Fin p → ℝ}
    {w s : ℕ → Fin N → Fin p → ℝ}
    (htraj : IsDeslrTraj G X Y γ M k α ψ w s)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t)
    (hα_not_sum : ¬ Summable α)
    (hα_sq_sum : Summable (fun t : ℕ ↦ α t ^ 2))
    {s_hat : Fin N → Fin p → ℝ}
    (hgap : ∃ y_star : Fin p → Fin N → ℝ,
      IsMaxOn (dualFunc G X Y γ M k) Set.univ y_star ∧
      dualFunc G X Y γ M k y_star = qipOptVal G X Y γ M k)
    (hdual_uniq : ∀ y_hat : Fin p → Fin N → ℝ,
      IsMaxOn (dualFunc G X Y γ M k) Set.univ y_hat →
      ∀ (w' s' : Fin N → Fin p → ℝ), (w', s') ∈ dualSubproblemSet M k →
        lagrangian G X Y γ w' y_hat = dualFunc G X Y γ M k y_hat → s' = s_hat) :
    ∀ᶠ t : ℕ in atTop, s t = s_hat := by
  obtain ⟨y_hat, hmax_yhat, _, hy_tend⟩ :=
    isDeslrTraj_tendsto_argmax hM htraj hα_nonneg hα_not_sum hα_sq_sum hgap
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨Sfin, hSfin_mem⟩ : ∃ Sfin : Finset (Fin N → Fin p → ℝ),
      ∀ s₀ : Fin N → Fin p → ℝ, s₀ ∈ Sfin ↔ ∀ i : Fin N, s₀ i ∈ sparsityPatternSet p k := by
    have hSfin : (Set.pi Set.univ fun _ : Fin N ↦ sparsityPatternSet p k).Finite :=
      Set.Finite.pi fun _ ↦ finite_sparsityPatternSet p k
    exact ⟨hSfin.toFinset, fun s₀ ↦ by simp [hSfin.mem_toFinset]⟩
  have hSmem : ∀ t : ℕ, s t ∈ Sfin := fun t ↦ (hSfin_mem (s t)).2 fun i ↦ (htraj t).1.1 i
  have hfreq_exists : ∃ s_bar ∈ Sfin, ∃ᶠ t : ℕ in atTop, s t = s_bar ∧ s t ≠ s_hat := by
    by_contra hall
    push Not at hall
    have hev : ∀ᶠ t : ℕ in atTop, s t = s_hat := by
      have hfin_ev : ∀ᶠ t : ℕ in atTop, ∀ s_bar ∈ Sfin, ¬ (s t = s_bar ∧ s t ≠ s_hat) :=
        eventually_all_finset Sfin |>.2 fun s_bar hs_bar ↦
          (hall s_bar hs_bar).mono fun t ht h ↦ h.2 (ht h.1)
      filter_upwards [hfin_ev] with t ht
      by_contra hne
      exact ht (s t) (hSmem t) ⟨rfl, hne⟩
    exact hnot (hev.mono fun _ h hn ↦ hn h)
  obtain ⟨s_bar, hs_bar_fin, hfreq⟩ := hfreq_exists
  have hs_bar : ∀ i : Fin N, s_bar i ∈ sparsityPatternSet p k := (hSfin_mem s_bar).1 hs_bar_fin
  let 𝓕 : Filter ℕ := atTop ⊓ 𝓟 {t : ℕ | s t = s_bar ∧ s t ≠ s_hat}
  have h𝓕_ne : 𝓕.NeBot := Filter.frequently_iff_neBot.1 hfreq
  have hw_box : ∀ᶠ t : ℕ in 𝓕, w t ∈ bigMBox M s_bar := by
    have hp : ∀ᶠ t : ℕ in 𝓕, s t = s_bar ∧ s t ≠ s_hat :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    filter_upwards [hp] with t ht
    have hbox := (htraj t).1.2
    rwa [ht.1] at hbox
  have hw_le_prin : Filter.map w 𝓕 ≤ 𝓟 (bigMBox M s_bar) := Filter.le_principal_iff.2 hw_box
  obtain ⟨w_bar, hw_bar_box, hcl⟩ := (isCompact_bigMBox M s_bar).exists_clusterPt hw_le_prin
  let 𝓖 : Filter ℕ := 𝓕 ⊓ Filter.comap w (nhds w_bar)
  have h𝓖_ne : 𝓖.NeBot := by
    refine Filter.inf_neBot_iff.2 fun {U} hU {V} hV ↦ ?_
    obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV
    have hwU : w '' U ∈ Filter.map w 𝓕 :=
      Filter.mem_map.2 (Filter.mem_of_superset hU (Set.subset_preimage_image w U))
    obtain ⟨y, hyW, z, hzU, rfl⟩ := Filter.inf_neBot_iff.1 hcl hW hwU
    exact ⟨z, hzU, hWV hyW⟩
  have hw_lim : Tendsto w 𝓖 (nhds w_bar) := Filter.tendsto_comap.mono_left inf_le_right
  have hy_lim : Tendsto (fun t ↦ dualFromLocal (ψ t)) 𝓖 (nhds y_hat) :=
    hy_tend.mono_left (inf_le_left.trans inf_le_left)
  have hlag_lim : Tendsto (fun t ↦ lagrangian G X Y γ (w t) (dualFromLocal (ψ t))) 𝓖
      (nhds (lagrangian G X Y γ w_bar y_hat)) :=
    tendsto_lagrangian G X Y γ hw_lim hy_lim
  have hdual_lim : Tendsto (fun t ↦ dualFunc G X Y γ M k (dualFromLocal (ψ t))) 𝓖
      (nhds (dualFunc G X Y γ M k y_hat)) :=
    ((dualFunc_continuous G X Y γ hM k).tendsto y_hat).comp hy_lim
  have heq_fun : (fun t ↦ lagrangian G X Y γ (w t) (dualFromLocal (ψ t))) =
      (fun t ↦ dualFunc G X Y γ M k (dualFromLocal (ψ t))) :=
    funext fun t ↦ (htraj t).2.1
  rw [heq_fun] at hlag_lim
  have hlag_eq : lagrangian G X Y γ w_bar y_hat = dualFunc G X Y γ M k y_hat :=
    tendsto_nhds_unique hlag_lim hdual_lim
  have hs_bar_eq : s_bar = s_hat :=
    hdual_uniq y_hat hmax_yhat w_bar s_bar ⟨hs_bar, hw_bar_box⟩ hlag_eq
  have hmem_𝓖 : {t : ℕ | s t = s_bar ∧ s t ≠ s_hat} ∈ 𝓖 :=
    Filter.mem_inf_of_left (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  obtain ⟨t, ht⟩ := Filter.nonempty_of_mem hmem_𝓖
  exact ht.2 (ht.1.trans hs_bar_eq)

private lemma lagrangian_midpoint_strong_convex {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ)
    (w₁ w₂ : Fin N → Fin p → ℝ) (y : Fin p → Fin N → ℝ) :
    lagrangian G X Y γ ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) y +
      (1 / (4 * γ * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin p, (w₁ i j - w₂ i j) ^ 2 ≤
      (1 / 2 : ℝ) * lagrangian G X Y γ w₁ y + (1 / 2 : ℝ) * lagrangian G X Y γ w₂ y := by
  let wm : Fin N → Fin p → ℝ := (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
  rw [lagrangian_def, lagrangian_def, lagrangian_def]
  have hlin : ∑ j : Fin p, dotProduct (y j) (G.lapMatrix ℝ *ᵥ featureVec wm j) =
      (1 / 2 : ℝ) * ∑ j : Fin p, dotProduct (y j) (G.lapMatrix ℝ *ᵥ featureVec w₁ j) +
        (1 / 2 : ℝ) * ∑ j : Fin p, dotProduct (y j) (G.lapMatrix ℝ *ᵥ featureVec w₂ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfeat : featureVec wm j = (1 / 2 : ℝ) • featureVec w₁ j + (1 / 2 : ℝ) • featureVec w₂ j :=
      rfl
    rw [hfeat, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [qipObj_def, qipObj_def, qipObj_def]
  have hquad : ∑ i : Fin N,
      ((1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ wm i) r) ^ 2 +
        (1 / (γ * (N : ℝ))) * ∑ j : Fin p, wm i j ^ 2) +
      (1 / (4 * γ * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin p, (w₁ i j - w₂ i j) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin N,
        ((1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ w₁ i) r) ^ 2 +
          (1 / (γ * (N : ℝ))) * ∑ j : Fin p, w₁ i j ^ 2) +
      (1 / 2 : ℝ) * ∑ i : Fin N,
        ((1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ w₂ i) r) ^ 2 +
          (1 / (γ * (N : ℝ))) * ∑ j : Fin p, w₂ i j ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hres : (1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ wm i) r) ^ 2 ≤
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ w₁ i) r) ^ 2) +
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ w₂ i) r) ^ 2) := by
      have hsum_r : ∑ r : Fin (n i), (Y i r - (X i *ᵥ wm i) r) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ w₁ i) r) ^ 2 +
            (1 / 2 : ℝ) * ∑ r : Fin (n i), (Y i r - (X i *ᵥ w₂ i) r) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hwmi : wm i = (1 / 2 : ℝ) • w₁ i + (1 / 2 : ℝ) • w₂ i := rfl
        have hxm : (X i *ᵥ wm i) r =
            (1 / 2 : ℝ) * (X i *ᵥ w₁ i) r + (1 / 2 : ℝ) * (X i *ᵥ w₂ i) r := by
          rw [hwmi, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
          simp [Pi.add_apply, Pi.smul_apply]
        rw [hxm]
        nlinarith [sq_nonneg ((X i *ᵥ w₁ i) r - (X i *ᵥ w₂ i) r)]
      linarith
    have htik : (1 / (γ * (N : ℝ))) * ∑ j : Fin p, wm i j ^ 2 +
        (1 / (4 * γ * (N : ℝ))) * ∑ j : Fin p, (w₁ i j - w₂ i j) ^ 2 =
        (1 / 2 : ℝ) * ((1 / (γ * (N : ℝ))) * ∑ j : Fin p, w₁ i j ^ 2) +
          (1 / 2 : ℝ) * ((1 / (γ * (N : ℝ))) * ∑ j : Fin p, w₂ i j ^ 2) := by
      have hsum_id : ∑ j : Fin p,
          ((1 / (γ * (N : ℝ))) * wm i j ^ 2 +
            (1 / (4 * γ * (N : ℝ))) * (w₁ i j - w₂ i j) ^ 2) =
          ∑ j : Fin p,
            ((1 / 2 : ℝ) * ((1 / (γ * (N : ℝ))) * w₁ i j ^ 2) +
              (1 / 2 : ℝ) * ((1 / (γ * (N : ℝ))) * w₂ i j ^ 2)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hwmij : wm i j = (1 / 2 : ℝ) * w₁ i j + (1 / 2 : ℝ) * w₂ i j := rfl
        rw [hwmij]
        have hsq_id : ((1 / 2 : ℝ) * w₁ i j + (1 / 2 : ℝ) * w₂ i j) ^ 2 +
            (1 / 4 : ℝ) * (w₁ i j - w₂ i j) ^ 2 =
            (1 / 2 : ℝ) * w₁ i j ^ 2 + (1 / 2 : ℝ) * w₂ i j ^ 2 := by ring
        have hdiv_id : (1 / (4 * γ * (N : ℝ))) = (1 / (γ * (N : ℝ))) * (1 / 4 : ℝ) := by ring
        calc
          1 / (γ * (N : ℝ)) * ((1 / 2 : ℝ) * w₁ i j + (1 / 2 : ℝ) * w₂ i j) ^ 2 +
              1 / (4 * γ * (N : ℝ)) * (w₁ i j - w₂ i j) ^ 2
            = (1 / (γ * (N : ℝ))) *
                (((1 / 2 : ℝ) * w₁ i j + (1 / 2 : ℝ) * w₂ i j) ^ 2 +
                  (1 / 4 : ℝ) * (w₁ i j - w₂ i j) ^ 2) := by rw [hdiv_id]; ring
          _ = (1 / (γ * (N : ℝ))) * ((1 / 2 : ℝ) * w₁ i j ^ 2 + (1 / 2 : ℝ) * w₂ i j ^ 2) := by
              rw [hsq_id]
          _ = 1 / 2 * (1 / (γ * (N : ℝ)) * w₁ i j ^ 2) +
                1 / 2 * (1 / (γ * (N : ℝ)) * w₂ i j ^ 2) := by ring
      simpa only [Finset.sum_add_distrib, Finset.mul_sum] using hsum_id
    linarith
  linarith

private lemma lagrangian_box_quadratic_growth {N p : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ)
    (Y : ∀ i : Fin N, Fin (n i) → ℝ) (γ : ℝ) {M : ℝ}
    {s : Fin N → Fin p → ℝ} {w₁ w₂ : Fin N → Fin p → ℝ}
    (hw₁ : w₁ ∈ bigMBox M s) (hw₂ : w₂ ∈ bigMBox M s) (y : Fin p → Fin N → ℝ)
    (hmin₂ : ∀ w ∈ bigMBox M s, lagrangian G X Y γ w₂ y ≤ lagrangian G X Y γ w y) :
    (1 / (2 * γ * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin p, (w₁ i j - w₂ i j) ^ 2 ≤
      lagrangian G X Y γ w₁ y - lagrangian G X Y γ w₂ y := by
  have hmid_mem : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ ∈ bigMBox M s :=
    (convex_bigMBox M s) hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num)
  have hmid_min := hmin₂ _ hmid_mem
  have hsc := lagrangian_midpoint_strong_convex G X Y γ w₁ w₂ y
  have hmul2 : 2 * ((1 / (4 * γ * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin p, (w₁ i j - w₂ i j) ^ 2) =
      (1 / (2 * γ * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin p, (w₁ i j - w₂ i j) ^ 2 := by ring
  linarith

/-- Primal iterate convergence $\lim_{t \to \infty} w^t = \hat{w}$ for Algorithm 1 under
$\gamma > 0$, $M \ge 0$, zero duality gap, and uniqueness of the Lagrangian minimizer at dual
optima. -/
theorem tendsto_primal_of_isDeslrTraj {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ}
    {Y : ∀ i : Fin N, Fin (n i) → ℝ} {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) {k : ℕ}
    {α : ℕ → ℝ} {ψ : ℕ → Fin N → Fin p → ℝ}
    {w s : ℕ → Fin N → Fin p → ℝ}
    (htraj : IsDeslrTraj G X Y γ M k α ψ w s)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t)
    (hα_not_sum : ¬ Summable α)
    (hα_sq_sum : Summable (fun t : ℕ ↦ α t ^ 2))
    {w_hat s_hat : Fin N → Fin p → ℝ}
    (hfeas_hat : IsQipFeasible G M k w_hat s_hat)
    (hopt_hat : qipObj X Y γ w_hat = qipOptVal G X Y γ M k)
    (hgap : ∃ y_star : Fin p → Fin N → ℝ,
      IsMaxOn (dualFunc G X Y γ M k) Set.univ y_star ∧
      dualFunc G X Y γ M k y_star = qipOptVal G X Y γ M k)
    (hdual_uniq : ∀ y_hat : Fin p → Fin N → ℝ,
      IsMaxOn (dualFunc G X Y γ M k) Set.univ y_hat →
      ∀ (w' s' : Fin N → Fin p → ℝ), (w', s') ∈ dualSubproblemSet M k →
        lagrangian G X Y γ w' y_hat = dualFunc G X Y γ M k y_hat → s' = s_hat) :
    Tendsto w atTop (nhds w_hat) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hsub : Subsingleton (Fin 0 → Fin p → ℝ) := inferInstance
    have heq : w = fun _ ↦ w_hat := funext fun t ↦ Subsingleton.elim _ _
    rw [heq]
    exact tendsto_const_nhds
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
    obtain ⟨y_hat, hmax_yhat, hgap_yhat, hy_tend⟩ :=
      isDeslrTraj_tendsto_argmax hM htraj hα_nonneg hα_not_sum hα_sq_sum hgap
    have hev_s := eventually_sparsity_eq_of_isDeslrTraj hM htraj hα_nonneg hα_not_sum hα_sq_sum
      hgap hdual_uniq
    have hsaddle :=
      (zero_duality_gap_iff_saddle hM hfeas_hat hopt_hat y_hat).1 hgap_yhat
    have hmin_box : ∀ w' ∈ bigMBox M s_hat,
        lagrangian G X Y γ w_hat y_hat ≤ lagrangian G X Y γ w' y_hat :=
      fun w' hw' ↦ hsaddle w' s_hat ⟨hfeas_hat.2.2, hw'⟩
    have hlag_yhat_eq : lagrangian G X Y γ w_hat y_hat = dualFunc G X Y γ M k y_hat := by
      rw [lagrangian_eq_qipObj_of_consensus X Y γ hfeas_hat.1 y_hat, hopt_hat, hgap_yhat]
    obtain ⟨B, _, hB⟩ := exists_dual_supergrad_bound G M k
    have hpert_tend : Tendsto
        (fun t ↦ ∑ j : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec (w t) j)
          (y_hat j - dualFromLocal (ψ t) j)) atTop (nhds 0) := by
      have hbound : ∀ t : ℕ,
          ‖∑ j : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec (w t) j)
            (y_hat j - dualFromLocal (ψ t) j)‖ ≤
            B * ‖dualToEuclid y_hat - dualToEuclid (dualFromLocal (ψ t))‖ := by
        intro t
        have hinner : ∑ j : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec (w t) j)
            (y_hat j - dualFromLocal (ψ t) j) =
            inner ℝ (dualToEuclid (fun j ↦ G.lapMatrix ℝ *ᵥ featureVec (w t) j))
              (dualToEuclid y_hat - dualToEuclid (dualFromLocal (ψ t))) := by
          have hsub : dualToEuclid y_hat - dualToEuclid (dualFromLocal (ψ t)) =
              dualToEuclid (y_hat - dualFromLocal (ψ t)) := rfl
          rw [hsub, inner_dualToEuclid]
          rfl
        rw [hinner]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hB (w t) (s t) (htraj t).1) (norm_nonneg _))
      have hrhs : Tendsto
          (fun t ↦ B * ‖dualToEuclid y_hat - dualToEuclid (dualFromLocal (ψ t))‖)
          atTop (nhds 0) := by
        have hyE : Tendsto (fun t ↦ dualToEuclid (dualFromLocal (ψ t)))
            atTop (nhds (dualToEuclid y_hat)) :=
          ((continuous_dualToEuclid N p).tendsto y_hat).comp hy_tend
        have hsub : Tendsto
            (fun t ↦ dualToEuclid y_hat - dualToEuclid (dualFromLocal (ψ t)))
            atTop (nhds 0) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := dualToEuclid y_hat)).sub hyE
        simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hsub.norm
      exact tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall hbound) hrhs)
    have hgap_tend : Tendsto
        (fun t ↦ lagrangian G X Y γ (w t) y_hat - lagrangian G X Y γ w_hat y_hat)
        atTop (nhds 0) := by
      have heq : (fun t ↦ lagrangian G X Y γ (w t) y_hat - lagrangian G X Y γ w_hat y_hat) =
          fun t ↦ (dualFunc G X Y γ M k (dualFromLocal (ψ t)) - dualFunc G X Y γ M k y_hat) +
            ∑ j : Fin p, dotProduct (G.lapMatrix ℝ *ᵥ featureVec (w t) j)
              (y_hat j - dualFromLocal (ψ t) j) := by
        funext t
        have hdiff := lagrangian_sub_lagrangian G X Y γ (w t) y_hat (dualFromLocal (ψ t))
        rw [(htraj t).2.1] at hdiff
        rw [hlag_yhat_eq]
        linarith
      rw [heq]
      have hφ_tend : Tendsto
          (fun t ↦ dualFunc G X Y γ M k (dualFromLocal (ψ t)) - dualFunc G X Y γ M k y_hat)
          atTop (nhds 0) := by
        simpa only [Function.comp_def, sub_self] using
          (((dualFunc_continuous G X Y γ hM k).tendsto y_hat).comp hy_tend).sub
            (tendsto_const_nhds (x := dualFunc G X Y γ M k y_hat))
      simpa only [add_zero] using hφ_tend.add hpert_tend
    have hsum_sq_tend : Tendsto
        (fun t ↦ ∑ i : Fin N, ∑ j : Fin p, (w t i j - w_hat i j) ^ 2) atTop (nhds 0) := by
      have hev_le : ∀ᶠ t : ℕ in atTop,
          ∑ i : Fin N, ∑ j : Fin p, (w t i j - w_hat i j) ^ 2 ≤
            (2 * γ * (N : ℝ)) *
              (lagrangian G X Y γ (w t) y_hat - lagrangian G X Y γ w_hat y_hat) := by
        filter_upwards [hev_s] with t hst
        have hwt_box : w t ∈ bigMBox M s_hat := hst ▸ (htraj t).1.2
        have hgrow := lagrangian_box_quadratic_growth G X Y γ hwt_box hfeas_hat.2.1 y_hat hmin_box
        have hmul := mul_le_mul_of_nonneg_left hgrow (by positivity : 0 ≤ 2 * γ * (N : ℝ))
        have hcancel : (2 * γ * (N : ℝ)) * (1 / (2 * γ * (N : ℝ))) = 1 := by
          field_simp [hγ.ne', hNpos.ne']
        linarith [show (2 * γ * (N : ℝ)) *
            ((1 / (2 * γ * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin p, (w t i j - w_hat i j) ^ 2) =
            ∑ i : Fin N, ∑ j : Fin p, (w t i j - w_hat i j) ^ 2 by
          rw [← mul_assoc, hcancel, one_mul]]
      have hrhs : Tendsto
          (fun t ↦ (2 * γ * (N : ℝ)) *
            (lagrangian G X Y γ (w t) y_hat - lagrangian G X Y γ w_hat y_hat))
          atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hgap_tend
      exact squeeze_zero'
        (Eventually.of_forall fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        hev_le hrhs
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have hsq_ij : Tendsto (fun t ↦ (w t i j - w_hat i j) ^ 2) atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun t ↦ ?_) hsum_sq_tend
      exact le_trans
        (Finset.single_le_sum (f := fun m : Fin p ↦ (w t i m - w_hat i m) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun r : Fin N ↦ ∑ m : Fin p, (w t r m - w_hat r m) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    have habs_ij : Tendsto (fun t ↦ |w t i j - w_hat i j|) atTop (nhds 0) := by
      have hsqrt := hsq_ij.sqrt
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.2 habs_ij

/-- Euclidean distance $\|w^i - w^j\|$ between the local regressors of the two endpoints of an
undirected edge $e \in E(\mathcal{G})$. -/
def edgeRegDiff {N p : ℕ} (w : Fin N → Fin p → ℝ) (e : Sym2 (Fin N)) : ℝ :=
  Sym2.lift ⟨fun i j : Fin N ↦ ‖w i - w j‖, fun i j ↦ norm_sub_rev (w i) (w j)⟩ e

@[simp]
lemma edgeRegDiff_mk {N p : ℕ} (w : Fin N → Fin p → ℝ) (i j : Fin N) :
    edgeRegDiff w s(i, j) = ‖w i - w j‖ :=
  rfl

/-- Asymptotic consensus of Algorithm 1 on a connected graph $\mathcal{G}$: for every
$\varepsilon > 0$, eventually every pair of agents satisfies $\|w^i_t - w^j_t\| \le \varepsilon$,
and when $E(\mathcal{G}) \neq \emptyset$ the average edge consensus error
$\frac{1}{\|E(\mathcal{G})\|} \sum_{(i, j) \in E(\mathcal{G})} \|w^i_t - w^j_t\|$ is eventually
at most $\varepsilon$. -/
theorem eventually_avgEdgeDiff_le_of_isDeslrTraj {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    {X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ}
    {Y : ∀ i : Fin N, Fin (n i) → ℝ} {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) {k : ℕ}
    {α : ℕ → ℝ} {ψ : ℕ → Fin N → Fin p → ℝ}
    {w s : ℕ → Fin N → Fin p → ℝ}
    (htraj : IsDeslrTraj G X Y γ M k α ψ w s)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t)
    (hα_not_sum : ¬ Summable α)
    (hα_sq_sum : Summable (fun t : ℕ ↦ α t ^ 2))
    {w_hat s_hat : Fin N → Fin p → ℝ}
    (hfeas_hat : IsQipFeasible G M k w_hat s_hat)
    (hopt_hat : qipObj X Y γ w_hat = qipOptVal G X Y γ M k)
    (hgap : ∃ y_star : Fin p → Fin N → ℝ,
      IsMaxOn (dualFunc G X Y γ M k) Set.univ y_star ∧
      dualFunc G X Y γ M k y_star = qipOptVal G X Y γ M k)
    (hdual_uniq : ∀ y_hat : Fin p → Fin N → ℝ,
      IsMaxOn (dualFunc G X Y γ M k) Set.univ y_hat →
      ∀ (w' s' : Fin N → Fin p → ℝ), (w', s') ∈ dualSubproblemSet M k →
        lagrangian G X Y γ w' y_hat = dualFunc G X Y γ M k y_hat → s' = s_hat)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ t : ℕ in atTop, ∀ i j : Fin N, ‖w t i - w t j‖ ≤ ε) ∧
      (G.edgeFinset.Nonempty →
        ∀ᶠ t : ℕ in atTop,
          (1 / (G.edgeFinset.card : ℝ)) * ∑ e ∈ G.edgeFinset, edgeRegDiff (w t) e ≤ ε) := by
  have hw_tend := tendsto_primal_of_isDeslrTraj hγ hM htraj hα_nonneg hα_not_sum hα_sq_sum
    hfeas_hat hopt_hat hgap hdual_uniq
  have hcons := (lapMatrix_mulVec_featureVec_eq_zero_iff hG w_hat).1 hfeas_hat.1
  have hpair : ∀ᶠ t : ℕ in atTop, ∀ i j : Fin N, ‖w t i - w t j‖ ≤ ε := by
    have hall : ∀ i : Fin N, ∀ᶠ t : ℕ in atTop, ‖w t i - w_hat i‖ ≤ ε / 2 := by
      intro i
      have hti : Tendsto (fun t ↦ w t i) atTop (nhds (w_hat i)) :=
        ((continuous_apply i).tendsto w_hat).comp hw_tend
      exact ((tendsto_iff_norm_sub_tendsto_zero.1 hti).eventually
        (Iio_mem_nhds (half_pos hε))).mono fun _ h ↦ h.le
    filter_upwards [eventually_all.2 hall] with t ht i j
    have hsplit : w t i - w t j = (w t i - w_hat i) - (w t j - w_hat j) := by
      rw [hcons i j]
      abel
    calc
      ‖w t i - w t j‖ ≤ ‖w t i - w_hat i‖ + ‖w t j - w_hat j‖ := by
        rw [hsplit]
        exact norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (ht i) (ht j)
      _ = ε := add_halves ε
  refine ⟨hpair, fun hE ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 hE)
  filter_upwards [hpair] with t ht
  have hsum_le : ∑ e ∈ G.edgeFinset, edgeRegDiff (w t) e ≤ (G.edgeFinset.card : ℝ) * ε := by
    calc
      ∑ e ∈ G.edgeFinset, edgeRegDiff (w t) e
        ≤ ∑ _ ∈ G.edgeFinset, ε := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ i j => exact ht i j
      _ = (G.edgeFinset.card : ℝ) * ε := by simp
  calc
    (1 / (G.edgeFinset.card : ℝ)) * ∑ e ∈ G.edgeFinset, edgeRegDiff (w t) e
      ≤ (1 / (G.edgeFinset.card : ℝ)) * ((G.edgeFinset.card : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ε := by field_simp [hcard_pos.ne']

/-- Cauchy property of each agent's local regressor sequence $\{w^i_t\}_{t \ge 0}$ along Algorithm 1
(Remark 1). -/
theorem cauchySeq_agent_of_isDeslrTraj {N p : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {X : ∀ i : Fin N, Matrix (Fin (n i)) (Fin p) ℝ}
    {Y : ∀ i : Fin N, Fin (n i) → ℝ} {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) {k : ℕ}
    {α : ℕ → ℝ} {ψ : ℕ → Fin N → Fin p → ℝ}
    {w s : ℕ → Fin N → Fin p → ℝ}
    (htraj : IsDeslrTraj G X Y γ M k α ψ w s)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t)
    (hα_not_sum : ¬ Summable α)
    (hα_sq_sum : Summable (fun t : ℕ ↦ α t ^ 2))
    {w_hat s_hat : Fin N → Fin p → ℝ}
    (hfeas_hat : IsQipFeasible G M k w_hat s_hat)
    (hopt_hat : qipObj X Y γ w_hat = qipOptVal G X Y γ M k)
    (hgap : ∃ y_star : Fin p → Fin N → ℝ,
      IsMaxOn (dualFunc G X Y γ M k) Set.univ y_star ∧
      dualFunc G X Y γ M k y_star = qipOptVal G X Y γ M k)
    (hdual_uniq : ∀ y_hat : Fin p → Fin N → ℝ,
      IsMaxOn (dualFunc G X Y γ M k) Set.univ y_hat →
      ∀ (w' s' : Fin N → Fin p → ℝ), (w', s') ∈ dualSubproblemSet M k →
        lagrangian G X Y γ w' y_hat = dualFunc G X Y γ M k y_hat → s' = s_hat)
    (i : Fin N) :
    CauchySeq (fun t : ℕ ↦ w t i) :=
  (((continuous_apply i).tendsto w_hat).comp
    (tendsto_primal_of_isDeslrTraj hγ hM htraj hα_nonneg hα_not_sum hα_sq_sum
      hfeas_hat hopt_hat hgap hdual_uniq)).cauchySeq

end ConsensusConvergence

end Papers.arxiv_2204_00529
