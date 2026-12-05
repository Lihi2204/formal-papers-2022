module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.Model
public import Papers.arxiv_2204_09787.Bridge

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Linear Kernel POMDPs and Tabular Embeddings

This module formalizes the linear kernel POMDP candidate class (`Definition \ref{linearpomdp-def}`),
establishes structural integrability and pointwise bounds together with the specialized bridge
property (`LinearKernelPOMDP.bridge_property`), and proves that all tabular POMDPs embed into
linear kernel POMDPs (`Lemma \ref{1}`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.LinearKernelPOMDP`: linear kernel POMDP model class.
* `Papers.arxiv_2204_09787.LinearKernelPOMDP.integrable_prefixJointDensity_mul_trans`,
  `Papers.arxiv_2204_09787.LinearKernelPOMDP.bridge_property`: structural bounds and automatic
  discharge of the bridge property prefix-transition integrability hypothesis.
* `Papers.arxiv_2204_09787.TabularKernelCandidate`,
  `Papers.arxiv_2204_09787.tabularEpisodicPOMDP`,
  `Papers.arxiv_2204_09787.LinearKernelPOMDP.ofCountingPOMDP`,
  `Papers.arxiv_2204_09787.tabularLinearKernelPOMDP`,
  `Papers.arxiv_2204_09787.tabularLinearKernelPOMDP_universal`: embedding of all tabular POMDPs
  with a given horizon, initial law, reward, and initialization kernels into `LinearKernelPOMDP`.

## Source correspondence

* `appendix.tex` §A (, Definition `\ref{linearpomdp-def}`, Lemma `\ref{1}`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set Matrix
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2204_09787

open scoped EpisodicPOMDP

/-! ### Linear Kernel POMDP Model (`Definition \ref{linearpomdp-def}`) -/

/-- A linear kernel POMDP candidate class whose transition and emission densities factorize as
$\mathcal{T}^\theta_h(s' \mid s, a) = u(s')^\top M^\theta_{h, a} v(s)$ and
$\mathcal{E}^\theta_h(o \mid s) = q(o)^\top g^\theta_h(s)$ over nonnegative basis features
with $\mu \in \mathrm{conh}(u)$. -/
structure LinearKernelPOMDP (S O A Θ : Type*)
    [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A] where
  /-- Underlying episodic POMDP model. -/
  M : EpisodicPOMDP S O A Θ
  /-- State left-factor dimension $d_u$. -/
  du : ℕ
  /-- State right-factor dimension $d_v$. -/
  dv : ℕ
  /-- Observation feature dimension $d_q$. -/
  dq : ℕ
  /-- Positivity $0 < d_u$. -/
  du_pos : 0 < du
  /-- Positivity $0 < d_v$. -/
  dv_pos : 0 < dv
  /-- Positivity $0 < d_q$. -/
  dq_pos : 0 < dq
  /-- State left-factor densities $\{[u(\cdot)]_i\}_{i=1}^{d_u} \subset \Delta(\mathcal{S})$. -/
  u : Fin du → S → ℝ
  /-- Measurability of each $[u(\cdot)]_i$. -/
  measurable_u : ∀ i, Measurable (u i)
  /-- Nonnegativity of each $[u(\cdot)]_i$. -/
  u_nonneg : ∀ i s, 0 ≤ u i s
  /-- Normalization $\int_{\mathcal{S}} [u(s)]_i\,d\mu_{\mathcal{S}}(s) = 1$. -/
  u_integral : ∀ i, ∫ s, u i s ∂M.μS = 1
  /-- State right-factor features $v : \mathcal{S} \to \mathbb{R}_{\ge 0}^{d_v}$. -/
  v : Fin dv → S → ℝ
  /-- Measurability of each $[v(\cdot)]_j$. -/
  measurable_v : ∀ j, Measurable (v j)
  /-- Nonnegativity of each $[v(\cdot)]_j$. -/
  v_nonneg : ∀ j s, 0 ≤ v j s
  /-- Observation basis densities $\{[q(\cdot)]_\ell\}_{\ell=1}^{d_q} \subset
  \Delta(\mathcal{O})$. -/
  q : Fin dq → O → ℝ
  /-- Measurability of each $[q(\cdot)]_\ell$. -/
  measurable_q : ∀ l, Measurable (q l)
  /-- Nonnegativity of each $[q(\cdot)]_\ell$. -/
  q_nonneg : ∀ l o, 0 ≤ q l o
  /-- Normalization $\int_{\mathcal{O}} [q(o)]_\ell\,d\mu_{\mathcal{O}}(o) = 1$. -/
  q_integral : ∀ l, ∫ o, q l o ∂M.μO = 1
  /-- Transition core matrix $M^\theta_{h, a} \in \mathbb{R}_{\ge 0}^{d_u \times d_v}$. -/
  Mmat : Θ → ℕ → A → Matrix (Fin du) (Fin dv) ℝ
  /-- Nonnegativity of entries $[M^\theta_{h, a}]_{i, j} \ge 0$. -/
  Mmat_nonneg : ∀ θ h a i j, 0 ≤ Mmat θ h a i j
  /-- Emission feature maps $g^\theta_h : \mathcal{S} \to \mathbb{R}_{\ge 0}^{d_q}$. -/
  g : Θ → ℕ → S → Fin dq → ℝ
  /-- Measurability of $s \mapsto [g^\theta_h(s)]_\ell$. -/
  measurable_g : ∀ θ h l, Measurable (fun s ↦ g θ h s l)
  /-- Nonnegativity of $[g^\theta_h(s)]_\ell \ge 0$. -/
  g_nonneg : ∀ θ h s l, 0 ≤ g θ h s l
  /-- Initial density membership $\mu \in \mathrm{conh}(\{[u(\cdot)]_i\}_{i=1}^{d_u})$. -/
  init_mem_hull : M.initDensity ∈ convexHull ℝ (Set.range u)
  /-- Bilinear transition density identity $\mathcal{T}^\theta_h(s' \mid s, a) =
  u(s')^\top M^\theta_{h, a} v(s)$. -/
  trans_eq : ∀ θ h s' s a,
    M.transDensity θ h s' s a = ∑ i, ∑ j, u i s' * (Mmat θ h a i j * v j s)
  /-- Linear emission density identity $\mathcal{E}^\theta_h(o \mid s) =
  q(o)^\top g^\theta_h(s)$. -/
  emit_eq : ∀ θ h o s, M.emitDensity θ h o s = ∑ l, q l o * g θ h s l

namespace LinearKernelPOMDP

section StructuralBounds

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (LK : LinearKernelPOMDP S O A Θ)

private lemma integrable_mul_of_nonneg_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f b : X → ℝ} (hf : Integrable f μ) (hb_meas : AEStronglyMeasurable b μ)
    (hb_nn : ∀ x, 0 ≤ b x) {C : ℝ} (hb_le : ∀ x, b x ≤ C) :
    Integrable (fun x ↦ f x * b x) μ := by
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hb_meas)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nn x), Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb_le x) (abs_nonneg _)

/-- Integrability of each state basis density $[u(\cdot)]_i$ with respect to $\mu_{\mathcal{S}}$. -/
lemma integrable_u (i : Fin LK.du) : Integrable (LK.u i) LK.M.μS :=
  integrable_of_integral_eq_one (LK.u_integral i)

/-- Integrability of each observation basis density $[q(\cdot)]_\ell$ with respect to
$\mu_{\mathcal{O}}$. -/
lemma integrable_q (l : Fin LK.dq) : Integrable (LK.q l) LK.M.μO :=
  integrable_of_integral_eq_one (LK.q_integral l)

/-- Emission weights sum to $1$: $\sum_{\ell=1}^{d_q} [g^\theta_h(s)]_\ell = 1$. -/
lemma sum_g_eq_one (θ : Θ) (h : ℕ) (s : S) : ∑ l, LK.g θ h s l = 1 := by
  have hint : ∀ l ∈ Finset.univ, Integrable (fun o ↦ LK.g θ h s l * LK.q l o) LK.M.μO :=
    fun l _ ↦ (LK.integrable_q l).const_mul _
  calc ∑ l, LK.g θ h s l
      = ∑ l, LK.g θ h s l * ∫ o, LK.q l o ∂LK.M.μO :=
        Finset.sum_congr rfl fun l _ ↦ by rw [LK.q_integral l, mul_one]
    _ = ∑ l, ∫ o, LK.g θ h s l * LK.q l o ∂LK.M.μO :=
        Finset.sum_congr rfl fun l _ ↦ (integral_const_mul _ _).symm
    _ = ∫ o, ∑ l, LK.g θ h s l * LK.q l o ∂LK.M.μO :=
        (integral_finsetSum Finset.univ hint).symm
    _ = ∫ o, LK.M.emitDensity θ h o s ∂LK.M.μO := by
        refine integral_congr_ae (ae_of_all _ fun o ↦ ?_)
        dsimp only; rw [LK.emit_eq]
        exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    _ = 1 := LK.M.emit_integral θ h s

/-- Componentwise upper bound $[g^\theta_h(s)]_\ell \le 1$. -/
lemma g_le_one (θ : Θ) (h : ℕ) (s : S) (l : Fin LK.dq) : LK.g θ h s l ≤ 1 :=
  (Finset.single_le_sum (fun l' _ ↦ LK.g_nonneg θ h s l') (Finset.mem_univ l)).trans
    (LK.sum_g_eq_one θ h s).le

/-- Pointwise bound $\mathcal{E}^\theta_h(o \mid s) \le \sum_{\ell=1}^{d_q} [q(o)]_\ell$. -/
lemma emitDensity_le_sum_q (θ : Θ) (h : ℕ) (o : O) (s : S) :
    LK.M.emitDensity θ h o s ≤ ∑ l, LK.q l o := by
  rw [LK.emit_eq]
  exact Finset.sum_le_sum fun l _ ↦
    mul_le_of_le_one_right (LK.q_nonneg l o) (LK.g_le_one θ h s l)

/-- Any $\mu_{\mathcal{S}}$-integrable function remains integrable when multiplied by
$s \mapsto \mathcal{E}^\theta_h(o \mid s)$. -/
lemma integrable_mul_emitDensity {f : S → ℝ} (hf : Integrable f LK.M.μS)
    (θ : Θ) (h : ℕ) (o : O) :
    Integrable (fun s ↦ f s * LK.M.emitDensity θ h o s) LK.M.μS :=
  integrable_mul_of_nonneg_le hf
    ((LK.M.measurable_emit θ h).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (fun s ↦ LK.M.emit_nonneg θ h o s) (fun s ↦ LK.emitDensity_le_sum_q θ h o s)

/-- Total transition weight identity
$\sum_{i=1}^{d_u} \sum_{j=1}^{d_v} [M^\theta_{h, a}]_{i, j} [v(s)]_j = 1$. -/
lemma sum_Mmat_mul_v_eq_one (θ : Θ) (h : ℕ) (a : A) (s : S) :
    ∑ i, ∑ j, LK.Mmat θ h a i j * LK.v j s = 1 := by
  have hint : ∀ i ∈ Finset.univ,
      Integrable (fun s' ↦ LK.u i s' * ∑ j, LK.Mmat θ h a i j * LK.v j s) LK.M.μS :=
    fun i _ ↦ (LK.integrable_u i).mul_const _
  calc ∑ i, ∑ j, LK.Mmat θ h a i j * LK.v j s
      = ∑ i, (∫ s', LK.u i s' ∂LK.M.μS) * ∑ j, LK.Mmat θ h a i j * LK.v j s :=
        Finset.sum_congr rfl fun i _ ↦ by rw [LK.u_integral i, one_mul]
    _ = ∑ i, ∫ s', LK.u i s' * ∑ j, LK.Mmat θ h a i j * LK.v j s ∂LK.M.μS :=
        Finset.sum_congr rfl fun i _ ↦ (integral_mul_const _ _).symm
    _ = ∫ s', ∑ i, LK.u i s' * ∑ j, LK.Mmat θ h a i j * LK.v j s ∂LK.M.μS :=
        (integral_finsetSum Finset.univ hint).symm
    _ = ∫ s', LK.M.transDensity θ h s' s a ∂LK.M.μS := by
        refine integral_congr_ae (ae_of_all _ fun s' ↦ ?_)
        dsimp only; rw [LK.trans_eq]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = 1 := LK.M.trans_integral θ h s a

/-- Row-wise transition bound $\sum_{j=1}^{d_v} [M^\theta_{h, a}]_{i, j} [v(s)]_j \le 1$. -/
lemma sum_Mmat_mul_v_le_one (θ : Θ) (h : ℕ) (a : A) (s : S) (i : Fin LK.du) :
    ∑ j, LK.Mmat θ h a i j * LK.v j s ≤ 1 :=
  (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (LK.Mmat_nonneg θ h a i' j) (LK.v_nonneg j s)) (Finset.mem_univ i)).trans
    (LK.sum_Mmat_mul_v_eq_one θ h a s).le

/-- Entrywise transition bound $[M^\theta_{h, a}]_{i, j} [v(s)]_j \le 1$. -/
lemma Mmat_mul_v_le_one (θ : Θ) (h : ℕ) (a : A) (s : S) (i : Fin LK.du) (j : Fin LK.dv) :
    LK.Mmat θ h a i j * LK.v j s ≤ 1 :=
  (Finset.single_le_sum (fun j' _ ↦ mul_nonneg (LK.Mmat_nonneg θ h a i j') (LK.v_nonneg j' s))
    (Finset.mem_univ j)).trans (LK.sum_Mmat_mul_v_le_one θ h a s i)

/-- Uniform upper bound $\mathcal{T}^\theta_h(s' \mid s, a) \le \sum_{i=1}^{d_u} [u(s')]_i$. -/
lemma transDensity_le_sum_u (θ : Θ) (h : ℕ) (s' s : S) (a : A) :
    LK.M.transDensity θ h s' s a ≤ ∑ i, LK.u i s' := by
  rw [LK.trans_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (LK.u_nonneg i s') (LK.sum_Mmat_mul_v_le_one θ h a s i)

/-- Whenever some $[M^\theta_{h, a}]_{i, j} > 0$, the feature $[v(\cdot)]_j$ is uniformly
bounded by $[M^\theta_{h, a}]_{i, j}^{-1}$. -/
lemma v_le_inv_of_Mmat_pos {θ : Θ} {h : ℕ} {a : A} {i : Fin LK.du} {j : Fin LK.dv}
    (hpos : 0 < LK.Mmat θ h a i j) (s : S) :
    LK.v j s ≤ (LK.Mmat θ h a i j)⁻¹ := by
  have hmul : LK.Mmat θ h a i j * LK.v j s ≤ 1 := LK.Mmat_mul_v_le_one θ h a s i j
  calc LK.v j s
      = (LK.Mmat θ h a i j)⁻¹ * (LK.Mmat θ h a i j * LK.v j s) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (LK.Mmat θ h a i j)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
    _ = (LK.Mmat θ h a i j)⁻¹ := mul_one _

/-- Whenever column $j$ of some $M^\theta_{h, a}$ has a positive entry, the product
$[u(\cdot)]_i [v(\cdot)]_j$ is $\mu_{\mathcal{S}}$-integrable for every $i$. -/
lemma integrable_u_mul_v_of_Mmat_pos {θ : Θ} {h : ℕ} {a : A} {i₂ : Fin LK.du} {j : Fin LK.dv}
    (hpos : 0 < LK.Mmat θ h a i₂ j) (i : Fin LK.du) :
    Integrable (fun s ↦ LK.u i s * LK.v j s) LK.M.μS :=
  integrable_mul_of_nonneg_le (LK.integrable_u i) (LK.measurable_v j).aestronglyMeasurable
    (LK.v_nonneg j) (LK.v_le_inv_of_Mmat_pos hpos)

/-- Measurability of `prefixJointDensity θ k τ` for every step `k` and prefix history `τ`. -/
lemma measurable_prefixJointDensity (θ : Θ) :
    ∀ (k : ℕ) (τ : FullHist O A k), Measurable (LK.M.prefixJointDensity θ k τ)
  | 0, τ => by
    have heq : LK.M.prefixJointDensity θ 0 τ = fun _ ↦ 1 :=
      funext (LK.M.prefixJointDensity_zero θ τ)
    rw [heq]
    exact measurable_const
  | 1, τ => by
    have heq : LK.M.prefixJointDensity θ 1 τ =
        fun s ↦ LK.M.initDensity s * LK.M.emitDensity θ 1 (τ.obs 0) s :=
      funext (LK.M.prefixJointDensity_one θ τ)
    rw [heq]
    exact LK.M.measurable_init.mul
      ((LK.M.measurable_emit θ 1).comp (measurable_const.prodMk measurable_id))
  | h + 2, τ => by
    let τ_prev : FullHist O A (h + 1) := ⟨Fin.init τ.obs, fun i ↦ τ.acts i.castSucc⟩
    have heq : LK.M.prefixJointDensity θ (h + 2) τ =
        fun s' ↦ (∫ s, LK.M.prefixJointDensity θ (h + 1) τ_prev s *
            LK.M.transDensity θ (h + 1) s' s (τ.acts (Fin.last h)) ∂LK.M.μS) *
          LK.M.emitDensity θ (h + 2) τ.lastObs s' :=
      funext (LK.M.prefixJointDensity_succ_succ θ h τ)
    rw [heq]
    have hker : Measurable (fun p : S × S ↦
        LK.M.prefixJointDensity θ (h + 1) τ_prev p.2 *
          LK.M.transDensity θ (h + 1) p.1 p.2 (τ.acts (Fin.last h))) :=
      ((measurable_prefixJointDensity θ (h + 1) τ_prev).comp measurable_snd).mul
        (LK.M.measurable_trans θ (h + 1) (τ.acts (Fin.last h)))
    exact hker.stronglyMeasurable.integral_prod_right'.measurable.mul
      ((LK.M.measurable_emit θ (h + 2)).comp (measurable_const.prodMk measurable_id))

/-- Integrability of `prefixJointDensity θ k τ` with respect to $\mu_{\mathcal{S}}$ for every
$k \ge 1$ and full history $\tau$. -/
lemma integrable_prefixJointDensity (θ : Θ) :
    ∀ (k : ℕ) (_ : 1 ≤ k) (τ : FullHist O A k),
      Integrable (LK.M.prefixJointDensity θ k τ) LK.M.μS
  | 0, hk, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, τ => by
    have heq : LK.M.prefixJointDensity θ 1 τ =
        fun s ↦ LK.M.initDensity s * LK.M.emitDensity θ 1 (τ.obs 0) s :=
      funext (LK.M.prefixJointDensity_one θ τ)
    rw [heq]
    exact LK.integrable_mul_emitDensity (integrable_of_integral_eq_one LK.M.init_integral)
      θ 1 (τ.obs 0)
  | h + 2, _, τ => by
    let τ_prev : FullHist O A (h + 1) := ⟨Fin.init τ.obs, fun i ↦ τ.acts i.castSucc⟩
    let a_prev := τ.acts (Fin.last h)
    have hprev_int : Integrable (LK.M.prefixJointDensity θ (h + 1) τ_prev) LK.M.μS :=
      integrable_prefixJointDensity θ (h + 1) (Nat.succ_pos h) τ_prev
    let C := ∫ s, LK.M.prefixJointDensity θ (h + 1) τ_prev s ∂LK.M.μS
    have hsum_u : Integrable (fun s' ↦ C * ∑ i, LK.u i s') LK.M.μS :=
      (integrable_finsetSum Finset.univ fun i _ ↦ LK.integrable_u i).const_mul C
    have hker : Measurable (fun p : S × S ↦
        LK.M.prefixJointDensity θ (h + 1) τ_prev p.2 *
          LK.M.transDensity θ (h + 1) p.1 p.2 a_prev) :=
      ((LK.measurable_prefixJointDensity θ (h + 1) τ_prev).comp measurable_snd).mul
        (LK.M.measurable_trans θ (h + 1) a_prev)
    have hint_mid : Integrable (fun s' ↦
        ∫ s, LK.M.prefixJointDensity θ (h + 1) τ_prev s *
          LK.M.transDensity θ (h + 1) s' s a_prev ∂LK.M.μS) LK.M.μS := by
      refine hsum_u.mono'
        hker.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
        (ae_of_all _ fun s' ↦ ?_)
      have hnn : 0 ≤ ∫ s, LK.M.prefixJointDensity θ (h + 1) τ_prev s *
          LK.M.transDensity θ (h + 1) s' s a_prev ∂LK.M.μS :=
        integral_nonneg fun s ↦ mul_nonneg (LK.M.prefixJointDensity_nonneg θ (h + 1) τ_prev s)
          (LK.M.trans_nonneg θ (h + 1) s' s a_prev)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hmul_int : Integrable (fun s ↦ LK.M.prefixJointDensity θ (h + 1) τ_prev s *
          LK.M.transDensity θ (h + 1) s' s a_prev) LK.M.μS :=
        integrable_mul_of_nonneg_le hprev_int
          ((LK.M.measurable_trans θ (h + 1) a_prev).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (fun s ↦ LK.M.trans_nonneg θ (h + 1) s' s a_prev)
          (fun s ↦ LK.transDensity_le_sum_u θ (h + 1) s' s a_prev)
      calc ∫ s, LK.M.prefixJointDensity θ (h + 1) τ_prev s *
              LK.M.transDensity θ (h + 1) s' s a_prev ∂LK.M.μS
          ≤ ∫ s, LK.M.prefixJointDensity θ (h + 1) τ_prev s * ∑ i, LK.u i s' ∂LK.M.μS :=
            integral_mono hmul_int (hprev_int.mul_const _) fun s ↦ mul_le_mul_of_nonneg_left
              (LK.transDensity_le_sum_u θ (h + 1) s' s a_prev)
              (LK.M.prefixJointDensity_nonneg θ (h + 1) τ_prev s)
        _ = C * ∑ i, LK.u i s' := integral_mul_const _ _
    have heq : LK.M.prefixJointDensity θ (h + 2) τ =
        fun s' ↦ (∫ s, LK.M.prefixJointDensity θ (h + 1) τ_prev s *
            LK.M.transDensity θ (h + 1) s' s a_prev ∂LK.M.μS) *
          LK.M.emitDensity θ (h + 2) τ.lastObs s' :=
      funext (LK.M.prefixJointDensity_succ_succ θ h τ)
    rw [heq]
    exact LK.integrable_mul_emitDensity hint_mid θ (h + 2) τ.lastObs

/-- Automatic verification of the prefix-transition integrability condition required by
`EpisodicPOMDP.condStateGivenSigma_mem_span` and `EpisodicPOMDP.bridge_property`. -/
lemma integrable_prefixJointDensity_mul_trans (θ : Θ) (m : ℕ) (σ : PreActionHist O A (m + 1))
    (s' : S) :
    Integrable (fun s ↦
      LK.M.prefixJointDensity θ (m + 1) ⟨σ.obs, fun i ↦ σ.acts i.castSucc⟩ s *
        LK.M.transDensity θ (m + 1) s' s (σ.acts (Fin.last m))) LK.M.μS :=
  integrable_mul_of_nonneg_le
    (LK.integrable_prefixJointDensity θ (m + 1) (Nat.succ_pos m)
      ⟨σ.obs, fun i ↦ σ.acts i.castSucc⟩)
    ((LK.M.measurable_trans θ (m + 1) (σ.acts (Fin.last m))).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (fun s ↦ LK.M.trans_nonneg θ (m + 1) s' s (σ.acts (Fin.last m)))
    (fun s ↦ LK.transDensity_le_sum_u θ (m + 1) s' s (σ.acts (Fin.last m)))

/-- Bridge Property specialized to a `LinearKernelPOMDP`, discharging the prefix-transition
integrability hypothesis automatically. -/
theorem bridge_property {ds do_ : ℕ} {A1 : LK.M.HasLinearApprox ds do_}
    (A2 : LK.M.HasInvertibleEmission A1) {θ : Θ} {h : ℕ} (hle : h + 1 ≤ LK.M.H)
    (σ : PreActionHist O A h) (s : S) :
    ∫ o, A2.Z θ (h + 1) s o * LK.M.condObsGivenSigma θ h σ o ∂LK.M.μO =
      LK.M.condStateGivenSigma θ h σ s :=
  LK.M.bridge_property A2 hle σ (fun m hm s' ↦ by
    subst hm
    exact LK.integrable_prefixJointDensity_mul_trans θ m σ s') s

end StructuralBounds

end LinearKernelPOMDP

/-! ### Tabular POMDPs as Linear Kernel POMDPs (`Lemma \ref{1}`) -/

section TabularPOMDP

/-- Candidate class parameterizing all valid tabular state-transition and observation-emission
kernel pairs $(\tilde{\mathcal{T}}, \tilde{\mathcal{E}})$ matching the known initialization
kernels $(\mathcal{T}_1, \mathcal{E}_1, \mathcal{E}_2)$. -/
@[ext]
structure TabularKernelCandidate (S O A : Type*) [Fintype S] [Fintype O]
    (T₁ : S → S → A → ℝ) (E₁ E₂ : O → S → ℝ) where
  /-- State transition probabilities $\tilde{\mathcal{T}}_h(s' \mid s, a)$. -/
  T : ℕ → S → S → A → ℝ
  /-- Nonnegativity of transitions. -/
  T_nonneg : ∀ h s' s a, 0 ≤ T h s' s a
  /-- Normalization $\sum_{s'} \tilde{\mathcal{T}}_h(s' \mid s, a) = 1$. -/
  T_sum : ∀ h s a, ∑ s', T h s' s a = 1
  /-- Known step-1 transition kernel. -/
  T_one : T 1 = T₁
  /-- Observation emission probabilities $\tilde{\mathcal{E}}_h(o \mid s)$. -/
  E : ℕ → O → S → ℝ
  /-- Nonnegativity of emissions. -/
  E_nonneg : ∀ h o s, 0 ≤ E h o s
  /-- Normalization $\sum_o \tilde{\mathcal{E}}_h(o \mid s) = 1$. -/
  E_sum : ∀ h s, ∑ o, E h o s = 1
  /-- Known step-1 emission kernel. -/
  E_one : E 1 = E₁
  /-- Known step-2 emission kernel. -/
  E_two : E 2 = E₂

/-- Episodic POMDP built from all valid tabular kernel candidates over finite spaces `S` and `O`
with counting reference measures. -/
def tabularEpisodicPOMDP {S O A : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    EpisodicPOMDP S O A (TabularKernelCandidate S O A T₁ E₁ E₂) where
  μS := Measure.count
  μO := Measure.count
  sigmaFinite_μS := inferInstance
  sigmaFinite_μO := inferInstance
  H := H
  H_pos := H_pos
  initDensity := initDensity
  measurable_init := measurable_of_finite _
  init_nonneg := init_nonneg
  init_integral := by rw [integral_count]; exact init_sum
  transDensity := fun θ h s' s a ↦ θ.T h s' s a
  measurable_trans := fun _ _ _ ↦ measurable_of_finite _
  trans_nonneg := fun θ h s' s a ↦ θ.T_nonneg h s' s a
  trans_integral := fun θ h s a ↦ by rw [integral_count]; exact θ.T_sum h s a
  emitDensity := fun θ h o s ↦ θ.E h o s
  measurable_emit := fun _ _ ↦ measurable_of_finite _
  emit_nonneg := fun θ h o s ↦ θ.E_nonneg h o s
  emit_integral := fun θ h s ↦ by rw [integral_count]; exact θ.E_sum h s
  reward := reward
  measurable_reward := measurable_reward
  reward_nonneg := reward_nonneg
  reward_le_one := reward_le_one
  thetaStar := thetaStar
  trans_one_eq := fun θ ↦ by rw [θ.T_one, thetaStar.T_one]
  emit_one_eq := fun θ ↦ by rw [θ.E_one, thetaStar.E_one]
  emit_two_eq := fun θ ↦ by rw [θ.E_two, thetaStar.E_two]

@[simp]
lemma tabularEpisodicPOMDP_μS {S O A : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    (tabularEpisodicPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
      reward_nonneg reward_le_one thetaStar).μS = Measure.count := by rfl

@[simp]
lemma tabularEpisodicPOMDP_μO {S O A : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    (tabularEpisodicPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
      reward_nonneg reward_le_one thetaStar).μO = Measure.count := by rfl

@[simp]
lemma tabularEpisodicPOMDP_H {S O A : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    (tabularEpisodicPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
      reward_nonneg reward_le_one thetaStar).H = H := by rfl

@[simp]
lemma tabularEpisodicPOMDP_emitDensity {S O A : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    (tabularEpisodicPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
      reward_nonneg reward_le_one thetaStar).emitDensity = fun θ h o s ↦ θ.E h o s := by rfl

@[simp]
lemma tabularEpisodicPOMDP_thetaStar {S O A : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    (tabularEpisodicPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
      reward_nonneg reward_le_one thetaStar).thetaStar = thetaStar := by rfl

private lemma mem_convexHull_range_of_sum_smul {X ι : Type*} [Fintype ι]
    (f : ι → X → ℝ) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    (fun x ↦ ∑ i, w i * f i x) ∈ convexHull ℝ (Set.range f) := by
  have heq : (fun x ↦ ∑ i, w i * f i x) = ∑ i, w i • f i := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact (convex_convexHull ℝ (Set.range f)).sum_mem (fun i _ ↦ hw_nn i) hw_sum
    (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)

/-- Any finite-state, finite-observation episodic POMDP whose reference measures are counting
measures admits a canonical `LinearKernelPOMDP` representation via one-hot state and
observation indicator features (`du = dv = |S|`, `dq = |O|`). -/
def LinearKernelPOMDP.ofCountingPOMDP {S O A Θ : Type*}
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype O] [Nonempty O] [MeasurableSpace O] [MeasurableSingletonClass O]
    [MeasurableSpace A] (M : EpisodicPOMDP S O A Θ)
    (hμS : M.μS = Measure.count) (hμO : M.μO = Measure.count) :
    LinearKernelPOMDP S O A Θ := by
  classical
  let eS := Fintype.equivFin S
  let eO := Fintype.equivFin O
  refine
    { M := M
      du := Fintype.card S
      dv := Fintype.card S
      dq := Fintype.card O
      du_pos := Fintype.card_pos
      dv_pos := Fintype.card_pos
      dq_pos := Fintype.card_pos
      u := fun i s ↦ if s = eS.symm i then 1 else 0
      measurable_u := fun _ ↦ measurable_of_finite _
      u_nonneg := fun i s ↦ by split_ifs <;> norm_num
      u_integral := fun i ↦ by rw [hμS, integral_count]; simp
      v := fun j s ↦ if s = eS.symm j then 1 else 0
      measurable_v := fun _ ↦ measurable_of_finite _
      v_nonneg := fun j s ↦ by split_ifs <;> norm_num
      q := fun l o ↦ if o = eO.symm l then 1 else 0
      measurable_q := fun _ ↦ measurable_of_finite _
      q_nonneg := fun l o ↦ by split_ifs <;> norm_num
      q_integral := fun l ↦ by rw [hμO, integral_count]; simp
      Mmat := fun θ h a i j ↦ M.transDensity θ h (eS.symm i) (eS.symm j) a
      Mmat_nonneg := fun θ h a i j ↦ M.trans_nonneg θ h _ _ a
      g := fun θ h s l ↦ M.emitDensity θ h (eO.symm l) s
      measurable_g := fun _ _ _ ↦ measurable_of_finite _
      g_nonneg := fun θ h s l ↦ M.emit_nonneg θ h _ s
      init_mem_hull := ?_
      trans_eq := ?_
      emit_eq := ?_ }
  · have hi := M.init_integral
    rw [hμS, integral_count] at hi
    have hsum : ∑ i : Fin (Fintype.card S), M.initDensity (eS.symm i) = 1 :=
      (eS.symm.sum_comp M.initDensity).trans hi
    have hfun : M.initDensity = fun s ↦ ∑ i : Fin (Fintype.card S),
        M.initDensity (eS.symm i) * (if s = eS.symm i then 1 else 0) := by
      ext s; rw [← Equiv.sum_comp eS]; simp
    rw [hfun]
    exact mem_convexHull_range_of_sum_smul
      (fun i s ↦ if s = eS.symm i then (1 : ℝ) else 0)
      (fun i ↦ M.initDensity (eS.symm i)) (fun i ↦ M.init_nonneg _) hsum
  · intro θ h s' s a
    rw [← Equiv.sum_comp eS]
    simp only [Equiv.symm_apply_apply]
    simp_rw [← Equiv.sum_comp eS]
    simp
  · intro θ h o s
    rw [← Equiv.sum_comp eO]
    simp

@[simp]
lemma LinearKernelPOMDP.ofCountingPOMDP_M {S O A Θ : Type*}
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype O] [Nonempty O] [MeasurableSpace O] [MeasurableSingletonClass O]
    [MeasurableSpace A] (M : EpisodicPOMDP S O A Θ)
    (hμS : M.μS = Measure.count) (hμO : M.μO = Measure.count) :
    (LinearKernelPOMDP.ofCountingPOMDP M hμS hμO).M = M := by rfl

@[simp]
lemma LinearKernelPOMDP.ofCountingPOMDP_du {S O A Θ : Type*}
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype O] [Nonempty O] [MeasurableSpace O] [MeasurableSingletonClass O]
    [MeasurableSpace A] (M : EpisodicPOMDP S O A Θ)
    (hμS : M.μS = Measure.count) (hμO : M.μO = Measure.count) :
    (LinearKernelPOMDP.ofCountingPOMDP M hμS hμO).du = Fintype.card S := by rfl

@[simp]
lemma LinearKernelPOMDP.ofCountingPOMDP_dv {S O A Θ : Type*}
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype O] [Nonempty O] [MeasurableSpace O] [MeasurableSingletonClass O]
    [MeasurableSpace A] (M : EpisodicPOMDP S O A Θ)
    (hμS : M.μS = Measure.count) (hμO : M.μO = Measure.count) :
    (LinearKernelPOMDP.ofCountingPOMDP M hμS hμO).dv = Fintype.card S := by rfl

@[simp]
lemma LinearKernelPOMDP.ofCountingPOMDP_dq {S O A Θ : Type*}
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype O] [Nonempty O] [MeasurableSpace O] [MeasurableSingletonClass O]
    [MeasurableSpace A] (M : EpisodicPOMDP S O A Θ)
    (hμS : M.μS = Measure.count) (hμO : M.μO = Measure.count) :
    (LinearKernelPOMDP.ofCountingPOMDP M hμS hμO).dq = Fintype.card O := by rfl

/-- Linear kernel POMDP structure on the candidate class of all valid tabular POMDPs with fixed
finite nonempty state and observation spaces, horizon, initial distribution, reward, and
initialization kernels. -/
def tabularLinearKernelPOMDP {S O A : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [Nonempty O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    LinearKernelPOMDP S O A (TabularKernelCandidate S O A T₁ E₁ E₂) :=
  LinearKernelPOMDP.ofCountingPOMDP
    (tabularEpisodicPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
      reward_nonneg reward_le_one thetaStar) rfl rfl

@[simp]
lemma tabularLinearKernelPOMDP_M {S O A : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [Nonempty O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    (tabularLinearKernelPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
      reward_nonneg reward_le_one thetaStar).M =
      tabularEpisodicPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
        reward_nonneg reward_le_one thetaStar := by rfl

@[simp]
lemma tabularLinearKernelPOMDP_du {S O A : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [Nonempty O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    (tabularLinearKernelPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
      reward_nonneg reward_le_one thetaStar).du = Fintype.card S := by rfl

@[simp]
lemma tabularLinearKernelPOMDP_dv {S O A : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [Nonempty O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    (tabularLinearKernelPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
      reward_nonneg reward_le_one thetaStar).dv = Fintype.card S := by rfl

@[simp]
lemma tabularLinearKernelPOMDP_dq {S O A : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype O] [Nonempty O] [MeasurableSpace O]
    [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂) :
    (tabularLinearKernelPOMDP H H_pos initDensity init_nonneg init_sum reward measurable_reward
      reward_nonneg reward_le_one thetaStar).dq = Fintype.card O := by rfl

/-- Any valid stochastic tabular transition/emission kernel pair matching the initialization
kernels `(T₁, E₁, E₂)` is realized by a parameter in `tabularLinearKernelPOMDP`. -/
theorem tabularLinearKernelPOMDP_universal {S O A : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype O] [Nonempty O]
    [MeasurableSpace O] [MeasurableSingletonClass O] [MeasurableSpace A]
    (H : ℕ) (H_pos : 0 < H) (initDensity : S → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
    (init_sum : ∑ s, initDensity s = 1) (reward : O → A → ℝ)
    (measurable_reward : Measurable (Function.uncurry reward))
    (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
    {T₁ : S → S → A → ℝ} {E₁ E₂ : O → S → ℝ}
    (thetaStar : TabularKernelCandidate S O A T₁ E₁ E₂)
    (T : ℕ → S → S → A → ℝ) (hT_nn : ∀ h s' s a, 0 ≤ T h s' s a)
    (hT_sum : ∀ h s a, ∑ s', T h s' s a = 1) (hT_one : T 1 = T₁)
    (E : ℕ → O → S → ℝ) (hE_nn : ∀ h o s, 0 ≤ E h o s)
    (hE_sum : ∀ h s, ∑ o, E h o s = 1) (hE_one : E 1 = E₁) (hE_two : E 2 = E₂) :
    let LK := tabularLinearKernelPOMDP H H_pos initDensity init_nonneg init_sum reward
      measurable_reward reward_nonneg reward_le_one thetaStar
    ∃ θ, LK.M.transDensity θ = T ∧ LK.M.emitDensity θ = E :=
  ⟨⟨T, hT_nn, hT_sum, hT_one, E, hE_nn, hE_sum, hE_one, hE_two⟩, rfl, rfl⟩

/-- On any state space with counting reference measure, an integrable nonnegative `u i * v j`
product with zero integral vanishes pointwise. -/
lemma LinearKernelPOMDP.u_mul_v_eq_zero_of_count {S O A Θ : Type*}
    [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
    (LK : LinearKernelPOMDP S O A Θ) (hμS : LK.M.μS = Measure.count)
    (i : Fin LK.du) (j : Fin LK.dv)
    (hint : Integrable (fun s ↦ LK.u i s * LK.v j s) LK.M.μS)
    (h0 : ∫ s, LK.u i s * LK.v j s ∂LK.M.μS = 0) (s : S) :
    LK.u i s * LK.v j s = 0 := by
  have hae : (fun s' ↦ LK.u i s' * LK.v j s') =ᵐ[Measure.count] 0 := by
    rw [← hμS]
    exact (integral_eq_zero_iff_of_nonneg
      (fun s' ↦ mul_nonneg (LK.u_nonneg i s') (LK.v_nonneg j s')) hint).mp h0
  exact Measure.ae_count_iff.mp hae s

end TabularPOMDP

end Papers.arxiv_2204_09787
