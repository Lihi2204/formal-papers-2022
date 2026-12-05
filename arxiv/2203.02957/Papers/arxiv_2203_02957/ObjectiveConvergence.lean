module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "A
   regularized Newton method for $\ell_q$-norm composite optimization problems",
   arXiv:2203.02957, https://arxiv.org/abs/2203.02957. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02957.Defs
public import Papers.arxiv_2203_02957.SubdiffKL
public import Papers.arxiv_2203_02957.AlgorithmProps
public import Papers.arxiv_2203_02957.NewtonBounds
public import PaperLib.Dynamics.HybridSystem.BasicCondition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-!
# Objective Convergence and Support Identification for HpgSRN (`arXiv:2203.02957`)

Formalization of Section 4.1 of Yuqia Wu, Shaohua Pan, and Xiaoqi Yang,
*"A regularized Newton method for $\ell_q$-norm composite optimization problems"*,
`arXiv:2203.02957`:
- Lemma 4.3 (`lemma-sequence`): sufficient decrease of $\{F(x^k)\}$, $\lim \|x^k - \overline{x}^k\|
  = 0$, outer semicontinuity of the prox-gradient mapping, and $L$-type stationarity of all cluster
  points in $\Omega(x^0)$.
- Lemma 4.4 (`lemma-gap`): subdifferential distance bound $\mathrm{dist}(0, \partial F(x^k)) \le
  (\widehat{L} + \widetilde{L} + \widehat{c}_2)\|x^k - \overline{x}^k\|$ on $\mathcal{K}_2$ and
  vanishing of $\|r^k\|, \|d^k\|$ along $\mathcal{K}_2$.
- Lemma 4.5 (`supp-lemma`): finite-step support identification $\mathrm{supp}(x^k) =
  \mathrm{supp}(\overline{x}^k) = \mathrm{supp}(x^*) = S_*$ and eventual Step-2 regime
  $k \in \mathcal{K}_2$ for all $k \ge \widehat{k}$.
- Proposition 4.1 (`obj-rlinear`): $Q$-linear convergence of $\{F(x^k)\}$ under Assumption 4.1
  and the Kurdyka–Łojasiewicz property of exponent $1/2$.
-/

public section

namespace Papers.arxiv_2203_02957

open scoped RealInnerProductSpace NNReal ENNReal Pointwise
open Filter Topology Set

/-! ### Auxiliary Lemmas on Distance to Cluster Set and Prox-Gradient Semicontinuity -/

/-- Distance from a bounded sequence to its cluster point set vanishes:
$\lim_{k \to \infty} \mathrm{dist}(x^k, \Omega(x^0)) = 0$. -/
theorem tendsto_infDist_clusterSet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    Tendsto (fun k ↦ Metric.infDist (seq.x k) seq.clusterSet) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hfreq : ∃ᶠ k in atTop, ε ≤ Metric.infDist (seq.x k) seq.clusterSet := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkN, hk⟩ := hnot N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk
    exact ⟨k, hkN, hk⟩
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hmem_sub : ∀ j, seq.x (φ j) ∈ sublevelSet A f q lam (seq.x 0) :=
    fun j ↦ mem_sublevelSet_x seq hq (φ j)
  have hcomp := isCompact_sublevelSet A f hf hbdd hq hlam (seq.x 0)
  obtain ⟨xStar, _, ψ, hψ_mono, hψ_tend⟩ := hcomp.tendsto_subseq hmem_sub
  have hxStar_mem : xStar ∈ seq.clusterSet := by
    rw [seq.mem_clusterSet_iff]
    have hcl : ClusterPt xStar (Filter.map (seq.x ∘ (φ ∘ ψ)) atTop) :=
      ClusterPt.of_le_nhds hψ_tend
    exact hcl.mono (by
      rw [← Filter.map_map]
      exact Filter.map_mono (hφ_mono.comp hψ_mono).tendsto_atTop)
  have hdist_tend : Tendsto (fun j ↦ dist (seq.x (φ (ψ j))) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hψ_tend
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hdist_tend ε hε
  have h1 := hJ J le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
  have h2 : Metric.infDist (seq.x (φ (ψ J))) seq.clusterSet ≤ dist (seq.x (φ (ψ J))) xStar :=
    Metric.infDist_le_dist_of_mem hxStar_mem
  linarith [hφ_ge (ψ J)]

/-- Outer semicontinuity (`Dynamics.IsOuterSemicontinuousAt`) of the proximal-gradient mapping
$\mathcal{F}(\mu, x) := \mathrm{prox}_{\mu^{-1}(\lambda g)}(x - \mu^{-1} \nabla \psi(x))$
at any $(\mu_0, x_0)$ with $\mu_0 > 0$ (used in Lemma 4.3 (iii)). -/
theorem isOuterSemicontinuousAt_proxGradMap {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam : ℝ}
    (hq : q ∈ Set.Ioo 0 1)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Dynamics.IsOuterSemicontinuousAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        proxMap (fun z ↦ lam * lqQuasiNormPow q z) p.1⁻¹
          (p.2 - p.1⁻¹ • gradient (psi A f) p.2))
      (μ₀, x₀) := by
  rw [Dynamics.isOuterSemicontinuousAt_iff]
  intro ps ys y hps hmem hys
  have hμ_tend : Tendsto (fun j ↦ (ps j).1) atTop (𝓝 μ₀) :=
    continuous_fst.continuousAt.tendsto.comp hps
  have hx_tend : Tendsto (fun j ↦ (ps j).2) atTop (𝓝 x₀) :=
    continuous_snd.continuousAt.tendsto.comp hps
  have hgrad_cont : Continuous (gradient (psi A f)) := by
    have hpsi : ContDiff ℝ 2 (psi A f) := by
      rw [show psi A f = f ∘ (Matrix.toEuclideanLin A).toContinuousLinearMap from
        funext (psi_def A f)]
      exact hf.comp (Matrix.toEuclideanLin A).toContinuousLinearMap.contDiff
    have h1 : ContDiff ℝ 1 (fderiv ℝ (psi A f)) := hpsi.fderiv_right (m := 1) (by decide)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      h1.continuous
  have hg_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ lam * lqQuasiNormPow q z) := by
    refine continuous_const.mul ?_
    have heq : lqQuasiNormPow q = fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |z.ofLp i| ^ q :=
      funext (lqQuasiNormPow_def q)
    rw [heq]
    have hterm : ∀ i : Fin n, Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ |z.ofLp i| ^ q) :=
      fun i ↦ (continuous_abs.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous).rpow_const fun _ ↦ Or.inr hq.1.le
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuous_const])
      fun a s ha ih ↦ ?_
    have hsum : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ insert a s, |z.ofLp i| ^ q) =
        fun z ↦ |z.ofLp a| ^ q + ∑ i ∈ s, |z.ofLp i| ^ q :=
      funext fun z ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hterm a).add ih
  rw [mem_proxMap_iff (inv_pos.2 hμ₀)]
  intro z
  have hμ_pos_ev : ∀ᶠ j in atTop, 0 < (ps j).1 := hμ_tend.eventually (Ioi_mem_nhds hμ₀)
  have hcenter : Tendsto (fun j ↦ (ps j).2 - (ps j).1⁻¹ • gradient (psi A f) (ps j).2)
      atTop (𝓝 (x₀ - μ₀⁻¹ • gradient (psi A f) x₀)) :=
    hx_tend.sub ((hμ_tend.inv₀ hμ₀.ne').smul (hgrad_cont.continuousAt.tendsto.comp hx_tend))
  have hcoeff : Tendsto (fun j ↦ (2 * (ps j).1⁻¹)⁻¹) atTop (𝓝 ((2 * μ₀⁻¹)⁻¹)) :=
    ((tendsto_const_nhds.mul (hμ_tend.inv₀ hμ₀.ne')).inv₀ (by positivity))
  have hlhs : Tendsto
      (fun j ↦ (2 * (ps j).1⁻¹)⁻¹ *
          ‖ys j - ((ps j).2 - (ps j).1⁻¹ • gradient (psi A f) (ps j).2)‖ ^ 2 +
        lam * lqQuasiNormPow q (ys j))
      atTop
      (𝓝 ((2 * μ₀⁻¹)⁻¹ * ‖y - (x₀ - μ₀⁻¹ • gradient (psi A f) x₀)‖ ^ 2 +
        lam * lqQuasiNormPow q y)) :=
    (hcoeff.mul (((hys.sub hcenter).norm).pow 2)).add (hg_cont.continuousAt.tendsto.comp hys)
  have hrhs : Tendsto
      (fun j ↦ (2 * (ps j).1⁻¹)⁻¹ *
          ‖z - ((ps j).2 - (ps j).1⁻¹ • gradient (psi A f) (ps j).2)‖ ^ 2 +
        lam * lqQuasiNormPow q z)
      atTop
      (𝓝 ((2 * μ₀⁻¹)⁻¹ * ‖z - (x₀ - μ₀⁻¹ • gradient (psi A f) x₀)‖ ^ 2 +
        lam * lqQuasiNormPow q z)) :=
    (hcoeff.mul (((tendsto_const_nhds.sub hcenter).norm).pow 2)).add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hlhs hrhs (hμ_pos_ev.mono fun j hj ↦ ?_)
  exact (mem_proxMap_iff (inv_pos.2 hj)).1 (hmem j) z

/-! ### Lemma 4.3 (`lemma-sequence`) -/

/-- Sufficient decrease of $\{F(x^k)\}$ under Assumption 4.1 (Lemma 4.3 (i)):
there exists $\widehat{\gamma} > 0$ such that
$F(x^{k+1}) \le F(x^k) - \frac{\widehat{\gamma}}{2} \|x^k - \overline{x}^k\|^2$
for all $k \in \mathbb{N}$. -/
theorem exists_sufficient_decrease {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    ∃ gammaHat > (0 : ℝ), ∀ k : ℕ,
      objective A f q lam (seq.x (k + 1)) ≤
        objective A f q lam (seq.x k) - (gammaHat / 2) * ‖seq.x k - seq.xBar k‖ ^ 2 := by
  obtain ⟨LHat, hLHat_pos, hLipGrad⟩ := exists_lipschitzOn_gradient_psi seq hf hbdd hq hlam
  let LT := LTilde tauTilde alphaTilde muMax LHat
  have hLT : ∀ k, seq.muBar k < LT :=
    fun k ↦ muBar_lt_LTilde seq hf hbdd hq hlam hLHat_pos.le hLipGrad k
  have hLT_pos : 0 < LT := (seq.hmuMin.trans_le (muMin_le_muBar seq 0)).trans (hLT 0)
  have hnu_pos : 0 < nu q lam LT := nu_pos hq hlam hLT_pos
  obtain ⟨_, varpi, hvarpi_pos, _, hvarpi_coord⟩ :=
    exists_varpi_le_omegaBar seq hbdd hq hlam hLT
  obtain ⟨rMax, hrMax_pos, hrMax⟩ := exists_rMax_bounds_of_mem_K2 seq hf hbdd hq hlam
  obtain ⟨alphaBar, halphaBar_pos, halphaBar⟩ :=
    exists_alpha_lower_bound hf hbdd hq hlam hAss1 seq
  have hsub_bdd : Bornology.IsBounded (sublevelSet A f q lam (seq.x 0)) :=
    (isCompact_sublevelSet A f hf hbdd hq hlam (seq.x 0)).isBounded
  obtain ⟨_, _, c2, hc2_pos, _, _, hderiv⟩ :=
    exists_uniform_deriv_bounds (A := A) hf hq hlam hsub_bdd hnu_pos
  let denom : ℝ := (1 + b₁) * c2 + b₂ * rMax ^ σ
  have hdenom_pos : 0 < denom := by
    have hb1_pos : 0 < 1 + b₁ := by linarith [seq.hb₁]
    have hb2_pos : 0 < b₂ := seq.hb₂
    positivity
  let gammaHat : ℝ := min (varrho * alphaBar * varpi ^ 2 / (8 * denom)) alphaTilde
  have hgamma_pos : 0 < gammaHat := by
    refine lt_min ?_ seq.halpha
    have hϱ : 0 < varrho := seq.hvarrho.1
    positivity
  refine ⟨gammaHat, hgamma_pos, fun k ↦ ?_⟩
  by_cases hk : k ∈ seq.K2
  · have hsw := (seq.mem_K2_iff).1 hk
    have hstep2 := seq.hstep2 k hsw
    have harm := seq.harmijo k hsw
    dsimp only at harm
    have hsupp_d : support (seq.d k) ⊆ seq.supp k := seq.hd_supp k hsw
    have hx_emb : embedSubspace (seq.supp k) (seq.u k) = seq.x k :=
      embedSubspace_restrictSubspace_eq Subset.rfl
    have hd_emb : embedSubspace (seq.supp k) (seq.dSub k) = seq.d k :=
      embedSubspace_restrictSubspace_eq hsupp_d
    have hx1_emb : embedSubspace (seq.supp k) (seq.u k + seq.alpha k • seq.dSub k) =
        seq.x (k + 1) := by
      rw [map_add, map_smul, hx_emb, hd_emb, seq.alpha_def, hstep2]
    have hF_step : objective A f q lam (seq.x (k + 1)) - objective A f q lam (seq.x k) ≤
        seq.alpha k * varrho * ⟪seq.r k, seq.dSub k⟫ := by
      rw [← hx1_emb, ← hx_emb, objective_embedSubspace A f hq.1 lam,
        objective_embedSubspace A f hq.1 lam, seq.alpha_def]
      linarith
    have hx_ne : seq.x k ≠ 0 := (seq.x_ne_zero_of_mem_K2 hk).1
    have hH_le : ‖seq.H k‖ ≤ c2 :=
      (hderiv (seq.x k) (mem_sublevelSet_x seq hq k) hx_ne
        (nu_lt_minAbsNonzero_x_of_mem_K2 seq hq hlam hLT hk).le).2.1
    have hr_le : ‖seq.r k‖ ≤ rMax := (hrMax k hk).1
    have hG_op : ‖seq.G k‖ ≤ denom := by
      have hzeta_le : seq.zeta k ≤ ‖seq.H k‖ := by
        change zetaSub A f q lam (seq.supp k) (seq.u k) ≤ ‖seq.H k‖
        rw [zetaSub_def]
        refine max_le ?_ (norm_nonneg _)
        have hS_ne : (seq.supp k).Nonempty := support_nonempty_iff.2 hx_ne
        have : Nonempty (seq.supp k) := hS_ne.to_subtype
        obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (seq.supp k))
        set w := ‖v₀‖⁻¹ • v₀
        have hw : ‖w‖ = 1 := by
          simp [w, norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hv₀).ne']
        have hle := minEig_mul_norm_sq_le (seq.H k) w
        rw [hw, one_pow, mul_one] at hle
        have hcs : |⟪seq.H k w, w⟫| ≤ ‖seq.H k‖ := by
          calc |⟪seq.H k w, w⟫| ≤ ‖seq.H k w‖ * ‖w‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖seq.H k‖ * ‖w‖) * ‖w‖ :=
              mul_le_mul_of_nonneg_right ((seq.H k).le_opNorm w) (norm_nonneg w)
            _ = ‖seq.H k‖ := by rw [hw]; ring
        have hbd : -‖seq.H k‖ ≤ minEig (seq.H k) := by
          rw [minEig_def]
          refine le_csInf ⟨⟪seq.H k w, w⟫, w, hw, rfl⟩ ?_
          rintro _ ⟨v, hv, rfl⟩
          have hvcs : |⟪seq.H k v, v⟫| ≤ ‖seq.H k‖ := by
            calc |⟪seq.H k v, v⟫| ≤ ‖seq.H k v‖ * ‖v‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖seq.H k‖ * ‖v‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right ((seq.H k).le_opNorm v) (norm_nonneg v)
              _ = ‖seq.H k‖ := by rw [hv]; ring
          exact neg_le_of_abs_le hvcs
        linarith
      have hrpow_le : ‖seq.r k‖ ^ σ ≤ rMax ^ σ :=
        Real.rpow_le_rpow (norm_nonneg _) hr_le seq.hσ.1.le
      have hreg_def : seq.G k = seq.H k +
          (b₁ * seq.zeta k + b₂ * ‖seq.r k‖ ^ σ) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (seq.supp k)) :=
        regHessianSub_def A f q lam b₁ b₂ σ (seq.supp k) (seq.u k)
      have hcoeff_nn : 0 ≤ b₁ * seq.zeta k + b₂ * ‖seq.r k‖ ^ σ :=
        add_nonneg (mul_nonneg (by linarith [seq.hb₁]) (zetaSub_nonneg _ _ _ _ _ _))
          (mul_nonneg seq.hb₂.le (Real.rpow_nonneg (norm_nonneg _) _))
      have hid_le : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (seq.supp k))‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      calc ‖seq.G k‖
          ≤ ‖seq.H k‖ + ‖(b₁ * seq.zeta k + b₂ * ‖seq.r k‖ ^ σ) •
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (seq.supp k))‖ := by
            rw [hreg_def]; exact norm_add_le _ _
        _ = ‖seq.H k‖ + (b₁ * seq.zeta k + b₂ * ‖seq.r k‖ ^ σ) *
              ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (seq.supp k))‖ := by
            rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
        _ ≤ ‖seq.H k‖ + (b₁ * seq.zeta k + b₂ * ‖seq.r k‖ ^ σ) * 1 := by
            linarith [mul_le_mul_of_nonneg_left hid_le hcoeff_nn]
        _ ≤ denom := by
            dsimp [denom]
            have hb1_nn : 0 ≤ b₁ := by linarith [seq.hb₁]
            have h1 : b₁ * seq.zeta k ≤ b₁ * c2 :=
              mul_le_mul_of_nonneg_left (hzeta_le.trans hH_le) hb1_nn
            have h2 : b₂ * ‖seq.r k‖ ^ σ ≤ b₂ * rMax ^ σ :=
              mul_le_mul_of_nonneg_left hrpow_le seq.hb₂.le
            linarith
    -- Since G^k d^k = -r^k and G^k is symmetric PSD with ‖G^k‖ ≤ denom:
    -- ‖r^k‖^2 = ‖G^k d^k‖^2 ≤ denom * ⟪G^k d^k, d^k⟫ = denom * (-⟪r^k, d^k⟫).
    -- Prove via Cauchy-Schwarz on the square root or via ⟪G^k (d - t r), d - t r⟫ ≥ 0!
    have hinner_neg : ‖seq.r k‖ ^ 2 ≤ denom * (-⟪seq.r k, seq.dSub k⟫) := by
      have hG_eq : seq.G k (seq.dSub k) = -seq.r k := seq.hd_eq k hsw
      have hG_symm : (seq.G k).toLinearMap.IsSymmetric := by
        have hH_symm := hessianSub_isSymmetric (A := A) (f := f) hf (q := q) lam (seq.supp k)
          (fun i ↦ by rw [restrictSubspace_apply]; exact mem_support_iff.1 i.2)
        intro x y
        simp only [ContinuousLinearMap.coe_coe, regHessianSub_def, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, conj_trivial]
        have := hH_symm x y
        simp only [ContinuousLinearMap.coe_coe] at this
        rw [this]
      have hG_psd : ∀ v, 0 ≤ ⟪seq.G k v, v⟫ := fun v ↦ by
        have hS_ne : (seq.supp k).Nonempty := support_nonempty_iff.2 hx_ne
        have hmin := le_minEig_regHessianSub A f q lam b₁ b₂ σ hS_ne (seq.u k)
        have h0 : 0 ≤ minEig (seq.G k) := by
          have hb1 : 0 ≤ (b₁ - 1) * seq.zeta k :=
            mul_nonneg (by linarith [seq.hb₁]) (zetaSub_nonneg _ _ _ _ _ _)
          have hb2 : 0 ≤ b₂ * ‖seq.r k‖ ^ σ :=
            mul_nonneg seq.hb₂.le (Real.rpow_nonneg (norm_nonneg _) _)
          linarith
        exact (mul_nonneg h0 (sq_nonneg ‖v‖)).trans (minEig_mul_norm_sq_le (seq.G k) v)
      set t : ℝ := denom⁻¹
      have ht_pos : 0 < t := inv_pos.2 hdenom_pos
      have h0 := hG_psd (seq.dSub k + t • seq.r k)
      have hexp : ⟪seq.G k (seq.dSub k + t • seq.r k), seq.dSub k + t • seq.r k⟫ =
          -⟪seq.r k, seq.dSub k⟫ - 2 * t * ‖seq.r k‖ ^ 2 +
            t ^ 2 * ⟪seq.G k (seq.r k), seq.r k⟫ := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
        have hsym : ⟪seq.G k (seq.r k), seq.dSub k⟫ = ⟪seq.r k, seq.G k (seq.dSub k)⟫ := by
          simpa using hG_symm (seq.r k) (seq.dSub k)
        rw [hsym, hG_eq]
        simp only [inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq, conj_trivial]
        ring
      have hGr_le : ⟪seq.G k (seq.r k), seq.r k⟫ ≤ denom * ‖seq.r k‖ ^ 2 := by
        calc ⟪seq.G k (seq.r k), seq.r k⟫
            ≤ ‖seq.G k (seq.r k)‖ * ‖seq.r k‖ := real_inner_le_norm _ _
          _ ≤ (‖seq.G k‖ * ‖seq.r k‖) * ‖seq.r k‖ :=
            mul_le_mul_of_nonneg_right ((seq.G k).le_opNorm _) (norm_nonneg _)
          _ = ‖seq.G k‖ * ‖seq.r k‖ ^ 2 := by ring
          _ ≤ denom * ‖seq.r k‖ ^ 2 := mul_le_mul_of_nonneg_right hG_op (sq_nonneg _)
      have hquad : t ^ 2 * ⟪seq.G k (seq.r k), seq.r k⟫ ≤ t * ‖seq.r k‖ ^ 2 := by
        calc t ^ 2 * ⟪seq.G k (seq.r k), seq.r k⟫
            ≤ t ^ 2 * (denom * ‖seq.r k‖ ^ 2) := mul_le_mul_of_nonneg_left hGr_le (sq_nonneg t)
          _ = t * (t * denom) * ‖seq.r k‖ ^ 2 := by ring
          _ = t * ‖seq.r k‖ ^ 2 := by rw [inv_mul_cancel₀ hdenom_pos.ne', mul_one]
      have hle_t : t * ‖seq.r k‖ ^ 2 ≤ -⟪seq.r k, seq.dSub k⟫ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle_t hdenom_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hdenom_pos.ne', one_mul] at hmul
      exact hmul
    have hr_lb := norm_r_ge_varpi_div_four_mul_norm_x_sub seq hf hq hlam hvarpi_pos
      hvarpi_coord hk
    have hr_sq_lb : (varpi ^ 2 / 16) * ‖seq.x k - seq.xBar k‖ ^ 2 ≤ ‖seq.r k‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hr_lb 2
      linarith [show ((varpi / 4) * ‖seq.x k - seq.xBar k‖) ^ 2 =
        (varpi ^ 2 / 16) * ‖seq.x k - seq.xBar k‖ ^ 2 by ring]
    have hneg_desc : (varrho * alphaBar / denom) * ‖seq.r k‖ ^ 2 ≤
        -(seq.alpha k * varrho * ⟪seq.r k, seq.dSub k⟫) := by
      have h1 : ‖seq.r k‖ ^ 2 / denom ≤ -⟪seq.r k, seq.dSub k⟫ :=
        (div_le_iff₀ hdenom_pos).2 (by linarith)
      have h2 : alphaBar * varrho * (‖seq.r k‖ ^ 2 / denom) ≤
          seq.alpha k * varrho * (-⟪seq.r k, seq.dSub k⟫) := by
        have hpos_r : 0 ≤ ‖seq.r k‖ ^ 2 / denom := div_nonneg (sq_nonneg _) hdenom_pos.le
        have hα_ge : alphaBar * varrho ≤ seq.alpha k * varrho :=
          mul_le_mul_of_nonneg_right (halphaBar k hk) seq.hvarrho.1.le
        exact mul_le_mul hα_ge h1 hpos_r (mul_nonneg (seq.alpha_pos k).le seq.hvarrho.1.le)
      linarith [show alphaBar * varrho * (‖seq.r k‖ ^ 2 / denom) =
        (varrho * alphaBar / denom) * ‖seq.r k‖ ^ 2 by ring]
    have hgamma_le : gammaHat / 2 ≤ varrho * alphaBar * varpi ^ 2 / (16 * denom) := by
      have h1 : gammaHat ≤ varrho * alphaBar * varpi ^ 2 / (8 * denom) := min_le_left _ _
      have h2 : varrho * alphaBar * varpi ^ 2 / (8 * denom) / 2 =
          varrho * alphaBar * varpi ^ 2 / (16 * denom) := by
        rw [div_div, show 8 * denom * 2 = 16 * denom by ring]
      linarith
    have hcomb : (varrho * alphaBar * varpi ^ 2 / (16 * denom)) * ‖seq.x k - seq.xBar k‖ ^ 2 ≤
        -(seq.alpha k * varrho * ⟪seq.r k, seq.dSub k⟫) := by
      have hfac : (varrho * alphaBar * varpi ^ 2 / (16 * denom)) * ‖seq.x k - seq.xBar k‖ ^ 2 =
          (varrho * alphaBar / denom) * ((varpi ^ 2 / 16) * ‖seq.x k - seq.xBar k‖ ^ 2) := by
        field_simp [hdenom_pos.ne']
      calc (varrho * alphaBar * varpi ^ 2 / (16 * denom)) * ‖seq.x k - seq.xBar k‖ ^ 2
          = (varrho * alphaBar / denom) * ((varpi ^ 2 / 16) * ‖seq.x k - seq.xBar k‖ ^ 2) := hfac
        _ ≤ (varrho * alphaBar / denom) * ‖seq.r k‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hr_sq_lb
              (div_nonneg (mul_nonneg seq.hvarrho.1.le halphaBar_pos.le) hdenom_pos.le)
        _ ≤ -(seq.alpha k * varrho * ⟪seq.r k, seq.dSub k⟫) := hneg_desc
    have hfinal : (gammaHat / 2) * ‖seq.x k - seq.xBar k‖ ^ 2 ≤
        (varrho * alphaBar * varpi ^ 2 / (16 * denom)) * ‖seq.x k - seq.xBar k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hgamma_le (sq_nonneg _)
    linarith
  · have hstep1 := seq.hstep1 k (by rwa [← seq.mem_K2_iff])
    have hpg := seq.hpg k
    rw [isPGBacktrackingStep_def] at hpg
    rcases hpg with ⟨_, _, _, hdec, _⟩
    have hnorm : ‖seq.xBar k - seq.x k‖ = ‖seq.x k - seq.xBar k‖ := norm_sub_rev _ _
    have hgamma_le : gammaHat ≤ alphaTilde := min_le_right _ _
    rw [hstep1]
    rw [hnorm] at hdec
    have hmul : (gammaHat / 2) * ‖seq.x k - seq.xBar k‖ ^ 2 ≤
        (alphaTilde / 2) * ‖seq.x k - seq.xBar k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith

/-- Vanishing PG step length under Assumption 4.1 (Lemma 4.3 (ii)):
$\lim_{k \to \infty} \|x^k - \overline{x}^k\| = 0$. -/
theorem tendsto_norm_x_sub_xBar {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    Tendsto (fun k ↦ ‖seq.x k - seq.xBar k‖) atTop (𝓝 0) := by
  obtain ⟨gammaHat, hgamma_pos, hdec⟩ := exists_sufficient_decrease hf hbdd hq hlam hAss1 seq
  obtain ⟨FStar, hFStar⟩ := exists_tendsto_objective_seq seq hbdd hq hlam
  have hdiff_tend : Tendsto (fun k ↦ objective A f q lam (seq.x k) -
      objective A f q lam (seq.x (k + 1))) atTop (𝓝 0) := by
    have h1 := hFStar.sub (hFStar.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, sub_self] using h1
  have hsq_tend : Tendsto (fun k ↦ ‖seq.x k - seq.xBar k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hdiff_tend.const_mul (2 / gammaHat))
    have h1 := hdec k
    have h2 : (gammaHat / 2) * ‖seq.x k - seq.xBar k‖ ^ 2 ≤
        objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1)) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / gammaHat)
    have h4 : (2 / gammaHat) * ((gammaHat / 2) * ‖seq.x k - seq.xBar k‖ ^ 2) =
        ‖seq.x k - seq.xBar k‖ ^ 2 := by field_simp [hgamma_pos.ne']
    linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Every cluster point $x^* \in \Omega(x^0)$ is an $L$-type stationary point under
Assumption 4.1 (Lemma 4.3 (iii)). -/
theorem isLStationary_of_mem_clusterSet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ seq.clusterSet) :
    IsLStationary A f q lam xStar := by
  obtain ⟨LHat, hLHat_pos, hLipGrad⟩ := exists_lipschitzOn_gradient_psi seq hf hbdd hq hlam
  let LT := LTilde tauTilde alphaTilde muMax LHat
  have hLT : ∀ k, seq.muBar k < LT :=
    fun k ↦ muBar_lt_LTilde seq hf hbdd hq hlam hLHat_pos.le hLipGrad k
  rw [seq.mem_clusterSet_iff] at hxStar
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := subseq_tendsto_of_neBot (hxStar.neBot)
  have hmu_mem : ∀ j, seq.muBar (φ j) ∈ Set.Icc muMin LT :=
    fun j ↦ ⟨muMin_le_muBar seq (φ j), (hLT (φ j)).le⟩
  obtain ⟨muStar, hmuStar_mem, ψ, hψ_mono, hψ_tend⟩ := isCompact_Icc.tendsto_subseq hmu_mem
  have hmuStar_pos : 0 < muStar := seq.hmuMin.trans_le hmuStar_mem.1
  have hx_sub : Tendsto (fun j ↦ seq.x (φ (ψ j))) atTop (𝓝 xStar) :=
    hφ_tend.comp hψ_mono.tendsto_atTop
  have hdiff_sub : Tendsto (fun j ↦ ‖seq.x (φ (ψ j)) - seq.xBar (φ (ψ j))‖) atTop (𝓝 0) :=
    (tendsto_norm_x_sub_xBar hf hbdd hq hlam hAss1 seq).comp
      (hφ_mono.comp hψ_mono).tendsto_atTop
  have hxBar_sub : Tendsto (fun j ↦ seq.xBar (φ (ψ j))) atTop (𝓝 xStar) := by
    have h0 : Tendsto (fun j ↦ seq.x (φ (ψ j)) - seq.xBar (φ (ψ j))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hdiff_sub
    simpa only [sub_sub_cancel, sub_zero] using hx_sub.sub h0
  have hosc := isOuterSemicontinuousAt_proxGradMap (A := A) (lam := lam) hf hq hmuStar_pos xStar
  rw [Dynamics.isOuterSemicontinuousAt_iff] at hosc
  have hp_tend : Tendsto (fun j ↦ (seq.muBar (φ (ψ j)), seq.x (φ (ψ j)))) atTop
      (𝓝 (muStar, xStar)) := hψ_tend.prodMk_nhds hx_sub
  have hmem_prox : ∀ j, seq.xBar (φ (ψ j)) ∈
      proxMap (fun z ↦ lam * lqQuasiNormPow q z) (seq.muBar (φ (ψ j)))⁻¹
        (seq.x (φ (ψ j)) - (seq.muBar (φ (ψ j)))⁻¹ • gradient (psi A f) (seq.x (φ (ψ j)))) := by
    intro j
    have hpg := seq.hpg (φ (ψ j))
    rw [isPGBacktrackingStep_def] at hpg
    exact hpg.choose_spec.2.1
  rw [isLStationary_def]
  exact ⟨muStar, hmuStar_pos, hosc hp_tend hmem_prox hxBar_sub⟩

/-! ### Lemma 4.4 (`lemma-gap`) -/

/-- Distance from $0$ to $\partial F(x^k)$ is bounded linearly by $\|x^k - \overline{x}^k\|$ on
$\mathcal{K}_2$ (Lemma 4.4, first part): given $\widehat{L}$ from `exists_lipschitzOn_gradient_psi`,
there exists $\widehat{c}_2 > 0$ such that for all $k \in \mathcal{K}_2$,
$\mathrm{dist}(0, \partial F(x^k)) \le (\widehat{L} + \widetilde{L} + \widehat{c}_2)
\|x^k - \overline{x}^k\|$. -/
theorem exists_infDist_limitingSubdiff_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    {LHat : ℝ} (hLHat : 0 ≤ LHat)
    (hLip : LipschitzOnWith (Real.toNNReal LHat) (gradient (psi A f))
      (sublevelSet A f q lam (seq.x 0) +
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (tauBar A f q lam muMin (seq.x 0)))) :
    ∃ cHat2 > (0 : ℝ), ∀ k ∈ seq.K2,
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff
            (fun z ↦ (objective A f q lam z : EReal)) (seq.x k)) ≤
        (LHat + LTilde tauTilde alphaTilde muMax LHat + cHat2) * ‖seq.x k - seq.xBar k‖ := by
  let LT := LTilde tauTilde alphaTilde muMax LHat
  have hLT : ∀ k, seq.muBar k < LT :=
    fun k ↦ muBar_lt_LTilde seq hf hbdd hq hlam hLHat hLip k
  have hLT_pos : 0 < LT := (seq.hmuMin.trans_le (muMin_le_muBar seq 0)).trans (hLT 0)
  have hnu_pos : 0 < nu q lam LT := nu_pos hq hlam hLT_pos
  have hsub_comp := isCompact_sublevelSet A f hf hbdd hq hlam (seq.x 0)
  obtain ⟨R, hR⟩ := hsub_comp.isBounded.subset_closedBall 0
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (max R 0)
  have hC_conv : Convex ℝ C := convex_closedBall 0 (max R 0)
  have hC_bdd : Bornology.IsBounded C := (isCompact_closedBall 0 (max R 0)).isBounded
  have hsub_C : sublevelSet A f q lam (seq.x 0) ⊆ C :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  obtain ⟨_, _, cHat2, hcHat2_pos, _, _, hderiv⟩ :=
    exists_uniform_deriv_bounds (A := A) hf hq hlam hC_bdd hnu_pos
  refine ⟨cHat2, hcHat2_pos, fun k hk ↦ ?_⟩
  have hx_ne : seq.x k ≠ 0 := (seq.x_ne_zero_of_mem_K2 hk).1
  have hxBar_ne : seq.xBar k ≠ 0 := (seq.x_ne_zero_of_mem_K2 hk).2
  have hsw := (seq.mem_K2_iff).1 hk
  rw [switchingCondition_def] at hsw
  have hsupp_eq : support (seq.xBar k) = seq.supp k := (support_eq_of_signVec_eq hsw.1).symm
  have hinf_eq := infDist_zero_limitingSubdiff_objective (A := A) hf hq hlam (seq.x k)
  rw [hinf_eq]
  -- Step 1: Bound ‖∇F_{S_k}(ū^k)‖ ≤ (LHat + LT) ‖x^k - x̄^k‖
  set uBar : EuclideanSpace ℝ (seq.supp k) := restrictSubspace (seq.supp k) (seq.xBar k)
  have huBar_ne : ∀ i : seq.supp k, uBar.ofLp i ≠ 0 := fun i ↦ by
    rw [restrictSubspace_apply]
    exact mem_support_iff.1 (hsupp_eq.symm ▸ i.2)
  have hu_ne : ∀ i : seq.supp k, (seq.u k).ofLp i ≠ 0 := fun i ↦ by
    rw [restrictSubspace_apply]; exact mem_support_iff.1 i.2
  have hpg := seq.hpg k
  rw [isPGBacktrackingStep_def] at hpg
  rcases hpg with ⟨_, _, hxBar_prox, _, _⟩
  have hmu_pos : 0 < seq.muBar k := seq.hmuMin.trans_le (muMin_le_muBar seq k)
  have hgrad_uBar_coord : ∀ i : seq.supp k,
      (gradient (objectiveSub A f q lam (seq.supp k)) uBar).ofLp i =
        (gradient (psi A f) (seq.xBar k) - gradient (psi A f) (seq.x k) +
          seq.muBar k • (seq.x k - seq.xBar k)).ofLp i.1 := by
    intro i
    have hga := gradient_objectiveSub_apply (A := A) hf (q := q) lam (seq.supp k) huBar_ne i
    have hemb_uBar : embedSubspace (seq.supp k) uBar = seq.xBar k :=
      embedSubspace_restrictSubspace_eq hsupp_eq.le
    rw [gradient_psiSub_eq hf (seq.supp k) uBar, hemb_uBar] at hga
    -- Optimality of xBar k for proxMap: 1D derivative at (xBar k)_i is 0
    have hmin1d : IsMinOn
        (fun t : ℝ ↦ (seq.muBar k / 2) *
          (t - ((seq.x k).ofLp i.1 -
            (seq.muBar k)⁻¹ * (gradient (psi A f) (seq.x k)).ofLp i.1)) ^ 2 +
          lam * |t| ^ q) Set.univ ((seq.xBar k).ofLp i.1) := by
      intro t _
      let z : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (Function.update (seq.xBar k).ofLp i.1 t)
      have hz := (mem_proxMap_iff (inv_pos.2 hmu_pos)).1 hxBar_prox z
      have hinv : (2 * (seq.muBar k)⁻¹)⁻¹ = seq.muBar k / 2 := by field_simp [hmu_pos.ne']
      rw [hinv, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        lqQuasiNormPow_def, lqQuasiNormPow_def, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hz
      have hdiff_sum :
          ∑ j : Fin n, ((seq.muBar k / 2) *
              ‖(seq.xBar k - (seq.x k -
                (seq.muBar k)⁻¹ • gradient (psi A f) (seq.x k))).ofLp j‖ ^ 2 +
              lam * |(seq.xBar k).ofLp j| ^ q) -
          ∑ j : Fin n, ((seq.muBar k / 2) *
              ‖(z - (seq.x k - (seq.muBar k)⁻¹ • gradient (psi A f) (seq.x k))).ofLp j‖ ^ 2 +
              lam * |z.ofLp j| ^ q) ≤ 0 := by linarith
      rw [← Finset.sum_sub_distrib,
        Finset.sum_eq_single i.1 (fun j _ hj ↦ by
          have hzj : z.ofLp j = (seq.xBar k).ofLp j := by
            simp [z, Function.update_of_ne hj]
          simp [PiLp.sub_apply, hzj]) (fun h ↦ absurd (Finset.mem_univ i.1) h)] at hdiff_sum
      have hzi : z.ofLp i.1 = t := by simp [z]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
        hzi] at hdiff_sum
      exact sub_nonpos.1 hdiff_sum
    have huBar_i : uBar.ofLp i = (seq.xBar k).ofLp i.1 := restrictSubspace_apply _ _ i
    have hti_ne : (seq.xBar k).ofLp i.1 ≠ 0 := huBar_i ▸ huBar_ne i
    have hderiv_zero : seq.muBar k * ((seq.xBar k).ofLp i.1 -
          ((seq.x k).ofLp i.1 - (seq.muBar k)⁻¹ * (gradient (psi A f) (seq.x k)).ofLp i.1)) +
        lam * q * Real.sign ((seq.xBar k).ofLp i.1) * |(seq.xBar k).ofLp i.1| ^ (q - 1) = 0 := by
      let c_i : ℝ := (seq.x k).ofLp i.1 - (seq.muBar k)⁻¹ * (gradient (psi A f) (seq.x k)).ofLp i.1
      have hd1 : HasDerivAt (fun t : ℝ ↦ (seq.muBar k / 2) * (t - c_i) ^ 2)
          (seq.muBar k * ((seq.xBar k).ofLp i.1 - c_i)) ((seq.xBar k).ofLp i.1) := by
        have h1 := ((hasDerivAt_id ((seq.xBar k).ofLp i.1)).sub_const c_i).pow 2
        exact (h1.const_mul (seq.muBar k / 2)).congr_deriv (by simp only [id_eq]; ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ lam * |t| ^ q)
          (lam * q * Real.sign ((seq.xBar k).ofLp i.1) * |(seq.xBar k).ofLp i.1| ^ (q - 1))
          ((seq.xBar k).ofLp i.1) := by
        rcases lt_or_gt_of_ne hti_ne with hneg | hpos
        · have hev : (fun t : ℝ ↦ lam * |t| ^ q) =ᶠ[𝓝 ((seq.xBar k).ofLp i.1)]
              fun t ↦ lam * (-t) ^ q :=
            Filter.Eventually.mono (Iio_mem_nhds hneg) fun s hs ↦ by dsimp only; rw [abs_of_neg hs]
          have hd := ((Real.hasDerivAt_rpow_const (p := q) (x := -((seq.xBar k).ofLp i.1))
            (Or.inl (neg_pos.2 hneg).ne')).comp _ (hasDerivAt_neg _)).const_mul lam
          refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
          rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
        · have hev : (fun t : ℝ ↦ lam * |t| ^ q) =ᶠ[𝓝 ((seq.xBar k).ofLp i.1)]
              fun t ↦ lam * t ^ q :=
            Filter.Eventually.mono (Ioi_mem_nhds hpos) fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
          have hd := (Real.hasDerivAt_rpow_const (p := q) (x := (seq.xBar k).ofLp i.1)
            (Or.inl hpos.ne')).const_mul lam
          refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
          rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
      exact (hmin1d.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hd1.add hd2)
    rw [hga, restrictSubspace_apply, huBar_i]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hmul_inv : seq.muBar k * ((seq.muBar k)⁻¹ * (gradient (psi A f) (seq.x k)).ofLp i.1) =
        (gradient (psi A f) (seq.x k)).ofLp i.1 := by
      rw [← mul_assoc, mul_inv_cancel₀ hmu_pos.ne', one_mul]
    linarith [show seq.muBar k * ((seq.xBar k).ofLp i.1 -
        ((seq.x k).ofLp i.1 - (seq.muBar k)⁻¹ * (gradient (psi A f) (seq.x k)).ofLp i.1)) =
      seq.muBar k * ((seq.xBar k).ofLp i.1 - (seq.x k).ofLp i.1) +
        seq.muBar k * ((seq.muBar k)⁻¹ * (gradient (psi A f) (seq.x k)).ofLp i.1) by ring]
  have hnorm_uBar : ‖gradient (objectiveSub A f q lam (seq.supp k)) uBar‖ ≤
      (LHat + LT) * ‖seq.x k - seq.xBar k‖ := by
    have hvec_eq : gradient (objectiveSub A f q lam (seq.supp k)) uBar =
        restrictSubspace (seq.supp k)
          (gradient (psi A f) (seq.xBar k) - gradient (psi A f) (seq.x k) +
            seq.muBar k • (seq.x k - seq.xBar k)) := by
      ext i; rw [restrictSubspace_apply]; exact hgrad_uBar_coord i
    rw [hvec_eq]
    have hmem_plus : ∀ z ∈ sublevelSet A f q lam (seq.x 0),
        z ∈ sublevelSet A f q lam (seq.x 0) +
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (tauBar A f q lam muMin (seq.x 0)) :=
      fun z hz ↦ ⟨z, hz, 0, Metric.mem_closedBall_self
        (tauBar_nonneg A f hf hbdd hq hlam seq.hmuMin (seq.x 0)), add_zero z⟩
    have hlip_step : ‖gradient (psi A f) (seq.xBar k) - gradient (psi A f) (seq.x k)‖ ≤
        LHat * ‖seq.x k - seq.xBar k‖ := by
      have h1 := hLip.dist_le_mul (seq.xBar k) (hmem_plus _ (mem_sublevelSet_xBar seq hq k))
        (seq.x k) (hmem_plus _ (mem_sublevelSet_x seq hq k))
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal LHat hLHat, norm_sub_rev (seq.xBar k)] at h1
      exact h1
    calc ‖restrictSubspace (seq.supp k)
            (gradient (psi A f) (seq.xBar k) - gradient (psi A f) (seq.x k) +
              seq.muBar k • (seq.x k - seq.xBar k))‖
        ≤ ‖gradient (psi A f) (seq.xBar k) - gradient (psi A f) (seq.x k) +
            seq.muBar k • (seq.x k - seq.xBar k)‖ := norm_restrictSubspace_le _ _
      _ ≤ ‖gradient (psi A f) (seq.xBar k) - gradient (psi A f) (seq.x k)‖ +
            ‖seq.muBar k • (seq.x k - seq.xBar k)‖ := norm_add_le _ _
      _ = ‖gradient (psi A f) (seq.xBar k) - gradient (psi A f) (seq.x k)‖ +
            seq.muBar k * ‖seq.x k - seq.xBar k‖ := by
          rw [norm_smul, Real.norm_of_nonneg hmu_pos.le]
      _ ≤ LHat * ‖seq.x k - seq.xBar k‖ + LT * ‖seq.x k - seq.xBar k‖ :=
          add_le_add hlip_step (mul_le_mul_of_nonneg_right (hLT k).le (norm_nonneg _))
      _ = (LHat + LT) * ‖seq.x k - seq.xBar k‖ := by ring
  -- Step 2: MVT along segment [uBar, u^k] for gradient (objectiveSub ...)
  have hseg_prop : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      let z := uBar + τ • (seq.u k - uBar)
      embedSubspace (seq.supp k) z ∈ C ∧
      (∀ i : seq.supp k, nu q lam LT < |z.ofLp i|) := by
    intro τ hτ
    set z := uBar + τ • (seq.u k - uBar)
    have hz_emb : embedSubspace (seq.supp k) z =
        (1 - τ) • seq.xBar k + τ • seq.x k := by
      have h1 : z = (1 - τ) • uBar + τ • seq.u k := by module
      rw [h1, map_add, map_smul, map_smul, embedSubspace_restrictSubspace_eq hsupp_eq.le,
        embedSubspace_restrictSubspace_eq Subset.rfl]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hz_emb]
      exact hC_conv (hsub_C (mem_sublevelSet_xBar seq hq k))
        (hsub_C (mem_sublevelSet_x seq hq k)) (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    · have hsign_i : Real.sign ((seq.x k).ofLp i.1) = Real.sign ((seq.xBar k).ofLp i.1) := by
        simpa only [signVec_apply] using congrFun hsw.1 i.1
      have hnu_x : nu q lam LT < |(seq.x k).ofLp i.1| :=
        (nu_lt_minAbsNonzero_x_of_mem_K2 seq hq hlam hLT hk).trans_le (minAbsNonzero_le i.2)
      have hnu_xB : nu q lam LT < |(seq.xBar k).ofLp i.1| :=
        nu_lt_abs_xBar seq hq hlam hLT k i.1 (hsupp_eq.symm ▸ i.2)
      have hz_i : z.ofLp i = (1 - τ) * (seq.xBar k).ofLp i.1 + τ * (seq.x k).ofLp i.1 := by
        simp only [z, uBar, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          restrictSubspace_apply]; ring
      rw [hz_i]
      rcases lt_or_gt_of_ne (mem_support_iff.1 i.2) with hneg | hpos
      · have hnegB : (seq.xBar k).ofLp i.1 < 0 := by
          rw [Real.sign_of_neg hneg] at hsign_i
          rcases lt_trichotomy ((seq.xBar k).ofLp i.1) 0 with h | h | h
          · exact h
          · rw [h, Real.sign_zero] at hsign_i; norm_num at hsign_i
          · rw [Real.sign_of_pos h] at hsign_i; norm_num at hsign_i
        rw [abs_of_neg hneg] at hnu_x; rw [abs_of_neg hnegB] at hnu_xB
        have hlt : (1 - τ) * (seq.xBar k).ofLp i.1 + τ * (seq.x k).ofLp i.1 < -nu q lam LT := by
          rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
          · linarith
          · have h1 : (1 - τ) * (seq.xBar k).ofLp i.1 ≤ (1 - τ) * (-nu q lam LT) :=
              mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hτ.2)
            have h2 : τ * (seq.x k).ofLp i.1 < τ * (-nu q lam LT) :=
              mul_lt_mul_of_pos_left (by linarith) hτ_pos
            linarith
        rw [abs_of_neg (by linarith)]; linarith
      · have hposB : 0 < (seq.xBar k).ofLp i.1 := by
          rw [Real.sign_of_pos hpos] at hsign_i
          rcases lt_trichotomy ((seq.xBar k).ofLp i.1) 0 with h | h | h
          · rw [Real.sign_of_neg h] at hsign_i; norm_num at hsign_i
          · rw [h, Real.sign_zero] at hsign_i; norm_num at hsign_i
          · exact h
        rw [abs_of_pos hpos] at hnu_x; rw [abs_of_pos hposB] at hnu_xB
        have hgt : nu q lam LT < (1 - τ) * (seq.xBar k).ofLp i.1 + τ * (seq.x k).ofLp i.1 := by
          rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
          · linarith
          · have h1 : (1 - τ) * nu q lam LT ≤ (1 - τ) * (seq.xBar k).ofLp i.1 :=
              mul_le_mul_of_nonneg_left hnu_xB.le (sub_nonneg.2 hτ.2)
            have h2 : τ * nu q lam LT < τ * (seq.x k).ofLp i.1 :=
              mul_lt_mul_of_pos_left hnu_x hτ_pos
            linarith
        rw [abs_of_pos (by linarith)]; exact hgt
  have hgrad_diff : ‖seq.r k - gradient (objectiveSub A f q lam (seq.supp k)) uBar‖ ≤
      cHat2 * ‖seq.u k - uBar‖ := by
    let γ : ℝ → EuclideanSpace ℝ (seq.supp k) :=
      fun τ ↦ gradient (objectiveSub A f q lam (seq.supp k)) (uBar + τ • (seq.u k - uBar))
    have hγ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt γ
          (hessianSub A f q lam (seq.supp k) (uBar + τ • (seq.u k - uBar)) (seq.u k - uBar))
          (Set.Icc 0 1) τ := fun τ hτ ↦ by
      have hz_ne : ∀ i : seq.supp k, (uBar + τ • (seq.u k - uBar)).ofLp i ≠ 0 := fun i ↦
        abs_pos.1 (hnu_pos.trans ((hseg_prop τ hτ).2 i))
      have hc2 := contDiffAt_objectiveSub (A := A) hf (q := q) lam (seq.supp k) hz_ne
      have hgrad_diff_at : DifferentiableAt ℝ (gradient (objectiveSub A f q lam (seq.supp k)))
          (uBar + τ • (seq.u k - uBar)) := by
        have h1 : ContDiffAt ℝ 1 (fderiv ℝ (objectiveSub A f q lam (seq.supp k)))
            (uBar + τ • (seq.u k - uBar)) := hc2.fderiv_right (m := 1) (by decide)
        let e : StrongDual ℝ (EuclideanSpace ℝ (seq.supp k)) →L[ℝ]
            EuclideanSpace ℝ (seq.supp k) :=
          LinearMap.toContinuousLinearMap
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (seq.supp k))).symm.toLinearMap
        have hcomp : gradient (objectiveSub A f q lam (seq.supp k)) =
            e ∘ fderiv ℝ (objectiveSub A f q lam (seq.supp k)) := rfl
        rw [hcomp]
        exact (e.contDiff.contDiffAt.comp _ h1).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun s : ℝ ↦ uBar + s • (seq.u k - uBar)) (seq.u k - uBar) τ := by
        simpa using (hasDerivAt_id τ).smul_const (seq.u k - uBar) |>.const_add uBar
      rw [hessianSub_def]
      exact (hgrad_diff_at.hasFDerivAt.comp_hasDerivAt τ hline).hasDerivWithinAt
    have hγ_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖hessianSub A f q lam (seq.supp k) (uBar + τ • (seq.u k - uBar)) (seq.u k - uBar)‖ ≤
          cHat2 * ‖seq.u k - uBar‖ := fun τ hτ ↦ by
      set z := uBar + τ • (seq.u k - uBar)
      set y := embedSubspace (seq.supp k) z
      have hy_C : y ∈ C := (hseg_prop τ hτ).1
      have hz_gt : ∀ i : seq.supp k, nu q lam LT < |z.ofLp i| := (hseg_prop τ hτ).2
      have hsupp_y : support y = seq.supp k := by
        ext i; rw [mem_support_iff]; simp only [y, embedSubspace_apply]
        split_ifs with hi
        · exact iff_of_true (abs_pos.1 (hnu_pos.trans (hz_gt ⟨i, hi⟩))) hi
        · exact iff_of_false (not_not.2 rfl) hi
      have hy_ne : y ≠ 0 := by
        rw [← support_nonempty_iff, hsupp_y]; exact support_nonempty_iff.2 hx_ne
      have hy_min : nu q lam LT ≤ minAbsNonzero y := by
        rw [le_minAbsNonzero_iff hy_ne]
        intro i hi
        have hiS : i ∈ seq.supp k := hsupp_y ▸ hi
        rw [show y.ofLp i = z.ofLp ⟨i, hiS⟩ from embedSubspace_apply_of_mem z hiS]
        exact (hz_gt ⟨i, hiS⟩).le
      have hH_y := (hderiv y hy_C hy_ne hy_min).2.1
      have hH_le_c : ‖hessianSub A f q lam (seq.supp k) z‖ ≤ cHat2 := by
        have hrz : restrictSubspace (seq.supp k) y = z := restrictSubspace_embedSubspace _ z
        have heq : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (w : EuclideanSpace ℝ (Fin n)),
            ‖hessianSub A f q lam S₁ (restrictSubspace S₁ w)‖ =
              ‖hessianSub A f q lam S₂ (restrictSubspace S₂ w)‖ := by
          rintro S₁ _ rfl _; rfl
        rw [← hrz, ← heq (support y) (seq.supp k) hsupp_y y]
        exact hH_y
      calc ‖hessianSub A f q lam (seq.supp k) z (seq.u k - uBar)‖
          ≤ ‖hessianSub A f q lam (seq.supp k) z‖ * ‖seq.u k - uBar‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ cHat2 * ‖seq.u k - uBar‖ :=
            mul_le_mul_of_nonneg_right hH_le_c (norm_nonneg _)
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ hγ_deriv τ hτ) (fun τ hτ ↦ hγ_bound τ hτ)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hγ0 : γ 0 = gradient (objectiveSub A f q lam (seq.supp k)) uBar := by simp [γ]
    have hγ1 : γ 1 = seq.r k := by simp [γ]
    rw [hγ1, hγ0, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmv
    exact hmv
  have hnorm_u_eq : ‖seq.u k - uBar‖ = ‖seq.x k - seq.xBar k‖ := by
    calc ‖seq.u k - uBar‖
        = ‖embedSubspace (seq.supp k) (seq.u k - uBar)‖ :=
          ((embedSubspace (seq.supp k)).norm_map _).symm
      _ = ‖seq.x k - seq.xBar k‖ := by
          rw [map_sub, embedSubspace_restrictSubspace_eq Subset.rfl,
            embedSubspace_restrictSubspace_eq hsupp_eq.le]
  calc ‖seq.r k‖
      = ‖(seq.r k - gradient (objectiveSub A f q lam (seq.supp k)) uBar) +
          gradient (objectiveSub A f q lam (seq.supp k)) uBar‖ := by rw [sub_add_cancel]
    _ ≤ ‖seq.r k - gradient (objectiveSub A f q lam (seq.supp k)) uBar‖ +
          ‖gradient (objectiveSub A f q lam (seq.supp k)) uBar‖ := norm_add_le _ _
    _ ≤ cHat2 * ‖seq.u k - uBar‖ + (LHat + LT) * ‖seq.x k - seq.xBar k‖ :=
        add_le_add hgrad_diff hnorm_uBar
    _ = (LHat + LT + cHat2) * ‖seq.x k - seq.xBar k‖ := by rw [hnorm_u_eq]; ring

/-- Existential form of Lemma 4.4: there exists $\widetilde{c}_2 > 0$ such that
$\|r^k\| \le \widetilde{c}_2 \|x^k - \overline{x}^k\|$ for all $k \in \mathcal{K}_2$. -/
theorem exists_norm_r_le_mul_norm_sub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    ∃ cTilde2 > (0 : ℝ), ∀ k ∈ seq.K2, ‖seq.r k‖ ≤ cTilde2 * ‖seq.x k - seq.xBar k‖ := by
  obtain ⟨LHat, hLHat_pos, hLipGrad⟩ := exists_lipschitzOn_gradient_psi seq hf hbdd hq hlam
  obtain ⟨cHat2, hcHat2_pos, hbd⟩ :=
    exists_infDist_limitingSubdiff_bound hf hbdd hq hlam seq hLHat_pos.le hLipGrad
  have hLT_pos : 0 < LTilde tauTilde alphaTilde muMax LHat :=
    (seq.hmuMin.trans_le (muMin_le_muBar seq 0)).trans
      (muBar_lt_LTilde seq hf hbdd hq hlam hLHat_pos.le hLipGrad 0)
  refine ⟨LHat + LTilde tauTilde alphaTilde muMax LHat + cHat2, by positivity, fun k hk ↦ ?_⟩
  have hinf := infDist_zero_limitingSubdiff_objective (A := A) hf hq hlam (seq.x k)
  simpa only [hinf] using hbd k hk

/-- Vanishing of $\|r^k\|$ and $\|d^k\|$ along $\mathcal{K}_2$ under Assumption 4.1
(Lemma 4.4, second part). -/
theorem tendsto_norm_r_and_d_on_K2 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    Tendsto (fun k ↦ ‖seq.r k‖) (atTop ⊓ 𝓟 seq.K2) (𝓝 0) ∧
      Tendsto (fun k ↦ ‖seq.d k‖) (atTop ⊓ 𝓟 seq.K2) (𝓝 0) := by
  obtain ⟨cTilde2, hcTilde2_pos, hr_bd⟩ := exists_norm_r_le_mul_norm_sub hf hbdd hq hlam seq
  have hdiff := tendsto_norm_x_sub_xBar hf hbdd hq hlam hAss1 seq
  have hr_tend : Tendsto (fun k ↦ ‖seq.r k‖) (atTop ⊓ 𝓟 seq.K2) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev : ∀ᶠ k in atTop, ‖seq.x k - seq.xBar k‖ < ε / cTilde2 :=
      (Metric.tendsto_nhds.1 hdiff (ε / cTilde2) (div_pos hε hcTilde2_pos)).mono fun k hk ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
    exact (Filter.eventually_inf_principal.2 (hev.mono fun k hk hK2 ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      calc ‖seq.r k‖ ≤ cTilde2 * ‖seq.x k - seq.xBar k‖ := hr_bd k hK2
        _ < cTilde2 * (ε / cTilde2) := mul_lt_mul_of_pos_left hk hcTilde2_pos
        _ = ε := mul_div_cancel₀ ε hcTilde2_pos.ne'))
  have hd_tend : Tendsto (fun k ↦ ‖seq.d k‖) (atTop ⊓ 𝓟 seq.K2) (𝓝 0) := by
    have h1σ : 0 < 1 - σ := by linarith [seq.hσ.2]
    have hrpow_tend : Tendsto (fun k ↦ b₂⁻¹ * ‖seq.r k‖ ^ (1 - σ)) (atTop ⊓ 𝓟 seq.K2) (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ ‖seq.r k‖ ^ (1 - σ)) (atTop ⊓ 𝓟 seq.K2) (𝓝 ((0 : ℝ) ^ (1 - σ))) :=
        (Real.continuous_rpow_const h1σ.le).continuousAt.tendsto.comp hr_tend
      rw [Real.zero_rpow h1σ.ne'] at h0
      simpa only [mul_zero] using h0.const_mul b₂⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_tend
      (Eventually.of_forall fun k ↦ norm_nonneg _) ?_
    exact Filter.eventually_inf_principal.2 (Eventually.of_forall fun k hk ↦
      (norm_d_le_inv_b2_mul_norm_r_rpow seq hf hbdd hq hlam hk).2)
  exact ⟨hr_tend, hd_tend⟩

/-! ### Lemma 4.5 (`supp-lemma`) -/

/-- Support identification and eventual Step-2 regime under Assumption 4.1 (Lemma 4.5):
there exist a nonempty support $S_* \subseteq \mathrm{Fin}\,n$ and $\widehat{k} \in \mathbb{N}$
such that for all $k \ge \widehat{k}$, $\mathrm{supp}(x^k) = \mathrm{supp}(\overline{x}^k) = S_*$
and $k \in \mathcal{K}_2$, and every cluster point $x^* \in \Omega(x^0)$ satisfies
$\mathrm{supp}(x^*) = S_*$. -/
theorem exists_stable_support_and_eventually_K2 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    ∃ SStar : Finset (Fin n), SStar.Nonempty ∧
      (∃ kHat : ℕ, ∀ k ≥ kHat,
        seq.supp k = SStar ∧ support (seq.xBar k) = SStar ∧ k ∈ seq.K2) ∧
      (∀ xStar ∈ seq.clusterSet, support xStar = SStar) := by
  obtain ⟨LHat, hLHat_pos, hLipGrad⟩ := exists_lipschitzOn_gradient_psi seq hf hbdd hq hlam
  let LT := LTilde tauTilde alphaTilde muMax LHat
  have hLT : ∀ k, seq.muBar k < LT :=
    fun k ↦ muBar_lt_LTilde seq hf hbdd hq hlam hLHat_pos.le hLipGrad k
  have hLT_pos : 0 < LT := (seq.hmuMin.trans_le (muMin_le_muBar seq 0)).trans (hLT 0)
  have hnu_pos : 0 < nu q lam LT := nu_pos hq hlam hLT_pos
  obtain ⟨_, varpi, hvarpi_pos, hvarpi, _⟩ := exists_varpi_le_omegaBar seq hbdd hq hlam hLT
  have hdiff := tendsto_norm_x_sub_xBar hf hbdd hq hlam hAss1 seq
  have hd_tend := (tendsto_norm_r_and_d_on_K2 hf hbdd hq hlam hAss1 seq).2
  let δ_sw : ℝ := min (nu q lam LT / 3)
    (2 ^ (q - 3) * varpi /
      (2 * lam * q * (1 - q) * (2 - q) * nu q lam LT ^ (q - 3)))
  have hδ_sw_pos : 0 < δ_sw := by
    refine lt_min (by positivity) ?_
    have h1q : 0 < 1 - q := sub_pos.2 hq.2
    have h2q : 0 < 2 - q := by linarith [hq.2]
    have hq0 : 0 < q := hq.1
    positivity
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hdiff δ_sw hδ_sw_pos
  have hd_ev : ∃ K₂ : ℕ, ∀ k ≥ K₂, k ∈ seq.K2 → ‖seq.d k‖ < nu q lam LT / 3 := by
    have h1 := Filter.eventually_inf_principal.1
      (Metric.tendsto_nhds.1 hd_tend (nu q lam LT / 3) (by positivity))
    rw [Filter.eventually_atTop] at h1
    obtain ⟨K₂, hK₂⟩ := h1
    exact ⟨K₂, fun k hk hmem ↦ by
      have h := hK₂ k hk hmem
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h⟩
  obtain ⟨K₂, hK₂⟩ := hd_ev
  let K₀ : ℕ := max K₁ K₂
  have hstep_small : ∀ k ≥ K₀, ‖seq.x k - seq.xBar k‖ < δ_sw := fun k hk ↦ by
    have h := hK₁ k ((le_max_left K₁ K₂).trans hk)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hstep_nu3 : ∀ k ≥ K₀, ‖seq.x k - seq.xBar k‖ < nu q lam LT / 3 :=
    fun k hk ↦ (hstep_small k hk).trans_le (min_le_left _ _)
  -- For all k ≥ K₀ + 1, every nonzero coordinate of x^k exceeds nu / 2
  have hx_coord_gt : ∀ k ≥ K₀ + 1, ∀ i ∈ seq.supp k, nu q lam LT / 2 < |(seq.x k).ofLp i| := by
    intro k hk i hi
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : K₀ ≤ j := by omega
    by_cases hj2 : j ∈ seq.K2
    · have hsw := (seq.mem_K2_iff).1 hj2
      have hstep2 := seq.hstep2 j hsw
      have hd_lt : ‖seq.d j‖ < nu q lam LT / 3 := hK₂ j ((le_max_right K₁ K₂).trans hj) hj2
      have hi_j : i ∈ seq.supp j := by
        by_contra hni
        have hxj0 : (seq.x j).ofLp i = 0 := by
          simpa only [mem_support_iff, not_not] using hni
        have hdj0 : (seq.d j).ofLp i = 0 := by
          have : i ∉ support (seq.d j) := fun h ↦ hni (seq.hd_supp j hsw h)
          simpa only [mem_support_iff, not_not] using this
        have hx1 : (seq.x (j + 1)).ofLp i = 0 := by
          rw [hstep2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxj0, hdj0, mul_zero, add_zero]
        exact mem_support_iff.1 hi hx1
      have hxj_gt : nu q lam LT < |(seq.x j).ofLp i| :=
        (nu_lt_minAbsNonzero_x_of_mem_K2 seq hq hlam hLT hj2).trans_le (minAbsNonzero_le hi_j)
      have hdi_lt : |(seq.d j).ofLp i| < nu q lam LT / 3 := by
        have h := PiLp.norm_apply_le (seq.d j) i
        rw [Real.norm_eq_abs] at h
        exact h.trans_lt hd_lt
      have hα_le : seq.alpha j ≤ 1 := seq.alpha_le_one j
      have hα_pos : 0 < seq.alpha j := seq.alpha_pos j
      have hstep_i : |(seq.x (j + 1)).ofLp i - (seq.x j).ofLp i| < nu q lam LT / 3 := by
        rw [hstep2, PiLp.add_apply, add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (pow_pos seq.hβ.1 _)]
        calc β ^ seq.mStep j * |(seq.d j).ofLp i|
            ≤ 1 * |(seq.d j).ofLp i| :=
              mul_le_mul_of_nonneg_right (by simpa [seq.alpha_def] using hα_le) (abs_nonneg _)
          _ = |(seq.d j).ofLp i| := one_mul _
          _ < nu q lam LT / 3 := hdi_lt
      have htri := abs_sub_abs_le_abs_sub ((seq.x j).ofLp i) ((seq.x (j + 1)).ofLp i)
      rw [abs_sub_comm] at htri
      linarith
    · have hstep1 := seq.hstep1 j (by rwa [← seq.mem_K2_iff])
      have hiB : i ∈ support (seq.xBar j) := by
        rw [← hstep1]; exact hi
      rw [hstep1]
      linarith [nu_lt_abs_xBar seq hq hlam hLT j i hiB]
  -- Hence for all k ≥ K₀ + 1, k ∈ K₂!
  have hev_K2 : ∀ k ≥ K₀ + 1, k ∈ seq.K2 := fun k hk ↦
    switchingCondition_of_small_step seq hq hlam hLT hvarpi_pos hvarpi
      (hx_coord_gt k hk) (hstep_small k (by omega)).le
  -- And for all k ≥ K₀ + 1, supp(x^k) = supp(x̄^k) and supp(x^(k+1)) = supp(x^k)
  have hsupp_bar : ∀ k ≥ K₀ + 1, support (seq.xBar k) = seq.supp k := fun k hk ↦ by
    have hsw := (seq.mem_K2_iff).1 (hev_K2 k hk)
    rw [switchingCondition_def] at hsw
    exact (support_eq_of_signVec_eq hsw.1).symm
  have hsupp_succ : ∀ k ≥ K₀ + 1, seq.supp (k + 1) = seq.supp k := fun k hk ↦ by
    have hk2 := hev_K2 k hk
    have hsw := (seq.mem_K2_iff).1 hk2
    have hstep2 := seq.hstep2 k hsw
    have hd_lt : ‖seq.d k‖ < nu q lam LT / 3 := hK₂ k (by omega) hk2
    ext i
    simp only [mem_support_iff]
    by_cases hi : i ∈ seq.supp k
    · have hxk_gt : nu q lam LT < |(seq.x k).ofLp i| :=
        (nu_lt_minAbsNonzero_x_of_mem_K2 seq hq hlam hLT hk2).trans_le (minAbsNonzero_le hi)
      have hdi_lt : |(seq.d k).ofLp i| < nu q lam LT / 3 := by
        have h := PiLp.norm_apply_le (seq.d k) i
        rw [Real.norm_eq_abs] at h
        exact h.trans_lt hd_lt
      have hα_le : β ^ seq.mStep k ≤ 1 := by simpa [seq.alpha_def] using seq.alpha_le_one k
      have hstep_i : |β ^ seq.mStep k * (seq.d k).ofLp i| < nu q lam LT / 3 := by
        rw [abs_mul, abs_of_pos (pow_pos seq.hβ.1 _)]
        calc β ^ seq.mStep k * |(seq.d k).ofLp i|
            ≤ 1 * |(seq.d k).ofLp i| := mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)
          _ = |(seq.d k).ofLp i| := one_mul _
          _ < nu q lam LT / 3 := hdi_lt
      have hpos : 0 < |(seq.x (k + 1)).ofLp i| := by
        rw [hstep2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have htri := abs_sub_abs_le_abs_sub ((seq.x k).ofLp i)
          (-(β ^ seq.mStep k * (seq.d k).ofLp i))
        rw [sub_neg_eq_add, abs_neg] at htri
        linarith
      exact iff_of_true (abs_pos.1 hpos) (mem_support_iff.1 hi)
    · have hxk0 : (seq.x k).ofLp i = 0 := by simpa only [mem_support_iff, not_not] using hi
      have hdk0 : (seq.d k).ofLp i = 0 := by
        have : i ∉ support (seq.d k) := fun h ↦ hi (seq.hd_supp k hsw h)
        simpa only [mem_support_iff, not_not] using this
      have hx1 : (seq.x (k + 1)).ofLp i = 0 := by
        rw [hstep2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxk0, hdk0, mul_zero, add_zero]
      exact iff_of_false (not_not.2 hx1) (not_not.2 hxk0)
  let SStar : Finset (Fin n) := seq.supp (K₀ + 1)
  have hSStar_ne : SStar.Nonempty :=
    support_nonempty_iff.2 (seq.x_ne_zero_of_mem_K2 (hev_K2 (K₀ + 1) le_rfl)).1
  have hsupp_const : ∀ k ≥ K₀ + 1, seq.supp k = SStar := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, hsupp_succ (K₀ + 1 + m) (by omega), ih (by omega)]
  refine ⟨SStar, hSStar_ne, ⟨K₀ + 1, fun k hk ↦
    ⟨hsupp_const k hk, (hsupp_bar k hk).trans (hsupp_const k hk), hev_K2 k hk⟩⟩, ?_⟩
  intro xStar hxStar
  rw [seq.mem_clusterSet_iff] at hxStar
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := subseq_tendsto_of_neBot (hxStar.neBot)
  ext i
  have hcoord_tend : Tendsto (fun j ↦ (seq.x (φ j)).ofLp i) atTop (𝓝 (xStar.ofLp i)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous.continuousAt.tendsto.comp hφ_tend
  have hev_large : ∀ᶠ j in atTop, K₀ + 1 ≤ φ j :=
    hφ_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop (K₀ + 1))
  simp only [mem_support_iff]
  by_cases hi : i ∈ SStar
  · refine iff_of_true ?_ hi
    have hge : nu q lam LT / 2 ≤ |xStar.ofLp i| := by
      refine ge_of_tendsto (continuous_abs.continuousAt.tendsto.comp hcoord_tend)
        (hev_large.mono fun j hj ↦ ?_)
      exact (hx_coord_gt (φ j) hj i ((hsupp_const (φ j) hj).symm ▸ hi)).le
    exact abs_pos.1 (lt_of_lt_of_le (by positivity) hge)
  · refine iff_of_false ?_ hi
    have heq0 : xStar.ofLp i = 0 := by
      refine tendsto_nhds_unique hcoord_tend (tendsto_const_nhds.congr'
        (hev_large.mono fun j hj ↦ ?_))
      have hni : i ∉ seq.supp (φ j) := (hsupp_const (φ j) hj).symm ▸ hi
      exact (by simpa only [mem_support_iff, not_not] using hni : (seq.x (φ j)).ofLp i = 0).symm
    exact not_not.2 heq0

/-! ### Proposition 4.1 (`obj-rlinear`) -/

/-- $Q$-linear convergence of the objective value sequence $\{F(x^k)\}$ under Assumption 4.1
and the KL property of exponent $1/2$ on the cluster point set $\Omega(x^0)$ (Proposition 4.1,
general form also reused in Theorem 4.1 (ii)). -/
theorem objective_qLinear_of_kl_half_on_clusterSet {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (hKL : ∀ x ∈ seq.clusterSet,
      VariationalAnalysis.HasSubdiffLojasiewiczAt
        (fun z ↦ (objective A f q lam z : EReal)) x (1 / 2)) :
    ∃ FStar : ℝ, Tendsto (fun k ↦ objective A f q lam (seq.x k)) atTop (𝓝 FStar) ∧
      ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ kHat : ℕ, ∀ k ≥ kHat,
        0 < objective A f q lam (seq.x k) - FStar ∧
        objective A f q lam (seq.x (k + 1)) - FStar ≤
          ρ * (objective A f q lam (seq.x k) - FStar) := by
  obtain ⟨FStar, hFStar⟩ := exists_tendsto_objective_seq seq hbdd hq hlam
  obtain ⟨gammaHat, hgamma_pos, hdec⟩ := exists_sufficient_decrease hf hbdd hq hlam hAss1 seq
  obtain ⟨cTilde2, hcTilde2_pos, hr_bd⟩ := exists_norm_r_le_mul_norm_sub hf hbdd hq hlam seq
  obtain ⟨_, _, ⟨K₂, hK₂⟩, _⟩ :=
    exists_stable_support_and_eventually_K2 hf hbdd hq hlam hAss1 seq
  -- Strict monotonicity F(x^(k+1)) < F(x^k) since x^k ≠ x̄^k
  have hstrict : ∀ k, objective A f q lam (seq.x (k + 1)) < objective A f q lam (seq.x k) := by
    intro k
    have hpos : 0 < ‖seq.x k - seq.xBar k‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (seq.hne k)))
    have h1 := hdec k
    nlinarith
  have hDelta_pos : ∀ k, 0 < objective A f q lam (seq.x k) - FStar := fun k ↦ by
    have hanti := antitone_objective_seq seq hq
    have hle : FStar ≤ objective A f q lam (seq.x (k + 1)) :=
      le_of_tendsto hFStar ((Filter.eventually_ge_atTop (k + 1)).mono fun j hj ↦ hanti hj)
    linarith [hstrict k]
  -- Uniform KL of exponent 1/2 on compact clusterSet
  have hΩ_comp := isCompact_clusterSet seq hf hbdd hq hlam
  have hΩ_ne := clusterSet_nonempty seq hf hbdd hq hlam
  have hΩ_const : ∀ x ∈ seq.clusterSet,
      (objective A f q lam x : EReal) = (FStar : EReal) :=
    fun x hx ↦ congrArg ((↑) : ℝ → EReal) (objective_eq_on_clusterSet seq hf hq hFStar x hx)
  obtain ⟨ε, hε_pos, η, hη_pos, c, hc_pos, hKL_unif⟩ :=
    exists_uniform_subdiffLojasiewicz_of_isCompact hΩ_comp hΩ_ne hΩ_const hKL
  rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff] at hKL_unif
  have hdist_tend := tendsto_infDist_clusterSet hf hbdd hq hlam seq
  obtain ⟨K_d, hK_d⟩ := Metric.tendsto_atTop.1 hdist_tend ε hε_pos
  obtain ⟨K_f, hK_f⟩ := Metric.tendsto_atTop.1 hFStar η hη_pos
  let K₀ : ℕ := max K₂ (max K_d K_f)
  -- For all k ≥ K₀: KL inequality gives (c / 2) * Δ_k^(-1/2) * ‖r^k‖ ≥ 1
  --Wait: TauCeti.lojasiewiczProfile c (1/2) t = (c / (1 - 1/2)) * t^(1 - 1/2) = 2 * c * t^(1/2),
  --so deriv (lojasiewiczProfile c (1/2)) t = c * t^(-1/2)!
  have hKL_step : ∀ k ≥ K₀,
      1 ≤ c * (objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2) * ‖seq.r k‖ := by
    intro k hk
    have hk2 : k ∈ seq.K2 := (hK₂ k ((le_max_left _ _).trans hk)).2.2
    have hdist_lt : Metric.infDist (seq.x k) seq.clusterSet < ε := by
      have h := hK_d k ((le_max_left K_d K_f).trans ((le_max_right _ _).trans hk))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
    have hΔ_pos := hDelta_pos k
    have hΔ_lt : objective A f q lam (seq.x k) - FStar < η := by
      have h := hK_f k ((le_max_right K_d K_f).trans ((le_max_right _ _).trans hk))
      rwa [Real.dist_eq, abs_of_pos hΔ_pos] at h
    have hmem_Ioo : (objective A f q lam (seq.x k) : EReal).toReal ∈ Set.Ioo FStar (FStar + η) := by
      rw [EReal.toReal_coe]
      exact ⟨by linarith, by linarith⟩
    have hsub_ne := limitingSubdiff_objective_nonempty (A := A) hf hq hlam (seq.x k)
    have hderiv_eq : deriv (TauCeti.lojasiewiczProfile c (1 / 2))
        (objective A f q lam (seq.x k) - FStar) =
        c * (objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2) := by
      have hd := TauCeti.hasDerivAt_lojasiewiczProfile (c := c) (θ := 1 / 2) (by norm_num) hΔ_pos
      simpa only [neg_div] using hd.deriv
    have hfor_all : ∀ ξ ∈ VariationalAnalysis.limitingSubdiff
        (fun z ↦ (objective A f q lam z : EReal)) (seq.x k),
        1 ≤ (c * (objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2)) * ‖ξ‖ := by
      intro ξ hξ
      have h1 := hKL_unif.2 (seq.x k) hdist_lt (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        hmem_Ioo ξ hξ
      rw [EReal.toReal_coe, hderiv_eq] at h1
      exact h1
    have hinf_ge := (VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hsub_ne
      (by positivity : 0 ≤ c * (objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2))).1
      hfor_all
    rwa [infDist_zero_limitingSubdiff_objective (A := A) hf hq hlam (seq.x k)] at hinf_ge
  -- Deduce Δ_{k+1} ≤ ρ * Δ_k with ρ = 1 - gammaHat / (2 * (c * cTilde2)^2) ∈ (0, 1)
  have hstep_ratio : ∀ k ≥ K₀,
      (gammaHat / (2 * (c * cTilde2) ^ 2)) * (objective A f q lam (seq.x k) - FStar) ≤
        objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1)) := by
    intro k hk
    have hk2 : k ∈ seq.K2 := (hK₂ k ((le_max_left _ _).trans hk)).2.2
    have hΔ_pos := hDelta_pos k
    have h1 := hKL_step k hk
    have h2 : 1 ≤ (c * cTilde2) * (objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2) *
        ‖seq.x k - seq.xBar k‖ := by
      calc 1 ≤ c * (objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2) * ‖seq.r k‖ := h1
        _ ≤ c * (objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2) *
              (cTilde2 * ‖seq.x k - seq.xBar k‖) :=
            mul_le_mul_of_nonneg_left (hr_bd k hk2) (by positivity)
        _ = (c * cTilde2) * (objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2) *
              ‖seq.x k - seq.xBar k‖ := by ring
    have hsq := pow_le_pow_left₀ zero_le_one h2 2
    have hrpow_sq : ((objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2)) ^ 2 =
        (objective A f q lam (seq.x k) - FStar)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]
      norm_num [Real.rpow_neg_one]
    have hsq' : 1 ≤ (c * cTilde2) ^ 2 * (objective A f q lam (seq.x k) - FStar)⁻¹ *
        ‖seq.x k - seq.xBar k‖ ^ 2 := by
      have hexp : ((c * cTilde2) * (objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2) *
          ‖seq.x k - seq.xBar k‖) ^ 2 =
          (c * cTilde2) ^ 2 *
            ((objective A f q lam (seq.x k) - FStar) ^ (-(1 : ℝ) / 2)) ^ 2 *
            ‖seq.x k - seq.xBar k‖ ^ 2 := by ring
      rw [hexp, hrpow_sq] at hsq
      linarith
    have hnorm_ge : (objective A f q lam (seq.x k) - FStar) / (c * cTilde2) ^ 2 ≤
        ‖seq.x k - seq.xBar k‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq' hΔ_pos.le
      rw [mul_one, show (objective A f q lam (seq.x k) - FStar) *
          ((c * cTilde2) ^ 2 * (objective A f q lam (seq.x k) - FStar)⁻¹ *
            ‖seq.x k - seq.xBar k‖ ^ 2) =
          (c * cTilde2) ^ 2 * ‖seq.x k - seq.xBar k‖ ^ 2 *
            ((objective A f q lam (seq.x k) - FStar) *
              (objective A f q lam (seq.x k) - FStar)⁻¹) by ring,
        mul_inv_cancel₀ hΔ_pos.ne', mul_one] at hmul
      exact (div_le_iff₀ (by positivity)).2 (by linarith)
    have hdec_k : (gammaHat / 2) * ‖seq.x k - seq.xBar k‖ ^ 2 ≤
        objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1)) := by
      linarith [hdec k]
    calc (gammaHat / (2 * (c * cTilde2) ^ 2)) * (objective A f q lam (seq.x k) - FStar)
        = (gammaHat / 2) * ((objective A f q lam (seq.x k) - FStar) / (c * cTilde2) ^ 2) := by
          ring
      _ ≤ (gammaHat / 2) * ‖seq.x k - seq.xBar k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
      _ ≤ objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1)) := hdec_k
  let ρ : ℝ := 1 - gammaHat / (2 * (c * cTilde2) ^ 2)
  have hρ_lt1 : ρ < 1 := by
    dsimp [ρ]; linarith [show 0 < gammaHat / (2 * (c * cTilde2) ^ 2) by positivity]
  have hρ_pos : 0 < ρ := by
    have h1 := hstep_ratio K₀ le_rfl
    have hΔ0 := hDelta_pos K₀
    have hΔ1 := hDelta_pos (K₀ + 1)
    have hlt : (gammaHat / (2 * (c * cTilde2) ^ 2)) * (objective A f q lam (seq.x K₀) - FStar) <
        objective A f q lam (seq.x K₀) - FStar := by linarith
    have hlt1 : gammaHat / (2 * (c * cTilde2) ^ 2) < 1 := by nlinarith
    dsimp [ρ]; linarith
  refine ⟨FStar, hFStar, ρ, ⟨hρ_pos, hρ_lt1⟩, K₀, fun k hk ↦ ⟨hDelta_pos k, ?_⟩⟩
  have h1 := hstep_ratio k hk
  dsimp [ρ]; linarith

/-- Proposition 4.1 (`obj-rlinear`): under Assumption 4.1, if $F$ is a KL function of exponent
$1/2$, then $\{F(x^k)\}_{k \in \mathbb{N}}$ converges to some $F^*$ at a $Q$-linear rate. -/
theorem objective_qLinear_convergence {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (hKL : ∀ x : EuclideanSpace ℝ (Fin n),
      VariationalAnalysis.HasSubdiffLojasiewiczAt
        (fun z ↦ (objective A f q lam z : EReal)) x (1 / 2)) :
    ∃ FStar : ℝ, Tendsto (fun k ↦ objective A f q lam (seq.x k)) atTop (𝓝 FStar) ∧
      ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ kHat : ℕ, ∀ k ≥ kHat,
        0 < objective A f q lam (seq.x k) - FStar ∧
        objective A f q lam (seq.x (k + 1)) - FStar ≤
          ρ * (objective A f q lam (seq.x k) - FStar) :=
  objective_qLinear_of_kl_half_on_clusterSet hf hbdd hq hlam hAss1 seq fun x _ ↦ hKL x

end Papers.arxiv_2203_02957
