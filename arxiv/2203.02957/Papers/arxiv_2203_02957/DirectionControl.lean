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
public import Papers.arxiv_2203_02957.ObjectiveConvergence
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.Sequences

/-!
# Direction-Control Implies Curve-Ratio Condition (`arXiv:2203.02957`)

Formalization of Lemma 4.7 (`lemma-cond`) of Yuqia Wu, Shaohua Pan, and Xiaoqi Yang,
*"A regularized Newton method for $\ell_q$-norm composite optimization problems"*,
`arXiv:2203.02957`: under Assumption 4.1, if the regularized Newton direction $d^k$ satisfies the
ZeroFPR/BELLA direction-control condition $\|d^k\| \le \widehat{c}\|x^k - \overline{x}^k\|$
for all $k \in \mathcal{K}_2$, then Assumption 4.2 (`CurveRatioCondition`) necessarily holds.
-/

public section

namespace Papers.arxiv_2203_02957

open scoped RealInnerProductSpace NNReal ENNReal
open Filter Topology Set

/-! ### Eigenbasis Helpers for Symmetric Positive-Definite Operators -/

private lemma inner_apply_eq_sum_eigenvalues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {T : E →L[ℝ] E} (hT : T.toLinearMap.IsSymmetric) (hn : Module.finrank ℝ E = n)
    (v : E) :
    ⟪T v, v⟫ = ∑ i : Fin n, hT.eigenvalues hn i * ((hT.eigenvectorBasis hn).repr v i) ^ 2 := by
  let b := hT.eigenvectorBasis hn
  calc ⟪T v, v⟫
      = ⟪b.repr (T v), b.repr v⟫ := (b.repr.inner_map_map (T v) v).symm
    _ = ∑ i : Fin n, (b.repr (T v) i) * (b.repr v i) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, Pi.star_apply, mul_comm]
    _ = ∑ i : Fin n, hT.eigenvalues hn i * (b.repr v i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 := hT.eigenvectorBasis_apply_self_apply hn v i
        change (b.repr (T v) i) * (b.repr v i) = hT.eigenvalues hn i * (b.repr v i) ^ 2
        rw [show b.repr (T v) i = hT.eigenvalues hn i * b.repr v i from h1]
        ring

private lemma norm_sq_eq_sum_repr_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E) (v : E) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (b.repr v i) ^ 2 := by
  rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma eigenvalues_ge_minEig {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    {T : E →L[ℝ] E} (hT : T.toLinearMap.IsSymmetric) (hn : Module.finrank ℝ E = n)
    (i : Fin n) :
    minEig T ≤ hT.eigenvalues hn i := by
  let v := hT.eigenvectorBasis hn i
  have hv_norm : ‖v‖ = 1 := (hT.eigenvectorBasis hn).orthonormal.1 i
  have hTv : T v = hT.eigenvalues hn i • v := hT.apply_eigenvectorBasis hn i
  have hle := minEig_mul_norm_sq_le T v
  rw [hv_norm, one_pow, mul_one, hTv, inner_smul_left, real_inner_self_eq_norm_sq, hv_norm,
    one_pow, mul_one, conj_trivial] at hle
  exact hle

/-! ### Lemma 4.7 (`lemma-cond`) -/

/-- Lemma 4.7 (`lemma-cond`): under Assumption 4.1, if the regularized Newton direction $d^k$
satisfies the direction-control condition $\|d^k\| \le \widehat{c} \|x^k - \overline{x}^k\|$ for
all $k \in \mathcal{K}_2$, then Assumption 4.2 (`CurveRatioCondition`) holds. -/
theorem curveRatioCondition_of_directionControlCondition {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)
    (hDir : seq.DirectionControlCondition) :
    seq.CurveRatioCondition := by
  rw [HpgSRNSequence.directionControlCondition_def] at hDir
  obtain ⟨cHat, hcHat_pos, hcHat⟩ := hDir
  -- Uniform lower bound ϖ > 0 from Lemma 3.3 / 4.1(ii)
  obtain ⟨LHat, hLHat_pos, hLipGrad⟩ := exists_lipschitzOn_gradient_psi seq hf hbdd hq hlam
  let LT := LTilde tauTilde alphaTilde muMax LHat
  have hLT : ∀ k, seq.muBar k < LT :=
    fun k ↦ muBar_lt_LTilde seq hf hbdd hq hlam hLHat_pos.le hLipGrad k
  obtain ⟨_, varpi, hvarpi_pos, _, hvarpi_coord⟩ :=
    exists_varpi_le_omegaBar seq hbdd hq hlam hLT
  -- Combine DirectionControlCondition + Lemma 4.1(ii): ‖d^k‖ ≤ (4 * cHat / varpi) * ‖r^k‖
  let cD : ℝ := 4 * cHat / varpi
  have hcD_pos : 0 < cD := by positivity
  have hd_le_r : ∀ k ∈ seq.K2, ‖seq.dSub k‖ ≤ cD * ‖seq.r k‖ := fun k hk ↦ by
    have h1 := norm_r_ge_varpi_div_four_mul_norm_x_sub seq hf hq hlam hvarpi_pos hvarpi_coord hk
    have h2 := hcHat k hk
    have h3 : ‖seq.d k‖ = ‖seq.dSub k‖ :=
      (norm_d_le_inv_b2_mul_norm_r_rpow seq hf hbdd hq hlam hk).1
    have h4 : ‖seq.x k - seq.xBar k‖ ≤ (4 / varpi) * ‖seq.r k‖ := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / varpi)
      have heq : (4 / varpi) * ((varpi / 4) * ‖seq.x k - seq.xBar k‖) =
          ‖seq.x k - seq.xBar k‖ := by field_simp [hvarpi_pos.ne']
      linarith
    calc ‖seq.dSub k‖ = ‖seq.d k‖ := h3.symm
      _ ≤ cHat * ‖seq.x k - seq.xBar k‖ := h2
      _ ≤ cHat * ((4 / varpi) * ‖seq.r k‖) := mul_le_mul_of_nonneg_left h4 hcHat_pos.le
      _ = cD * ‖seq.r k‖ := by dsimp [cD]; ring
  -- Proof by contradiction
  by_contra hnot
  rw [HpgSRNSequence.curveRatioCondition_def] at hnot
  push Not at hnot
  -- Extract strictly increasing sequence φ : ℕ → ℕ with φ j ∈ K₂ and ratio < 1 / (j + 1)
  have hex_next : ∀ (j K : ℕ), ∃ k ≥ K, k ∈ seq.K2 ∧
      -⟪seq.r k, seq.dSub k⟫ < (1 / ((j : ℝ) + 1)) * (‖seq.r k‖ * ‖seq.dSub k‖) := fun j K ↦
    hnot (1 / ((j : ℝ) + 1)) (by positivity) K
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_next 0 0))
    (fun j prev ↦ Classical.choose (hex_next (j + 1) (prev + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
    have h := (Classical.choose_spec (hex_next (j + 1) (φ j + 1))).1
    exact Nat.lt_of_succ_le h
  have hφ_prop : ∀ j : ℕ, φ j ∈ seq.K2 ∧
      -⟪seq.r (φ j), seq.dSub (φ j)⟫ < (1 / ((j : ℝ) +
        1)) * (‖seq.r (φ j)‖ * ‖seq.dSub (φ j)‖) := by
    intro j
    cases j with
    | zero => exact (Classical.choose_spec (hex_next 0 0)).2
    | succ j => exact (Classical.choose_spec (hex_next (j + 1) (φ j + 1))).2
  -- Extract convergent subsequence seq.x (φ (ψ j)) → xStar ∈ clusterSet
  have hcomp := isCompact_sublevelSet A f hf hbdd hq hlam (seq.x 0)
  obtain ⟨xStar, _, ψ, hψ_mono, hψ_tend⟩ :=
    hcomp.tendsto_subseq (fun j ↦ mem_sublevelSet_x seq hq (φ j))
  let idx : ℕ → ℕ := fun j ↦ φ (ψ j)
  have hidx_mono : StrictMono idx := hφ_strict.comp hψ_mono
  have hxStar_cl : xStar ∈ seq.clusterSet := by
    rw [seq.mem_clusterSet_iff]
    have hcl : ClusterPt xStar (Filter.map (seq.x ∘ idx) atTop) := ClusterPt.of_le_nhds hψ_tend
    exact hcl.mono (by rw [← Filter.map_map]; exact Filter.map_mono hidx_mono.tendsto_atTop)
  -- Support stability (Lemma 4.5)
  obtain ⟨SStar, hSStar_ne, ⟨K_supp, hK_supp⟩, hSStar_cl⟩ :=
    exists_stable_support_and_eventually_K2 hf hbdd hq hlam hAss1 seq
  have hsupp_xStar : support xStar = SStar := hSStar_cl xStar hxStar_cl
  have hxStar_ne : xStar ≠ 0 := support_nonempty_iff.1 (hsupp_xStar.symm ▸ hSStar_ne)
  let s : ℕ := SStar.card
  have hs_pos : 0 < s := SStar.card_pos.2 hSStar_ne
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ SStar) = s := by
    rw [finrank_euclideanSpace, Fintype.card_coe]
  let uStar : EuclideanSpace ℝ SStar := restrictSubspace SStar xStar
  have huStar_ne : ∀ i : SStar, uStar.ofLp i ≠ 0 := fun i ↦ by
    rw [restrictSubspace_apply]; exact mem_support_iff.1 (hsupp_xStar.symm ▸ i.2)
  -- Define u_j, r_j, d_j, G_j on fixed subspace SStar
  let uj : ℕ → EuclideanSpace ℝ SStar := fun j ↦ restrictSubspace SStar (seq.x (idx j))
  let rj : ℕ → EuclideanSpace ℝ SStar := fun j ↦ gradient (objectiveSub A f q lam SStar) (uj j)
  let dj : ℕ → EuclideanSpace ℝ SStar := fun j ↦ restrictSubspace SStar (seq.d (idx j))
  let Gj : ℕ → EuclideanSpace ℝ SStar →L[ℝ] EuclideanSpace ℝ SStar :=
    fun j ↦ regHessianSub A f q lam b₁ b₂ σ SStar (uj j)
  let HStar : EuclideanSpace ℝ SStar →L[ℝ] EuclideanSpace ℝ SStar :=
    hessianSub A f q lam SStar uStar
  let GStar : EuclideanSpace ℝ SStar →L[ℝ] EuclideanSpace ℝ SStar :=
    HStar + (b₁ * zetaSub A f q lam SStar uStar) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ SStar)
  have huj_tend : Tendsto uj atTop (𝓝 uStar) :=
    (restrictSubspace SStar).continuous.continuousAt.tendsto.comp hψ_tend
  -- Continuity of hessianSub at uStar gives Gj j → GStar
  have hH_cont : ContinuousAt (hessianSub A f q lam SStar) uStar := by
    have hc2 := contDiffAt_objectiveSub (A := A) hf (q := q) lam SStar huStar_ne
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (objectiveSub A f q lam SStar)) uStar :=
      hc2.fderiv_right (m := 1) (by decide)
    let e : StrongDual ℝ (EuclideanSpace ℝ SStar) →L[ℝ] EuclideanSpace ℝ SStar :=
      LinearMap.toContinuousLinearMap
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ SStar)).symm.toLinearMap
    have hcomp_g : gradient (objectiveSub A f q lam SStar) =
        e ∘ fderiv ℝ (objectiveSub A f q lam SStar) := rfl
    have hg1 : ContDiffAt ℝ 1 (gradient (objectiveSub A f q lam SStar)) uStar := by
      rw [hcomp_g]; exact e.contDiff.contDiffAt.comp uStar h1
    rw [show hessianSub A f q lam SStar = fderiv ℝ (gradient (objectiveSub A f q lam SStar))
      from funext (hessianSub_def A f q lam SStar)]
    exact hg1.continuousAt_fderiv one_ne_zero
  have hHj_tend : Tendsto (fun j ↦ hessianSub A f q lam SStar (uj j)) atTop (𝓝 HStar) :=
    hH_cont.tendsto.comp huj_tend
  have hzeta_tend : Tendsto (fun j ↦ zetaSub A f q lam SStar (uj j)) atTop
      (𝓝 (zetaSub A f q lam SStar uStar)) := by
    have : Nonempty SStar := hSStar_ne.to_subtype
    have hmin_tend : Tendsto (fun j ↦ minEig (hessianSub A f q lam SStar (uj j))) atTop
        (𝓝 (minEig HStar)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hHj_tend δ hδ
      refine ⟨J, fun j hj ↦ ?_⟩
      rw [Real.dist_eq]
      exact (abs_minEig_sub_le _ _).trans_lt (by simpa only [dist_eq_norm] using hJ j hj)
    have hmax := (hmin_tend.neg).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa only [zetaSub_def] using hmax
  -- rj j → 0 since ‖seq.r (idx j)‖ → 0 by Lemma 4.4
  obtain ⟨J_supp, hJ_supp⟩ : ∃ J : ℕ, ∀ j ≥ J, K_supp ≤ idx j := by
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1
      (hidx_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop K_supp))
    exact ⟨J, hJ⟩
  have hsupp_j : ∀ j ≥ J_supp, seq.supp (idx j) = SStar := fun j hj ↦
    (hK_supp (idx j) (hJ_supp j hj)).1
  have hrj_tend : Tendsto (fun j ↦ ‖rj j‖) atTop (𝓝 0) := by
    have hr_K2 := (tendsto_norm_r_and_d_on_K2 hf hbdd hq hlam hAss1 seq).1
    have hidx_K2 : Tendsto idx atTop (atTop ⊓ 𝓟 seq.K2) :=
      tendsto_inf.2 ⟨hidx_mono.tendsto_atTop,
        tendsto_principal.2 (Eventually.of_forall fun j ↦ (hφ_prop (ψ j)).1)⟩
    have h1 := hr_K2.comp hidx_K2
    refine h1.congr' ((Filter.eventually_ge_atTop J_supp).mono fun j hj ↦ ?_)
    have htr : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (x : EuclideanSpace ℝ (Fin n)),
        ‖gradient (objectiveSub A f q lam S₁) (restrictSubspace S₁ x)‖ =
          ‖gradient (objectiveSub A f q lam S₂) (restrictSubspace S₂ x)‖ := by
      rintro S₁ _ rfl _; rfl
    exact htr (seq.supp (idx j)) SStar (hsupp_j j hj) (seq.x (idx j))
  have hGj_tend : Tendsto Gj atTop (𝓝 GStar) := by
    have hrpow_tend : Tendsto (fun j ↦ ‖rj j‖ ^ σ) atTop (𝓝 0) := by
      have h1 := (Real.continuous_rpow_const seq.hσ.1.le).continuousAt.tendsto.comp hrj_tend
      rwa [Real.zero_rpow seq.hσ.1.ne'] at h1
    have hcoeff : Tendsto (fun j ↦ b₁ * zetaSub A f q lam SStar (uj j) + b₂ * ‖rj j‖ ^ σ) atTop
        (𝓝 (b₁ * zetaSub A f q lam SStar uStar)) := by
      simpa only [mul_zero, add_zero] using
        (hzeta_tend.const_mul b₁).add (hrpow_tend.const_mul b₂)
    have hsum := hHj_tend.add
      (hcoeff.smul (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ SStar))))
    refine hsum.congr fun j ↦ ?_
    exact (regHessianSub_def A f q lam b₁ b₂ σ SStar (uj j)).symm
  -- Symmetry of GStar and Gj j (for j ≥ J_supp), plus PSD of GStar
  have hGStar_symm : GStar.toLinearMap.IsSymmetric := by
    have hH := hessianSub_isSymmetric (A := A) (f := f) hf (q := q) lam SStar huStar_ne
    intro x y
    simp only [GStar, ContinuousLinearMap.coe_coe, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, conj_trivial]
    have := hH x y; simp only [ContinuousLinearMap.coe_coe] at this; rw [this]
  have hGStar_min_nn : 0 ≤ minEig GStar := by
    have : Nonempty SStar := hSStar_ne.to_subtype
    dsimp [GStar]
    rw [minEig_add_smul_id]
    have h1 : -minEig HStar ≤ zetaSub A f q lam SStar uStar := by
      rw [zetaSub_def]; exact le_max_left _ _
    have h2 : 0 ≤ (b₁ - 1) * zetaSub A f q lam SStar uStar :=
      mul_nonneg (by linarith [seq.hb₁]) (zetaSub_nonneg _ _ _ _ _ _)
    linarith
  let lamStar : Fin s → ℝ := hGStar_symm.eigenvalues hdim
  have hlamStar_nn : ∀ i : Fin s, 0 ≤ lamStar i :=
    fun i ↦ hGStar_min_nn.trans (eigenvalues_ge_minEig hGStar_symm hdim i)
  have hGj_symm : ∀ j ≥ J_supp, (Gj j).toLinearMap.IsSymmetric := fun j hj ↦ by
    have huj_ne : ∀ i : SStar, (uj j).ofLp i ≠ 0 := fun i ↦ by
      rw [restrictSubspace_apply]
      exact mem_support_iff.1 ((hsupp_j j hj).symm ▸ i.2)
    have hH := hessianSub_isSymmetric (A := A) (f := f) hf (q := q) lam SStar huj_ne
    intro x y
    simp only [Gj, regHessianSub_def, ContinuousLinearMap.coe_coe, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, conj_trivial]
    have := hH x y; simp only [ContinuousLinearMap.coe_coe] at this; rw [this]
  -- Transport equations for j ≥ J_supp: Gj j (dj j) = -rj j, ‖dj j‖ ≤ cD ‖rj j‖, ratio < 1/(ψ j +
  -- 1)
  have hGj_eq : ∀ j ≥ J_supp, Gj j (dj j) = -rj j := fun j hj ↦ by
    have hsw := (seq.mem_K2_iff).1 (hφ_prop (ψ j)).1
    have h1 := seq.hd_eq (idx j) hsw
    have htr : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (x d : EuclideanSpace ℝ (Fin n)),
        regHessianSub A f q lam b₁ b₂ σ S₁ (restrictSubspace S₁ x) (restrictSubspace S₁ d) =
          -gradient (objectiveSub A f q lam S₁) (restrictSubspace S₁ x) →
        regHessianSub A f q lam b₁ b₂ σ S₂ (restrictSubspace S₂ x) (restrictSubspace S₂ d) =
          -gradient (objectiveSub A f q lam S₂) (restrictSubspace S₂ x) := by
      rintro S₁ _ rfl _ _ h; exact h
    exact htr (seq.supp (idx j)) SStar (hsupp_j j hj) (seq.x (idx j)) (seq.d (idx j)) h1
  have hrj_pos : ∀ j ≥ J_supp, 0 < ‖rj j‖ := fun j hj ↦ by
    have h1 := norm_r_pos_of_mem_K2 seq hf hbdd hq hlam (hφ_prop (ψ j)).1
    have htr : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (x : EuclideanSpace ℝ (Fin n)),
        ‖gradient (objectiveSub A f q lam S₁) (restrictSubspace S₁ x)‖ =
          ‖gradient (objectiveSub A f q lam S₂) (restrictSubspace S₂ x)‖ := by
      rintro S₁ _ rfl _; rfl
    rwa [htr (seq.supp (idx j)) SStar (hsupp_j j hj) (seq.x (idx j))] at h1
  have hdj_le_rj : ∀ j ≥ J_supp, ‖dj j‖ ≤ cD * ‖rj j‖ := fun j hj ↦ by
    have h1 := hd_le_r (idx j) (hφ_prop (ψ j)).1
    have htr : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (x d : EuclideanSpace ℝ (Fin n)),
        ‖restrictSubspace S₁ d‖ ≤
            cD * ‖gradient (objectiveSub A f q lam S₁) (restrictSubspace S₁ x)‖ →
        ‖restrictSubspace S₂ d‖ ≤
            cD * ‖gradient (objectiveSub A f q lam S₂) (restrictSubspace S₂ x)‖ := by
      rintro S₁ _ rfl _ _ h; exact h
    exact htr (seq.supp (idx j)) SStar (hsupp_j j hj) (seq.x (idx j)) (seq.d (idx j)) h1
  have hratio_lt : ∀ j ≥ J_supp,
      -⟪rj j, dj j⟫ < (1 / ((j : ℝ) + 1)) * (‖rj j‖ * ‖dj j‖) := fun j hj ↦ by
    have h1 := (hφ_prop (ψ j)).2
    have htr : ∀ (S₁ S₂ : Finset (Fin n)) (h : S₁ = S₂) (x d : EuclideanSpace ℝ (Fin n)),
        -⟪gradient (objectiveSub A f q lam S₁) (restrictSubspace S₁ x), restrictSubspace S₁ d⟫ <
            (1 / ((ψ j : ℝ) + 1)) *
              (‖gradient (objectiveSub A f q lam S₁) (restrictSubspace S₁ x)‖ *
                ‖restrictSubspace S₁ d‖) →
        -⟪gradient (objectiveSub A f q lam S₂) (restrictSubspace S₂ x), restrictSubspace S₂ d⟫ <
            (1 / ((ψ j : ℝ) + 1)) *
              (‖gradient (objectiveSub A f q lam S₂) (restrictSubspace S₂ x)‖ *
                ‖restrictSubspace S₂ d‖) := by
      rintro S₁ _ rfl _ _ h; exact h
    have h2 := htr (seq.supp (idx j)) SStar (hsupp_j j hj) (seq.x (idx j)) (seq.d (idx j)) h1
    have hψj : (j : ℝ) ≤ ψ j := Nat.cast_le.2 (hψ_mono.id_le j)
    have hinv_le : (1 / ((ψ j : ℝ) + 1)) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h2.trans_le
      (mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hGj_min_pos : ∀ j ≥ J_supp, 0 < minEig (Gj j) := fun j hj ↦ by
    have h1 := le_minEig_regHessianSub A f q lam b₁ b₂ σ hSStar_ne (uj j)
    have h2 : 0 ≤ (b₁ - 1) * zetaSub A f q lam SStar (uj j) :=
      mul_nonneg (by linarith [seq.hb₁]) (zetaSub_nonneg _ _ _ _ _ _)
    have h3 : 0 < b₂ * ‖rj j‖ ^ σ := mul_pos seq.hb₂ (Real.rpow_pos_of_pos (hrj_pos j hj) σ)
    linarith
  -- Eigenvalue convergence via Weyl's inequality (`abs_eigenvalues_sub_le_opNorm`)
  have heig_weyl : ∀ j (hj : J_supp ≤ j) (i : Fin s),
      |(hGj_symm j hj).eigenvalues hdim i - lamStar i| ≤ ‖Gj j - GStar‖ := fun j hj i ↦ by
    have h1 := LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm (hGj_symm j hj) hGStar_symm
      hdim i
    have heq : LinearMap.toContinuousLinearMap ((Gj j).toLinearMap - GStar.toLinearMap) =
        Gj j - GStar := by ext v; rfl
    rwa [heq] at h1
  -- Partition Fin s into I_pos = {i | 0 < lamStar i} and I_zero = {i | lamStar i = 0}
  classical
  let I_pos : Finset (Fin s) := Finset.univ.filter fun i ↦ 0 < lamStar i
  let I_zero : Finset (Fin s) := Finset.univ.filter fun i ↦ lamStar i = 0
  have hpart : ∀ i : Fin s, i ∈ I_pos ∨ i ∈ I_zero := fun i ↦ by
    rcases eq_or_lt_of_le (hlamStar_nn i) with h0 | hpos
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ i, h0.symm⟩)
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos⟩)
  by_cases hIpos : I_pos.Nonempty
  · -- I_pos is nonempty (covers both Case 1: I_zero = ∅ and Case 2 with t > 1 simultaneously!)
    let lamMax : ℝ := I_pos.sup' hIpos lamStar
    have hlamMax_pos : 0 < lamMax := by
      obtain ⟨i₀, hi₀⟩ := hIpos
      exact (Finset.mem_filter.1 hi₀).2.trans_le (Finset.le_sup' lamStar hi₀)
    -- Choose ε > 0 small enough that:
    -- ε ≤ lamMax, and s * ε^2 * cD^2 ≤ 1 / 4
    let ε : ℝ := min lamMax (1 / (2 * cD * Real.sqrt (s : ℝ)))
    have hε_pos : 0 < ε := by
      have hs_r : (0 : ℝ) < s := Nat.cast_pos.2 hs_pos
      positivity
    obtain ⟨J_G, hJ_G⟩ := Metric.tendsto_atTop.1 hGj_tend ε hε_pos
    -- Choose a single large index j with j ≥ max J_supp J_G and 1 / (j + 1) ≤ 3 / (8 * cD * lamMax)
    let cLow : ℝ := 3 / (8 * cD * lamMax)
    have hcLow_pos : 0 < cLow := by positivity
    obtain ⟨J_c, hJ_c⟩ := exists_nat_gt (1 / cLow)
    let j : ℕ := max (max J_supp J_G) J_c
    have hj_supp : J_supp ≤ j := (le_max_left J_supp J_G).trans (le_max_left _ _)
    have hj_G : J_G ≤ j := (le_max_right J_supp J_G).trans (le_max_left _ _)
    have hj_c : J_c ≤ j := le_max_right _ _
    have hGj_close : ‖Gj j - GStar‖ < ε := by
      simpa only [dist_eq_norm] using hJ_G j hj_G
    -- Work in the orthonormal eigenbasis of Gj j
    let hsym := hGj_symm j hj_supp
    let b := hsym.eigenvectorBasis hdim
    let lamJ : Fin s → ℝ := hsym.eigenvalues hdim
    have hlamJ_pos : ∀ i : Fin s, 0 < lamJ i := fun i ↦
      (hGj_min_pos j hj_supp).trans_le (eigenvalues_ge_minEig hsym hdim i)
    -- Spectral representation of rj j and dj j
    -- Since Gj j (dj j) = -rj j: lamJ i * (b.repr (dj j) i) = -(b.repr (rj j) i)
    have hrepr_d : ∀ i : Fin s, b.repr (dj j) i = -(b.repr (rj j) i) / lamJ i := fun i ↦ by
      have h1 := hsym.eigenvectorBasis_apply_self_apply hdim (dj j) i
      change b.repr (Gj j (dj j)) i = lamJ i * b.repr (dj j) i at h1
      rw [hGj_eq j hj_supp, map_neg, PiLp.neg_apply] at h1
      rw [eq_div_iff (hlamJ_pos i).ne']; linarith
    have hr_pos : 0 < ‖rj j‖ := hrj_pos j hj_supp
    -- Normalized coefficients γ_i := b.repr (rj j) i / ‖rj j‖
    let γ : Fin s → ℝ := fun i ↦ b.repr (rj j) i / ‖rj j‖
    have hγ_sum : ∑ i : Fin s, (γ i) ^ 2 = 1 := by
      have h1 := norm_sq_eq_sum_repr_sq b (rj j)
      have h2 : ∑ i : Fin s, (γ i) ^ 2 = (∑ i : Fin s, (b.repr (rj j) i) ^ 2) / ‖rj j‖ ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [γ]; rw [div_pow]
      rw [h2, ← h1, div_self (sq_pos_of_pos hr_pos).ne']
    -- From ‖dj j‖ ≤ cD * ‖rj j‖: ∑ i, (γ i / lamJ i)^2 ≤ cD^2
    have hd_sum : ∑ i : Fin s, (γ i / lamJ i) ^ 2 ≤ cD ^ 2 := by
      have h1 : ‖dj j‖ ^ 2 = ‖rj j‖ ^ 2 * ∑ i : Fin s, (γ i / lamJ i) ^ 2 := by
        rw [norm_sq_eq_sum_repr_sq b (dj j), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrepr_d i]; dsimp [γ]; field_simp [hr_pos.ne', (hlamJ_pos i).ne']
      have h2 : ‖dj j‖ ^ 2 ≤ cD ^ 2 * ‖rj j‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hdj_le_rj j hj_supp) 2
        linarith [show (cD * ‖rj j‖) ^ 2 = cD ^ 2 * ‖rj j‖ ^ 2 by ring]
      rw [h1] at h2
      exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hr_pos)
    -- Bound ∑_{i ∈ I_zero} γ_i^2 ≤ 1 / 4
    have hIzero_sum : ∑ i ∈ I_zero, (γ i) ^ 2 ≤ 1 / 4 := by
      have hterm : ∀ i ∈ I_zero, (γ i) ^ 2 ≤ ε ^ 2 * cD ^ 2 := fun i hi ↦ by
        have hi0 : lamStar i = 0 := (Finset.mem_filter.1 hi).2
        have hlamJ_lt : lamJ i < ε := by
          have h1 := (heig_weyl j hj_supp i).trans_lt hGj_close
          rw [hi0, sub_zero, abs_of_pos (hlamJ_pos i)] at h1
          exact h1
        have hsingle : (γ i / lamJ i) ^ 2 ≤ cD ^ 2 :=
          (Finset.single_le_sum (fun x _ ↦ sq_nonneg (γ x / lamJ x)) (Finset.mem_univ i)).trans
            hd_sum
        have hγ_le : (γ i) ^ 2 ≤ (lamJ i) ^ 2 * cD ^ 2 := by
          rw [div_pow, div_le_iff₀ (sq_pos_of_pos (hlamJ_pos i))] at hsingle
          linarith
        exact hγ_le.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hlamJ_pos i).le hlamJ_lt.le 2) (sq_nonneg cD))
      have hsum_le : ∑ i ∈ I_zero, (γ i) ^ 2 ≤ (I_zero.card : ℝ) * (ε ^ 2 * cD ^ 2) := by
        calc ∑ i ∈ I_zero, (γ i) ^ 2
            ≤ ∑ _ ∈ I_zero, (ε ^ 2 * cD ^ 2) := Finset.sum_le_sum hterm
          _ = (I_zero.card : ℝ) * (ε ^ 2 * cD ^ 2) := by simp
      have hcard_le : (I_zero.card : ℝ) ≤ (s : ℝ) := by
        have h1 : I_zero.card ≤ (Finset.univ : Finset (Fin s)).card :=
          Finset.card_le_card (Finset.subset_univ I_zero)
        rw [Finset.card_univ, Fintype.card_fin] at h1
        exact Nat.cast_le.2 h1
      have hε_le : ε ≤ 1 / (2 * cD * Real.sqrt (s : ℝ)) := min_le_right _ _
      have hε_sq : ε ^ 2 ≤ 1 / (4 * cD ^ 2 * (s : ℝ)) := by
        have h1 := pow_le_pow_left₀ hε_pos.le hε_le 2
        have h2 : (1 / (2 * cD * Real.sqrt (s : ℝ))) ^ 2 = 1 / (4 * cD ^ 2 * (s : ℝ)) := by
          rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
          ring
        rwa [h2] at h1
      calc ∑ i ∈ I_zero, (γ i) ^ 2
          ≤ (I_zero.card : ℝ) * (ε ^ 2 * cD ^ 2) := hsum_le
        _ ≤ (s : ℝ) * (ε ^ 2 * cD ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ ≤ (s : ℝ) * ((1 / (4 * cD ^ 2 * (s : ℝ))) * cD ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_sq (sq_nonneg cD))
              (Nat.cast_nonneg s)
        _ = 1 / 4 := by
            have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs_pos.ne'
            field_simp [hs_ne, hcD_pos.ne']
    -- Hence ∑_{i ∈ I_pos} γ_i^2 ≥ 3 / 4
    have hIpos_sum : 3 / 4 ≤ ∑ i ∈ I_pos, (γ i) ^ 2 := by
      have hdisj : Disjoint I_pos I_zero := Finset.disjoint_filter.2 fun i _ hpos h0 ↦ hpos.ne' h0
      have hunion : I_pos ∪ I_zero = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]; exact hpart i
      have hsplit : ∑ i ∈ I_pos, (γ i) ^ 2 + ∑ i ∈ I_zero, (γ i) ^ 2 = 1 := by
        rw [← Finset.sum_union hdisj, hunion, hγ_sum]
      linarith
    -- Lower bound -⟪rj j, dj j⟫ = ⟪Gj j (dj j), dj j⟫ = ‖rj j‖^2 * ∑ γ_i^2 / lamJ i
    have hinner_eq : -⟪rj j, dj j⟫ = ‖rj j‖ ^ 2 * ∑ i : Fin s, (γ i) ^ 2 / lamJ i := by
      have h1 : -⟪rj j, dj j⟫ = ⟪Gj j (dj j), dj j⟫ := by rw [hGj_eq j hj_supp, inner_neg_left]
      rw [h1, inner_apply_eq_sum_eigenvalues hsym hdim (dj j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrepr_d i]; dsimp [γ]; field_simp [hr_pos.ne', (hlamJ_pos i).ne']; ring
    have hsum_pos_ge : 3 / (8 * lamMax) ≤ ∑ i : Fin s, (γ i) ^ 2 / lamJ i := by
      have hsub : ∑ i ∈ I_pos, (γ i) ^ 2 / lamJ i ≤ ∑ i : Fin s, (γ i) ^ 2 / lamJ i :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ div_nonneg (sq_nonneg _) (hlamJ_pos i).le
      have hterm : ∀ i ∈ I_pos, (γ i) ^ 2 / (2 * lamMax) ≤ (γ i) ^ 2 / lamJ i := fun i hi ↦ by
        have hlam_le : lamJ i ≤ 2 * lamMax := by
          have h1 := (heig_weyl j hj_supp i).trans_lt hGj_close
          have h2 : lamStar i ≤ lamMax := Finset.le_sup' lamStar hi
          have h3 : ε ≤ lamMax := min_le_left _ _
          linarith [(abs_lt.1 h1).2]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (hlamJ_pos i) hlam_le
      calc 3 / (8 * lamMax)
          = (3 / 4 : ℝ) / (2 * lamMax) := by ring
        _ ≤ (∑ i ∈ I_pos, (γ i) ^ 2) / (2 * lamMax) :=
            div_le_div_of_nonneg_right hIpos_sum (by positivity)
        _ = ∑ i ∈ I_pos, (γ i) ^ 2 / (2 * lamMax) := Finset.sum_div _ _ _
        _ ≤ ∑ i ∈ I_pos, (γ i) ^ 2 / lamJ i := Finset.sum_le_sum hterm
        _ ≤ ∑ i : Fin s, (γ i) ^ 2 / lamJ i := hsub
    -- Combine with ‖dj j‖ ≤ cD * ‖rj j‖ to contradict hratio_lt j
    have hinner_ge : cLow * (‖rj j‖ * ‖dj j‖) ≤ -⟪rj j, dj j⟫ := by
      have h1 : ‖rj j‖ * ‖dj j‖ ≤ cD * ‖rj j‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hdj_le_rj j hj_supp) hr_pos.le
        linarith [show ‖rj j‖ * (cD * ‖rj j‖) = cD * ‖rj j‖ ^ 2 by ring]
      calc cLow * (‖rj j‖ * ‖dj j‖)
          ≤ cLow * (cD * ‖rj j‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hcLow_pos.le
        _ = ‖rj j‖ ^ 2 * (3 / (8 * lamMax)) := by dsimp [cLow]; field_simp [hcD_pos.ne']
        _ ≤ ‖rj j‖ ^ 2 * ∑ i : Fin s, (γ i) ^ 2 / lamJ i :=
            mul_le_mul_of_nonneg_left hsum_pos_ge (sq_nonneg _)
        _ = -⟪rj j, dj j⟫ := hinner_eq.symm
    have hinv_le : 1 / ((j : ℝ) + 1) ≤ cLow := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
      have h1 : (1 / cLow) < (J_c : ℝ) := hJ_c
      have h2 : (J_c : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hj_c
      have h3 : 1 / cLow < (j : ℝ) + 1 := by linarith
      have h4 := (div_lt_iff₀ hcLow_pos).1 h3
      linarith
    have hlt := hratio_lt j hj_supp
    have hle2 : (1 / ((j : ℝ) + 1)) * (‖rj j‖ * ‖dj j‖) ≤ cLow * (‖rj j‖ * ‖dj j‖) :=
      mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith
  · -- I_pos is empty: all eigenvalues of GStar are 0, contradicting ‖dj j‖ ≤ cD * ‖rj j‖!
    have hall0 : ∀ i : Fin s, lamStar i = 0 := fun i ↦ by
      rcases hpart i with hp | h0
      · exact absurd ⟨i, hp⟩ hIpos
      · exact (Finset.mem_filter.1 h0).2
    let ε : ℝ := 1 / (2 * cD)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨J_G, hJ_G⟩ := Metric.tendsto_atTop.1 hGj_tend ε hε_pos
    let j : ℕ := max J_supp J_G
    have hj_supp : J_supp ≤ j := le_max_left _ _
    have hj_G : J_G ≤ j := le_max_right _ _
    have hGj_close : ‖Gj j - GStar‖ < ε := by
      simpa only [dist_eq_norm] using hJ_G j hj_G
    let hsym := hGj_symm j hj_supp
    let b := hsym.eigenvectorBasis hdim
    let lamJ : Fin s → ℝ := hsym.eigenvalues hdim
    have hlamJ_pos : ∀ i : Fin s, 0 < lamJ i := fun i ↦
      (hGj_min_pos j hj_supp).trans_le (eigenvalues_ge_minEig hsym hdim i)
    have hlamJ_lt : ∀ i : Fin s, lamJ i < ε := fun i ↦ by
      have h1 := (heig_weyl j hj_supp i).trans_lt hGj_close
      rwa [hall0 i, sub_zero, abs_of_pos (hlamJ_pos i)] at h1
    -- ‖rj j‖^2 = ‖Gj j (dj j)‖^2 = ∑ (lamJ i)^2 (b.repr (dj j) i)^2 ≤ ε^2 ‖dj j‖^2
    have hr_sq : ‖rj j‖ ^ 2 ≤ ε ^ 2 * ‖dj j‖ ^ 2 := by
      have h1 : ‖rj j‖ ^ 2 = ∑ i : Fin s, (lamJ i) ^ 2 * (b.repr (dj j) i) ^ 2 := by
        rw [norm_sq_eq_sum_repr_sq b (rj j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h2 := hsym.eigenvectorBasis_apply_self_apply hdim (dj j) i
        change b.repr (Gj j (dj j)) i = lamJ i * b.repr (dj j) i at h2
        rw [hGj_eq j hj_supp, map_neg, PiLp.neg_apply] at h2
        have h3 : b.repr (rj j) i = -(lamJ i * b.repr (dj j) i) := by linarith
        rw [h3]; ring
      rw [h1, norm_sq_eq_sum_repr_sq b (dj j), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hlamJ_pos i).le (hlamJ_lt i).le 2) (sq_nonneg _)
    have hr_le : ‖rj j‖ ≤ ε * ‖dj j‖ := by
      have h1 := Real.sqrt_le_sqrt hr_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hε_pos.le, Real.sqrt_sq (norm_nonneg _)] at h1
    have hd_le := hdj_le_rj j hj_supp
    have hcontra : ‖rj j‖ ≤ (1 / 2 : ℝ) * ‖rj j‖ := by
      calc ‖rj j‖ ≤ ε * ‖dj j‖ := hr_le
        _ ≤ ε * (cD * ‖rj j‖) := mul_le_mul_of_nonneg_left hd_le hε_pos.le
        _ = (1 / 2 : ℝ) * ‖rj j‖ := by dsimp [ε]; field_simp [hcD_pos.ne']
    linarith [hrj_pos j hj_supp]

end Papers.arxiv_2203_02957
