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
public import PaperLib.Optimization.VariationalAnalysis.PartlySmooth
import PaperLib.Optimization.VariationalAnalysis.ConcavePower
import PaperLib.Optimization.VariationalAnalysis.SeparablePi
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Subdifferential Calculus, Subspace Derivatives, and KL Exponent $1/2$ (`arXiv:2203.02957`)

Formalization of Section 2.2–2.3 of Yuqia Wu, Shaohua Pan, and Xiaoqi Yang, *"A regularized Newton
method for $\ell_q$-norm composite optimization problems"*, `arXiv:2203.02957`:

- **Lemma 2.2 (`subdiff-g`)**: Fréchet, limiting, and horizon subdifferentials and
  subdifferential regularity of $g(x) = \|x\|_q^q$ and the composite objective $F(x)$.
- **Remark 2.1**: equivalence of $L$-type stationary points and limiting critical points
  (`isLStationary_iff_isCriticalPoint`).
- **Lemma 2.3 (`property-FS`)**: subspace $C^2$ smoothness of $F_S$, $C^3$ smoothness of $g_S$,
  explicit gradient/Hessian/third-derivative formulas, uniform derivative bounds on bounded sets
  away from zero, and exact distance to $0 \in \partial F(x)$.
- **Proposition 2.1 (`prop-FS-KL`)**: equivalence between the KL property of exponent $1/2$ of $F$
  at $\overline{x} \neq 0$ and that of $F_{\overline{S}}$ at $\overline{x}_{\overline{S}}$.
- **Uniform Łojasiewicz property**: uniform KL inequality of exponent $1/2$ on compact
  constant-level sets (`exists_uniform_subdiffLojasiewicz_of_isCompact`).
-/

public section

namespace Papers.arxiv_2203_02957

open scoped RealInnerProductSpace NNReal ENNReal Matrix
open Filter Topology Set

/-! ### Private Algebraic and Analytic Helpers -/

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w; rfl

private lemma sign_mul_sign_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Real.sign t * Real.sign t = 1 := by
  rcases lt_or_gt_of_ne ht with h | h
  · simp [Real.sign_of_neg h]
  · simp [Real.sign_of_pos h]

private lemma abs_sign_of_ne_zero {t : ℝ} (ht : t ≠ 0) : |Real.sign t| = 1 := by
  rcases lt_or_gt_of_ne ht with h | h
  · simp [Real.sign_of_neg h]
  · simp [Real.sign_of_pos h]

private lemma sign_eq_const_near {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ s in 𝓝 t, Real.sign s = Real.sign t ∧ s ≠ 0 := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact Filter.Eventually.mono (Iio_mem_nhds hlt) fun s (hs : s < 0) ↦
      ⟨by simp [Real.sign_of_neg hs, Real.sign_of_neg hlt], hs.ne⟩
  · exact Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s (hs : 0 < s) ↦
      ⟨by simp [Real.sign_of_pos hs, Real.sign_of_pos hgt], hs.ne'⟩

private lemma hasDerivAt_abs_rpow_of_ne {p t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * Real.sign t * |t| ^ (p - 1)) t := by
  have hpow := Real.hasDerivAt_rpow_const (p := p) (Or.inl (abs_ne_zero.2 ht))
  rcases lt_or_gt_of_ne ht with h | h
  · refine (hpow.comp t (hasDerivAt_abs_neg h)).congr_deriv ?_
    rw [Real.sign_of_neg h]; ring
  · refine (hpow.comp t (hasDerivAt_abs_pos h)).congr_deriv ?_
    rw [Real.sign_of_pos h]; ring

private lemma hasDerivAt_sign_abs_rpow_of_ne {p t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.sign s * |s| ^ p) (p * |t| ^ (p - 1)) t := by
  have h1 := (hasDerivAt_abs_rpow_of_ne (p := p) ht).const_mul (Real.sign t)
  have hev : (fun s : ℝ ↦ Real.sign t * |s| ^ p) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ Real.sign s * |s| ^ p) :=
    (sign_eq_const_near ht).mono fun s ⟨hsign, _⟩ ↦ by rw [← hsign]
  refine (h1.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  calc Real.sign t * (p * Real.sign t * |t| ^ (p - 1))
      = p * (Real.sign t * Real.sign t) * |t| ^ (p - 1) := by ring
    _ = p * |t| ^ (p - 1) := by rw [sign_mul_sign_of_ne_zero ht, mul_one]

private lemma contDiffAt_abs_rpow_of_ne {p t : ℝ} {k : ℕ∞} (ht : t ≠ 0) :
    ContDiffAt ℝ k (fun s : ℝ ↦ |s| ^ p) t :=
  (Real.contDiffAt_rpow_const_of_ne (abs_ne_zero.2 ht)).comp t (ContDiffAt.abs contDiffAt_id ht)

private lemma smul_lqQuasiNormPow_eq_sum {n : ℕ} (lam q : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    lam * lqQuasiNormPow q z =
      ∑ i : Fin n, VariationalAnalysis.concavePowerPenalty lam q id (z.ofLp i) := by
  rw [lqQuasiNormPow_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private noncomputable def diagCLM {n : ℕ} (S : Finset (Fin n)) :
    (S → ℝ) →L[ℝ] (EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 fun i : S ↦ a i * v.ofLp i
          map_add' := fun u v ↦ by ext i; simp [mul_add]
          map_smul' := fun c v ↦ by ext i; simp [mul_left_comm] }
      map_add' := fun a b ↦ by ext v i; simp [add_mul]
      map_smul' := fun c a ↦ by ext v i; simp [mul_assoc] }

@[simp]
private lemma diagCLM_apply_ofLp {n : ℕ} (S : Finset (Fin n)) (a : S → ℝ)
    (v : EuclideanSpace ℝ S) (i : S) :
    (diagCLM S a v).ofLp i = a i * v.ofLp i := rfl

private lemma norm_diagCLM_le {n : ℕ} (S : Finset (Fin n)) (a : S → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i : S, |a i| ≤ B) :
    ‖diagCLM S a‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hsq : ∑ i : S, ‖(diagCLM S a v).ofLp i‖ ^ 2 ≤ B ^ 2 * ∑ i : S, ‖v.ofLp i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [diagCLM_apply_ofLp, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_abs (a i) ▸ pow_le_pow_left₀ (abs_nonneg _) (ha i) 2) (sq_nonneg (v.ofLp i))
  calc √(∑ i : S, ‖(diagCLM S a v).ofLp i‖ ^ 2)
      ≤ √(B ^ 2 * ∑ i : S, ‖v.ofLp i‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = B * √(∑ i : S, ‖v.ofLp i‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]

private lemma contDiff_psi {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (psi A f) := by
  rw [show psi A f = f ∘ (Matrix.toEuclideanLin A).toContinuousLinearMap from
    funext (psi_def A f)]
  exact hf.comp (Matrix.toEuclideanLin A).toContinuousLinearMap.contDiff

private lemma contDiff_psiSub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (S : Finset (Fin n)) :
    ContDiff ℝ 2 (psiSub A f S) := by
  rw [show psiSub A f S = psi A f ∘ (embedSubspace S).toContinuousLinearMap from
    funext (psiSub_def A f S)]
  exact (contDiff_psi hf).comp (embedSubspace S).toContinuousLinearMap.contDiff

private noncomputable def toDualSymmCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : (E →L[ℝ] ℝ) →L[ℝ] E where
  toFun := (InnerProductSpace.toDual ℝ E).symm
  map_add' x y := map_add _ x y
  map_smul' c x := by simp
  cont := (InnerProductSpace.toDual ℝ E).symm.continuous

private lemma contDiff_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (gradient φ) := by
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) le_rfl
  rw [show gradient φ = toDualSymmCLM E ∘ fderiv ℝ φ from rfl]
  exact (toDualSymmCLM E).contDiff.comp hfderiv

private lemma fderiv_gradient_isSymmetric_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {u : H}
    (hφ : ContDiffAt ℝ 2 φ u) :
    (fderiv ℝ (gradient φ) u).toLinearMap.IsSymmetric := by
  have hsymm : IsSymmSndFDerivAt ℝ φ u := hφ.isSymmSndFDerivAt (by simp)
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ φ) u :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgrad_fd : HasFDerivAt (gradient φ)
      ((toDualSymmCLM H).comp (fderiv ℝ (fderiv ℝ φ) u)) u :=
    (toDualSymmCLM H).hasFDerivAt.comp u hfd2.hasFDerivAt
  rw [hgrad_fd.fderiv]
  intro v w
  change ⟪(InnerProductSpace.toDual ℝ H).symm (fderiv ℝ (fderiv ℝ φ) u v), w⟫ =
    ⟪v, (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ (fderiv ℝ φ) u w)⟫
  rw [InnerProductSpace.toDual_symm_apply, real_inner_comm _ v,
    InnerProductSpace.toDual_symm_apply, hsymm.eq v w]

private lemma coord_ne_zero_of_norm_sub_lt {ι : Type*} [Fintype ι]
    {x y : EuclideanSpace ℝ ι} {i : ι} (hy : y.ofLp i ≠ 0)
    (hxy : ‖x - y‖ < |y.ofLp i| / 2) : x.ofLp i ≠ 0 := by
  have h1 : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have h2 : |y.ofLp i| / 2 < |x.ofLp i| := by
    linarith [abs_sub_abs_le_abs_sub (y.ofLp i) (x.ofLp i),
      abs_sub_comm (y.ofLp i) (x.ofLp i), h1.trans_lt hxy]
  exact abs_pos.1 ((half_pos (abs_pos.2 hy)).trans h2)

private lemma norm_gradient_objectiveSub_eq_of_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q lam : ℝ} {S₁ S₂ : Finset (Fin n)}
    (hS : S₁ = S₂) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (objectiveSub A f q lam S₁) (restrictSubspace S₁ x)‖ =
      ‖gradient (objectiveSub A f q lam S₂) (restrictSubspace S₂ x)‖ := by
  subst hS; rfl

private lemma innerLimitingSubdiff_smul_lqQuasiNormPow {n : ℕ} {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal)) x ↔
      ∀ i : Fin n, x.ofLp i ≠ 0 →
        v.ofLp i = lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal)) =
      fun z ↦ ((∑ i : Fin n, VariationalAnalysis.concavePowerPenalty lam q id (z.ofLp i) : ℝ) :
        EReal) := by ext z; rw [smul_lqQuasiNormPow_eq_sum]
  have hcont : ∀ _ : Fin n, Continuous (VariationalAnalysis.concavePowerPenalty lam q id) :=
    fun _ ↦ VariationalAnalysis.continuous_concavePowerPenalty hq.1.le continuousOn_id
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, ← toDual_eq_innerSL, hfun,
    VariationalAnalysis.mem_limitingSubdiff_sum_euclidean_iff hcont]
  refine forall_congr' fun i ↦ ?_
  by_cases hxi : x.ofLp i = 0
  · rw [hxi, VariationalAnalysis.limitingSubdiff_concavePowerPenalty_zero_of_lt_one hlam hq.1 hq.2
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)) zero_lt_one]; simp
  · rw [VariationalAnalysis.limitingSubdiff_concavePowerPenalty_of_ne_zero hxi contDiffAt_id
      (hasDerivAt_id _), Set.mem_singleton_iff]
    refine ⟨fun h _ ↦ ?_, fun h ↦ ContinuousLinearMap.ext_ring ?_⟩
    · have h1 := congrArg (· (1 : ℝ)) h
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at h1; linarith
    · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]; linarith [h hxi]

private lemma innerFrechetSubdiff_smul_lqQuasiNormPow {n : ℕ} {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal)) x ↔
      ∀ i : Fin n, x.ofLp i ≠ 0 →
        v.ofLp i = lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal)) =
      fun z ↦ ((∑ i : Fin n, VariationalAnalysis.concavePowerPenalty lam q id (z.ofLp i) : ℝ) :
        EReal) := by ext z; rw [smul_lqQuasiNormPow_eq_sum]
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, ← toDual_eq_innerSL, hfun,
    VariationalAnalysis.mem_frechetSubdiff_sum_euclidean_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hxi : x.ofLp i = 0
  · rw [hxi, VariationalAnalysis.frechetSubdiff_concavePowerPenalty_zero_of_lt_one hlam hq.1 hq.2
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)) zero_lt_one]; simp
  · rw [VariationalAnalysis.frechetSubdiff_concavePowerPenalty_of_ne_zero hxi (hasDerivAt_id _),
      Set.mem_singleton_iff]
    refine ⟨fun h _ ↦ ?_, fun h ↦ ContinuousLinearMap.ext_ring ?_⟩
    · have h1 := congrArg (· (1 : ℝ)) h
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at h1; linarith
    · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]; linarith [h hxi]

private lemma mem_innerHorizonSubdiff_smul_lqQuasiNormPow_iff {n : ℕ} {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ VariationalAnalysis.innerHorizonSubdiff
        (fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal)) x ↔
      ∀ i : Fin n, x.ofLp i ≠ 0 → v.ofLp i = 0 := by
  constructor
  · intro hv i hxi
    rcases VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq.1 hv with
      ⟨_, _, u, d, t, _, ht0, hd_mem, hu_lim, _, htd_lim⟩
    have hu_i : Tendsto (fun k ↦ (u k).ofLp i) atTop (𝓝 (x.ofLp i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous.tendsto x).comp hu_lim
    have hcoeff_lim : Tendsto (fun k ↦ (d k).ofLp i) atTop
        (𝓝 (lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1))) := by
      have hev_eq : ∀ᶠ k in atTop,
          (d k).ofLp i = lam * q * Real.sign (x.ofLp i) * |(u k).ofLp i| ^ (q - 1) :=
        (hu_i.eventually (sign_eq_const_near hxi)).mono fun k ⟨hs, hne⟩ ↦ by
          rw [(innerFrechetSubdiff_smul_lqQuasiNormPow hq hlam (u k) (d k)).1 (hd_mem k) i hne,
            hs]
      have hpow : Tendsto (fun k ↦ lam * q * Real.sign (x.ofLp i) * |(u k).ofLp i| ^ (q - 1))
          atTop (𝓝 (lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1))) :=
        tendsto_const_nhds.mul
          (((continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.2 hxi))).tendsto).comp hu_i)
      exact hpow.congr' (hev_eq.mono fun _ h ↦ h.symm)
    have hmul_zero : Tendsto (fun k ↦ (t k • d k).ofLp i) atTop (𝓝 0) := by
      simpa [zero_mul] using ht0.mul hcoeff_lim
    have hmul_v : Tendsto (fun k ↦ (t k • d k).ofLp i) atTop (𝓝 (v.ofLp i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous.tendsto v).comp htd_lim
    exact tendsto_nhds_unique hmul_v hmul_zero
  · intro hv
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq]
    let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 fun i : Fin n ↦
      if x.ofLp i ≠ 0 then lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1)
      else ((k : ℝ) + 1) * v.ofLp i
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ ↦ x, d, t,
      fun k ↦ by dsimp [t]; positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
      fun k ↦ (innerFrechetSubdiff_smul_lqQuasiNormPow hq hlam x (d k)).2 fun i hxi ↦ by
        simp [d, hxi],
      tendsto_const_nhds, tendsto_const_nhds, ?_⟩
    let e := EuclideanSpace.equiv (Fin n) ℝ
    have hcoord : ∀ i : Fin n, Tendsto (fun k : ℕ ↦ (t k • d k).ofLp i) atTop (𝓝 (v.ofLp i)) := by
      intro i
      by_cases hxi : x.ofLp i ≠ 0
      · have hconst : ∀ k : ℕ, (t k • d k).ofLp i =
            (1 / ((k : ℝ) + 1)) * (lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1)) :=
          fun k ↦ by simp [d, t, hxi]
        rw [hv i hxi]
        have htend := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
          (lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1))
        rw [zero_mul] at htend
        exact htend.congr fun k ↦ (hconst k).symm
      · have hconst : ∀ k : ℕ, (t k • d k).ofLp i = v.ofLp i := fun k ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, d, t]
          rw [ite_eq_right hxi]
          field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
        exact tendsto_const_nhds.congr fun k ↦ (hconst k).symm
    have hlim : Tendsto (fun k : ℕ ↦ e.symm (fun i ↦ (t k • d k).ofLp i))
        atTop (𝓝 (e.symm (e v))) :=
      (e.symm.continuous.tendsto (e v)).comp (tendsto_pi_nhds.2 hcoord)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hlim
    exact hlim.congr fun k ↦ by ext i; rfl

private lemma isSubdiffRegularAt_smul_lqQuasiNormPow {n : ℕ} {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsSubdiffRegularAt
      (fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal)) x := by
  have hcont_real : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ lam * lqQuasiNormPow q z) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ lam * lqQuasiNormPow q z) =
        fun z ↦ ∑ i ∈ Finset.univ,
          VariationalAnalysis.concavePowerPenalty lam q id (z.ofLp i) from
      funext (smul_lqQuasiNormPow_eq_sum lam q)]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact (VariationalAnalysis.continuous_concavePowerPenalty hq.1.le continuousOn_id).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous
  have hlsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt
      (fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal)) x :=
    (continuous_coe_real_ereal.comp hcont_real).lowerSemicontinuous.isLocallyLowerSemicontinuousAt
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  refine ⟨hlsc, ?_, ?_⟩
  · ext v
    rw [innerLimitingSubdiff_smul_lqQuasiNormPow hq hlam,
      innerFrechetSubdiff_smul_lqQuasiNormPow hq hlam]
  · have hrec : (Set.recessionCone ℝ (VariationalAnalysis.innerFrechetSubdiff
        (fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal)) x) :
          Set (EuclideanSpace ℝ (Fin n))) =
        {v | ∀ i : Fin n, x.ofLp i ≠ 0 → v.ofLp i = 0} := by
      let w0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
        if x.ofLp i ≠ 0 then lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1) else 0
      have hw0 : w0 ∈ VariationalAnalysis.innerFrechetSubdiff
          (fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal)) x := by
        rw [innerFrechetSubdiff_smul_lqQuasiNormPow hq hlam]
        intro i hxi; simp [w0, hxi]
      ext v
      simp only [SetLike.mem_coe, Set.mem_recessionCone, Set.mem_ofPred_eq]
      constructor
      · intro hv i hxi
        have h1 := (innerFrechetSubdiff_smul_lqQuasiNormPow hq hlam x (w0 + (1 : ℝ) • v)).1
          (hv w0 hw0 1 zero_le_one) i hxi
        simp only [PiLp.add_apply, one_smul, w0] at h1
        rw [ite_eq_left hxi] at h1
        linarith
      · intro hv w hw t _
        rw [innerFrechetSubdiff_smul_lqQuasiNormPow hq hlam] at hw ⊢
        intro i hxi
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv i hxi, mul_zero, add_zero]
        exact hw i hxi
    rw [hrec]
    ext v
    exact mem_innerHorizonSubdiff_smul_lqQuasiNormPow_iff hq hlam x v

/-! ### Lemma 2.2: Subdifferentials and Regularity of $g$ and $F$ -/

/-- Coordinate characterization of the primal Fréchet subdifferential $\widehat{\partial}g(x)$
for $g(x) = \|x\|_q^q$ with $q \in (0, 1)$ (Lemma 2.2). -/
theorem innerFrechetSubdiff_lqQuasiNormPow {n : ℕ} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (lqQuasiNormPow q z : EReal)) x ↔
      ∀ i : Fin n, x.ofLp i ≠ 0 → v.ofLp i = q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1) := by
  simpa using innerFrechetSubdiff_smul_lqQuasiNormPow hq zero_lt_one x v

/-- Coordinate characterization of the primal limiting subdifferential $\partial g(x)$
for $g(x) = \|x\|_q^q$ with $q \in (0, 1)$ (Lemma 2.2). -/
theorem innerLimitingSubdiff_lqQuasiNormPow {n : ℕ} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (lqQuasiNormPow q z : EReal)) x ↔
      ∀ i : Fin n, x.ofLp i ≠ 0 → v.ofLp i = q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1) := by
  simpa using innerLimitingSubdiff_smul_lqQuasiNormPow hq zero_lt_one x v

/-- Coordinate characterization of the primal horizon subdifferential $\partial^\infty g(x)$
for $g(x) = \|x\|_q^q$ with $q \in (0, 1)$ (Lemma 2.2). -/
theorem mem_innerHorizonSubdiff_lqQuasiNormPow_iff {n : ℕ} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (lqQuasiNormPow q z : EReal)) x ↔
      ∀ i : Fin n, x.ofLp i ≠ 0 → v.ofLp i = 0 := by
  simpa using mem_innerHorizonSubdiff_smul_lqQuasiNormPow_iff hq zero_lt_one x v

/-- Horizon-recession identity $\partial^\infty g(x) = [\widehat{\partial} g(x)]^\infty$ for
$g(x) = \|x\|_q^q$ with $q \in (0, 1)$ (Lemma 2.2). -/
theorem innerHorizonSubdiff_lqQuasiNormPow {n : ℕ} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.innerHorizonSubdiff (fun z ↦ (lqQuasiNormPow q z : EReal)) x =
      (Set.recessionCone ℝ (VariationalAnalysis.innerFrechetSubdiff
        (fun z ↦ (lqQuasiNormPow q z : EReal)) x) : Set (EuclideanSpace ℝ (Fin n))) := by
  have hreg := isSubdiffRegularAt_smul_lqQuasiNormPow hq zero_lt_one x
  simpa using hreg.innerHorizonSubdiff_eq

/-- Subdifferential regularity of $g(x) = \|x\|_q^q$ for $q \in (0, 1)$ (Lemma 2.2). -/
theorem isSubdiffRegularAt_lqQuasiNormPow {n : ℕ} {q : ℝ} (hq : q ∈ Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsSubdiffRegularAt (fun z ↦ (lqQuasiNormPow q z : EReal)) x := by
  simpa using isSubdiffRegularAt_smul_lqQuasiNormPow hq zero_lt_one x

/-- Subdifferential regularity of the composite objective $F(x) = \psi(x) + \lambda g(x)$
for $C^2$ $f$, $q \in (0, 1)$, and $\lambda > 0$ (Section 2.2). -/
theorem isSubdiffRegularAt_objective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsSubdiffRegularAt
      (fun z ↦ (objective A f q lam z : EReal)) x := by
  have hfun : (fun z ↦ (objective A f q lam z : EReal)) =
      fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal) + (psi A f z : EReal) := by
    ext z; rw [objective_def, ← EReal.coe_add, add_comm]
  rw [hfun]
  have hpsi_c1 : ContDiffOn ℝ 1 (psi A f) Set.univ :=
    ((contDiff_psi hf).of_le (by norm_num)).contDiffOn
  exact (isSubdiffRegularAt_smul_lqQuasiNormPow hq hlam x).add_coe_of_contDiffOn
    isOpen_univ (Set.mem_univ x) hpsi_c1

/-- Exact primal limiting subdifferential formula for the composite objective $F$ (Section 2.2). -/
theorem innerLimitingSubdiff_objective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ (objective A f q lam z : EReal)) x ↔
      ∀ i : Fin n, x.ofLp i ≠ 0 →
        v.ofLp i = (gradient (psi A f) x).ofLp i +
          lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1) := by
  have hfun : (fun z ↦ (objective A f q lam z : EReal)) =
      fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal) + (psi A f z : EReal) := by
    ext z; rw [objective_def, ← EReal.coe_add, add_comm]
  have hpsi_c1 : ContDiffOn ℝ 1 (psi A f) Set.univ :=
    ((contDiff_psi hf).of_le (by norm_num)).contDiffOn
  rw [hfun, VariationalAnalysis.mem_innerLimitingSubdiff_add_coe_iff_of_contDiffOn
    isOpen_univ (Set.mem_univ x) hpsi_c1, innerLimitingSubdiff_smul_lqQuasiNormPow hq hlam]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  simp only [PiLp.sub_apply]
  constructor <;> intro h <;> linarith

/-- Nonemptiness of the limiting subdifferential $\partial F(x)$ everywhere (Section 2.2). -/
theorem limitingSubdiff_objective_nonempty {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    (VariationalAnalysis.limitingSubdiff
      (fun z ↦ (objective A f q lam z : EReal)) x).Nonempty := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
    (gradient (psi A f) x).ofLp i +
      if x.ofLp i ≠ 0 then lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1) else 0
  refine ⟨innerSL ℝ v, (innerLimitingSubdiff_objective hf hq hlam x v).2 fun i hxi ↦ ?_⟩
  simp [v, hxi]

/-! ### Remark 2.1: Equivalence of $L$-Type Stationarity and Criticality -/

private lemma exists_quad_bound_one_dim_of_zero {lam q c : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) :
    ∃ μ > (0 : ℝ), ∀ t : ℝ, 0 ≤ lam * |t| ^ q + c * t + (μ / 2) * t ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  let r : ℝ := (lam / (|c| + 1)) ^ (1 / (1 - q))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hlam (by positivity)) _
  let μ : ℝ := 2 * (|c| / r) + 1
  refine ⟨μ, by positivity, fun t ↦ ?_⟩
  have hct : -(|c| * |t|) ≤ c * t := by rw [← abs_mul]; exact neg_abs_le (c * t)
  by_cases ht : t = 0
  · subst ht; simp [Real.zero_rpow hq.1.ne']
  · by_cases hle : |t| ≤ r
    · have hpow_le : |t| ^ (1 - q) ≤ lam / (|c| + 1) := by
        calc |t| ^ (1 - q) ≤ r ^ (1 - q) :=
              Real.rpow_le_rpow (abs_nonneg t) hle h1q.le
          _ = (lam / (|c| + 1)) ^ ((1 / (1 - q)) * (1 - q)) := by
              rw [← Real.rpow_mul (div_pos hlam (by positivity)).le]
          _ = lam / (|c| + 1) := by rw [one_div_mul_cancel h1q.ne', Real.rpow_one]
      have hmul_pow : |t| = |t| ^ (1 - q) * |t| ^ q := by
        rw [← Real.rpow_add (abs_pos.2 ht)]; simp
      have hlin_le : (|c| + 1) * |t| ≤ lam * |t| ^ q := by
        calc (|c| + 1) * |t|
            = (|c| + 1) * |t| ^ (1 - q) * |t| ^ q := by
                conv_lhs => rw [hmul_pow]
                ring
          _ ≤ (|c| + 1) * (lam / (|c| + 1)) * |t| ^ q :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                (Real.rpow_nonneg (abs_nonneg t) q)
          _ = lam * |t| ^ q := by
              have hne : |c| + 1 ≠ 0 := by positivity
              field_simp [hne]
      have hquad : 0 ≤ (μ / 2) * t ^ 2 := mul_nonneg (by positivity) (sq_nonneg t)
      nlinarith [abs_nonneg t]
    · push Not at hle
      have h1 : |c| * |t| ≤ (|c| / r) * t ^ 2 := by
        rw [← sq_abs, sq]
        have hdiv : |c| ≤ (|c| / r) * |t| := by
          calc |c| = (|c| / r) * r := by field_simp [hr_pos.ne']
            _ ≤ (|c| / r) * |t| := by gcongr
        calc |c| * |t| ≤ ((|c| / r) * |t|) * |t| := by gcongr
          _ = (|c| / r) * (|t| * |t|) := by ring
      have hμ_ge : |c| / r ≤ μ / 2 := by
        have hμ_eq : μ / 2 = |c| / r + 1 / 2 := by dsimp [μ]; ring
        linarith
      have h2 : (|c| / r) * t ^ 2 ≤ (μ / 2) * t ^ 2 :=
        mul_le_mul_of_nonneg_right hμ_ge (sq_nonneg _)
      have hpow_nn : 0 ≤ lam * |t| ^ q :=
        mul_nonneg hlam.le (Real.rpow_nonneg (abs_nonneg t) q)
      linarith

private lemma exists_quad_bound_one_dim {lam q a c : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam)
    (hstat : a ≠ 0 → c + lam * q * Real.sign a * |a| ^ (q - 1) = 0) :
    ∃ μ > (0 : ℝ), ∀ t : ℝ,
      lam * |a| ^ q ≤ lam * |t| ^ q + c * (t - a) + (μ / 2) * (t - a) ^ 2 := by
  by_cases ha : a = 0
  · subst ha
    simpa [abs_zero, Real.zero_rpow hq.1.ne', mul_zero, sub_zero] using
      exists_quad_bound_one_dim_of_zero hq hlam (c := c)
  · have hc_eq : c = -(lam * q * Real.sign a * |a| ^ (q - 1)) := by linarith [hstat ha]
    let h : ℝ → ℝ := fun s ↦ lam * |s| ^ q
    let h' : ℝ → ℝ := fun s ↦ lam * q * Real.sign s * |s| ^ (q - 1)
    let h'' : ℝ → ℝ := fun s ↦ lam * q * (q - 1) * |s| ^ (q - 2)
    let M : ℝ := lam * q * (1 - q) * (|a| / 2) ^ (q - 2)
    have hM_nn : 0 ≤ M :=
      mul_nonneg (mul_nonneg (mul_nonneg hlam.le hq.1.le) (sub_pos.2 hq.2).le)
        (Real.rpow_nonneg (by positivity) _)
    let μ : ℝ := max (2 * M) (8 * lam * |a| ^ q / |a| ^ 2 + 4 * |c| / |a| + 1)
    have ha_pos : 0 < |a| := abs_pos.2 ha
    have hμ_pos : 0 < μ := by
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      have hq_nn : 0 ≤ lam * |a| ^ q := mul_nonneg hlam.le (Real.rpow_nonneg ha_pos.le q)
      positivity
    refine ⟨μ, hμ_pos, fun t ↦ ?_⟩
    by_cases hnear : |t - a| ≤ |a| / 2
    · let B : Set ℝ := Metric.closedBall a |t - a|
      have hB_conv : Convex ℝ B := convex_closedBall a |t - a|
      have ha_B : a ∈ B := Metric.mem_closedBall_self (abs_nonneg _)
      have ht_B : t ∈ B := Metric.mem_closedBall.2 (by rw [Real.dist_eq])
      have hB_ge : ∀ r ∈ B, |a| / 2 ≤ |r| ∧ r ≠ 0 := fun r hr ↦ by
        have hdist : |r - a| ≤ |a| / 2 :=
          (by simpa [B, Metric.mem_closedBall, Real.dist_eq] using hr : |r - a| ≤ |t - a|).trans
            hnear
        have h1 := abs_sub_abs_le_abs_sub a r
        rw [abs_sub_comm] at h1
        have hge : |a| / 2 ≤ |r| := by linarith
        exact ⟨hge, abs_pos.1 ((half_pos ha_pos).trans_le hge)⟩
      have hh'_deriv : ∀ r ∈ B, HasDerivWithinAt h' (h'' r) B r := fun r hr ↦ by
        have hr_ne := (hB_ge r hr).2
        have hcd := (hasDerivAt_sign_abs_rpow_of_ne (p := q - 1) hr_ne).const_mul (lam * q)
        have hfun : (fun s : ℝ ↦ lam * q * (Real.sign s * |s| ^ (q - 1))) = h' := by
          ext s; dsimp [h']; ring
        rw [hfun] at hcd
        exact (hcd.congr_deriv (by
          rw [show q - 1 - 1 = q - 2 by ring]; dsimp only [h'']; ring)).hasDerivWithinAt
      have hh'_bound : ∀ r ∈ B, ‖h'' r‖ ≤ M := fun r hr ↦ by
        have hr_ge := (hB_ge r hr).1
        have hpow_le : |r| ^ (q - 2) ≤ (|a| / 2) ^ (q - 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hr_ge (by linarith [hq.2])
        have hcoeff_nn : 0 ≤ lam * q * (1 - q) :=
          mul_nonneg (mul_nonneg hlam.le hq.1.le) (sub_pos.2 hq.2).le
        have hh''_nn : 0 ≤ lam * q * (1 - q) * |r| ^ (q - 2) :=
          mul_nonneg hcoeff_nn (Real.rpow_nonneg (abs_nonneg _) _)
        rw [Real.norm_eq_abs, show h'' r = -(lam * q * (1 - q) * |r| ^ (q - 2)) by
          dsimp [h'']; ring, abs_neg, abs_of_nonneg hh''_nn]
        exact mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
      have hh'_lip : ∀ r ∈ B, |h' r - h' a| ≤ M * |t - a| := fun r hr ↦ by
        have hmv := hB_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hh'_deriv hh'_bound ha_B hr
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
        have hra : |r - a| ≤ |t - a| := by simpa [B, Metric.mem_closedBall, Real.dist_eq] using hr
        exact hmv.trans (mul_le_mul_of_nonneg_left hra hM_nn)
      let φ : ℝ → ℝ := fun r ↦ h r - h a - h' a * (r - a)
      let φ' : ℝ → ℝ := fun r ↦ h' r - h' a
      have hφ_deriv : ∀ r ∈ B, HasDerivWithinAt φ (φ' r) B r := fun r hr ↦ by
        have hd1 : HasDerivAt h (h' r) r :=
          ((hasDerivAt_abs_rpow_of_ne (p := q) (hB_ge r hr).2).const_mul lam).congr_deriv
            (by dsimp [h']; ring)
        have hd2 : HasDerivAt (fun r : ℝ ↦ h a + h' a * (r - a)) (h' a) r := by
          simpa using ((hasDerivAt_id r).sub_const a).const_mul (h' a) |>.const_add (h a)
        exact ((hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
          dsimp [φ]; ring)).hasDerivWithinAt
      have hmv2 := hB_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv
        (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hh'_lip r hr) ha_B ht_B
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show φ a = 0 by simp [φ], sub_zero] at hmv2
      have hlow : -(M * (t - a) ^ 2) ≤ h t - h a - h' a * (t - a) := by
        have hsq : |t - a| * |t - a| = (t - a) ^ 2 := by rw [← sq_abs, sq]
        nlinarith [(abs_le.1 hmv2).1]
      have hquad_le : M * (t - a) ^ 2 ≤ (μ / 2) * (t - a) ^ 2 :=
        mul_le_mul_of_nonneg_right (by have : 2 * M ≤ μ := le_max_left _ _; linarith) (sq_nonneg _)
      have hc_eq' : c = -h' a := by simpa [h'] using hc_eq
      dsimp [h] at hlow; rw [hc_eq']; linarith
    · push Not at hnear
      have hta_sq : (|a| / 2) ^ 2 ≤ (t - a) ^ 2 := by
        rw [← sq_abs (t - a)]
        exact sq_le_sq' (by linarith) hnear.le
      have h1 : lam * |a| ^ q ≤ (4 * lam * |a| ^ q / |a| ^ 2) * (t - a) ^ 2 := by
        calc lam * |a| ^ q = (4 * lam * |a| ^ q / |a| ^ 2) * (|a| / 2) ^ 2 := by
              field_simp [ha_pos.ne']; ring
          _ ≤ (4 * lam * |a| ^ q / |a| ^ 2) * (t - a) ^ 2 := by gcongr
      have h2 : -c * (t - a) ≤ (2 * |c| / |a|) * (t - a) ^ 2 := by
        have hc1 : -c * (t - a) ≤ |c| * |t - a| := by
          rw [← abs_neg c, ← abs_mul]; exact le_abs_self _
        have hinv : |t - a| ≤ (2 / |a|) * (t - a) ^ 2 := by
          rw [← sq_abs (t - a)]
          calc |t - a| = (2 / |a|) * (|a| / 2) * |t - a| := by field_simp [ha_pos.ne']
            _ ≤ (2 / |a|) * |t - a| * |t - a| := by gcongr
            _ = (2 / |a|) * |t - a| ^ 2 := by ring
        calc -c * (t - a) ≤ |c| * |t - a| := hc1
          _ ≤ |c| * ((2 / |a|) * (t - a) ^ 2) := by gcongr
          _ = (2 * |c| / |a|) * (t - a) ^ 2 := by ring
      have hμ_ge : 4 * lam * |a| ^ q / |a| ^ 2 + 2 * |c| / |a| ≤ μ / 2 := by
        have hmax : 8 * lam * |a| ^ q / |a| ^ 2 + 4 * |c| / |a| + 1 ≤ μ := le_max_right _ _
        have hdiv : (8 * lam * |a| ^ q / |a| ^ 2 + 4 * |c| / |a| + 1) / 2 =
            4 * lam * |a| ^ q / |a| ^ 2 + 2 * |c| / |a| + 1 / 2 := by ring
        linarith
      have h3 := mul_le_mul_of_nonneg_right hμ_ge (sq_nonneg (t - a))
      have hpow_nn : 0 ≤ lam * |t| ^ q :=
        mul_nonneg hlam.le (Real.rpow_nonneg (abs_nonneg t) q)
      linarith

private lemma mem_proxMap_iff_quad_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q lam μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) μ⁻¹
        (x - μ⁻¹ • gradient (psi A f) x) ↔
      ∀ z : EuclideanSpace ℝ (Fin n),
        lam * lqQuasiNormPow q x ≤
          lam * lqQuasiNormPow q z + ⟪gradient (psi A f) x, z - x⟫ + (μ / 2) * ‖z - x‖ ^ 2 := by
  rw [mem_proxMap_iff (inv_pos.2 hμ)]
  set g : EuclideanSpace ℝ (Fin n) := gradient (psi A f) x
  have h2inv : (2 * μ⁻¹)⁻¹ = μ / 2 := by field_simp [hμ.ne']
  simp_rw [h2inv]
  refine forall_congr' fun z ↦ ?_
  have hdiff_x : x - (x - μ⁻¹ • g) = μ⁻¹ • g := by abel
  have hdiff_z : z - (x - μ⁻¹ • g) = (z - x) + μ⁻¹ • g := by abel
  rw [hdiff_x, hdiff_z, norm_add_sq_real]
  have hinner : μ / 2 * (2 * ⟪z - x, μ⁻¹ • g⟫) = ⟪g, z - x⟫ := by
    rw [inner_smul_right, real_inner_comm (z - x) g]; field_simp [hμ.ne']
  have hring : μ / 2 * (‖z - x‖ ^ 2 + 2 * ⟪z - x, μ⁻¹ • g⟫ + ‖μ⁻¹ • g‖ ^ 2) =
      μ / 2 * ‖z - x‖ ^ 2 + ⟪g, z - x⟫ + μ / 2 * ‖μ⁻¹ • g‖ ^ 2 := by linarith [hinner]
  rw [hring]
  constructor <;> intro h <;> linarith

/-- Equivalence between $L$-type stationarity and limiting criticality for problem (1.1)
(Remark 2.1). -/
theorem isLStationary_iff_isCriticalPoint {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    IsLStationary A f q lam x ↔ IsCriticalPoint A f q lam x := by
  constructor
  · intro hstat
    rw [isLStationary_def] at hstat
    rcases hstat with ⟨μ, hμ, hx⟩
    rw [mem_proxMap_iff_quad_bound hμ x] at hx
    let g := gradient (psi A f) x
    let q_sm : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪g, z - x⟫ + (μ / 2) * ‖z - x‖ ^ 2
    let φ : EuclideanSpace ℝ (Fin n) → EReal :=
      fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal) + (q_sm z : EReal)
    have hmin : IsLocalMin φ x := Eventually.of_forall fun z ↦ by
      dsimp only [φ]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hx' := hx z
      simp only [q_sm, sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero,
        add_zero]
      linarith
    have hbot : φ x ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
    have htop : φ x ≠ ⊤ := EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
    have h0_mem := VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin
    have hq_cd : ContDiffAt ℝ 1 q_sm x :=
      ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).add
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))).contDiffAt
    have hq_fd : HasFDerivAt q_sm (innerSL ℝ g) x := by
      have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - x)
          (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const x
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪g, z - x⟫) (innerSL ℝ g) x :=
        ((innerSL ℝ g).hasFDerivAt.comp x hsub).congr_fderiv (by ext v; simp)
      have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (μ / 2) * ‖z - x‖ ^ 2) 0 x :=
        (hsub.norm_sq.const_mul (μ / 2)).congr_fderiv (by ext v; simp [sub_self])
      exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp [q_sm])).congr_fderiv (by ext v; simp)
    dsimp only [φ] at h0_mem
    rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hq_cd,
      hq_fd.fderiv, zero_sub] at h0_mem
    have hpsi_cd : ContDiffAt ℝ 1 (psi A f) x :=
      ((contDiff_psi hf).of_le (by norm_num)).contDiffAt
    have hpsi_fd : fderiv ℝ (psi A f) x = innerSL ℝ g := by
      rw [← toDual_eq_innerSL]; exact toDual_gradient.symm
    have hobj_eq : (fun z ↦ (objective A f q lam z : EReal)) =
        fun z ↦ ((lam * lqQuasiNormPow q z : ℝ) : EReal) + (psi A f z : EReal) := by
      ext z; rw [objective_def, ← EReal.coe_add, add_comm]
    rw [isCriticalPoint_def, hobj_eq,
      VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hpsi_cd,
      hpsi_fd, zero_sub]
    exact h0_mem
  · intro hcrit
    rw [isCriticalPoint_def] at hcrit
    have hcrit_inner : (0 : EuclideanSpace ℝ (Fin n)) ∈ VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ (objective A f q lam z : EReal)) x := by
      simpa [VariationalAnalysis.mem_innerLimitingSubdiff_iff] using hcrit
    rw [innerLimitingSubdiff_objective hf hq hlam] at hcrit_inner
    choose μi hμi_pos hμi_le using fun i : Fin n ↦
      exists_quad_bound_one_dim hq hlam fun hne ↦ (hcrit_inner i hne).symm
    let μ : ℝ := 1 + ∑ i : Fin n, μi i
    have hμ_pos : 0 < μ := by
      have : 0 ≤ ∑ i : Fin n, μi i := Finset.sum_nonneg fun i _ ↦ (hμi_pos i).le
      linarith
    have hμ_ge : ∀ i : Fin n, μi i ≤ μ := fun i ↦ by
      have := Finset.single_le_sum (fun j _ ↦ (hμi_pos j).le) (Finset.mem_univ i)
      linarith
    rw [isLStationary_def]
    refine ⟨μ, hμ_pos, (mem_proxMap_iff_quad_bound hμ_pos x).2 fun z ↦ ?_⟩
    have hsum : ∑ i : Fin n, lam * |x.ofLp i| ^ q ≤ ∑ i : Fin n,
        (lam * |z.ofLp i| ^ q + (gradient (psi A f) x).ofLp i * (z.ofLp i - x.ofLp i) +
          (μ / 2) * (z.ofLp i - x.ofLp i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := hμi_le i (z.ofLp i)
      have h2 : (μi i / 2) * (z.ofLp i - x.ofLp i) ^ 2 ≤
          (μ / 2) * (z.ofLp i - x.ofLp i) ^ 2 := by gcongr; exact hμ_ge i
      linarith
    have hnorm_sq : ‖z - x‖ ^ 2 = ∑ i : Fin n, (z.ofLp i - x.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hinner_eq : ⟪gradient (psi A f) x, z - x⟫ =
        ∑ i : Fin n, (gradient (psi A f) x).ofLp i * (z.ofLp i - x.ofLp i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    simp only [Finset.sum_add_distrib] at hsum
    rw [lqQuasiNormPow_def, lqQuasiNormPow_def, Finset.mul_sum, Finset.mul_sum,
      hnorm_sq, hinner_eq, Finset.mul_sum]
    exact hsum

/-! ### Lemma 2.3: Differential Properties of $F_S$ and Distance to $\partial F(x)$ -/

/-- The reduced objective $F_S$ is $C^2$ at any vector $u \in \mathbb{R}^{|S|}$ with all
coordinates nonzero (Lemma 2.3 (i)). -/
theorem contDiffAt_objectiveSub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q : ℝ} (lam : ℝ)
    (S : Finset (Fin n)) {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0) :
    ContDiffAt ℝ 2 (objectiveSub A f q lam S) u := by
  rw [show objectiveSub A f q lam S = fun z ↦ psiSub A f S z + lam * gSub q S z from
    funext (objectiveSub_def A f q lam S)]
  have hpsi : ContDiffAt ℝ 2 (psiSub A f S) u := (contDiff_psiSub hf S).contDiffAt
  have hg : ContDiffAt ℝ 2 (gSub q S) u := by
    rw [show gSub q S = fun z : EuclideanSpace ℝ S ↦ ∑ i ∈ Finset.univ, |z.ofLp i| ^ q from
      funext (gSub_def q S)]
    refine ContDiffAt.sum fun i _ ↦ ?_
    exact (contDiffAt_abs_rpow_of_ne (p := q) (hu i)).comp u
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i).contDiff.contDiffAt
  exact hpsi.add (contDiffAt_const.mul hg)

/-- Explicit gradient formula $\nabla\psi(x) = A^\top \nabla f(Ax)$ (Lemma 2.3). -/
theorem gradient_psi_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (psi A f) x = Matrix.toEuclideanLin Aᵀ (gradient f (Matrix.toEuclideanLin A x)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt,
    show psi A f = fun z ↦ f (Matrix.toEuclideanLin A z) from funext (psi_def A f)]
  have hf_fd :=
    (hf.differentiable (by norm_num) (Matrix.toEuclideanLin A x)).hasGradientAt.hasFDerivAt
  have hcomp := hf_fd.comp x (Matrix.toEuclideanLin A).toContinuousLinearMap.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    InnerProductSpace.toDual_apply_apply]
  have hadj : Matrix.toEuclideanLin Aᵀ = LinearMap.adjoint (Matrix.toEuclideanLin A) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
  rw [hadj, LinearMap.adjoint_inner_left]

/-- Subspace gradient relation $\nabla\psi_S(u) = [\nabla\psi(\mathrm{embed}_S u)]_S$
(Lemma 2.3). -/
theorem gradient_psiSub_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f)
    (S : Finset (Fin n)) (u : EuclideanSpace ℝ S) :
    gradient (psiSub A f S) u = restrictSubspace S (gradient (psi A f) (embedSubspace S u)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt,
    show psiSub A f S = fun z ↦ psi A f (embedSubspace S z) from funext (psiSub_def A f S)]
  have hpsi_diff : DifferentiableAt ℝ (psi A f) (embedSubspace S u) :=
    (contDiff_psi hf).differentiable (by norm_num) _
  have hcomp := hpsi_diff.hasGradientAt.hasFDerivAt.comp u
    (embedSubspace S).toContinuousLinearMap.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm, inner_embedSubspace, real_inner_comm]

private lemma gradient_gSub_eq {n : ℕ} (q : ℝ) (S : Finset (Fin n))
    {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0) :
    gradient (gSub q S) u =
      WithLp.toLp 2 (fun i : S ↦ q * Real.sign (u.ofLp i) * |u.ofLp i| ^ (q - 1)) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt,
    show gSub q S = fun z : EuclideanSpace ℝ S ↦ ∑ i ∈ Finset.univ, |z.ofLp i| ^ q from
      funext (gSub_def q S)]
  have hd : ∀ i : S, HasFDerivAt (fun z : EuclideanSpace ℝ S ↦ |z.ofLp i| ^ q)
      ((q * Real.sign (u.ofLp i) * |u.ofLp i| ^ (q - 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i) u := fun i ↦
    ((hasDerivAt_abs_rpow_of_ne (p := q) (hu i)).comp_hasFDerivAt
      u (EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd i
  refine hsum.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit coordinate formula (2.1a) for $\nabla F_S(u)$ when all entries of $u$ are nonzero
(Lemma 2.3 (i)). -/
theorem gradient_objectiveSub_apply {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q : ℝ} (lam : ℝ)
    (S : Finset (Fin n)) {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0) (i : S) :
    (gradient (objectiveSub A f q lam S) u).ofLp i =
      (gradient (psiSub A f S) u).ofLp i +
        lam * q * Real.sign (u.ofLp i) * |u.ofLp i| ^ (q - 1) := by
  have hpsi_d : DifferentiableAt ℝ (psiSub A f S) u :=
    (contDiff_psiSub hf S).differentiable (by norm_num) u
  have hg_d : DifferentiableAt ℝ (gSub q S) u := by
    rw [show gSub q S = fun z : EuclideanSpace ℝ S ↦ ∑ j ∈ Finset.univ, |z.ofLp j| ^ q from
      funext (gSub_def q S)]
    have hd : ∀ j : S, DifferentiableAt ℝ (fun z : EuclideanSpace ℝ S ↦ |z.ofLp j| ^ q) u :=
      fun j ↦ (((hasDerivAt_abs_rpow_of_ne (p := q) (hu j)).differentiableAt).comp u
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := S) j).differentiableAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact DifferentiableAt.fun_sum (u := Finset.univ) fun j _ ↦ hd j
  have hgrad_sum : gradient (objectiveSub A f q lam S) u =
      gradient (psiSub A f S) u + lam • gradient (gSub q S) u := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt,
      show objectiveSub A f q lam S = fun z ↦ psiSub A f S z + lam * gSub q S z from
        funext (objectiveSub_def A f q lam S),
      map_add, map_smul]
    exact hpsi_d.hasGradientAt.hasFDerivAt.add
      (hg_d.hasGradientAt.hasFDerivAt.const_mul lam)
  rw [hgrad_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_gSub_eq q S hu]
  simp only; ring

/-- Subspace Hessian decomposition for $\psi_S$:
$\nabla^2\psi_S(u) = \mathrm{restrict}_S \circ A^\top \circ \nabla^2 f(A_S u) \circ A \circ
\mathrm{embed}_S$ (Lemma 2.3 (i)). -/
theorem hessianSub_psiSub_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f)
    (S : Finset (Fin n)) (u : EuclideanSpace ℝ S) :
    fderiv ℝ (gradient (psiSub A f S)) u =
      (restrictSubspace S).comp ((Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap.comp
        ((fderiv ℝ (gradient f) (Matrix.toEuclideanLin A (embedSubspace S u))).comp
          ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp
            (embedSubspace S).toContinuousLinearMap))) := by
  have hgrad_fun : gradient (psiSub A f S) = fun z ↦
      restrictSubspace S (Matrix.toEuclideanLin Aᵀ
        (gradient f (Matrix.toEuclideanLin A (embedSubspace S z)))) := by
    ext z i
    rw [gradient_psiSub_eq hf S z, gradient_psi_eq hf (embedSubspace S z)]
  rw [hgrad_fun]
  have hdiff_grad : DifferentiableAt ℝ (gradient f)
      (Matrix.toEuclideanLin A (embedSubspace S u)) :=
    (contDiff_gradient hf).differentiable one_ne_zero _
  let L_left : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ S :=
    (restrictSubspace S).comp (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap
  let L_right : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap.comp (embedSubspace S).toContinuousLinearMap
  exact (L_left.hasFDerivAt.comp u (hdiff_grad.hasFDerivAt.comp u L_right.hasFDerivAt)).fderiv

private lemma eventually_coord_ne_zero {n : ℕ} {S : Finset (Fin n)} {u : EuclideanSpace ℝ S}
    (hu : ∀ i : S, u.ofLp i ≠ 0) :
    ∀ᶠ z in 𝓝 u, ∀ i : S, z.ofLp i ≠ 0 := by
  rw [eventually_all]
  intro i
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i).continuous.tendsto u).eventually
    ((sign_eq_const_near (hu i)).mono fun _ hr ↦ hr.2)

private lemma hasFDerivAt_gradient_gSub {n : ℕ} (q : ℝ) (S : Finset (Fin n))
    {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0) :
    HasFDerivAt (gradient (gSub q S))
      (diagCLM S (fun i : S ↦ q * (q - 1) * |u.ofLp i| ^ (q - 2))) u := by
  have hev : gradient (gSub q S) =ᶠ[𝓝 u]
      fun z ↦ WithLp.toLp 2 (fun i : S ↦ q * Real.sign (z.ofLp i) * |z.ofLp i| ^ (q - 1)) :=
    (eventually_coord_ne_zero hu).mono fun z hz ↦ gradient_gSub_eq q S hz
  let e := EuclideanSpace.equiv S ℝ
  have hpi : HasFDerivAt
      (fun z : EuclideanSpace ℝ S ↦ fun i : S ↦ q * Real.sign (z.ofLp i) * |z.ofLp i| ^ (q - 1))
      (ContinuousLinearMap.pi fun i : S ↦
        (q * (q - 1) * |u.ofLp i| ^ (q - 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i) u := by
    rw [hasFDerivAt_pi]
    intro i
    have hd : HasDerivAt (fun s : ℝ ↦ q * (Real.sign s * |s| ^ (q - 1)))
        (q * ((q - 1) * |u.ofLp i| ^ (q - 2))) (u.ofLp i) := by
      have h1 := (hasDerivAt_sign_abs_rpow_of_ne (p := q - 1) (hu i)).const_mul q
      rwa [show q - 1 - 1 = q - 2 by ring] at h1
    have hcomp := hd.comp_hasFDerivAt u (EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i).hasFDerivAt
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      dsimp [EuclideanSpace.proj]; ring)).congr_fderiv ?_
    ext w
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have htot := ((e.symm : (S → ℝ) →L[ℝ] EuclideanSpace ℝ S).hasFDerivAt).comp u hpi
  refine (htot.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v i; simp [e]

private lemma fderiv_gradient_gSub_eq {n : ℕ} (q : ℝ) (S : Finset (Fin n))
    {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0) :
    fderiv ℝ (gradient (gSub q S)) u =
      diagCLM S (fun i : S ↦ q * (q - 1) * |u.ofLp i| ^ (q - 2)) :=
  (hasFDerivAt_gradient_gSub q S hu).fderiv

/-- Explicit Hessian formula (2.1b) for $\nabla^2 F_S(u)$ at $u$ with all coordinates nonzero
(Lemma 2.3 (i)). -/
theorem hessianSub_apply {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q : ℝ} (lam : ℝ)
    (S : Finset (Fin n)) {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0)
    (v : EuclideanSpace ℝ S) :
    hessianSub A f q lam S u v =
      (fderiv ℝ (gradient (psiSub A f S)) u) v +
        WithLp.toLp 2 (fun i : S ↦ lam * q * (q - 1) * |u.ofLp i| ^ (q - 2) * v.ofLp i) := by
  have hev : gradient (objectiveSub A f q lam S) =ᶠ[𝓝 u]
      gradient (psiSub A f S) + lam • gradient (gSub q S) :=
    (eventually_coord_ne_zero hu).mono fun z hz ↦ by
      ext i
      rw [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        gradient_objectiveSub_apply hf lam S hz i, gradient_gSub_eq q S hz]
      simp only; ring
  have hdiff_psi : DifferentiableAt ℝ (gradient (psiSub A f S)) u :=
    (contDiff_gradient (contDiff_psiSub hf S)).differentiable one_ne_zero u
  have hdiff_g : DifferentiableAt ℝ (gradient (gSub q S)) u :=
    (hasFDerivAt_gradient_gSub q S hu).differentiableAt
  have hfd_sum := (hdiff_psi.hasFDerivAt.add (hdiff_g.hasFDerivAt.const_smul lam)).fderiv
  rw [hessianSub_def, hev.fderiv_eq, hfd_sum, add_apply, smul_apply,
    fderiv_gradient_gSub_eq q S hu]
  congr 1; ext i; simp only [PiLp.smul_apply, smul_eq_mul, diagCLM_apply_ofLp]; ring

/-- Symmetry of the subspace Hessian $\nabla^2 F_S(u)$ at any $u$ with all coordinates nonzero
(Lemma 2.3 (i)). -/
theorem hessianSub_isSymmetric {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q : ℝ} (lam : ℝ)
    (S : Finset (Fin n)) {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0) :
    (hessianSub A f q lam S u).toLinearMap.IsSymmetric := by
  rw [hessianSub_def]
  exact fderiv_gradient_isSymmetric_of_contDiffAt (contDiffAt_objectiveSub hf lam S hu)

/-- The reduced penalty $g_S$ is $C^3$ at any vector $u \in \mathbb{R}^{|S|}$ with all
coordinates nonzero (Lemma 2.3 (i)). -/
theorem contDiffAt_gSub_three {n : ℕ} (q : ℝ) (S : Finset (Fin n))
    {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0) :
    ContDiffAt ℝ 3 (gSub q S) u := by
  rw [show gSub q S = fun z : EuclideanSpace ℝ S ↦ ∑ i ∈ Finset.univ, |z.ofLp i| ^ q from
    funext (gSub_def q S)]
  refine ContDiffAt.sum fun i _ ↦ ?_
  exact (contDiffAt_abs_rpow_of_ne (p := q) (hu i)).comp u
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i).contDiff.contDiffAt

/-- Explicit third-derivative formula (2.2) for $D^3 g_S(u)$ at $u$ with all coordinates nonzero
(Lemma 2.3 (i)). -/
theorem thirdDeriv_gSub_apply {n : ℕ} (q : ℝ) (S : Finset (Fin n))
    {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0)
    (w v : EuclideanSpace ℝ S) :
    fderiv ℝ (fun z ↦ fderiv ℝ (gradient (gSub q S)) z) u w v =
      WithLp.toLp 2 (fun i : S ↦
        q * (q - 1) * (q - 2) * Real.sign (u.ofLp i) * |u.ofLp i| ^ (q - 3) *
          w.ofLp i * v.ofLp i) := by
  have hev : (fun z ↦ fderiv ℝ (gradient (gSub q S)) z) =ᶠ[𝓝 u]
      fun z ↦ diagCLM S (fun i : S ↦ q * (q - 1) * |z.ofLp i| ^ (q - 2)) :=
    (eventually_coord_ne_zero hu).mono fun z hz ↦ fderiv_gradient_gSub_eq q S hz
  rw [hev.fderiv_eq]
  have hpi : HasFDerivAt
      (fun z : EuclideanSpace ℝ S ↦ fun i : S ↦ q * (q - 1) * |z.ofLp i| ^ (q - 2))
      (ContinuousLinearMap.pi fun i : S ↦
        (q * (q - 1) * (q - 2) * Real.sign (u.ofLp i) * |u.ofLp i| ^ (q - 3)) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i) u := by
    rw [hasFDerivAt_pi]
    intro i
    have hd : HasDerivAt (fun s : ℝ ↦ q * (q - 1) * |s| ^ (q - 2))
        (q * (q - 1) * ((q - 2) * Real.sign (u.ofLp i) * |u.ofLp i| ^ (q - 3))) (u.ofLp i) := by
      have h1 := (hasDerivAt_abs_rpow_of_ne (p := q - 2) (hu i)).const_mul (q * (q - 1))
      rwa [show q - 2 - 1 = q - 3 by ring] at h1
    refine (hd.comp_hasFDerivAt u
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i).hasFDerivAt).congr_fderiv ?_
    ext x; simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have htot := (diagCLM S).hasFDerivAt.comp u hpi
  have hcomp_eq : (fun z : EuclideanSpace ℝ S ↦
      diagCLM S (fun i : S ↦ q * (q - 1) * |z.ofLp i| ^ (q - 2))) =
      diagCLM S ∘ (fun z i ↦ q * (q - 1) * |z.ofLp i| ^ (q - 2)) := rfl
  rw [hcomp_eq, htot.fderiv]
  ext i
  simp [ContinuousLinearMap.comp_apply, diagCLM_apply_ofLp, smul_apply, smul_eq_mul, mul_assoc]

/-- Uniform derivative bounds on bounded sets with nonzero entries bounded away from $0$
(Lemma 2.3 (ii)). -/
theorem exists_uniform_deriv_bounds {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Bornology.IsBounded C) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c1 > (0 : ℝ), ∃ c2 > (0 : ℝ), ∃ c3 > (0 : ℝ),
      ∀ x ∈ C, x ≠ 0 → κ ≤ minAbsNonzero x →
        let S := support x
        let u := restrictSubspace S x
        ‖gradient (objectiveSub A f q lam S) u‖ ≤ c1 ∧
        ‖hessianSub A f q lam S u‖ ≤ c2 ∧
        ‖fderiv ℝ (fun z ↦ fderiv ℝ (gradient (gSub q S)) z) u‖ ≤ c3 := by
  obtain ⟨R, hRC⟩ := hC.subset_closedBall 0
  let R0 : ℝ := max R 0
  have hK_cpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0) :=
    isCompact_closedBall 0 R0
  have hgrad_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient f (Matrix.toEuclideanLin A y)‖) :=
    ((contDiff_gradient hf).continuous.comp
      (Matrix.toEuclideanLin A).toContinuousLinearMap.continuous).norm
  have hhess_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖fderiv ℝ (gradient f) (Matrix.toEuclideanLin A y)‖) :=
    (((contDiff_gradient hf).continuous_fderiv one_ne_zero).comp
      (Matrix.toEuclideanLin A).toContinuousLinearMap.continuous).norm
  have hball_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩
  obtain ⟨y1, _, hy1_max⟩ := hK_cpt.exists_isMaxOn hball_ne hgrad_cont.continuousOn
  obtain ⟨y2, _, hy2_max⟩ := hK_cpt.exists_isMaxOn hball_ne hhess_cont.continuousOn
  let M1 : ℝ := max (‖gradient f (Matrix.toEuclideanLin A y1)‖) 0
  let M2 : ℝ := max (‖fderiv ℝ (gradient f) (Matrix.toEuclideanLin A y2)‖) 0
  let Anorm : ℝ := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖
  let ATnorm : ℝ := ‖(Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap‖
  let B1 : ℝ := lam * q * κ ^ (q - 1)
  let B2 : ℝ := lam * q * (1 - q) * κ ^ (q - 2)
  let B3 : ℝ := |q * (q - 1) * (q - 2)| * κ ^ (q - 3)
  let c1 : ℝ := ATnorm * M1 + (n : ℝ) * B1 + 1
  let c2 : ℝ := ATnorm * M2 * Anorm + B2 + 1
  let c3 : ℝ := B3 + 1
  have hB1_nn : 0 ≤ B1 := mul_nonneg (mul_nonneg hlam.le hq.1.le) (Real.rpow_nonneg hκ.le _)
  have hB2_nn : 0 ≤ B2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hlam.le hq.1.le) (sub_pos.2 hq.2).le)
      (Real.rpow_nonneg hκ.le _)
  have hB3_nn : 0 ≤ B3 := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hκ.le _)
  have hc1_pos : 0 < c1 := by
    have : 0 ≤ ATnorm * M1 := mul_nonneg (norm_nonneg _) (le_max_right _ _)
    have : 0 ≤ (n : ℝ) * B1 := mul_nonneg (Nat.cast_nonneg n) hB1_nn
    dsimp [c1]; linarith
  have hc2_pos : 0 < c2 := by
    have : 0 ≤ ATnorm * M2 * Anorm :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
    dsimp [c2]; linarith
  refine ⟨c1, hc1_pos, c2, hc2_pos, c3, by dsimp [c3]; linarith, fun x hxC _ hxκ ↦ ?_⟩
  dsimp only
  set S := support x
  set u := restrictSubspace S x
  have hu_ne : ∀ i : S, u.ofLp i ≠ 0 := fun i ↦ by
    rw [restrictSubspace_apply]; exact mem_support_iff.1 i.2
  have hu_ge : ∀ i : S, κ ≤ |u.ofLp i| := fun i ↦ by
    rw [restrictSubspace_apply]; exact hxκ.trans (minAbsNonzero_le i.2)
  have hx_emb : embedSubspace S u = x := embedSubspace_restrictSubspace_eq Subset.rfl
  have hx_mem_K : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0 :=
    Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 (hRC hxC)).trans (le_max_left R 0))
  have hgrad_psi_le : ‖gradient (psiSub A f S) u‖ ≤ ATnorm * M1 := by
    rw [gradient_psiSub_eq hf S u, hx_emb, gradient_psi_eq hf x]
    calc ‖restrictSubspace S (Matrix.toEuclideanLin Aᵀ (gradient f (Matrix.toEuclideanLin A x)))‖
        ≤ ‖Matrix.toEuclideanLin Aᵀ (gradient f (Matrix.toEuclideanLin A x))‖ :=
          norm_restrictSubspace_le S _
      _ ≤ ATnorm * ‖gradient f (Matrix.toEuclideanLin A x)‖ :=
          (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap.le_opNorm _
      _ ≤ ATnorm * M1 :=
          mul_le_mul_of_nonneg_left ((hy1_max hx_mem_K).trans (le_max_left _ _)) (norm_nonneg _)
  have h1_bd : ‖gradient (objectiveSub A f q lam S) u‖ ≤ c1 := by
    let g_vec : EuclideanSpace ℝ S := WithLp.toLp 2 fun i : S ↦
      lam * q * Real.sign (u.ofLp i) * |u.ofLp i| ^ (q - 1)
    have hvec_eq : gradient (objectiveSub A f q lam S) u = gradient (psiSub A f S) u + g_vec := by
      ext i; exact gradient_objectiveSub_apply hf lam S hu_ne i
    have hgrad_g_le : ‖g_vec‖ ≤ (n : ℝ) * B1 := by
      have hcoord_le : ∀ i : S, ‖g_vec.ofLp i‖ ^ 2 ≤ B1 ^ 2 := fun i ↦ by
        have hpow := Real.rpow_le_rpow_of_nonpos hκ (hu_ge i) (sub_nonpos.2 hq.2.le)
        have habs : |g_vec.ofLp i| ≤ B1 := by
          change |lam * q * Real.sign (u.ofLp i) * |u.ofLp i| ^ (q - 1)| ≤ B1
          rw [abs_mul, abs_mul, abs_sign_of_ne_zero (hu_ne i), mul_one,
            abs_of_pos (mul_pos hlam hq.1), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hlam.le hq.1.le)
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Nat.cast_nonneg n) hB1_nn, ?_⟩
      by_cases hcard0 : S.card = 0
      · have hS_empty : S = ∅ := Finset.card_eq_zero.1 hcard0
        rw [Finset.sum_eq_zero fun i _ ↦ (Finset.notMem_empty i.1 (hS_empty ▸ i.2)).elim]
        exact sq_nonneg _
      · have hcard_pos : (1 : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hcard0)
        have hcard_le : (S.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
        have hsum_sq : ∑ i : S, ‖g_vec.ofLp i‖ ^ 2 ≤ (S.card : ℝ) * B1 ^ 2 :=
          (Finset.sum_le_sum fun i _ ↦ hcoord_le i).trans_eq (by simp)
        have hcard_sq : (S.card : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        calc ∑ i : S, ‖g_vec.ofLp i‖ ^ 2 ≤ (S.card : ℝ) * B1 ^ 2 := hsum_sq
          _ ≤ (n : ℝ) ^ 2 * B1 ^ 2 := mul_le_mul_of_nonneg_right hcard_sq (sq_nonneg B1)
          _ = ((n : ℝ) * B1) ^ 2 := by ring
    rw [hvec_eq]
    calc ‖gradient (psiSub A f S) u + g_vec‖
        ≤ ‖gradient (psiSub A f S) u‖ + ‖g_vec‖ := norm_add_le _ _
      _ ≤ ATnorm * M1 + (n : ℝ) * B1 := add_le_add hgrad_psi_le hgrad_g_le
      _ ≤ c1 := by dsimp [c1]; linarith
  have hhess_psi_le : ‖fderiv ℝ (gradient (psiSub A f S)) u‖ ≤ ATnorm * M2 * Anorm := by
    rw [hessianSub_psiSub_eq hf S u, hx_emb]
    have hres_le : ‖restrictSubspace S‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
        (norm_restrictSubspace_le S z).trans_eq (one_mul _).symm
    have hemb_le : ‖(embedSubspace S).toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simp [(embedSubspace S).norm_map z]
    have hhessf_le : ‖fderiv ℝ (gradient f) (Matrix.toEuclideanLin A x)‖ ≤ M2 :=
      (hy2_max hx_mem_K).trans (le_max_left _ _)
    have h2 : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap.comp
        (embedSubspace S).toContinuousLinearMap‖ ≤ Anorm :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left hemb_le (norm_nonneg _)).trans_eq (mul_one _))
    have h3 : ‖(fderiv ℝ (gradient f) (Matrix.toEuclideanLin A x)).comp
        ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp
          (embedSubspace S).toContinuousLinearMap)‖ ≤ M2 * Anorm :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hhessf_le h2 (norm_nonneg _) (le_max_right _ _))
    have h4 : ‖(Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap.comp
        ((fderiv ℝ (gradient f) (Matrix.toEuclideanLin A x)).comp
          ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp
            (embedSubspace S).toContinuousLinearMap))‖ ≤ ATnorm * (M2 * Anorm) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hres_le h4 (norm_nonneg _) zero_le_one).trans_eq
        (by rw [one_mul, mul_assoc]))
  have h2_bd : ‖hessianSub A f q lam S u‖ ≤ c2 := by
    have hsplit : hessianSub A f q lam S u = fderiv ℝ (gradient (psiSub A f S)) u +
        diagCLM S (fun i : S ↦ lam * q * (q - 1) * |u.ofLp i| ^ (q - 2)) := by
      ext v i; simp [hessianSub_apply hf lam S hu_ne v]
    have hdiag : ‖diagCLM S (fun i : S ↦ lam * q * (q - 1) * |u.ofLp i| ^ (q - 2))‖ ≤ B2 := by
      refine norm_diagCLM_le S _ hB2_nn fun i ↦ ?_
      have hpow := Real.rpow_le_rpow_of_nonpos hκ (hu_ge i) (show q - 2 ≤ 0 by linarith [hq.2])
      have hnn : 0 ≤ lam * q * (1 - q) * |u.ofLp i| ^ (q - 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg hlam.le hq.1.le) (sub_pos.2 hq.2).le)
          (Real.rpow_nonneg (abs_nonneg _) _)
      rw [show lam * q * (q - 1) * |u.ofLp i| ^ (q - 2) =
          -(lam * q * (1 - q) * |u.ofLp i| ^ (q - 2)) by ring, abs_neg, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (mul_nonneg hlam.le hq.1.le) (sub_pos.2 hq.2).le)
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add hhess_psi_le hdiag).trans (by dsimp [c2]; linarith))
  have h3_bd : ‖fderiv ℝ (fun z ↦ fderiv ℝ (gradient (gSub q S)) z) u‖ ≤ c3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [c3]; linarith) fun w ↦ ?_
    have hsplit : (fderiv ℝ (fun z ↦ fderiv ℝ (gradient (gSub q S)) z) u) w =
        diagCLM S (fun i : S ↦
          q * (q - 1) * (q - 2) * Real.sign (u.ofLp i) * |u.ofLp i| ^ (q - 3) * w.ofLp i) := by
      ext v i; rw [thirdDeriv_gSub_apply q S hu_ne w v, diagCLM_apply_ofLp]
    have hdiag := norm_diagCLM_le S (fun i : S ↦
        q * (q - 1) * (q - 2) * Real.sign (u.ofLp i) * |u.ofLp i| ^ (q - 3) * w.ofLp i)
      (mul_nonneg hB3_nn (norm_nonneg w)) fun i ↦ by
      have hpow := Real.rpow_le_rpow_of_nonpos hκ (hu_ge i) (show q - 3 ≤ 0 by linarith [hq.2])
      have hwi : |w.ofLp i| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
      rw [abs_mul, abs_mul, abs_mul, abs_sign_of_ne_zero (hu_ne i), mul_one,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg (q * (q - 1) * (q - 2))))
        hwi (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hκ.le _))
    rw [hsplit]
    exact hdiag.trans (mul_le_mul_of_nonneg_right (by dsimp [c3]; linarith) (norm_nonneg w))
  exact ⟨h1_bd, h2_bd, h3_bd⟩

/-- Exact distance from $0$ to $\partial F(x)$ equals
$\|\nabla F_{\mathrm{supp}(x)}(x_{\mathrm{supp}(x)})\|$ (Lemma 2.3 (iii)). -/
theorem infDist_zero_limitingSubdiff_objective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (VariationalAnalysis.limitingSubdiff
          (fun z ↦ (objective A f q lam z : EReal)) x) =
      ‖gradient (objectiveSub A f q lam (support x)) (restrictSubspace (support x) x)‖ := by
  set S := support x
  set u := restrictSubspace S x
  have hu_ne : ∀ i : S, u.ofLp i ≠ 0 := fun i ↦ by
    rw [restrictSubspace_apply]; exact mem_support_iff.1 i.2
  have hx_emb : embedSubspace S u = x := embedSubspace_restrictSubspace_eq Subset.rfl
  have himg : VariationalAnalysis.limitingSubdiff
      (fun z ↦ (objective A f q lam z : EReal)) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ''
        VariationalAnalysis.innerLimitingSubdiff
          (fun z ↦ (objective A f q lam z : EReal)) x := by
    ext ξ
    simp only [Set.mem_image, VariationalAnalysis.mem_innerLimitingSubdiff_iff, ← toDual_eq_innerSL]
    exact ⟨fun h ↦ ⟨(InnerProductSpace.toDual ℝ _).symm ξ, by simpa using h,
      LinearIsometryEquiv.apply_symm_apply _ _⟩, by rintro ⟨v, hv, rfl⟩; exact hv⟩
  rw [himg, VariationalAnalysis.infDist_zero_image_toDual]
  let w0 : EuclideanSpace ℝ (Fin n) := embedSubspace S (gradient (objectiveSub A f q lam S) u)
  have hw0_mem : w0 ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (objective A f q lam z : EReal)) x := by
    rw [innerLimitingSubdiff_objective hf hq hlam]
    intro i hxi
    have hiS : i ∈ S := mem_support_iff.2 hxi
    dsimp [w0]
    rw [embedSubspace_apply_of_mem _ hiS, gradient_objectiveSub_apply hf lam S hu_ne ⟨i, hiS⟩,
      gradient_psiSub_eq hf S u, restrictSubspace_apply, hx_emb]
    simp only [u, restrictSubspace_apply]
  have hw0_le : ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (objective A f q lam z : EReal)) x, ‖w0‖ ≤ ‖v‖ := by
    intro v hv
    rw [innerLimitingSubdiff_objective hf hq hlam] at hv
    have hw0_inner := (innerLimitingSubdiff_objective hf hq hlam x w0).1 hw0_mem
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hi : i ∈ S
    · have hxi : x.ofLp i ≠ 0 := mem_support_iff.1 hi
      rw [hv i hxi, hw0_inner i hxi]
    · dsimp [w0]; rw [embedSubspace_apply_of_notMem _ hi]; simp [sq_nonneg]
  have hnorm_w0 : ‖w0‖ = ‖gradient (objectiveSub A f q lam S) u‖ := (embedSubspace S).norm_map _
  rw [← hnorm_w0]
  refine le_antisymm ?_ ?_
  · simpa [dist_zero_right] using
      Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin n))) hw0_mem
  · rw [Metric.le_infDist ⟨w0, hw0_mem⟩]
    intro v hv; rw [dist_zero_left]; exact hw0_le v hv

/-! ### Proposition 2.1: Equivalence of KL Exponent $1/2$ for $F$ and $F_{\overline{S}}$ -/

/-- Equivalence between the subdifferential Kurdyka–Łojasiewicz property of exponent $1/2$ of $F$
at $\overline{x} \neq 0$ and that of $F_{\overline{S}}$ at $\overline{x}_{\overline{S}}$
(Proposition 2.1). -/
theorem hasSubdiffLojasiewiczAt_half_objective_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam : ℝ}
    (hq : q ∈ Ioo 0 1) (hlam : 0 < lam) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ≠ 0) :
    VariationalAnalysis.HasSubdiffLojasiewiczAt
        (fun z ↦ (objective A f q lam z : EReal)) xBar (1 / 2) ↔
      VariationalAnalysis.HasSubdiffLojasiewiczAt
        (fun u ↦ (objectiveSub A f q lam (support xBar) u : EReal))
        (restrictSubspace (support xBar) xBar) (1 / 2) := by
  set SBar := support xBar
  set uBar := restrictSubspace SBar xBar
  have hxBar_emb : embedSubspace SBar uBar = xBar := embedSubspace_restrictSubspace_eq Subset.rfl
  have hkappa : 0 < minAbsNonzero xBar := minAbsNonzero_pos hxBar
  have hSBar_ne : SBar.Nonempty := support_nonempty_iff.2 hxBar
  rw [VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm,
    VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  constructor
  · rintro ⟨hθ, _, _, U, hU, η, hη, c, hc, hkl⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨hθ, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Metric.ball uBar (min r (minAbsNonzero xBar / 2)),
      Metric.ball_mem_nhds uBar (lt_min hr (half_pos hkappa)), η, hη, c, hc,
      fun u hu _ _ hu_val ζ hζ ↦ ?_⟩
    have hu_ne : ∀ i : SBar, u.ofLp i ≠ 0 := fun i ↦ by
      have hdist : ‖u - uBar‖ < |uBar.ofLp i| / 2 := by
        have hle := (minAbsNonzero_le i.2 : minAbsNonzero xBar ≤ |xBar.ofLp i.1|)
        rw [← restrictSubspace_apply SBar xBar i] at hle
        exact (Metric.mem_ball.1 hu).trans_le ((min_le_right _ _).trans (by linarith))
      exact coord_ne_zero_of_norm_sub_lt (by
        rw [restrictSubspace_apply]; exact mem_support_iff.1 i.2) hdist
    let x : EuclideanSpace ℝ (Fin n) := embedSubspace SBar u
    have hx_supp : support x = SBar := by
      ext i; rw [mem_support_iff]
      by_cases hi : i ∈ SBar <;> simp [x, hi, hu_ne]
    have hx_ne : x ≠ 0 := support_nonempty_iff.1 (by rwa [hx_supp])
    have hx_U : x ∈ U := hball <| Metric.mem_ball.2 <| by
      rw [dist_eq_norm, show x - xBar = embedSubspace SBar (u - uBar) by
        dsimp [x]; rw [← hxBar_emb, map_sub], (embedSubspace SBar).norm_map]
      exact (Metric.mem_ball.1 hu).trans_le (min_le_left _ _)
    have hx_eq := objective_embedSubspace A f hq.1 lam SBar u
    have hxBar_eq : objective A f q lam xBar = objectiveSub A f q lam SBar uBar := by
      rw [← hxBar_emb]; exact objective_embedSubspace A f hq.1 lam SBar uBar
    have hx_val : (objective A f q lam x : EReal).toReal ∈
        Set.Ioo (objective A f q lam xBar : EReal).toReal
          ((objective A f q lam xBar : EReal).toReal + η) := by
      rw [EReal.toReal_coe, EReal.toReal_coe, hx_eq, hxBar_eq]
      simpa [EReal.toReal_coe] using hu_val
    have hinf_le : c * (objective A f q lam x - objective A f q lam xBar) ^ (1 / 2 : ℝ) ≤
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (fun z ↦ (objective A f q lam z : EReal)) x) := by
      rw [Metric.le_infDist (limitingSubdiff_objective_nonempty hf hq hlam x)]
      intro ξ hξ; rw [dist_zero_left]
      simpa [EReal.toReal_coe] using hkl x hx_U (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        hx_val ξ hξ
    rw [infDist_zero_limitingSubdiff_objective hf hq hlam x,
      norm_gradient_objectiveSub_eq_of_eq hx_supp x,
      show restrictSubspace SBar x = u from restrictSubspace_embedSubspace SBar u] at hinf_le
    have hobj_cd : ContDiffAt ℝ 1 (objectiveSub A f q lam SBar) u :=
      (contDiffAt_objectiveSub hf lam SBar hu_ne).of_le (by norm_num)
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hobj_cd,
      Set.mem_singleton_iff] at hζ
    rw [hζ, ← toDual_gradient, LinearIsometryEquiv.norm_map, EReal.toReal_coe, EReal.toReal_coe]
    rwa [hx_eq, hxBar_eq] at hinf_le
  · rintro ⟨hθ, _, _, U_S, hU_S, ηTilde, hηTilde, c, hc, hkl_S⟩
    obtain ⟨rTilde, hrTilde, hball_S⟩ := Metric.mem_nhds_iff.1 hU_S
    obtain ⟨z0, _, hz0_max⟩ := (isCompact_closedBall xBar 1).exists_isMaxOn
      ⟨xBar, Metric.mem_closedBall_self zero_le_one⟩
      (contDiff_gradient (contDiff_psi hf)).continuous.norm.continuousOn
    let varpiHat : ℝ := max ‖gradient (psi A f) z0‖ 0
    have hvarpi_nn : 0 ≤ varpiHat := le_max_right _ _
    have hgrad_ball : ∀ z ∈ Metric.closedBall xBar 1, ‖gradient (psi A f) z‖ ≤ varpiHat :=
      fun z hz ↦ (hz0_max hz).trans (le_max_left _ _)
    let δ_pow : ℝ := ((varpiHat + 1) / (lam * q)) ^ (1 / (q - 1))
    have hδ_pow_pos : 0 < δ_pow :=
      Real.rpow_pos_of_pos (div_pos (by positivity) (mul_pos hlam hq.1)) _
    let ε : ℝ := min (min (1 / 4) rTilde) (min (minAbsNonzero xBar / 2) δ_pow)
    have hε_pos : 0 < ε :=
      lt_min (lt_min (by norm_num) hrTilde) (lt_min (half_pos hkappa) hδ_pow_pos)
    let η : ℝ := (1 / 2 : ℝ) * min ηTilde 1
    let c' : ℝ := min c 1
    refine ⟨hθ, EReal.coe_ne_bot _, EReal.coe_ne_top _, Metric.ball xBar ε,
      Metric.ball_mem_nhds xBar hε_pos, η, by positivity, c', lt_min hc zero_lt_one,
      fun x hx _ _ hx_val ξ hξ ↦ ?_⟩
    have hdist_x : ‖x - xBar‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hsupp_sub : SBar ⊆ support x := fun i hi ↦ by
      rw [mem_support_iff]
      have hdist_i : ‖x - xBar‖ < |xBar.ofLp i| / 2 :=
        hdist_x.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
          (div_le_div_of_nonneg_right (minAbsNonzero_le hi) (by norm_num))))
      exact coord_ne_zero_of_norm_sub_lt (mem_support_iff.1 hi) hdist_i
    have hx_ne : x ≠ 0 := support_nonempty_iff.1 (hSBar_ne.mono hsupp_sub)
    by_cases hsupp_eq : support x = SBar
    · let u := restrictSubspace SBar x
      have hu_mem : u ∈ U_S := hball_S <| Metric.mem_ball.2 <| by
        rw [dist_eq_norm, show u - uBar = restrictSubspace SBar (x - xBar) by
          dsimp [u, uBar]; rw [map_sub]]
        exact (norm_restrictSubspace_le SBar (x - xBar)).trans_lt
          (hdist_x.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hx_emb : embedSubspace SBar u = x :=
        embedSubspace_restrictSubspace_eq (by rw [hsupp_eq])
      have hx_eq : objective A f q lam x = objectiveSub A f q lam SBar u := by
        rw [← hx_emb]; exact objective_embedSubspace A f hq.1 lam SBar u
      have hxBar_eq : objective A f q lam xBar = objectiveSub A f q lam SBar uBar := by
        rw [← hxBar_emb]; exact objective_embedSubspace A f hq.1 lam SBar uBar
      have hu_val : (objectiveSub A f q lam SBar u : EReal).toReal ∈
          Set.Ioo (objectiveSub A f q lam SBar uBar : EReal).toReal
            ((objectiveSub A f q lam SBar uBar : EReal).toReal + ηTilde) := by
        rw [EReal.toReal_coe, EReal.toReal_coe] at hx_val ⊢
        have hη_lt : η < ηTilde := by
          have : min ηTilde 1 ≤ ηTilde := min_le_left _ _
          dsimp [η]; linarith
        exact ⟨by linarith [hx_val.1], by linarith [hx_val.2]⟩
      have hu_ne : ∀ i : SBar, u.ofLp i ≠ 0 := fun i ↦ by
        rw [restrictSubspace_apply]; exact mem_support_iff.1 (hsupp_sub i.2)
      have hobj_cd : ContDiffAt ℝ 1 (objectiveSub A f q lam SBar) u :=
        (contDiffAt_objectiveSub hf lam SBar hu_ne).of_le (by norm_num)
      have hgrad_mem : fderiv ℝ (objectiveSub A f q lam SBar) u ∈
          VariationalAnalysis.limitingSubdiff (fun w ↦ (objectiveSub A f q lam SBar w : EReal))
            u := by
        rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hobj_cd,
          Set.mem_singleton_iff]
      have h1 := hkl_S u hu_mem (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hu_val
        (fderiv ℝ (objectiveSub A f q lam SBar) u) hgrad_mem
      have hgrad_norm : ‖fderiv ℝ (objectiveSub A f q lam SBar) u‖ =
          ‖gradient (objectiveSub A f q lam (support x)) (restrictSubspace (support x) x)‖ := by
        rw [← toDual_gradient, LinearIsometryEquiv.norm_map,
          norm_gradient_objectiveSub_eq_of_eq hsupp_eq x]
      have hinf_le : Metric.infDist (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (VariationalAnalysis.limitingSubdiff (fun z ↦ (objective A f q lam z : EReal)) x) ≤
          ‖ξ‖ := by
        simpa [dist_zero_left] using
          Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) hξ
      rw [infDist_zero_limitingSubdiff_objective hf hq hlam x] at hinf_le
      have hu_pos : 0 ≤ objectiveSub A f q lam SBar u - objectiveSub A f q lam SBar uBar := by
        rw [EReal.toReal_coe, EReal.toReal_coe] at hu_val; linarith [hu_val.1]
      calc c' * ((objective A f q lam x : EReal).toReal -
            (objective A f q lam xBar : EReal).toReal) ^ (1 / 2 : ℝ)
          ≤ c * ((objectiveSub A f q lam SBar u : EReal).toReal -
              (objectiveSub A f q lam SBar uBar : EReal).toReal) ^ (1 / 2 : ℝ) := by
              rw [EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe,
                hx_eq, hxBar_eq]
              exact mul_le_mul (min_le_left _ _) le_rfl (Real.rpow_nonneg hu_pos _) hc.le
        _ ≤ ‖fderiv ℝ (objectiveSub A f q lam SBar) u‖ := h1
        _ ≤ ‖ξ‖ := by rw [hgrad_norm]; exact hinf_le
    · obtain ⟨i, hi_supp, hi_not⟩ :=
        Finset.exists_of_ssubset (ssubset_iff_subset_ne.2 ⟨hsupp_sub, Ne.symm hsupp_eq⟩)
      have hxi_ne : x.ofLp i ≠ 0 := mem_support_iff.1 hi_supp
      have hxBar_i : xBar.ofLp i = 0 := by
        by_contra h0; exact hi_not (mem_support_iff.2 h0)
      have hxi_lt : |x.ofLp i| < δ_pow := by
        have h1 : |x.ofLp i| ≤ ‖x - xBar‖ := by
          simpa [Real.norm_eq_abs, hxBar_i, sub_zero] using PiLp.norm_apply_le (x - xBar) i
        exact h1.trans_lt (hdist_x.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have hpow_gt : (varpiHat + 1) / (lam * q) < |x.ofLp i| ^ (q - 1) := by
        have hlt := Real.rpow_lt_rpow_of_neg (abs_pos.2 hxi_ne) hxi_lt (sub_neg.2 hq.2)
        have heq : δ_pow ^ (q - 1) = (varpiHat + 1) / (lam * q) := by
          dsimp [δ_pow]
          rw [← Real.rpow_mul (div_pos (by positivity) (mul_pos hlam hq.1)).le,
            one_div_mul_cancel (sub_ne_zero.2 hq.2.ne), Real.rpow_one]
        rwa [heq] at hlt
      have hterm_gt : varpiHat + 1 < lam * q * |x.ofLp i| ^ (q - 1) := by
        have hmul := mul_lt_mul_of_pos_left hpow_gt (mul_pos hlam hq.1)
        rwa [mul_div_cancel₀ _ (mul_pos hlam hq.1).ne'] at hmul
      let v : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm ξ
      have hv_mem : v ∈ VariationalAnalysis.innerLimitingSubdiff
          (fun z ↦ (objective A f q lam z : EReal)) x := by
        rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, ← toDual_eq_innerSL]
        simpa [v] using hξ
      have hvi_eq := (innerLimitingSubdiff_objective hf hq hlam x v).1 hv_mem i hxi_ne
      have hx_ball1 : x ∈ Metric.closedBall xBar 1 := Metric.mem_closedBall.2 <| by
        rw [dist_eq_norm]
        exact hdist_x.le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (by norm_num))
      have hpsi_i_le : |(gradient (psi A f) x).ofLp i| ≤ varpiHat :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (psi A f) x) i :
          |(gradient (psi A f) x).ofLp i| ≤ ‖gradient (psi A f) x‖).trans (hgrad_ball x hx_ball1)
      have hvi_ge : 1 ≤ |v.ofLp i| := by
        have hsign_abs : |lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1)| =
            lam * q * |x.ofLp i| ^ (q - 1) := by
          rw [abs_mul, abs_mul, abs_sign_of_ne_zero hxi_ne, mul_one,
            abs_of_pos (mul_pos hlam hq.1), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hrev := abs_sub_abs_le_abs_sub
          (lam * q * Real.sign (x.ofLp i) * |x.ofLp i| ^ (q - 1)) (-(gradient (psi A f) x).ofLp i)
        simp only [abs_neg, sub_neg_eq_add] at hrev
        rw [add_comm, ← hvi_eq] at hrev
        linarith
      have hnorm_ge_one : 1 ≤ ‖ξ‖ := by
        rw [← LinearIsometryEquiv.norm_map
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm) ξ]
        exact hvi_ge.trans (by simpa [Real.norm_eq_abs, v] using PiLp.norm_apply_le v i)
      have hval_pos : 0 < (objective A f q lam x : EReal).toReal -
          (objective A f q lam xBar : EReal).toReal := sub_pos.2 hx_val.1
      have hval_le_one : (objective A f q lam x : EReal).toReal -
          (objective A f q lam xBar : EReal).toReal ≤ 1 := by
        have hη_le : η ≤ 1 := by
          have : min ηTilde 1 ≤ 1 := min_le_right _ _
          dsimp [η]; linarith
        linarith [hx_val.2]
      calc c' * ((objective A f q lam x : EReal).toReal -
            (objective A f q lam xBar : EReal).toReal) ^ (1 / 2 : ℝ)
          ≤ 1 * 1 := mul_le_mul (min_le_right _ _)
            (Real.rpow_le_one hval_pos.le hval_le_one (by norm_num))
            (Real.rpow_nonneg hval_pos.le _) zero_le_one
        _ ≤ ‖ξ‖ := by linarith

/-! ### Uniform KL Inequality of Exponent $1/2$ on a Compact Set -/

/-- Uniformized Kurdyka–Łojasiewicz property of exponent $1/2$ on a compact constant-level set
(used in Proposition 4.1). -/
theorem exists_uniform_subdiffLojasiewicz_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {Ω : Set E} {c_star : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hconst : ∀ x ∈ Ω, φ x = (c_star : EReal))
    (hkl : ∀ x ∈ Ω, VariationalAnalysis.HasSubdiffLojasiewiczAt φ x (1 / 2)) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
      VariationalAnalysis.SatisfiesSubdiffKLOn φ {x : E | Metric.infDist x Ω < ε}
        c_star η (TauCeti.lojasiewiczProfile c (1 / 2)) := by
  have hex : ∀ x : Ω, ∃ (r η c : ℝ), 0 < r ∧ 0 < c ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn φ (Metric.ball x.1 r) c_star η
        (TauCeti.lojasiewiczProfile c (1 / 2)) := by
    intro x
    obtain ⟨_, _, _, U, hU, η, c, hc, hsat⟩ := hkl x.1 x.2
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    rw [show (φ x.1).toReal = c_star by rw [hconst x.1 x.2, EReal.toReal_coe]] at hsat
    exact ⟨r, η, c, hr, hc, hsat.mono_set hball⟩
  choose r η c hr_pos hc_pos hsat using hex
  have hcover : Ω ⊆ ⋃ x : Ω, Metric.ball x.1 (r x / 2) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun x : Ω ↦ Metric.ball x.1 (r x / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w, hw⟩ := hΩ_ne
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.1 (hs_cover hw)
    exact ⟨x, hx⟩
  let ε : ℝ := s.inf' hs_ne fun x ↦ r x / 2
  let η₀ : ℝ := s.inf' hs_ne fun x ↦ η x
  let c₀ : ℝ := s.sup' hs_ne fun x ↦ c x
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ half_pos (hr_pos x)
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs_ne).2 fun x _ ↦ (hsat x).1.eta_pos
  have hc₀_pos : 0 < c₀ := by
    obtain ⟨x0, hx0⟩ := hs_ne
    exact (hc_pos x0).trans_le (Finset.le_sup' (f := fun z ↦ c z) hx0)
  have hdes : TauCeti.IsDesingularizingOn η₀ (TauCeti.lojasiewiczProfile c₀ (1 / 2)) :=
    TauCeti.isDesingularizingOn_lojasiewiczProfile hη₀_pos hc₀_pos ⟨by norm_num, by norm_num⟩
  refine ⟨ε, hε_pos, η₀, hη₀_pos, c₀, hc₀_pos, hdes, fun y hy hbot htop hval ξ hξ ↦ ?_⟩
  obtain ⟨w, hwΩ, hyw⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hy
  obtain ⟨x, hxs, hwx⟩ := Set.mem_iUnion₂.1 (hs_cover hwΩ)
  have hyx : y ∈ Metric.ball x.1 (r x) := by
    rw [Metric.mem_ball] at hwx ⊢
    have hε_le : ε ≤ r x / 2 := Finset.inf'_le (f := fun z ↦ r z / 2) hxs
    have htri : dist y x.1 ≤ dist y w + dist w x.1 := dist_triangle y w x.1
    linarith
  have hη_le : η₀ ≤ η x := Finset.inf'_le (f := fun z ↦ η z) hxs
  have hc_le : c x ≤ c₀ := Finset.le_sup' (f := fun z ↦ c z) hxs
  have h1 := (hsat x).2 y hyx hbot htop ⟨hval.1, by linarith [hval.2]⟩ ξ hξ
  set t : ℝ := (φ y).toReal - c_star
  rw [TauCeti.deriv_lojasiewiczProfile (by norm_num) (sub_pos.2 hval.1)] at h1 ⊢
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (sub_pos.2 hval.1).le _))
    (norm_nonneg ξ))

end Papers.arxiv_2203_02957
