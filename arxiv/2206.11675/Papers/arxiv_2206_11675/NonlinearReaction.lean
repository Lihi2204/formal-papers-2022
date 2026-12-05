module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.ExponentialBasis
public import Papers.arxiv_2206_11675.Geometry

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear RTE Galerkin Reaction and Fréchet Taylor Bounds

This module formalizes the nonlinear scattering Galerkin reaction vector $F(v, \mathbf{x})$
obtained by projecting the transformed radiative transport scattering operator onto the truncated
exponential-polynomial basis $\{\Psi_k\}_{k=0}^{N-1}$ in $L^2(-d, d)$, proves its equivalence with
the $\alpha$-derivative scattering integral under $C^1$ phase-kernel regularity, establishes joint
continuity, Fréchet differentiability in the modal vector $v$, Lipschitz continuity of the
Jacobian, and uniform first-order Taylor remainder bounds on bounded modal balls over the closed
prism $\overline{\Omega}$.

## Main declarations

* `rteNonlinearReaction`, `deriv_exp_neg_mul_integral_kernel_eq`,
  `rteNonlinearReaction_apply_eq_galerkin`,
  `rteNonlinearReaction_eq_zero_of_mu_eq_zero`,
  `rteNonlinearReaction_zero_of_alpha_indep`,
  `rteNonlinearReaction_zero_henyeyGreenstein_zero`:
  nonlinear Galerkin reaction vector $F(v, \mathbf{x})$, equivalence with the $\alpha$-derivative
  scattering projection on $(-d, d)$, and vanishing benchmarks when $\mu_s(\mathbf{x}) = 0$ or
  when $v = 0$ with an $\alpha$-independent phase kernel.
* `uniqueDiffOn_rteClosedPrism`, `uniqueDiffOn_rteClosedPrism_prod_Icc`,
  `continuousOn_kernel_and_derivWithin`,
  `exists_bound_kernel_and_derivWithin`,
  `continuousOn_rteNonlinearReaction`:
  unique differentiability of $\overline{\Omega} \times [-d, d]^2$, joint continuity and uniform
  boundedness of $K$ and $\partial_\alpha K$, and joint continuity of $F(v, \mathbf{x})$.
* `rteNonlinearReactionDeriv`, `rteNonlinearReactionRem`,
  `hasFDerivAt_rteNonlinearReaction`,
  `continuousOn_rteNonlinearReactionDeriv`,
  `exists_rteNonlinearReaction_taylor_bounds`:
  explicit Fréchet derivative $F_1(v, \mathbf{x})$ and Taylor remainder
  $F_2(v_1, v_2, \mathbf{x})$, pointwise `HasFDerivAt`, joint continuity of $F_1$, and uniform
  zeroth-, first-, Jacobian-Lipschitz, and quadratic Taylor remainder bounds on $\|v\| \le M$.

## Source correspondence

* `arXiv:2206.11675v1`, Section 3.3, `(3.22)`, `(3.26)`, `(3.260)`:
  `rteNonlinearReaction`, `deriv_exp_neg_mul_integral_kernel_eq`,
  `rteNonlinearReaction_apply_eq_galerkin`, `continuousOn_rteNonlinearReaction`.
* `arXiv:2206.11675v1`, Section 4, `(4.5)`--`(4.61)`, `(4.80)`:
  `rteNonlinearReactionDeriv`, `rteNonlinearReactionRem`, `hasFDerivAt_rteNonlinearReaction`,
  `continuousOn_rteNonlinearReactionDeriv`, `exists_rteNonlinearReaction_taylor_bounds`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_11675

open Filter Finset MeasureTheory Metric Set
open scoped Topology Interval

/-! ### Section 1: Nonlinear Scattering Galerkin Vector and Equivalence with `(3.22)` -/

/-- Nonlinear scattering Galerkin vector $F(v, \mathbf{x}) \in \mathbb{R}^N$ obtained by
projecting the expanded $\alpha$-derivative radiative-transport scattering term onto the truncated
exponential-polynomial basis $\{\Psi_k\}_{k=0}^{N-1}$ over $(-d, d)$. -/
def rteNonlinearReaction (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k : Fin N ↦
    -μs x * ∫ α in (-d)..d,
      (Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) / rteRayDir n x α (Fin.last n)) *
        (∫ β in (-d)..d,
          (derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
            (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
            Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) *
        klibanovBasis d k α

/-- Definitional formula for `rteNonlinearReaction`. -/
theorem rteNonlinearReaction_def (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNonlinearReaction n d μs K v x =
      WithLp.toLp 2 fun k : Fin N ↦
        -μs x * ∫ α in (-d)..d,
          (Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) / rteRayDir n x α (Fin.last n)) *
            (∫ β in (-d)..d,
              (derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
                (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
                Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) *
            klibanovBasis d k α := by rfl
/-- Coordinate evaluation of `rteNonlinearReaction`. -/
@[simp, grind =]
theorem rteNonlinearReaction_apply (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin N) :
    rteNonlinearReaction n d μs K v x k =
      -μs x * ∫ α in (-d)..d,
        (Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) / rteRayDir n x α (Fin.last n)) *
          (∫ β in (-d)..d,
            (derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
              (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
              Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) *
          klibanovBasis d k α := by rfl
/-- Vanishing of `rteNonlinearReaction n d μs K v x` whenever $\mu_s(\mathbf{x}) = 0$. -/
theorem rteNonlinearReaction_eq_zero_of_mu_eq_zero {n : ℕ} {d : ℝ} {N : ℕ}
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin (n + 1))} (hμ : μs x = 0) :
    rteNonlinearReaction n d μs K v x = 0 := by ext k; simp [hμ]
/-- Identical vanishing of `rteNonlinearReaction` when $\mu_s = 0$. -/
@[simp, grind =]
theorem rteNonlinearReaction_zero_mu (n : ℕ) (d : ℝ) {N : ℕ}
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNonlinearReaction n d 0 K v x = 0 :=
  rteNonlinearReaction_eq_zero_of_mu_eq_zero v rfl
/-- When $v = 0$ and $(\alpha, \beta) \mapsto K(\mathbf{x}, \alpha, \beta)$ is independent of
$\alpha$, the nonlinear reaction vector `rteNonlinearReaction n d μs K 0 x` vanishes for all
$\mu_s$ and $\mathbf{x}$. -/
theorem rteNonlinearReaction_zero_of_alpha_indep {n : ℕ} {d : ℝ} {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hK : ∃ c : ℝ → ℝ, ∀ α β, K x α β = c β) :
    rteNonlinearReaction n d μs K (0 : EuclideanSpace ℝ (Fin N)) x = 0 := by
  obtain ⟨c, hc⟩ := hK
  ext k
  have hder : ∀ α β, derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α = 0 := fun α β ↦ by
    rw [show (fun α' ↦ K x α' β) = Function.const ℝ (c β) from funext fun α' ↦ hc α' β,
      derivWithin_const]; rfl
  simp [rteNonlinearReaction_apply, hder]
/-- At $v = 0$ with the isotropic Henyey--Greenstein kernel ($g = 0$),
`rteNonlinearReaction` vanishes identically for all $\mu_s$ and $\mathbf{x}$. -/
@[grind =]
theorem rteNonlinearReaction_zero_henyeyGreenstein_zero (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNonlinearReaction n d μs (fun _ α β ↦ henyeyGreensteinKernel d 0 α β)
      (0 : EuclideanSpace ℝ (Fin N)) x = 0 :=
  rteNonlinearReaction_zero_of_alpha_indep μs ⟨fun _ ↦ (2 * d)⁻¹, fun _ _ ↦ by simp⟩
private lemma hasDerivWithinAt_fst_slice {d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    {α β : ℝ} (hα : α ∈ Set.Icc (-d) d) (hβ : β ∈ Set.Icc (-d) d) :
    HasDerivWithinAt (fun α' ↦ f (α', β))
      (fderivWithin ℝ f (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) (α, β) (1, 0))
      (Set.Icc (-d) d) α := by
  have hdiff : DifferentiableWithinAt ℝ f (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) (α, β) :=
    hf.differentiableOn one_ne_zero (α, β) ⟨hα, hβ⟩
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hι : HasFDerivAt (fun α' : ℝ ↦ (α', β)) L α := by
    have h1 : (fun α' : ℝ ↦ (α', β)) = fun α' ↦ L α' + (0, β) := by ext <;> simp [L]
    rw [h1]; exact L.hasFDerivAt.add_const (0, β)
  have hmaps : Set.MapsTo (fun α' : ℝ ↦ (α', β)) (Set.Icc (-d) d)
      (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) := fun _ hα' ↦ ⟨hα', hβ⟩
  have hcomp := (hdiff.hasFDerivWithinAt.comp α hι.hasFDerivWithinAt hmaps).hasDerivWithinAt
  simpa only [Function.comp_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.inl_apply,
    L] using hcomp
private lemma derivWithin_fst_slice_eq {d : ℝ} (hd : 0 < d) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    {α β : ℝ} (hα : α ∈ Set.Icc (-d) d) (hβ : β ∈ Set.Icc (-d) d) :
    derivWithin (fun α' ↦ f (α', β)) (Set.Icc (-d) d) α =
      fderivWithin ℝ f (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) (α, β) (1, 0) :=
  (hasDerivWithinAt_fst_slice hf hα hβ).derivWithin
    (uniqueDiffOn_Icc (by linarith : -d < d) α hα)
/-- For $d > 0$ and a $C^1$ kernel $(\alpha, \beta) \mapsto K(\mathbf{x}, \alpha, \beta)$ on
$[-d, d]^2$, the $\alpha$-derivative of
$\exp(-\sum_s v_s \Psi_s(\alpha)) \int_{-d}^d K(\mathbf{x}, \alpha, \beta)
\exp(\sum_s v_s \Psi_s(\beta))\,d\beta$ at any $\alpha \in (-d, d)$ equals the inner integral of
`rteNonlinearReaction`. -/
theorem deriv_exp_neg_mul_integral_kernel_eq {n : ℕ} {d : ℝ} {N : ℕ} (hd : 0 < d)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hK : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    (v : EuclideanSpace ℝ (Fin N)) {α : ℝ} (hα : α ∈ Set.Ioo (-d) d) :
    deriv (fun α' ↦ Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α')) *
        ∫ β in (-d)..d, K x α' β * Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) α =
      Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) *
        ∫ β in (-d)..d,
          (derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
            (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
            Real.exp (∑ s : Fin N, v s * klibanovBasis d s β) := by
  let S : Set (ℝ × ℝ) := Set.Icc (-d) d ×ˢ Set.Icc (-d) d
  have hlt : -d < d := by linarith
  have hK_cont : ContinuousOn (fun q : ℝ × ℝ ↦ K x q.1 q.2) S := hK.continuousOn
  have hKα_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ derivWithin (fun α' ↦ K x α' q.2) (Set.Icc (-d) d) q.1) S :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hK.continuousOn_fderivWithin ((uniqueDiffOn_Icc hlt).prod (uniqueDiffOn_Icc hlt))
        le_rfl)).congr fun _ hq ↦ derivWithin_fst_slice_eq hd hK hq.1 hq.2
  let E : ℝ → ℝ := fun β ↦ Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)
  have hE_cont : Continuous E := by fun_prop
  obtain ⟨BK, hBK⟩ := ((isCompact_Icc (a := -d) (b := d)).prod
    (isCompact_Icc (a := -d) (b := d))).exists_bound_of_continuousOn hKα_cont
  obtain ⟨BE, hBE⟩ :=
    (isCompact_Icc (a := -d) (b := d)).exists_bound_of_continuousOn hE_cont.continuousOn
  have hα_Icc : α ∈ Set.Icc (-d) d := Set.Ioo_subset_Icc_self hα
  have hInt_deriv : HasDerivAt (fun α' ↦ ∫ β in (-d)..d, K x α' β * E β)
      (∫ β in (-d)..d, derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α * E β) α := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
      (μ := volume) (a := -d) (b := d) (F := fun α' β ↦ K x α' β * E β)
      (F' := fun α' β ↦ derivWithin (fun τ ↦ K x τ β) (Set.Icc (-d) d) α' * E β)
      (s := Set.Ioo (-d) d) (bound := fun _ ↦ max (BK * BE) 0) (Ioo_mem_nhds hα.1 hα.2)
      ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [Ioo_mem_nhds hα.1 hα.2] with α' hα'
      exact (((hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun β hβ ↦ ⟨Set.Ioo_subset_Icc_self hα', hβ⟩).mul hE_cont.continuousOn).mono
        (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le hlt.le]))).aestronglyMeasurable
        measurableSet_uIoc
    · exact ContinuousOn.intervalIntegrable_of_Icc hlt.le <|
        (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun β hβ ↦ ⟨hα_Icc, hβ⟩).mul hE_cont.continuousOn
    · exact (((hKα_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun β hβ ↦ ⟨hα_Icc, hβ⟩).mul hE_cont.continuousOn).mono
        (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le hlt.le]))).aestronglyMeasurable
        measurableSet_uIoc
    · refine Eventually.of_forall fun β hβ α' hα' ↦ ?_
      have hβ_Icc : β ∈ Set.Icc (-d) d := by
        have := Set.uIoc_subset_uIcc hβ; rwa [Set.uIcc_of_le hlt.le] at this
      have hα'_Icc : α' ∈ Set.Icc (-d) d := Set.Ioo_subset_Icc_self hα'
      rw [norm_mul]
      exact (mul_le_mul (hBK (α', β) ⟨hα'_Icc, hβ_Icc⟩) (hBE β hβ_Icc)
        (norm_nonneg _) ((norm_nonneg _).trans (hBK (α', β) ⟨hα'_Icc, hβ_Icc⟩))).trans
        (le_max_left _ _)
    · refine Eventually.of_forall fun β hβ α' hα' ↦ ?_
      have hβ_Icc : β ∈ Set.Icc (-d) d := by
        have := Set.uIoc_subset_uIcc hβ; rwa [Set.uIcc_of_le hlt.le] at this
      have hα'_Icc : α' ∈ Set.Icc (-d) d := Set.Ioo_subset_Icc_self hα'
      have hw := hasDerivWithinAt_fst_slice hK hα'_Icc hβ_Icc
      rw [← derivWithin_fst_slice_eq hd hK hα'_Icc hβ_Icc] at hw
      exact (hw.hasDerivAt (Icc_mem_nhds hα'.1 hα'.2)).mul_const (E β)
  have hsum_deriv : HasDerivAt (fun α' ↦ ∑ s : Fin N, v s * klibanovBasis d s α')
      (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) α := by
    simpa using HasDerivAt.fun_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin N))) ↦
      (differentiable_klibanovBasis d s α).hasDerivAt.const_mul (v s)
  have hprod := (hsum_deriv.fun_neg.exp.fun_mul hInt_deriv).deriv
  have hint1 : IntervalIntegrable
      (fun β ↦ derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α * E β) volume (-d) d :=
    ContinuousOn.intervalIntegrable_of_Icc hlt.le <|
      (hKα_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun β hβ ↦ ⟨hα_Icc, hβ⟩).mul hE_cont.continuousOn
  have hint2 : IntervalIntegrable
      (fun β ↦ ((∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) * E β)
      volume (-d) d :=
    ContinuousOn.intervalIntegrable_of_Icc hlt.le <|
      (continuousOn_const.mul (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun β hβ ↦ ⟨hα_Icc, hβ⟩)).mul hE_cont.continuousOn
  have hpull : ∫ β in (-d)..d,
      ((∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) * E β =
      (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * ∫ β in (-d)..d, K x α β * E β := by
    simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  dsimp only [E] at hprod hint1 hint2 hpull ⊢
  rw [hprod, show (fun β ↦ (derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
        (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
        Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) =
      fun β ↦ derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α *
        Real.exp (∑ s : Fin N, v s * klibanovBasis d s β) -
        ((∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
        Real.exp (∑ s : Fin N, v s * klibanovBasis d s β) from funext fun _ ↦ by ring,
    intervalIntegral.integral_sub hint1 hint2, hpull]
  ring
/-- For $d > 0$ and a $C^1$ kernel $(\alpha, \beta) \mapsto K(\mathbf{x}, \alpha, \beta)$ on
$[-d, d]^2$, each coordinate `rteNonlinearReaction n d μs K v x k` equals the exact $L^2(-d, d)$
Galerkin projection of the $\alpha$-derivative radiative-transport scattering operator. -/
theorem rteNonlinearReaction_apply_eq_galerkin {n : ℕ} {d : ℝ} {N : ℕ} (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hK : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    (v : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    rteNonlinearReaction n d μs K v x k =
      -∫ α in (-d)..d, (μs x / rteRayDir n x α (Fin.last n)) *
        deriv (fun α' ↦ Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α')) *
          ∫ β in (-d)..d, K x α' β * Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) α *
        klibanovBasis d k α := by
  have hlt : -d < d := by linarith
  rw [rteNonlinearReaction_apply]
  have hae : ∀ᵐ α ∂volume, α ∈ Ι (-d) d →
      (Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) / rteRayDir n x α (Fin.last n)) *
          (∫ β in (-d)..d, (derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
            (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
            Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) * klibanovBasis d k α =
        (1 / rteRayDir n x α (Fin.last n)) *
          deriv (fun α' ↦ Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α')) *
            ∫ β in (-d)..d, K x α' β * Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) α *
          klibanovBasis d k α := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton d)] with α hαd hα_mem
    rw [Set.uIoc_of_le hlt.le] at hα_mem
    rw [deriv_exp_neg_mul_integral_kernel_eq hd hK v ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hαd⟩]; ring
  rw [intervalIntegral.integral_congr_ae hae]
  have hmul : ∀ α, (μs x / rteRayDir n x α (Fin.last n)) *
        deriv (fun α' ↦ Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α')) *
          ∫ β in (-d)..d, K x α' β * Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) α *
        klibanovBasis d k α =
      μs x * ((1 / rteRayDir n x α (Fin.last n)) *
        deriv (fun α' ↦ Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α')) *
          ∫ β in (-d)..d, K x α' β * Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) α *
        klibanovBasis d k α) := fun _ ↦ by ring
  simp_rw [hmul, intervalIntegral.integral_const_mul, neg_mul]

/-! ### Section 2: Domain Regularity, Kernel Bounds, and Joint Continuity -/
private lemma convex_rteClosedPrism (n : ℕ) (A a b : ℝ) :
    Convex ℝ (rteClosedPrism n A a b) := by
  intro x hx y hy u v hu hv huv
  rw [mem_rteClosedPrism] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa [PiLp.add_apply, PiLp.smul_apply] using
      convex_Icc (-A) A (hx.1 i) (hy.1 i) hu hv huv
  · simpa [PiLp.add_apply, PiLp.smul_apply] using
      convex_Icc a b hx.2 hy.2 hu hv huv
/-- For $A > 0$ and $a < b$, the closed prism `rteClosedPrism n A a b` has `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_rteClosedPrism {n : ℕ} {A a b : ℝ} (hA : 0 < A) (hab : a < b) :
    UniqueDiffOn ℝ (rteClosedPrism n A a b) := by
  refine uniqueDiffOn_convex (convex_rteClosedPrism n A a b) ?_
  let c : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.lastCases ((a + b) / 2) fun _ : Fin n ↦ (0 : ℝ))
  have hc : c ∈ rtePrism n A a b := by
    rw [mem_rtePrism]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [c, Fin.lastCases_castSucc, Set.mem_Ioo]; constructor <;> linarith
    · simp only [c, Fin.lastCases_last, Set.mem_Ioo]; constructor <;> linarith
  exact ⟨c, interior_maximal (rtePrism_subset_rteClosedPrism n A a b) (isOpen_rtePrism n A a b) hc⟩
/-- For $A > 0$, $a < b$, and $d > 0$, the product domain
$\overline{\Omega} \times ([-d, d] \times [-d, d])$ has `UniqueDiffOn ℝ`. -/
theorem uniqueDiffOn_rteClosedPrism_prod_Icc {n : ℕ} {A a b d : ℝ}
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) :
    UniqueDiffOn ℝ (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) := by
  have hlt : -d < d := by linarith
  exact (uniqueDiffOn_rteClosedPrism hA hab).prod
    ((uniqueDiffOn_Icc hlt).prod (uniqueDiffOn_Icc hlt))
private lemma derivWithin_kernel_prod_eq {n : ℕ} {A a b d : ℝ} (hd : 0 < d)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ}
    (hp : p ∈ rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) :
    derivWithin (fun α' ↦ K p.1 α' p.2.2) (Set.Icc (-d) d) p.2.1 =
      fderivWithin ℝ (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
        (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) p (0, (1, 0)) := by
  have hdiff : DifferentiableWithinAt ℝ
      (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) p :=
    (hK.of_le one_le_two).differentiableOn one_ne_zero p hp
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ :=
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (n + 1))) (ℝ × ℝ)).comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hι : HasFDerivAt (fun α' : ℝ ↦ (p.1, (α', p.2.2))) L p.2.1 := by
    have h1 : (fun α' : ℝ ↦ (p.1, (α', p.2.2))) = fun α' ↦ L α' + (p.1, (0, p.2.2)) := by
      ext <;> simp [L]
    rw [h1]; exact L.hasFDerivAt.add_const (p.1, (0, p.2.2))
  have hmaps : Set.MapsTo (fun α' : ℝ ↦ (p.1, (α', p.2.2))) (Set.Icc (-d) d)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) :=
    fun _ hα' ↦ ⟨hp.1, hα', hp.2.2⟩
  have hcomp :=
    (hdiff.hasFDerivWithinAt.comp p.2.1 hι.hasFDerivWithinAt hmaps).hasDerivWithinAt
  have hder : HasDerivWithinAt (fun α' ↦ K p.1 α' p.2.2)
      (fderivWithin ℝ (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K q.1 q.2.1 q.2.2)
        (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) p (0, (1, 0)))
      (Set.Icc (-d) d) p.2.1 := by
    rcases p with ⟨x, α, β⟩
    simpa only [Function.comp_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.inl_apply, L] using hcomp
  exact hder.derivWithin (uniqueDiffOn_Icc (by linarith : -d < d) p.2.1 hp.2.1)
/-- Under $C^2$ regularity of $K$ on $\overline{\Omega} \times ([-d, d] \times [-d, d])$, both $K$
and its $\alpha$-derivative `derivWithin (fun α' ↦ K p.1 α' p.2.2) (Set.Icc (-d) d) p.2.1` are
jointly continuous on $\overline{\Omega} \times ([-d, d] \times [-d, d])$. -/
theorem continuousOn_kernel_and_derivWithin {n : ℕ} {A a b d : ℝ}
    (hA : 0 < A) (hab : a < b) (hd : 0 < d)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
        (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) ∧
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦
          derivWithin (fun α' ↦ K p.1 α' p.2.2) (Set.Icc (-d) d) p.2.1)
        (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) := by
  refine ⟨hK.continuousOn, ?_⟩
  have hUnique := uniqueDiffOn_rteClosedPrism_prod_Icc (n := n) hA hab hd
  have hfderiv := (hK.of_le one_le_two).continuousOn_fderivWithin hUnique le_rfl
  let dir : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ := (0, (1, 0))
  have happly := (ContinuousLinearMap.apply ℝ ℝ dir).continuous.comp_continuousOn hfderiv
  exact happly.congr fun p hp ↦ derivWithin_kernel_prod_eq hd hK hp
/-- Under $C^2$ regularity of $K$ on $\overline{\Omega} \times ([-d, d] \times [-d, d])$, both
$|K(\mathbf{x}, \alpha, \beta)|$ and $|\partial_\alpha K(\mathbf{x}, \alpha, \beta)|$ are uniformly
bounded on $\overline{\Omega} \times [-d, d]^2$. -/
theorem exists_bound_kernel_and_derivWithin {n : ℕ} {A a b d : ℝ}
    (hA : 0 < A) (hab : a < b) (hd : 0 < d)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))) :
    ∃ BK ≥ 0, ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Set.Icc (-d) d, ∀ β ∈ Set.Icc (-d) d,
      |K x α β| ≤ BK ∧ |derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α| ≤ BK := by
  obtain ⟨hK_cont, hKα_cont⟩ := continuousOn_kernel_and_derivWithin hA hab hd hK
  have hcomp : IsCompact (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) :=
    (isCompact_rteClosedPrism n A a b).prod
      ((isCompact_Icc (a := -d) (b := d)).prod (isCompact_Icc (a := -d) (b := d)))
  obtain ⟨B₁, hB₁⟩ := hcomp.exists_bound_of_continuousOn hK_cont
  obtain ⟨B₂, hB₂⟩ := hcomp.exists_bound_of_continuousOn hKα_cont
  refine ⟨max 0 (max B₁ B₂), le_max_left _ _, fun x hx α hα β hβ ↦ ⟨?_, ?_⟩⟩
  · exact (Real.norm_eq_abs _ ▸ hB₁ (x, (α, β)) ⟨hx, hα, hβ⟩).trans
      ((le_max_left B₁ B₂).trans (le_max_right 0 _))
  · exact (Real.norm_eq_abs _ ▸ hB₂ (x, (α, β)) ⟨hx, hα, hβ⟩).trans
      ((le_max_right B₁ B₂).trans (le_max_right 0 _))
/-- Helper for interval integrals depending continuously on parameters. -/
private lemma continuousOn_intervalIntegral {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set P} {a b : ℝ} (hab : a ≤ b)
    {f : P → ℝ → E} (hf : ContinuousOn (Function.uncurry f) (s ×ˢ Set.Icc a b)) :
    ContinuousOn (fun p ↦ ∫ t in a..b, f p t) s := by
  intro q hq
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_mul_lt hε |b - a|
  obtain ⟨v, hv_mem, hv⟩ :=
    (isCompact_Icc (a := a) (b := b)).mem_uniformity_of_prod hf hq (dist_mem_uniformity hδ_pos)
  have hint : ∀ p ∈ s, IntervalIntegrable (f p) volume a b := fun p hp ↦
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hp, ht⟩)
  filter_upwards [hv_mem, self_mem_nhdsWithin] with p hp_v hp_s
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint p hp_s) (hint q hq)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) fun t ht ↦ ?_).trans_lt
    (by linarith [mul_comm δ |b - a|])
  have ht_Icc : t ∈ Set.Icc a b := by
    have := Set.uIoc_subset_uIcc ht; rwa [Set.uIcc_of_le hab] at this
  exact dist_eq_norm (f p t) (f q t) ▸ (hv p hp_v t ht_Icc).le
private lemma continuousOn_rteRayDir_coord {n : ℕ} {A a b : ℝ} (hn : 1 ≤ n) (ha : 0 < a)
    (k : Fin (n + 1)) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ rteRayDir n q.1 q.2 k)
      (rteClosedPrism n A a b ×ˢ Set.univ) := by
  intro q hq
  have hy : 0 < q.1 (Fin.last n) := ha.trans_le (mem_rteClosedPrism.mp hq.1).2.1
  have hne : q.1 ≠ rteSourcePoint n q.2 := rteSourcePoint_ne_of_last_pos hn hy
  exact ((PiLp.continuous_apply 2 _ k).continuousAt.comp
    (contDiffAt_rteRayDir hne).continuousAt).continuousWithinAt
private lemma euclideanSpace_eq_sum_single {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    u = ∑ k : Fin N, u k • EuclideanSpace.single k (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]
/-- Joint continuity of
$(v, \mathbf{x}) \mapsto \mathrm{rteNonlinearReaction}\,n\,d\,\mu_s\,K\,v\,\mathbf{x}$
on $\mathbb{R}^N \times \overline{\Omega}$ under the standing prism and phase-kernel regularity. -/
theorem continuousOn_rteNonlinearReaction {n : ℕ} {A a b d : ℝ} {N : ℕ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        rteNonlinearReaction n d μs K p.1 p.2)
      (Set.univ ×ˢ rteClosedPrism n A a b) := by
  obtain ⟨hK_cont, hKα_cont⟩ := continuousOn_kernel_and_derivWithin hA hab hd hK
  let S : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.univ ×ˢ rteClosedPrism n A a b
  have hlt : -d ≤ d := by linarith
  let S₂ := (S ×ˢ Set.Icc (-d) d) ×ˢ Set.Icc (-d) d
  have hmap : ContinuousOn
      (fun r : ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ) × ℝ ↦
        (r.1.1.2, (r.1.2, r.2))) S₂ := by fun_prop
  have hmaps : Set.MapsTo
      (fun r : ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ) × ℝ ↦
        (r.1.1.2, (r.1.2, r.2))) S₂
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) :=
    fun _ hr ↦ ⟨hr.1.1.2, hr.1.2, hr.2⟩
  have hinner : ContinuousOn
      (fun q : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
        ∫ β in (-d)..d, (derivWithin (fun α' ↦ K q.1.2 α' β) (Set.Icc (-d) d) q.2 -
          (∑ s : Fin N, q.1.1 s * deriv (klibanovBasis d s) q.2) * K q.1.2 q.2 β) *
          Real.exp (∑ s : Fin N, q.1.1 s * klibanovBasis d s β)) (S ×ˢ Set.Icc (-d) d) :=
    continuousOn_intervalIntegral hlt <|
      ((hKα_cont.comp hmap hmaps).sub
        ((by fun_prop : Continuous _).continuousOn.mul (hK_cont.comp hmap hmaps))).mul
        (by fun_prop : Continuous _).continuousOn
  have hray : ContinuousOn
      (fun q : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
        rteRayDir n q.1.2 q.2 (Fin.last n)) (S ×ˢ Set.Icc (-d) d) :=
    (continuousOn_rteRayDir_coord hn ha (Fin.last n)).comp
      (by fun_prop : Continuous
        (fun q : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
          (q.1.2, q.2))).continuousOn fun _ hq ↦ ⟨hq.1.2, trivial⟩
  refine (continuousOn_finsetSum _ fun k (_ : k ∈ Finset.univ) ↦ ?_).congr
    fun _ _ ↦ euclideanSpace_eq_sum_single _
  have hint : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∫ α in (-d)..d, (Real.exp (-(∑ s : Fin N, p.1 s * klibanovBasis d s α)) /
        rteRayDir n p.2 α (Fin.last n)) * (∫ β in (-d)..d,
          (derivWithin (fun α' ↦ K p.2 α' β) (Set.Icc (-d) d) α -
            (∑ s : Fin N, p.1 s * deriv (klibanovBasis d s) α) * K p.2 α β) *
            Real.exp (∑ s : Fin N, p.1 s * klibanovBasis d s β)) * klibanovBasis d k α) S :=
    continuousOn_intervalIntegral hlt <|
      (((by fun_prop : Continuous _).continuousOn.div hray fun q hq ↦
        (rteRayDir_last_pos hn (ha.trans_le (mem_rteClosedPrism.mp hq.1.2).2.1) q.2).ne').mul
        hinner).mul (by fun_prop : Continuous _).continuousOn
  exact (((hμ.comp (s := S) continuousOn_snd fun _ hp ↦ hp.2).neg.mul hint).congr
    fun _ _ ↦ rfl).smul continuousOn_const

/-! ### Section 3: Explicit Fréchet Derivative, Taylor Remainder, and Quantitative Bounds -/

private def reactionJacobianEntry (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (k r : Fin N) : ℝ :=
  -μs x * ∫ α in (-d)..d,
    (Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) / rteRayDir n x α (Fin.last n)) *
      (∫ β in (-d)..d,
        ((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
            (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
            (klibanovBasis d r β - klibanovBasis d r α) -
          deriv (klibanovBasis d r) α * K x α β) *
          Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) *
      klibanovBasis d k α
/-- Explicit continuous linear Fréchet derivative
$F_1(v, \mathbf{x}) : \mathbb{R}^N \to_L \mathbb{R}^N$ of
$v \mapsto \mathrm{rteNonlinearReaction}\,n\,d\,\mu_s\,K\,v\,\mathbf{x}$. -/
def rteNonlinearReactionDeriv (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ∑ k : Fin N, ∑ r : Fin N,
    (-μs x * ∫ α in (-d)..d,
      (Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) / rteRayDir n x α (Fin.last n)) *
        (∫ β in (-d)..d,
          ((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
              (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
              (klibanovBasis d r β - klibanovBasis d r α) -
            deriv (klibanovBasis d r) α * K x α β) *
            Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) *
        klibanovBasis d k α) •
      (EuclideanSpace.proj (𝕜 := ℝ) r).smulRight (EuclideanSpace.single k (1 : ℝ))
/-- Definitional formula for `rteNonlinearReactionDeriv`. -/
theorem rteNonlinearReactionDeriv_def (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNonlinearReactionDeriv n d μs K v x =
      ∑ k : Fin N, ∑ r : Fin N,
        (-μs x * ∫ α in (-d)..d,
          (Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) / rteRayDir n x α (Fin.last n)) *
            (∫ β in (-d)..d,
              ((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
                  (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
                  (klibanovBasis d r β - klibanovBasis d r α) -
                deriv (klibanovBasis d r) α * K x α β) *
                Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) *
            klibanovBasis d k α) •
          (EuclideanSpace.proj (𝕜 := ℝ) r).smulRight (EuclideanSpace.single k (1 : ℝ)) := by rfl
/-- Coordinate evaluation of `rteNonlinearReactionDeriv`. -/
@[simp, grind =]
theorem rteNonlinearReactionDeriv_apply (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v u : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin N) :
    rteNonlinearReactionDeriv n d μs K v x u k =
      ∑ r : Fin N,
        (-μs x * ∫ α in (-d)..d,
          (Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) / rteRayDir n x α (Fin.last n)) *
            (∫ β in (-d)..d,
              ((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
                  (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
                  (klibanovBasis d r β - klibanovBasis d r α) -
                deriv (klibanovBasis d r) α * K x α β) *
                Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) *
            klibanovBasis d k α) * u r := by
  rw [rteNonlinearReactionDeriv_def]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]
  simp_rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm (u r)]
  · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk
/-- First-order Taylor remainder $F_2(v_1, v_2, \mathbf{x}) = F(v_2, \mathbf{x}) -
F(v_1, \mathbf{x}) - F_1(v_1, \mathbf{x})(v_2 - v_1)$ of `rteNonlinearReaction` in the modal
argument. -/
def rteNonlinearReactionRem (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin N) :=
  rteNonlinearReaction n d μs K v₂ x - rteNonlinearReaction n d μs K v₁ x -
    rteNonlinearReactionDeriv n d μs K v₁ x (v₂ - v₁)
/-- Definitional formula for `rteNonlinearReactionRem`. -/
theorem rteNonlinearReactionRem_def (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNonlinearReactionRem n d μs K v₁ v₂ x =
      rteNonlinearReaction n d μs K v₂ x - rteNonlinearReaction n d μs K v₁ x -
        rteNonlinearReactionDeriv n d μs K v₁ x (v₂ - v₁) := by rfl
/-- Coordinate evaluation of `rteNonlinearReactionRem`. -/
@[simp, grind =]
theorem rteNonlinearReactionRem_apply (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin N) :
    rteNonlinearReactionRem n d μs K v₁ v₂ x k =
      rteNonlinearReaction n d μs K v₂ x k - rteNonlinearReaction n d μs K v₁ x k -
        rteNonlinearReactionDeriv n d μs K v₁ x (v₂ - v₁) k := by rfl

/-- Vanishing of the Taylor remainder `rteNonlinearReactionRem` on the diagonal $v_1 = v_2$. -/
@[simp, grind =]
theorem rteNonlinearReactionRem_self (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNonlinearReactionRem n d μs K v v x = 0 := by simp [rteNonlinearReactionRem_def]

/-- Exact first-order Taylor decomposition of `rteNonlinearReaction` around $v_1$. -/
theorem rteNonlinearReaction_eq_add_deriv_add_rem (n : ℕ) (d : ℝ) {N : ℕ}
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rteNonlinearReaction n d μs K v₂ x =
      rteNonlinearReaction n d μs K v₁ x +
        rteNonlinearReactionDeriv n d μs K v₁ x (v₂ - v₁) +
        rteNonlinearReactionRem n d μs K v₁ v₂ x := by
  rw [rteNonlinearReactionRem_def]; abel

private lemma norm_basisCLM_le_one {N : ℕ} (k r : Fin N) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) r).smulRight (EuclideanSpace.single k (1 : ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, EuclideanSpace.coe_proj, Real.norm_eq_abs,
    PiLp.norm_single, norm_one, mul_one, one_mul, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le u r

private lemma hasFDerivAt_modal_inner {N : ℕ} (d : ℝ) (cKA cK : ℝ) (α β : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin N) ↦
        (cKA - (∑ s : Fin N, w s * deriv (klibanovBasis d s) α) * cK) *
          Real.exp ((∑ s : Fin N, w s * klibanovBasis d s β) -
            (∑ s : Fin N, w s * klibanovBasis d s α)))
      (∑ r : Fin N,
        (((cKA - (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * cK) *
            (klibanovBasis d r β - klibanovBasis d r α) -
          deriv (klibanovBasis d r) α * cK) *
          Real.exp ((∑ s : Fin N, v s * klibanovBasis d s β) -
            (∑ s : Fin N, v s * klibanovBasis d s α))) •
          EuclideanSpace.proj (𝕜 := ℝ) r) v := by
  let L₁ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    ∑ r : Fin N, deriv (klibanovBasis d r) α • EuclideanSpace.proj (𝕜 := ℝ) r
  let L₂ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    ∑ r : Fin N, (klibanovBasis d r β - klibanovBasis d r α) • EuclideanSpace.proj (𝕜 := ℝ) r
  have hL₁_eq : ∀ w : EuclideanSpace ℝ (Fin N),
      L₁ w = ∑ s : Fin N, w s * deriv (klibanovBasis d s) α := fun w ↦ by
    simp [L₁, mul_comm]
  have hL₂_eq : ∀ w : EuclideanSpace ℝ (Fin N),
      L₂ w = (∑ s : Fin N, w s * klibanovBasis d s β) -
        (∑ s : Fin N, w s * klibanovBasis d s α) := fun w ↦ by
    simp only [L₂, sum_apply, smul_apply, EuclideanSpace.coe_proj,
      smul_eq_mul, ← Finset.sum_sub_distrib, sub_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hA : HasFDerivAt (fun w ↦ cKA - L₁ w * cK) (-(cK • L₁)) v :=
    ((hasFDerivAt_const cKA v).fun_sub (L₁.hasFDerivAt.mul_const cK)).congr_fderiv (by
      ext u; simp)
  have hB : HasFDerivAt (fun w ↦ Real.exp (L₂ w)) (Real.exp (L₂ v) • L₂) v :=
    L₂.hasFDerivAt.exp
  have hprod := hA.fun_mul hB
  simp_rw [← hL₁_eq, ← hL₂_eq]
  refine hprod.congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, neg_apply, sum_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    L₁, L₂, Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; ring

private lemma continuousOn_jac_poly {P : Type*} [TopologicalSpace P] {N : ℕ} (d : ℝ) (r : Fin N)
    {S : Set P} {w : P → EuclideanSpace ℝ (Fin N)} {fα fβ Kx KAx : P → ℝ}
    (hK : ContinuousOn Kx S) (hKA : ContinuousOn KAx S)
    (hw : Continuous w := by fun_prop) (hα : Continuous fα := by fun_prop)
    (hβ : Continuous fβ := by fun_prop) :
    ContinuousOn (fun p ↦
      ((KAx p - (∑ s : Fin N, w p s * deriv (klibanovBasis d s) (fα p)) * Kx p) *
          (klibanovBasis d r (fβ p) - klibanovBasis d r (fα p)) -
        deriv (klibanovBasis d r) (fα p) * Kx p)) S := by
  have hcS1 : Continuous (fun p ↦ ∑ s : Fin N, w p s * deriv (klibanovBasis d s) (fα p)) :=
    by fun_prop
  have hcDiff : Continuous (fun p ↦ klibanovBasis d r (fβ p) - klibanovBasis d r (fα p)) :=
    by fun_prop
  have hcDr : Continuous (fun p ↦ deriv (klibanovBasis d r) (fα p)) := by fun_prop
  exact ((hKA.sub (hcS1.continuousOn.mul hK)).mul hcDiff.continuousOn).sub
    (hcDr.continuousOn.mul hK)

/-- Pointwise Fréchet differentiability of
$v \mapsto \mathrm{rteNonlinearReaction}\,n\,d\,\mu_s\,K\,v\,\mathbf{x}$ with derivative
`rteNonlinearReactionDeriv n d μs K v x` at every $\mathbf{x} \in \overline{\Omega}$ and
$v \in \mathbb{R}^N$. -/
theorem hasFDerivAt_rteNonlinearReaction {n : ℕ} {A a b d : ℝ} {N : ℕ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ rteClosedPrism n A a b) :
    HasFDerivAt (fun w ↦ rteNonlinearReaction n d μs K w x)
      (rteNonlinearReactionDeriv n d μs K v x) v := by
  obtain ⟨hK_cont, hKα_cont⟩ := continuousOn_kernel_and_derivWithin hA hab hd hK
  have hlt : -d ≤ d := by linarith
  have huIcc : Set.uIcc (-d) d = Set.Icc (-d) d := Set.uIcc_of_le hlt
  let KA : ℝ → ℝ → ℝ := fun α β ↦ derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α
  have hKx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) :=
    hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hq ↦ ⟨hx, hq⟩
  have hKAx_cont : ContinuousOn (fun q : ℝ × ℝ ↦ KA q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d) :=
    hKα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hq ↦ ⟨hx, hq⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun α w β ↦
    (KA α β - (∑ s : Fin N, w s * deriv (klibanovBasis d s) α) * K x α β) *
      Real.exp ((∑ s : Fin N, w s * klibanovBasis d s β) -
        (∑ s : Fin N, w s * klibanovBasis d s α))
  let φ' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := fun α w β ↦
    ∑ r : Fin N,
      (((KA α β - (∑ s : Fin N, w s * deriv (klibanovBasis d s) α) * K x α β) *
          (klibanovBasis d r β - klibanovBasis d r α) -
        deriv (klibanovBasis d r) α * K x α β) *
        Real.exp ((∑ s : Fin N, w s * klibanovBasis d s β) -
          (∑ s : Fin N, w s * klibanovBasis d s α))) • EuclideanSpace.proj (𝕜 := ℝ) r
  have hφ_deriv : ∀ α w β, HasFDerivAt (fun w' ↦ φ α w' β) (φ' α w β) w :=
    fun α w β ↦ hasFDerivAt_modal_inner d (KA α β) (K x α β) α β w
  have hInner_deriv : ∀ α ∈ Set.Icc (-d) d, ∀ w : EuclideanSpace ℝ (Fin N),
      HasFDerivAt (fun w' ↦ ∫ β in (-d)..d, φ α w' β) (∫ β in (-d)..d, φ' α w β) w := by
    intro α hα w
    have hfderiv_eq : ∀ p : EuclideanSpace ℝ (Fin N) × ℝ,
        fderiv ℝ (fun w' ↦ φ α w' p.2) p.1 = φ' α p.1 p.2 := fun p ↦ (hφ_deriv α p.1 p.2).fderiv
    let U := (Set.univ : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Set.Icc (-d) d
    have hcK : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ K x α p.2) U :=
      hKx_cont.comp (continuousOn_const.prodMk continuousOn_snd) fun _ hp ↦ ⟨hα, hp.2⟩
    have hcKA : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ KA α p.2) U :=
      hKAx_cont.comp (continuousOn_const.prodMk continuousOn_snd) fun _ hp ↦ ⟨hα, hp.2⟩
    have hcont₁ : ContinuousOn (Function.uncurry (φ α))
        ((Set.univ : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Set.uIcc (-d) d) := by
      rw [huIcc]
      exact (hcKA.sub ((by fun_prop : Continuous _).continuousOn.mul hcK)).mul
        (by fun_prop : Continuous _).continuousOn
    have hcont₃ : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ fderiv ℝ (fun w' ↦ φ α w' p.2) p.1)
        ((Set.univ : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Set.uIcc (-d) d) := by
      simp_rw [hfderiv_eq]; rw [huIcc]
      exact continuousOn_finsetSum _ fun r _ ↦
        ((continuousOn_jac_poly d r hcK hcKA).mul
          (by fun_prop : Continuous _).continuousOn).smul
          (continuousOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) r))
    have hI := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (𝕜 := ℝ) (μ := volume) (x₀ := w) Filter.univ_mem hcont₁
      (fun β _ w' _ ↦ (hφ_deriv α w' β).differentiableAt.differentiableWithinAt) hcont₃
    rwa [intervalIntegral.integral_congr fun β _ ↦ (hφ_deriv α w β).fderiv] at hI
  have hcoord : ∀ k : Fin N, HasFDerivAt (fun w ↦ rteNonlinearReaction n d μs K w x k)
      (∑ r : Fin N, reactionJacobianEntry n d μs K v x k r •
        EuclideanSpace.proj (𝕜 := ℝ) r) v := fun k ↦ by
    let ψ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun w α ↦
      ((rteRayDir n x α (Fin.last n))⁻¹ * klibanovBasis d k α) * ∫ β in (-d)..d, φ α w β
    let ψ' : EuclideanSpace ℝ (Fin N) → ℝ → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := fun w α ↦
      ((rteRayDir n x α (Fin.last n))⁻¹ * klibanovBasis d k α) • ∫ β in (-d)..d, φ' α w β
    have hψ_eq : ∀ w, rteNonlinearReaction n d μs K w x k = -μs x * ∫ α in (-d)..d, ψ w α := by
      intro w; rw [rteNonlinearReaction_apply]; congr 1
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      have hfactor : ∀ β, φ α w β = Real.exp (-(∑ s : Fin N, w s * klibanovBasis d s α)) *
          ((KA α β - (∑ s : Fin N, w s * deriv (klibanovBasis d s) α) * K x α β) *
            Real.exp (∑ s : Fin N, w s * klibanovBasis d s β)) := fun β ↦ by
        dsimp [φ]; rw [Real.exp_sub, Real.exp_neg]; ring
      dsimp [ψ]; simp_rw [hfactor, intervalIntegral.integral_const_mul]; ring
    have hψ_deriv : ∀ α ∈ Set.Icc (-d) d, ∀ w, HasFDerivAt (fun w' ↦ ψ w' α) (ψ' w α) w :=
      fun α hα w ↦ ((hInner_deriv α hα w).const_smul
        ((rteRayDir n x α (Fin.last n))⁻¹ * klibanovBasis d k α)).congr_fderiv (by ext u; rfl)
    have hray_inv_cont : ContinuousOn
        (fun α : ℝ ↦ (rteRayDir n x α (Fin.last n))⁻¹ * klibanovBasis d k α) (Set.Icc (-d) d) :=
      (ContinuousOn.inv₀ ((continuousOn_rteRayDir_coord hn ha (Fin.last n)).comp
          (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨hx, trivial⟩)
        fun α _ ↦ (rteRayDir_last_pos hn (ha.trans_le (mem_rteClosedPrism.mp hx).2.1) α).ne').mul
        (continuous_klibanovBasis d k).continuousOn
    let S₂ := ((Set.univ : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Set.Icc (-d) d) ×ˢ Set.Icc (-d) d
    have hproj₂ : ContinuousOn (fun q : (EuclideanSpace ℝ (Fin N) × ℝ) × ℝ ↦ (q.1.2, q.2)) S₂ :=
      by fun_prop
    have hcK₂ : ContinuousOn (fun q : (EuclideanSpace ℝ (Fin N) × ℝ) × ℝ ↦ K x q.1.2 q.2) S₂ :=
      hKx_cont.comp hproj₂ fun _ hq ↦ ⟨hq.1.2, hq.2⟩
    have hcKA₂ : ContinuousOn (fun q : (EuclideanSpace ℝ (Fin N) × ℝ) × ℝ ↦ KA q.1.2 q.2) S₂ :=
      hKAx_cont.comp hproj₂ fun _ hq ↦ ⟨hq.1.2, hq.2⟩
    have hcont_inner : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ ∫ β in (-d)..d, φ p.2 p.1 β)
        (Set.univ ×ˢ Set.Icc (-d) d) :=
      continuousOn_intervalIntegral hlt <|
        (hcKA₂.sub ((by fun_prop : Continuous _).continuousOn.mul hcK₂)).mul
          (by fun_prop : Continuous _).continuousOn
    have hcont_inner' : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ ∫ β in (-d)..d, φ' p.2 p.1 β)
        (Set.univ ×ˢ Set.Icc (-d) d) :=
      continuousOn_intervalIntegral hlt <| continuousOn_finsetSum _ fun r _ ↦
        ((continuousOn_jac_poly d r hcK₂ hcKA₂).mul
          (by fun_prop : Continuous _).continuousOn).smul
          (continuousOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) r))
    have hcont₁ : ContinuousOn (Function.uncurry ψ)
        ((Set.univ : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Set.uIcc (-d) d) := by
      rw [huIcc]
      exact (hray_inv_cont.comp continuousOn_snd
        (fun _ (hp : _ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Set.Icc (-d) d) ↦
          hp.2)).mul hcont_inner
    have hcont₃ : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ fderiv ℝ (fun w' ↦ ψ w' p.2) p.1)
        ((Set.univ : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Set.uIcc (-d) d) := by
      rw [huIcc]
      exact ((hray_inv_cont.comp continuousOn_snd
        (fun _ (hp : _ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Set.Icc (-d) d) ↦
          hp.2)).smul hcont_inner').congr fun p hp ↦ (hψ_deriv p.2 hp.2 p.1).fderiv
    have hOuter := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (𝕜 := ℝ) (μ := volume) (x₀ := v) Filter.univ_mem hcont₁
      (fun α hα w' _ ↦ (hψ_deriv α (huIcc ▸ hα) w').differentiableAt.differentiableWithinAt) hcont₃
    have hOuter' : HasFDerivAt (fun w ↦ -μs x * ∫ α in (-d)..d, ψ w α)
        ((-μs x) • ∫ α in (-d)..d, ψ' v α) v := by
      rw [intervalIntegral.integral_congr fun α hα ↦ (hψ_deriv α (huIcc ▸ hα) v).fderiv] at hOuter
      simpa [smul_eq_mul] using hOuter.const_mul (-μs x)
    simp_rw [hψ_eq]; refine hOuter'.congr_fderiv ?_
    have hscalar_int : ∀ (r : Fin N) (α : ℝ) (_ : α ∈ Set.Icc (-d) d), IntervalIntegrable
        (fun β ↦ (((KA α β - (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
            (klibanovBasis d r β - klibanovBasis d r α) - deriv (klibanovBasis d r) α * K x α β) *
          Real.exp ((∑ s : Fin N, v s * klibanovBasis d s β) -
            (∑ s : Fin N, v s * klibanovBasis d s α))) •
          EuclideanSpace.proj (𝕜 := ℝ) r) volume (-d) d := fun r α hα ↦
      ContinuousOn.intervalIntegrable_of_Icc hlt <|
        ((continuousOn_jac_poly d r
          (hKx_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hβ ↦ ⟨hα, hβ⟩)
          (hKAx_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hβ ↦ ⟨hα, hβ⟩)).mul
          (by fun_prop : Continuous _).continuousOn).smul
          (continuousOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) r))
    have hψ'_eq : ∀ α ∈ Set.uIcc (-d) d, ψ' v α = ∑ r : Fin N,
        ((Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) / rteRayDir n x α (Fin.last n)) *
          (∫ β in (-d)..d,
            ((KA α β - (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
                (klibanovBasis d r β - klibanovBasis d r α) -
              deriv (klibanovBasis d r) α * K x α β) *
              Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) *
          klibanovBasis d k α) • EuclideanSpace.proj (𝕜 := ℝ) r := fun α hα ↦ by
      dsimp [ψ', φ']
      rw [intervalIntegral.integral_finsetSum fun r _ ↦ hscalar_int r α (huIcc ▸ hα),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [intervalIntegral.integral_smul_const, smul_smul]; congr 1
      have hexp_split : ∀ β,
          (((KA α β - (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
              (klibanovBasis d r β - klibanovBasis d r α) -
            deriv (klibanovBasis d r) α * K x α β) *
            Real.exp ((∑ s : Fin N, v s * klibanovBasis d s β) -
              (∑ s : Fin N, v s * klibanovBasis d s α))) =
          Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) *
            (((KA α β - (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
                (klibanovBasis d r β - klibanovBasis d r α) -
              deriv (klibanovBasis d r) α * K x α β) *
              Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) := fun _ ↦ by
        rw [Real.exp_sub, Real.exp_neg]; ring
      simp_rw [hexp_split, intervalIntegral.integral_const_mul]; ring
    have houter_int : ∀ r : Fin N, IntervalIntegrable
        (fun α ↦
          ((Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) / rteRayDir n x α (Fin.last n)) *
            (∫ β in (-d)..d,
              ((KA α β - (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
                  (klibanovBasis d r β - klibanovBasis d r α) -
                deriv (klibanovBasis d r) α * K x α β) *
                Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) *
            klibanovBasis d k α) • EuclideanSpace.proj (𝕜 := ℝ) r) volume (-d) d := fun r ↦ by
      refine ContinuousOn.intervalIntegrable_of_Icc hlt ?_
      have hcInner : ContinuousOn (fun α : ℝ ↦ ∫ β in (-d)..d,
          ((KA α β - (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
              (klibanovBasis d r β - klibanovBasis d r α) -
            deriv (klibanovBasis d r) α * K x α β) *
            Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)) (Set.Icc (-d) d) :=
        continuousOn_intervalIntegral hlt <|
          (continuousOn_jac_poly d r hKx_cont hKAx_cont).mul
            (by fun_prop : Continuous _).continuousOn
      have hcRay : ContinuousOn (fun α : ℝ ↦ Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) /
          rteRayDir n x α (Fin.last n)) (Set.Icc (-d) d) :=
        (by fun_prop : Continuous _).continuousOn.div
          ((continuousOn_rteRayDir_coord hn ha (Fin.last n)).comp
            (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨hx, trivial⟩)
          fun α _ ↦ (rteRayDir_last_pos hn (ha.trans_le (mem_rteClosedPrism.mp hx).2.1) α).ne'
      exact ((hcRay.mul hcInner).mul (continuous_klibanovBasis d k).continuousOn).smul
        (continuousOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) r))
    rw [intervalIntegral.integral_congr hψ'_eq,
      intervalIntegral.integral_finsetSum fun r _ ↦ houter_int r, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_smul_const, smul_smul]; rfl
  rw [show (fun w ↦ rteNonlinearReaction n d μs K w x) =
      fun w ↦ ∑ k : Fin N, rteNonlinearReaction n d μs K w x k • EuclideanSpace.single k (1 : ℝ)
      from funext fun _ ↦ euclideanSpace_eq_sum_single _]
  refine (HasFDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin N))) ↦
    (hcoord k).smul_const (EuclideanSpace.single k (1 : ℝ))).congr_fderiv ?_
  rw [rteNonlinearReactionDeriv_def]; ext u i
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  simp_rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [reactionJacobianEntry]; ring

/-- Joint continuity of
$(v, \mathbf{x}) \mapsto \mathrm{rteNonlinearReactionDeriv}\,n\,d\,\mu_s\,K\,v\,\mathbf{x}$
on $\mathbb{R}^N \times \overline{\Omega}$ under the standing prism and phase-kernel regularity. -/
theorem continuousOn_rteNonlinearReactionDeriv {n : ℕ} {A a b d : ℝ} {N : ℕ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        rteNonlinearReactionDeriv n d μs K p.1 p.2)
      (Set.univ ×ˢ rteClosedPrism n A a b) := by
  obtain ⟨hK_cont, hKα_cont⟩ := continuousOn_kernel_and_derivWithin hA hab hd hK
  let S : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.univ ×ˢ rteClosedPrism n A a b
  have hlt : -d ≤ d := by linarith
  have hray : ContinuousOn
      (fun q : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
        rteRayDir n q.1.2 q.2 (Fin.last n)) (S ×ˢ Set.Icc (-d) d) :=
    (continuousOn_rteRayDir_coord hn ha (Fin.last n)).comp
      (by fun_prop : Continuous
        (fun q : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
          (q.1.2, q.2))).continuousOn fun _ hq ↦ ⟨hq.1.2, trivial⟩
  rw [funext fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1)) ↦
    rteNonlinearReactionDeriv_def n d μs K p.1 p.2]
  refine continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun r _ ↦ ?_
  let S₂ := (S ×ˢ Set.Icc (-d) d) ×ˢ Set.Icc (-d) d
  have hmap : ContinuousOn
      (fun z : ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ) × ℝ ↦
        (z.1.1.2, (z.1.2, z.2))) S₂ := by fun_prop
  have hmaps : Set.MapsTo
      (fun z : ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ) × ℝ ↦
        (z.1.1.2, (z.1.2, z.2))) S₂
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)) :=
    fun _ hz ↦ ⟨hz.1.1.2, hz.1.2, hz.2⟩
  have hinner : ContinuousOn
      (fun q : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1))) × ℝ ↦
        ∫ β in (-d)..d, ((derivWithin (fun α' ↦ K q.1.2 α' β) (Set.Icc (-d) d) q.2 -
            (∑ s : Fin N, q.1.1 s * deriv (klibanovBasis d s) q.2) * K q.1.2 q.2 β) *
            (klibanovBasis d r β - klibanovBasis d r q.2) -
          deriv (klibanovBasis d r) q.2 * K q.1.2 q.2 β) *
          Real.exp (∑ s : Fin N, q.1.1 s * klibanovBasis d s β)) (S ×ˢ Set.Icc (-d) d) :=
    continuousOn_intervalIntegral hlt <|
      (continuousOn_jac_poly d r (hK_cont.comp hmap hmaps) (hKα_cont.comp hmap hmaps)).mul
        (by fun_prop : Continuous _).continuousOn
  have houter : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∫ α in (-d)..d, (Real.exp (-(∑ s : Fin N, p.1 s * klibanovBasis d s α)) /
          rteRayDir n p.2 α (Fin.last n)) * (∫ β in (-d)..d,
            ((derivWithin (fun α' ↦ K p.2 α' β) (Set.Icc (-d) d) α -
                (∑ s : Fin N, p.1 s * deriv (klibanovBasis d s) α) * K p.2 α β) *
                (klibanovBasis d r β - klibanovBasis d r α) -
              deriv (klibanovBasis d r) α * K p.2 α β) *
              Real.exp (∑ s : Fin N, p.1 s * klibanovBasis d s β)) * klibanovBasis d k α) S :=
    continuousOn_intervalIntegral hlt <|
      (((by fun_prop : Continuous _).continuousOn.div hray fun q hq ↦
        (rteRayDir_last_pos hn (ha.trans_le (mem_rteClosedPrism.mp hq.1.2).2.1) q.2).ne').mul
        hinner).mul (by fun_prop : Continuous _).continuousOn
  exact (((hμ.comp (s := S) continuousOn_snd fun _ hp ↦ hp.2).neg).mul houter).smul
    (continuousOn_const (c := (EuclideanSpace.proj (𝕜 := ℝ) r).smulRight
      (EuclideanSpace.single k (1 : ℝ))))

private lemma exists_bound_klibanovBasis_and_deriv (d : ℝ) (N : ℕ) :
    ∃ BΨ ≥ 0, ∀ s : Fin N, ∀ α ∈ Set.Icc (-d) d,
      |klibanovBasis d s α| ≤ BΨ ∧ |deriv (klibanovBasis d s) α| ≤ BΨ := by
  have h1 : ∀ s : Fin N, ∃ c ≥ 0, ∀ α ∈ Set.Icc (-d) d,
      |klibanovBasis d s α| ≤ c ∧ |deriv (klibanovBasis d s) α| ≤ c := fun s ↦ by
    obtain ⟨c₁, hc₁⟩ := (isCompact_Icc (a := -d) (b := d)).exists_bound_of_continuousOn
      (continuous_klibanovBasis d s).continuousOn
    obtain ⟨c₂, hc₂⟩ := (isCompact_Icc (a := -d) (b := d)).exists_bound_of_continuousOn
      (continuous_deriv_klibanovBasis d s).continuousOn
    refine ⟨max 0 (max c₁ c₂), le_max_left _ _, fun α hα ↦ ⟨?_, ?_⟩⟩
    · exact (Real.norm_eq_abs _ ▸ hc₁ α hα).trans ((le_max_left c₁ c₂).trans (le_max_right 0 _))
    · exact (Real.norm_eq_abs _ ▸ hc₂ α hα).trans ((le_max_right c₁ c₂).trans (le_max_right 0 _))
  choose c hc_nonneg hc using h1
  refine ⟨∑ s : Fin N, c s, Finset.sum_nonneg fun s _ ↦ hc_nonneg s, fun s α hα ↦ ?_⟩
  have hle : c s ≤ ∑ j : Fin N, c j :=
    Finset.single_le_sum (fun j _ ↦ hc_nonneg j) (Finset.mem_univ s)
  exact ⟨(hc s α hα).1.trans hle, (hc s α hα).2.trans hle⟩

private lemma abs_modal_sum_le {N : ℕ} {f : Fin N → ℝ} {Bf : ℝ}
    (hf : ∀ s : Fin N, |f s| ≤ Bf) (u : EuclideanSpace ℝ (Fin N)) :
    |∑ s : Fin N, u s * f s| ≤ (N : ℝ) * Bf * ‖u‖ := by
  calc |∑ s : Fin N, u s * f s|
      ≤ ∑ s : Fin N, |u s * f s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, ‖u‖ * Bf := Finset.sum_le_sum fun s _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u s) (hf s)
          (abs_nonneg _) (norm_nonneg u)
    _ = (N : ℝ) * Bf * ‖u‖ := by simp; ring

private lemma abs_modal_diff_le {N : ℕ} {f : Fin N → ℝ} {Bf : ℝ}
    (hf : ∀ s : Fin N, |f s| ≤ Bf) (w₁ w₂ : EuclideanSpace ℝ (Fin N)) :
    |(∑ s : Fin N, w₁ s * f s) - (∑ s : Fin N, w₂ s * f s)| ≤ (N : ℝ) * Bf * ‖w₁ - w₂‖ := by
  have hsub : (∑ s : Fin N, w₁ s * f s) - (∑ s : Fin N, w₂ s * f s) =
      ∑ s : Fin N, (w₁ - w₂) s * f s := by simp [PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]; exact abs_modal_sum_le hf (w₁ - w₂)

private lemma abs_exp_sub_exp_le {R a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |Real.exp a - Real.exp b| ≤ Real.exp R * |a - b| := by
  have hderiv : ∀ x ∈ Set.Icc (-R) R, ‖deriv Real.exp x‖ ≤ Real.exp R := fun x hx ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2
  have hmv := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ Real.differentiableAt_exp) hderiv (abs_le.mp hb) (abs_le.mp ha)
  simpa only [Real.norm_eq_abs] using hmv

private lemma abs_mul_sub_mul_le (a₁ b₁ a₂ b₂ : ℝ) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by
  calc |a₁ * b₁ - a₂ * b₂|
      = |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| := by ring_nf
    _ ≤ |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ = |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by rw [abs_mul, abs_mul]

private lemma reaction_jac_poly_bound {BK BΨ R : ℝ} (hBK : 0 ≤ BK) (hBΨ : 0 ≤ BΨ)
    (hR : 0 ≤ R) {Kα Kαβ : ℝ} (hKα : |Kα| ≤ BK) (hKαβ : |Kαβ| ≤ BK)
    {Ψα Ψβ Ψ'r : ℝ} (hΨα : |Ψα| ≤ BΨ) (hΨβ : |Ψβ| ≤ BΨ) (hΨ'r : |Ψ'r| ≤ BΨ)
    {E'v : ℝ} (hE'v : |E'v| ≤ R) :
    |((Kαβ - E'v * Kα) * (Ψβ - Ψα) - Ψ'r * Kα)| ≤ (BK + R * BK) * (2 * BΨ) + BΨ * BK := by
  have h1 : |Kαβ - E'v * Kα| ≤ BK + R * BK := (abs_sub _ _).trans
    (add_le_add hKαβ (by rw [abs_mul]; exact mul_le_mul hE'v hKα (abs_nonneg _) hR))
  have h2 : |Ψβ - Ψα| ≤ 2 * BΨ := by linarith [abs_sub Ψβ Ψα]
  have h3 : |Ψ'r * Kα| ≤ BΨ * BK := by rw [abs_mul]; exact mul_le_mul hΨ'r hKα (abs_nonneg _) hBΨ
  refine (abs_sub _ _).trans (add_le_add ?_ h3)
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

private lemma reaction_jac_inner_bound {n : ℕ} {d : ℝ} {N : ℕ} (hd : 0 < d)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {BK BΨ M : ℝ} (hBK_nonneg : 0 ≤ BK) (hBΨ_nonneg : 0 ≤ BΨ) (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hBK : ∀ α ∈ Set.Icc (-d) d, ∀ β ∈ Set.Icc (-d) d,
      |K x α β| ≤ BK ∧ |derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α| ≤ BK)
    (hBΨ : ∀ s : Fin N, ∀ α ∈ Set.Icc (-d) d,
      |klibanovBasis d s α| ≤ BΨ ∧ |deriv (klibanovBasis d s) α| ≤ BΨ)
    {v : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ ≤ M) (r : Fin N) {α : ℝ} (hα : α ∈ Set.Icc (-d) d) :
    |∫ β in (-d)..d,
      ((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
          (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
          (klibanovBasis d r β - klibanovBasis d r α) -
        deriv (klibanovBasis d r) α * K x α β) *
        Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)| ≤
      (((BK + (N : ℝ) * BΨ * M * BK) * (2 * BΨ) + BΨ * BK) *
        Real.exp ((N : ℝ) * BΨ * M) * (2 * d)) := by
  let L : ℝ := (N : ℝ) * BΨ
  let R : ℝ := L * M
  have hL_nonneg : 0 ≤ L := by positivity
  have hR_nonneg : 0 ≤ R := by positivity
  have hlt : -d ≤ d := by linarith
  have hlen : |d - -d| = 2 * d := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  have hE'v : |∑ s : Fin N, v s * deriv (klibanovBasis d s) α| ≤ R :=
    (abs_modal_sum_le (fun s ↦ (hBΨ s α hα).2) v).trans (mul_le_mul_of_nonneg_left hv hL_nonneg)
  have hrew : ((BK + R * BK) * (2 * BΨ) + BΨ * BK) * Real.exp R * (2 * d) =
      (((BK + R * BK) * (2 * BΨ) + BΨ * BK) * Real.exp R) * |d - -d| := by rw [hlen]
  rw [← Real.norm_eq_abs, hrew]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (a := -d) (b := d)
    (C := ((BK + R * BK) * (2 * BΨ) + BΨ * BK) * Real.exp R) fun β hβ_mem ↦ ?_
  have hβ : β ∈ Set.Icc (-d) d := by
    have := Set.uIoc_subset_uIcc hβ_mem; rwa [Set.uIcc_of_le hlt] at this
  have hEvβ : |∑ s : Fin N, v s * klibanovBasis d s β| ≤ R :=
    (abs_modal_sum_le (fun s ↦ (hBΨ s β hβ).1) v).trans (mul_le_mul_of_nonneg_left hv hL_nonneg)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul
    (reaction_jac_poly_bound hBK_nonneg hBΨ_nonneg hR_nonneg (hBK α hα β hβ).1
      (hBK α hα β hβ).2 (hBΨ r α hα).1 (hBΨ r β hβ).1 (hBΨ r α hα).2 hE'v)
    (Real.exp_le_exp.mpr (abs_le.mp hEvβ).2) (Real.exp_pos _).le (by positivity)

private lemma reaction_entry_bound {n : ℕ} {d : ℝ} {N : ℕ} (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {BK BΨ Bμ Bν M : ℝ} (hBK_nonneg : 0 ≤ BK) (hBΨ_nonneg : 0 ≤ BΨ)
    (hBμ_nonneg : 0 ≤ Bμ) (hBν_nonneg : 0 ≤ Bν) (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hBK : ∀ α ∈ Set.Icc (-d) d, ∀ β ∈ Set.Icc (-d) d,
      |K x α β| ≤ BK ∧ |derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α| ≤ BK)
    (hBΨ : ∀ s : Fin N, ∀ α ∈ Set.Icc (-d) d,
      |klibanovBasis d s α| ≤ BΨ ∧ |deriv (klibanovBasis d s) α| ≤ BΨ)
    (hBμ : |μs x| ≤ Bμ)
    (hBν : ∀ α ∈ Set.Icc (-d) d, |(rteRayDir n x α (Fin.last n))⁻¹| ≤ Bν)
    {v : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ ≤ M) (k : Fin N) :
    |rteNonlinearReaction n d μs K v x k| ≤
      Bμ * (Real.exp ((N : ℝ) * BΨ * M) * Bν *
        ((BK + (N : ℝ) * BΨ * M * BK) * Real.exp ((N : ℝ) * BΨ * M) * (2 * d)) * BΨ *
          (2 * d)) := by
  let L : ℝ := (N : ℝ) * BΨ
  let R : ℝ := L * M
  let E_R : ℝ := Real.exp R
  have hL_nonneg : 0 ≤ L := by positivity
  have hR_nonneg : 0 ≤ R := by positivity
  have hER_pos : 0 < E_R := Real.exp_pos R
  have hlt : -d ≤ d := by linarith
  have hlen : |d - -d| = 2 * d := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [rteNonlinearReaction_apply, abs_mul, abs_neg]
  refine mul_le_mul hBμ ?_ (abs_nonneg _) hBμ_nonneg
  have hrew0 : E_R * Bν * ((BK + R * BK) * E_R * (2 * d)) * BΨ * (2 * d) =
      (E_R * Bν * ((BK + R * BK) * E_R * (2 * d)) * BΨ) * |d - -d| := by rw [hlen]
  rw [← Real.norm_eq_abs, hrew0]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (a := -d) (b := d)
    (C := E_R * Bν * ((BK + R * BK) * E_R * (2 * d)) * BΨ) fun α hα_mem ↦ ?_
  have hα : α ∈ Set.Icc (-d) d := by
    have := Set.uIoc_subset_uIcc hα_mem; rwa [Set.uIcc_of_le hlt] at this
  have hEv : |∑ s : Fin N, v s * klibanovBasis d s α| ≤ R :=
    (abs_modal_sum_le (fun s ↦ (hBΨ s α hα).1) v).trans (mul_le_mul_of_nonneg_left hv hL_nonneg)
  have hE'v : |∑ s : Fin N, v s * deriv (klibanovBasis d s) α| ≤ R :=
    (abs_modal_sum_le (fun s ↦ (hBΨ s α hα).2) v).trans (mul_le_mul_of_nonneg_left hv hL_nonneg)
  have hdiv_le : |Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) /
      rteRayDir n x α (Fin.last n)| ≤ E_R * Bν := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hEv).1]))
      (hBν α hα) (abs_nonneg _) hER_pos.le
  have hinner_le : |∫ β in (-d)..d,
      (derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
        (∑ s : Fin N, v s * deriv (klibanovBasis d s) α) * K x α β) *
        Real.exp (∑ s : Fin N, v s * klibanovBasis d s β)| ≤ (BK + R * BK) * E_R * (2 * d) := by
    have hrew : (BK + R * BK) * E_R * (2 * d) = ((BK + R * BK) * E_R) * |d - -d| := by rw [hlen]
    rw [← Real.norm_eq_abs, hrew]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (a := -d) (b := d)
      (C := (BK + R * BK) * E_R) fun β hβ_mem ↦ ?_
    have hβ : β ∈ Set.Icc (-d) d := by
      have := Set.uIoc_subset_uIcc hβ_mem; rwa [Set.uIcc_of_le hlt] at this
    have hEvβ : |∑ s : Fin N, v s * klibanovBasis d s β| ≤ R :=
      (abs_modal_sum_le (fun s ↦ (hBΨ s β hβ).1) v).trans (mul_le_mul_of_nonneg_left hv hL_nonneg)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul
      ((abs_sub _ _).trans (add_le_add (hBK α hα β hβ).2
        (by rw [abs_mul]; exact mul_le_mul hE'v (hBK α hα β hβ).1 (abs_nonneg _) hR_nonneg)))
      (Real.exp_le_exp.mpr (abs_le.mp hEvβ).2) (Real.exp_pos _).le (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hdiv_le hinner_le (abs_nonneg _) (by positivity))
    (hBΨ k α hα).1 (abs_nonneg _) (by positivity)

private lemma reaction_jac_entry_bound {n : ℕ} {d : ℝ} {N : ℕ} (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {BK BΨ Bμ Bν M : ℝ} (hBK_nonneg : 0 ≤ BK) (hBΨ_nonneg : 0 ≤ BΨ)
    (hBμ_nonneg : 0 ≤ Bμ) (hBν_nonneg : 0 ≤ Bν) (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hBK : ∀ α ∈ Set.Icc (-d) d, ∀ β ∈ Set.Icc (-d) d,
      |K x α β| ≤ BK ∧ |derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α| ≤ BK)
    (hBΨ : ∀ s : Fin N, ∀ α ∈ Set.Icc (-d) d,
      |klibanovBasis d s α| ≤ BΨ ∧ |deriv (klibanovBasis d s) α| ≤ BΨ)
    (hBμ : |μs x| ≤ Bμ)
    (hBν : ∀ α ∈ Set.Icc (-d) d, |(rteRayDir n x α (Fin.last n))⁻¹| ≤ Bν)
    {v : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ ≤ M) (k r : Fin N) :
    |reactionJacobianEntry n d μs K v x k r| ≤
      Bμ * (Real.exp ((N : ℝ) * BΨ * M) * Bν *
        (((BK + (N : ℝ) * BΨ * M * BK) * (2 * BΨ) + BΨ * BK) *
          Real.exp ((N : ℝ) * BΨ * M) * (2 * d)) * BΨ * (2 * d)) := by
  let L : ℝ := (N : ℝ) * BΨ
  let R : ℝ := L * M
  let E_R : ℝ := Real.exp R
  let C_Jin : ℝ := ((BK + R * BK) * (2 * BΨ) + BΨ * BK) * E_R * (2 * d)
  have hL_nonneg : 0 ≤ L := by positivity
  have hER_pos : 0 < E_R := Real.exp_pos R
  have hlt : -d ≤ d := by linarith
  have hlen : |d - -d| = 2 * d := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  dsimp [reactionJacobianEntry]; rw [abs_mul, abs_neg]
  refine mul_le_mul hBμ ?_ (abs_nonneg _) hBμ_nonneg
  have hrew0 : E_R * Bν * C_Jin * BΨ * (2 * d) = (E_R * Bν * C_Jin * BΨ) * |d - -d| := by rw [hlen]
  rw [← Real.norm_eq_abs, hrew0]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (a := -d) (b := d)
    (C := E_R * Bν * C_Jin * BΨ) fun α hα_mem ↦ ?_
  have hα : α ∈ Set.Icc (-d) d := by
    have := Set.uIoc_subset_uIcc hα_mem; rwa [Set.uIcc_of_le hlt] at this
  have hEv : |∑ s : Fin N, v s * klibanovBasis d s α| ≤ R :=
    (abs_modal_sum_le (fun s ↦ (hBΨ s α hα).1) v).trans (mul_le_mul_of_nonneg_left hv hL_nonneg)
  have hdiv_le : |Real.exp (-(∑ s : Fin N, v s * klibanovBasis d s α)) /
      rteRayDir n x α (Fin.last n)| ≤ E_R * Bν := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hEv).1]))
      (hBν α hα) (abs_nonneg _) hER_pos.le
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hdiv_le
    (reaction_jac_inner_bound hd hBK_nonneg hBΨ_nonneg hM hBK hBΨ hv r hα)
    (abs_nonneg _) (by positivity)) (hBΨ k α hα).1 (abs_nonneg _) (by positivity)

private lemma reaction_jac_entry_lip {n : ℕ} {A a b d : ℝ} {N : ℕ}
    (hn : 1 ≤ n) (ha : 0 < a) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    {BK BΨ Bμ Bν M : ℝ} (hBK_nonneg : 0 ≤ BK) (hBΨ_nonneg : 0 ≤ BΨ)
    (hBμ_nonneg : 0 ≤ Bμ) (hBν_nonneg : 0 ≤ Bν) (hM : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ rteClosedPrism n A a b)
    (hK_c : ContinuousOn (fun q : ℝ × ℝ ↦ K x q.1 q.2) (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    (hKα_c : ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun α' ↦ K x α' q.2) (Set.Icc (-d) d) q.1)
      (Set.Icc (-d) d ×ˢ Set.Icc (-d) d))
    (hBK : ∀ α ∈ Set.Icc (-d) d, ∀ β ∈ Set.Icc (-d) d,
      |K x α β| ≤ BK ∧ |derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α| ≤ BK)
    (hBΨ : ∀ s : Fin N, ∀ α ∈ Set.Icc (-d) d,
      |klibanovBasis d s α| ≤ BΨ ∧ |deriv (klibanovBasis d s) α| ≤ BΨ)
    (hBμ : |μs x| ≤ Bμ)
    (hBν : ∀ α ∈ Set.Icc (-d) d, |(rteRayDir n x α (Fin.last n))⁻¹| ≤ Bν)
    {w₁ w₂ : EuclideanSpace ℝ (Fin N)} (hw₁ : ‖w₁‖ ≤ M) (hw₂ : ‖w₂‖ ≤ M) (k r : Fin N) :
    |reactionJacobianEntry n d μs K w₁ x k r - reactionJacobianEntry n d μs K w₂ x k r| ≤
      (Bμ * ((Real.exp ((N : ℝ) * BΨ * M) * ((N : ℝ) * BΨ) * Bν *
          (((BK + (N : ℝ) * BΨ * M * BK) * (2 * BΨ) + BΨ * BK) *
            Real.exp ((N : ℝ) * BΨ * M) * (2 * d)) +
        Real.exp ((N : ℝ) * BΨ * M) * Bν *
          ((((N : ℝ) * BΨ) * BK * (2 * BΨ) * Real.exp ((N : ℝ) * BΨ * M) +
            ((BK + (N : ℝ) * BΨ * M * BK) * (2 * BΨ) + BΨ * BK) *
              (Real.exp ((N : ℝ) * BΨ * M) * ((N : ℝ) * BΨ))) * (2 * d))) * BΨ * (2 * d))) *
        ‖w₁ - w₂‖ := by
  let L : ℝ := (N : ℝ) * BΨ
  let R : ℝ := L * M
  let E_R : ℝ := Real.exp R
  let C_Jin : ℝ := ((BK + R * BK) * (2 * BΨ) + BΨ * BK) * E_R * (2 * d)
  let C_Jlip_in : ℝ :=
    (L * BK * (2 * BΨ) * E_R + ((BK + R * BK) * (2 * BΨ) + BΨ * BK) * (E_R * L)) * (2 * d)
  have hL_nonneg : 0 ≤ L := by positivity
  have hR_nonneg : 0 ≤ R := by positivity
  have hER_pos : 0 < E_R := Real.exp_pos R
  have hlt : -d ≤ d := by linarith
  have hlen : |d - -d| = 2 * d := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  let J_in : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun w α ↦
    ∫ β in (-d)..d,
      ((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
          (∑ s : Fin N, w s * deriv (klibanovBasis d s) α) * K x α β) *
          (klibanovBasis d r β - klibanovBasis d r α) -
        deriv (klibanovBasis d r) α * K x α β) *
        Real.exp (∑ s : Fin N, w s * klibanovBasis d s β)
  have houter_int : ∀ w : EuclideanSpace ℝ (Fin N), IntervalIntegrable
      (fun α ↦ (Real.exp (-(∑ s : Fin N, w s * klibanovBasis d s α)) /
        rteRayDir n x α (Fin.last n)) * J_in w α * klibanovBasis d k α) volume (-d) d := fun w ↦ by
    refine ContinuousOn.intervalIntegrable_of_Icc hlt ?_
    have hcIn : ContinuousOn (J_in w) (Set.Icc (-d) d) := continuousOn_intervalIntegral hlt <|
      (continuousOn_jac_poly d r hK_c hKα_c).mul (by fun_prop : Continuous _).continuousOn
    have hcDiv : ContinuousOn (fun α : ℝ ↦ Real.exp (-(∑ s : Fin N, w s * klibanovBasis d s α)) /
        rteRayDir n x α (Fin.last n)) (Set.Icc (-d) d) :=
      (by fun_prop : Continuous _).continuousOn.div
        ((continuousOn_rteRayDir_coord hn ha (Fin.last n)).comp
          (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨hx, trivial⟩)
        fun α _ ↦ (rteRayDir_last_pos hn (ha.trans_le (mem_rteClosedPrism.mp hx).2.1) α).ne'
    exact (hcDiv.mul hcIn).mul (continuous_klibanovBasis d k).continuousOn
  dsimp [reactionJacobianEntry]
  rw [← mul_sub, abs_mul, abs_neg, ← intervalIntegral.integral_sub (houter_int w₁) (houter_int w₂),
    mul_assoc]
  refine mul_le_mul hBμ ?_ (abs_nonneg _) hBμ_nonneg
  have hrew : ((E_R * L * Bν * C_Jin + E_R * Bν * C_Jlip_in) * BΨ * (2 * d)) * ‖w₁ - w₂‖ =
      ((E_R * L * Bν * C_Jin + E_R * Bν * C_Jlip_in) * BΨ * ‖w₁ - w₂‖) * |d - -d| := by
    rw [hlen]; ring
  rw [← Real.norm_eq_abs, hrew]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (a := -d) (b := d)
    (C := (E_R * L * Bν * C_Jin + E_R * Bν * C_Jlip_in) * BΨ * ‖w₁ - w₂‖) fun α hα_mem ↦ ?_
  have hα : α ∈ Set.Icc (-d) d := by
    have := Set.uIoc_subset_uIcc hα_mem; rwa [Set.uIcc_of_le hlt] at this
  have hEw₁ : |-(∑ s : Fin N, w₁ s * klibanovBasis d s α)| ≤ R := by
    rw [abs_neg]
    exact (abs_modal_sum_le (fun s ↦ (hBΨ s α hα).1) w₁).trans
      (mul_le_mul_of_nonneg_left hw₁ hL_nonneg)
  have hEw₂ : |-(∑ s : Fin N, w₂ s * klibanovBasis d s α)| ≤ R := by
    rw [abs_neg]
    exact (abs_modal_sum_le (fun s ↦ (hBΨ s α hα).1) w₂).trans
      (mul_le_mul_of_nonneg_left hw₂ hL_nonneg)
  have hEdiffα : |-(∑ s : Fin N, w₁ s * klibanovBasis d s α) -
      -(∑ s : Fin N, w₂ s * klibanovBasis d s α)| ≤ L * ‖w₁ - w₂‖ := by
    rw [neg_sub_neg, abs_sub_comm]; exact abs_modal_diff_le (fun s ↦ (hBΨ s α hα).1) w₁ w₂
  have hdiv_diff : |Real.exp (-(∑ s : Fin N, w₁ s * klibanovBasis d s α)) /
        rteRayDir n x α (Fin.last n) -
      Real.exp (-(∑ s : Fin N, w₂ s * klibanovBasis d s α)) /
        rteRayDir n x α (Fin.last n)| ≤ (E_R * L * Bν) * ‖w₁ - w₂‖ := by
    rw [← sub_div, div_eq_mul_inv, abs_mul]
    exact (mul_le_mul ((abs_exp_sub_exp_le hEw₁ hEw₂).trans
      (mul_le_mul_of_nonneg_left hEdiffα hER_pos.le)) (hBν α hα)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hdiv_w₂ : |Real.exp (-(∑ s : Fin N, w₂ s * klibanovBasis d s α)) /
      rteRayDir n x α (Fin.last n)| ≤ E_R * Bν := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp hEw₂).2) (hBν α hα) (abs_nonneg _) hER_pos.le
  have hJin_w₁ : |J_in w₁ α| ≤ C_Jin :=
    reaction_jac_inner_bound hd hBK_nonneg hBΨ_nonneg hM hBK hBΨ hw₁ r hα
  have hJin_diff : |J_in w₁ α - J_in w₂ α| ≤ C_Jlip_in * ‖w₁ - w₂‖ := by
    have hin_int : ∀ w : EuclideanSpace ℝ (Fin N), IntervalIntegrable
        (fun β ↦ ((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
            (∑ s : Fin N, w s * deriv (klibanovBasis d s) α) * K x α β) *
            (klibanovBasis d r β - klibanovBasis d r α) -
          deriv (klibanovBasis d r) α * K x α β) *
          Real.exp (∑ s : Fin N, w s * klibanovBasis d s β)) volume (-d) d := fun w ↦
      ContinuousOn.intervalIntegrable_of_Icc hlt <|
        (continuousOn_jac_poly d r
          (hK_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hβ ↦ ⟨hα, hβ⟩)
          (hKα_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hβ ↦ ⟨hα, hβ⟩)).mul
          (by fun_prop : Continuous _).continuousOn
    dsimp [J_in]
    have hrew2 : C_Jlip_in * ‖w₁ - w₂‖ =
        ((L * BK * (2 * BΨ) * E_R + ((BK + R * BK) * (2 * BΨ) + BΨ * BK) * (E_R * L)) *
          ‖w₁ - w₂‖) * |d - -d| := by dsimp [C_Jlip_in]; rw [hlen]; ring
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_sub (hin_int w₁) (hin_int w₂), hrew2]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (a := -d) (b := d)
      (C := (L * BK * (2 * BΨ) * E_R + ((BK + R * BK) * (2 * BΨ) + BΨ * BK) * (E_R * L)) *
        ‖w₁ - w₂‖) fun β hβ_mem ↦ ?_
    have hβ : β ∈ Set.Icc (-d) d := by
      have := Set.uIoc_subset_uIcc hβ_mem; rwa [Set.uIcc_of_le hlt] at this
    rw [Real.norm_eq_abs]; refine (abs_mul_sub_mul_le _ _ _ _).trans ?_
    have hE'diff := abs_modal_diff_le (fun s ↦ (hBΨ s α hα).2) w₁ w₂
    have hp_diff : |((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
          (∑ s : Fin N, w₁ s * deriv (klibanovBasis d s) α) * K x α β) *
          (klibanovBasis d r β - klibanovBasis d r α) -
        deriv (klibanovBasis d r) α * K x α β) -
        ((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
          (∑ s : Fin N, w₂ s * deriv (klibanovBasis d s) α) * K x α β) *
          (klibanovBasis d r β - klibanovBasis d r α) -
        deriv (klibanovBasis d r) α * K x α β)| ≤ (L * BK * (2 * BΨ)) * ‖w₁ - w₂‖ := by
      have halg : ((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
            (∑ s : Fin N, w₁ s * deriv (klibanovBasis d s) α) * K x α β) *
            (klibanovBasis d r β - klibanovBasis d r α) -
          deriv (klibanovBasis d r) α * K x α β) -
          ((derivWithin (fun α' ↦ K x α' β) (Set.Icc (-d) d) α -
            (∑ s : Fin N, w₂ s * deriv (klibanovBasis d s) α) * K x α β) *
            (klibanovBasis d r β - klibanovBasis d r α) -
          deriv (klibanovBasis d r) α * K x α β) =
          -((∑ s : Fin N, w₁ s * deriv (klibanovBasis d s) α) -
            (∑ s : Fin N, w₂ s * deriv (klibanovBasis d s) α)) *
            K x α β * (klibanovBasis d r β - klibanovBasis d r α) := by ring
      rw [halg, abs_mul, abs_mul, abs_neg]
      have h2 : |klibanovBasis d r β - klibanovBasis d r α| ≤ 2 * BΨ := by
        linarith [abs_sub (klibanovBasis d r β) (klibanovBasis d r α),
          (hBΨ r β hβ).1, (hBΨ r α hα).1]
      exact (mul_le_mul (mul_le_mul hE'diff (hBK α hα β hβ).1 (abs_nonneg _)
        (by positivity)) h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hEw₁β : |∑ s : Fin N, w₁ s * klibanovBasis d s β| ≤ R :=
      (abs_modal_sum_le (fun s ↦ (hBΨ s β hβ).1) w₁).trans (mul_le_mul_of_nonneg_left hw₁ hL_nonneg)
    have hEw₂β : |∑ s : Fin N, w₂ s * klibanovBasis d s β| ≤ R :=
      (abs_modal_sum_le (fun s ↦ (hBΨ s β hβ).1) w₂).trans (mul_le_mul_of_nonneg_left hw₂ hL_nonneg)
    have hexp_w₁ : |Real.exp (∑ s : Fin N, w₁ s * klibanovBasis d s β)| ≤ E_R := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (abs_le.mp hEw₁β).2
    have hexp_diff : |Real.exp (∑ s : Fin N, w₁ s * klibanovBasis d s β) -
        Real.exp (∑ s : Fin N, w₂ s * klibanovBasis d s β)| ≤ (E_R * L) * ‖w₁ - w₂‖ :=
      ((abs_exp_sub_exp_le hEw₁β hEw₂β).trans (mul_le_mul_of_nonneg_left
        (abs_modal_diff_le (fun s ↦ (hBΨ s β hβ).1) w₁ w₂) hER_pos.le)).trans_eq (by ring)
    have hE'w₂ : |∑ s : Fin N, w₂ s * deriv (klibanovBasis d s) α| ≤ R :=
      (abs_modal_sum_le (fun s ↦ (hBΨ s α hα).2) w₂).trans (mul_le_mul_of_nonneg_left hw₂ hL_nonneg)
    have hp_w₂ := reaction_jac_poly_bound hBK_nonneg hBΨ_nonneg hR_nonneg
      (hBK α hα β hβ).1 (hBK α hα β hβ).2 (hBΨ r α hα).1 (hBΨ r β hβ).1 (hBΨ r α hα).2 hE'w₂
    exact (add_le_add (mul_le_mul hp_diff hexp_w₁ (abs_nonneg _) (by positivity))
      (mul_le_mul hp_w₂ hexp_diff (abs_nonneg _) (by positivity))).trans_eq (by ring)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  refine (mul_le_mul (abs_mul_sub_mul_le _ _ _ _) (hBΨ k α hα).1 (abs_nonneg _)
    (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul hdiv_diff hJin_w₁ (abs_nonneg _) (by positivity))
    (mul_le_mul hdiv_w₂ hJin_diff (abs_nonneg _) (by positivity))) hBΨ_nonneg).trans_eq (by ring)

/-- Uniform quantitative bounds on bounded modal balls $\|v\| \le M$: there exists $C_F > 0$
independent of $\mathbf{x}, v, v_1, v_2$ bounding $\|F(v, \mathbf{x})\|$,
$\|F_1(v, \mathbf{x})\|$, the Jacobian Lipschitz seminorm
$\|F_1(v_1, \mathbf{x}) - F_1(v_2, \mathbf{x})\|$, and the quadratic Taylor remainder
$\|F_2(v_1, v_2, \mathbf{x})\|$ across $\overline{\Omega}$. -/
theorem exists_rteNonlinearReaction_taylor_bounds {n : ℕ} {A a b d : ℝ} {N : ℕ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Set.Icc (-d) d ×ˢ Set.Icc (-d) d)))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ CF > 0, ∀ x ∈ rteClosedPrism n A a b,
      (∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ ≤ M →
        ‖rteNonlinearReaction n d μs K v x‖ ≤ CF ∧
          ‖rteNonlinearReactionDeriv n d μs K v x‖ ≤ CF) ∧
      (∀ v₁ v₂ : EuclideanSpace ℝ (Fin N), ‖v₁‖ ≤ M → ‖v₂‖ ≤ M →
        ‖rteNonlinearReactionDeriv n d μs K v₁ x -
            rteNonlinearReactionDeriv n d μs K v₂ x‖ ≤ CF * ‖v₁ - v₂‖ ∧
          ‖rteNonlinearReactionRem n d μs K v₁ v₂ x‖ ≤ CF * ‖v₂ - v₁‖ ^ 2) := by
  obtain ⟨hK_cont, hKα_cont⟩ := continuousOn_kernel_and_derivWithin hA hab hd hK
  obtain ⟨BK, hBK_nonneg, hBK⟩ := exists_bound_kernel_and_derivWithin hA hab hd hK
  obtain ⟨BΨ, hBΨ_nonneg, hBΨ⟩ := exists_bound_klibanovBasis_and_deriv d N
  obtain ⟨Bμ₀, hBμ₀⟩ := (isCompact_rteClosedPrism n A a b).exists_bound_of_continuousOn hμ
  let Bμ : ℝ := max 0 Bμ₀
  have hBμ : ∀ x ∈ rteClosedPrism n A a b, |μs x| ≤ Bμ := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hBμ₀ x hx).trans (le_max_right 0 _)
  obtain ⟨Bν₀, hBν₀⟩ := ((isCompact_rteClosedPrism n A a b).prod
    (isCompact_Icc (a := -d) (b := d))).exists_bound_of_continuousOn
    (((continuousOn_rteRayDir_coord hn ha (Fin.last n)).mono
      (Set.prod_mono_right (Set.subset_univ _))).inv₀ fun q hq ↦
      (rteRayDir_last_pos hn (ha.trans_le (mem_rteClosedPrism.mp hq.1).2.1) q.2).ne')
  let Bν : ℝ := max 0 Bν₀
  have hBν : ∀ x ∈ rteClosedPrism n A a b, ∀ α ∈ Set.Icc (-d) d,
      |(rteRayDir n x α (Fin.last n))⁻¹| ≤ Bν := fun x hx α hα ↦
    (Real.norm_eq_abs _ ▸ hBν₀ (x, α) ⟨hx, hα⟩).trans (le_max_right 0 _)
  let L : ℝ := (N : ℝ) * BΨ
  let R : ℝ := L * M
  let E_R : ℝ := Real.exp R
  let C_in0 : ℝ := (BK + R * BK) * E_R * (2 * d)
  let C_F0 : ℝ := (N : ℝ) * (Bμ * (E_R * Bν * C_in0 * BΨ * (2 * d)))
  let C_Jin : ℝ := ((BK + R * BK) * (2 * BΨ) + BΨ * BK) * E_R * (2 * d)
  let C_J0 : ℝ := (N : ℝ) * ((N : ℝ) * (Bμ * (E_R * Bν * C_Jin * BΨ * (2 * d))))
  let C_Jlip_in : ℝ :=
    (L * BK * (2 * BΨ) * E_R + ((BK + R * BK) * (2 * BΨ) + BΨ * BK) * (E_R * L)) * (2 * d)
  let C_Jlip : ℝ := (N : ℝ) * ((N : ℝ) *
    (Bμ * ((E_R * L * Bν * C_Jin + E_R * Bν * C_Jlip_in) * BΨ * (2 * d))))
  let CF : ℝ := max 1 (max C_F0 (max C_J0 C_Jlip))
  have hCF_pos : 0 < CF := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨CF, hCF_pos, fun x hx ↦ ⟨fun v hv ↦ ⟨?_, ?_⟩, fun v₁ v₂ hv₁ hv₂ ↦ ?_⟩⟩
  · rw [euclideanSpace_eq_sum_single (rteNonlinearReaction n d μs K v x)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ Bμ * (E_R * Bν * C_in0 * BΨ * (2 * d))) fun k _ ↦ ?_).trans ?_)
    · rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      exact reaction_entry_bound hd hBK_nonneg hBΨ_nonneg (le_max_left 0 _) (le_max_left 0 _) hM
        (hBK x hx) hBΨ (hBμ x hx) (hBν x hx) hv k
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        C_in0, E_R, R, L]
      exact (le_max_left C_F0 _).trans (le_max_right 1 _)
  · rw [rteNonlinearReactionDeriv_def]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ ∑ _ : Fin N, Bμ * (E_R * Bν * C_Jin * BΨ * (2 * d))) fun k _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)).trans ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (norm_basisCLM_le_one k r)).trans
        (reaction_jac_entry_bound hd hBK_nonneg hBΨ_nonneg (le_max_left 0 _) (le_max_left 0 _) hM
          (hBK x hx) hBΨ (hBμ x hx) (hBν x hx) hv k r)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        C_Jin, E_R, R, L]
      exact (le_max_left C_J0 _).trans ((le_max_right C_F0 _).trans (le_max_right 1 _))
  · have hKx := hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hq ↦ ⟨hx, hq⟩
    have hKAx := hKα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hq ↦ ⟨hx, hq⟩
    have hlip_ball : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin N), ‖w₁‖ ≤ M → ‖w₂‖ ≤ M →
        ‖rteNonlinearReactionDeriv n d μs K w₁ x -
            rteNonlinearReactionDeriv n d μs K w₂ x‖ ≤ CF * ‖w₁ - w₂‖ := fun w₁ w₂ hw₁ hw₂ ↦ by
      rw [rteNonlinearReactionDeriv_def, rteNonlinearReactionDeriv_def, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ∑ _ : Fin N,
        (Bμ * ((E_R * L * Bν * C_Jin + E_R * Bν * C_Jlip_in) * BΨ * (2 * d))) * ‖w₁ - w₂‖)
        fun k _ ↦ ?_).trans ?_)
      · rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (norm_basisCLM_le_one k r)).trans
          (reaction_jac_entry_lip hn ha hd hBK_nonneg hBΨ_nonneg (le_max_left 0 _)
            (le_max_left 0 _) hM hx hKx hKAx (hBK x hx) hBΨ (hBμ x hx) (hBν x hx) hw₁ hw₂ k r)
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact (le_of_eq (by dsimp [C_Jlip, C_Jin, C_Jlip_in, E_R, R, L]; ring)).trans
          (mul_le_mul_of_nonneg_right ((le_max_right C_J0 _).trans
            ((le_max_right C_F0 _).trans (le_max_right 1 _))) (norm_nonneg _))
    refine ⟨hlip_ball v₁ v₂ hv₁ hv₂, ?_⟩
    have hseg_ball : ∀ w ∈ segment ℝ v₁ v₂, ‖w‖ ≤ M := fun w hw ↦ by
      simpa using (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) M).segment_subset
        (by simpa using hv₁) (by simpa using hv₂) hw
    have hseg_dist : ∀ w ∈ segment ℝ v₁ v₂, ‖w - v₁‖ ≤ ‖v₂ - v₁‖ := fun w hw ↦ by
      rw [segment_eq_image] at hw; rcases hw with ⟨t, ht, rfl⟩
      rw [show (1 - t) • v₁ + t • v₂ - v₁ = t • (v₂ - v₁) by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hrem := (convex_segment v₁ v₂).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun w ↦ rteNonlinearReaction n d μs K w x)
      (f' := fun w ↦ rteNonlinearReactionDeriv n d μs K w x)
      (φ := rteNonlinearReactionDeriv n d μs K v₁ x) (C := CF * ‖v₂ - v₁‖)
      (fun w _ ↦
        (hasFDerivAt_rteNonlinearReaction hn hA ha hab hd μs hK w hx).hasFDerivWithinAt)
      (fun w hw ↦ (hlip_ball w v₁ (hseg_ball w hw) hv₁).trans
        (mul_le_mul_of_nonneg_left (hseg_dist w hw) hCF_pos.le))
      (left_mem_segment ℝ v₁ v₂) (right_mem_segment ℝ v₁ v₂)
    simpa only [rteNonlinearReactionRem_def, mul_assoc, sq] using hrem

end Papers.arxiv_2206_11675
