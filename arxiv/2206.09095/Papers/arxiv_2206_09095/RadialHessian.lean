module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limei Dai, Jiguang Bao, Bo Wang, "Necessary
   and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of
   fully nonlinear elliptic equations", arXiv:2206.09095, https://arxiv.org/abs/2206.09095.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09095.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Radial Hessian Eigenvalues and Exterior PDE–ODE Equivalence

Computes the Fréchet derivative, Hessian operator, and Hessian eigenvalues `\eqref{eigen}` of a
radially symmetric function `u(x) = v(|x|)` away from the origin, and proves the two-way
equivalence between radial solutions `u ∈ Φ` of the exterior Dirichlet problem
`\eqref{ns1}`–`\eqref{ns2}` and solutions `W(r) = u'(r)/r` of the first-order initial-value
problem `\eqref{W}`–`\eqref{Wboun}` on `[1, ∞)` (Lemma 2.4).

## Main declarations

- `Papers.arxiv_2206_09095.contDiffAt_radial`: regularity transfer `ContDiffAt ℝ k v ‖x‖` to
  `ContDiffAt ℝ k (fun y ↦ v ‖y‖) x` away from the origin.
- `Papers.arxiv_2206_09095.fderiv_radial_apply`: first Fréchet derivative of `y ↦ v ‖y‖`.
- `Papers.arxiv_2206_09095.hessianOperator_radial_apply`: explicit rank-one plus scalar
  decomposition of `TauCeti.hessianOperator (fun y ↦ v ‖y‖) x`.
- `Papers.arxiv_2206_09095.hessianEigenvalues_radial_perm`: `hessianEigenvalues (fun y ↦ v ‖y‖) x`
  is a permutation of `(v''(‖x‖), v'(‖x‖)/‖x‖, …, v'(‖x‖)/‖x‖)` (`\eqref{eigen}`).
- `Papers.arxiv_2206_09095.exteriorRadialSolution_of_ode`: constructs an exterior radial solution
  `u(x) = b + ∫₁^{‖x‖} s W(s) ds` from a solution `W` of `\eqref{W}`–`\eqref{Wboun}`.
- `Papers.arxiv_2206_09095.ode_of_exteriorRadialSolution`: extracts the radial slope profile
  `W(r) = u'(r)/r` solving `\eqref{W}`–`\eqref{Wboun}` from any `u ∈ Φ` solving
  `\eqref{ns1}`–`\eqref{ns2}`.

## Source correspondence

- `main.tex`: Lemma 2.4, equations
  `\eqref{eigen}`, `\eqref{f-ode}`, `\eqref{Wscope}`, `\eqref{W}`, and `\eqref{Wboun}`
  (lines 124–133, 221–240).
-/

public section

namespace Papers.arxiv_2206_09095

open Filter InnerProductSpace MeasureTheory Topology
open scoped RealInnerProductSpace ContDiff

/-- A radial function `y ↦ v ‖y‖` inherits `C^k` regularity at `x ≠ 0` from `v` at `‖x‖`. -/
theorem contDiffAt_radial {n : ℕ} {v : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {k : WithTop ℕ∞} (hv : ContDiffAt ℝ k v ‖x‖) :
    ContDiffAt ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ v ‖y‖) x :=
  hv.comp x (contDiffAt_norm ℝ hx)

private theorem hasFDerivAt_radial {n : ℕ} {v : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hv : DifferentiableAt ℝ v ‖x‖) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ v ‖y‖)
      ((deriv v ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
  have h := hv.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
  rwa [div_eq_mul_inv, mul_smul]

/-- The directional derivative of `y ↦ v ‖y‖` at `x ≠ 0` is `v'(‖x‖) ⟪x, w⟫ / ‖x‖`. -/
theorem fderiv_radial_apply {n : ℕ} {v : ℝ → ℝ} {x w : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hv : DifferentiableAt ℝ v ‖x‖) :
    fderiv ℝ (fun y ↦ v ‖y‖) x w = deriv v ‖x‖ * (⟪x, w⟫_ℝ / ‖x‖) := by
  rw [(hasFDerivAt_radial hx hv).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- The Hessian operator of a radial function `y ↦ v ‖y‖` at `x ≠ 0` acts on `w` by
`(v'(‖x‖)/‖x‖) • w + (v''(‖x‖) - v'(‖x‖)/‖x‖) * (⟪x, w⟫ / ‖x‖²) • x`. -/
theorem hessianOperator_radial_apply {n : ℕ} {v : ℝ → ℝ} {x w : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hv : ContDiffAt ℝ 2 v ‖x‖) :
    TauCeti.hessianOperator (fun y ↦ v ‖y‖) x w =
      (deriv v ‖x‖ / ‖x‖) • w +
        ((deriv (deriv v) ‖x‖ - deriv v ‖x‖ / ‖x‖) * (⟪x, w⟫_ℝ / ‖x‖ ^ 2)) • x := by
  have hr₀ : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hdv : DifferentiableAt ℝ (deriv v) ‖x‖ :=
    (hv.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hψ : HasDerivAt (fun r : ℝ ↦ deriv v r / r)
      ((deriv (deriv v) ‖x‖ * ‖x‖ - deriv v ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hdv.hasDerivAt.div (hasDerivAt_id ‖x‖) hr₀
  have hφ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ deriv v ‖y‖ / ‖y‖)
      (((deriv (deriv v) ‖x‖ * ‖x‖ - deriv v ‖x‖ * 1) / ‖x‖ ^ 2) •
        (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hψ.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
  have hinner_fd : HasFDerivAt
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have hsmul := hφ.smul hinner_fd
  have hev_v : ∀ᶠ r in 𝓝 ‖x‖, ContDiffAt ℝ 2 v r := hv.eventually (by simp)
  have hev_fd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ v ‖y‖) =ᶠ[𝓝 x]
      fun y ↦ (deriv v ‖y‖ / ‖y‖) • innerSL ℝ y := by
    have hcont_norm : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      continuous_norm.continuousAt
    filter_upwards [eventually_ne_nhds hx, hcont_norm.eventually hev_v] with y hy hvy
    exact (hasFDerivAt_radial hy (hvy.differentiableAt (by simp))).fderiv
  refine ext_inner_right ℝ fun u ↦ ?_
  have hsmul' :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (deriv v ‖y‖ / ‖y‖) • innerSL ℝ y) _ x :=
    hsmul
  rw [TauCeti.inner_hessianOperator_left, hev_fd.fderiv_eq, hsmul'.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [innerSL_apply_apply ℝ w u]
  set a : ℝ := deriv v ‖x‖
  set b : ℝ := deriv (deriv v) ‖x‖
  set r : ℝ := ‖x‖
  set xw : ℝ := ⟪x, w⟫_ℝ
  set xu : ℝ := ⟪x, u⟫_ℝ
  set wu : ℝ := ⟪w, u⟫_ℝ
  have hr : r ≠ 0 := hr₀
  field_simp [hr]

private theorem exists_orthonormalBasis_radial {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (k : Fin n) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      b k = ‖x‖⁻¹ • x ∧ ∀ i : Fin n, i ≠ k → ⟪x, b i⟫_ℝ = 0 := by
  let u₀ : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hu₀ : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, norm_ne_zero_iff.mpr hx]
  have horth : Orthonormal ℝ (({k} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ u₀)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hik : i = k := by simpa using hi
    have hjk : j = k := by simpa using hj
    subst hik hjk
    simp [hu₀]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ)).trans (Fintype.card_fin n).symm
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  have hbk : b k = ‖x‖⁻¹ • x := hb k (Set.mem_singleton k)
  refine ⟨b, hbk, fun i hik ↦ ?_⟩
  have hinner : ⟪b k, b i⟫_ℝ = 0 := b.orthonormal.2 hik.symm
  rw [hbk, real_inner_smul_left] at hinner
  have hr₀ : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx)
  exact (mul_eq_zero.mp hinner).resolve_left hr₀

private theorem hessianOperator_radial_eigenbasis {n : ℕ} {v : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hv : ContDiffAt ℝ 2 v ‖x‖)
    {k : Fin n} {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hbk : b k = ‖x‖⁻¹ • x) (hb_orth : ∀ i : Fin n, i ≠ k → ⟪x, b i⟫_ℝ = 0) (i : Fin n) :
    TauCeti.hessianOperator (fun y ↦ v ‖y‖) x (b i) =
      (if i = k then deriv (deriv v) ‖x‖ else deriv v ‖x‖ / ‖x‖) • b i := by
  have hr₀ : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [hessianOperator_radial_apply hx hv]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, hbk]
    have hinner : ⟪x, ‖x‖⁻¹ • x⟫_ℝ = ‖x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hr₀]
    rw [hinner]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr₀]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik), hb_orth i hik]
    simp

/-- The Hessian eigenvalues `\eqref{eigen}` of `y ↦ v ‖y‖` at `x ≠ 0` are a permutation of
`(v''(‖x‖), v'(‖x‖)/‖x‖, …, v'(‖x‖)/‖x‖)`. -/
theorem hessianEigenvalues_radial_perm {n : ℕ} [NeZero n] {v : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hv : ContDiffAt ℝ 2 v ‖x‖)
    (hu : ContDiffAt ℝ 2 (fun y ↦ v ‖y‖) x) :
    ∃ σ : Equiv.Perm (Fin n),
      hessianEigenvalues (fun y ↦ v ‖y‖) x hu =
        (oneAndConst (deriv (deriv v) ‖x‖) (deriv v ‖x‖ / ‖x‖)) ∘ σ := by
  set β : ℝ := deriv (deriv v) ‖x‖
  set γ : ℝ := deriv v ‖x‖ / ‖x‖
  have hsymm : ((TauCeti.hessianOperator (fun y ↦ v ‖y‖) x).toLinearMap).IsSymmetric :=
    hu.isSelfAdjoint_hessianOperator.isSymmetric
  by_cases hβγ : γ ≤ β
  · obtain ⟨b, hbk, hb_orth⟩ := exists_orthonormalBasis_radial hx (0 : Fin n)
    have hμ : Antitone (oneAndConst (n := n) β γ) := by
      intro i j hij
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; exact le_rfl
        · simpa [hj] using hβγ
      · have hj : j ≠ 0 := fun h ↦ hi (le_antisymm (h ▸ hij) (Fin.zero_le i))
        simp [hi, hj]
    refine ⟨Equiv.refl (Fin n), ?_⟩
    rw [hessianEigenvalues_def, Equiv.coe_refl, Function.comp_id]
    refine hsymm.eigenvalues_eq_of_eigenbasis (finrank_euclideanSpace_fin (𝕜 := ℝ)) b hμ fun i ↦ ?_
    simpa [oneAndConst_def, β, γ] using
      hessianOperator_radial_eigenbasis hx hv hbk hb_orth i
  · push Not at hβγ
    let k : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
    obtain ⟨b, hbk, hb_orth⟩ := exists_orthonormalBasis_radial hx k
    let μ : Fin n → ℝ := fun i ↦ if i = k then β else γ
    have hμ : Antitone μ := by
      intro i j hij
      by_cases hj : j = k
      · subst hj
        by_cases hi : i = k
        · subst hi; exact le_rfl
        · simp [μ, hi, hβγ.le]
      · have hi : i ≠ k := by
          intro hik
          apply hj
          apply Fin.ext
          have h1 : i.1 ≤ j.1 := hij
          have h2 : j.1 ≤ n - 1 := Nat.le_sub_one_of_lt j.2
          have h3 : i.1 = n - 1 := congrArg Fin.val hik
          omega
        simp [μ, hi, hj]
    refine ⟨Equiv.swap 0 k, ?_⟩
    rw [hessianEigenvalues_def]
    have hcomp : (oneAndConst β γ) ∘ Equiv.swap 0 k = μ := by
      ext i
      simp [oneAndConst_def, μ, Equiv.swap_apply_eq_iff]
    rw [hcomp]
    refine hsymm.eigenvalues_eq_of_eigenbasis (finrank_euclideanSpace_fin (𝕜 := ℝ)) b hμ fun i ↦ ?_
    exact hessianOperator_radial_eigenbasis hx hv hbk hb_orth i

private theorem contDiffOn_radial_profile_of_ode {g : ℝ → ℝ} {γ₀ α b : ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi γ₀)) {W : ℝ → ℝ} (hW : IsRadialOdeSol g γ₀ α W) :
    ContDiffOn ℝ 1 (fun r : ℝ ↦ b + ∫ s in (1 : ℝ)..r, s * W s) (Set.Ici 1) ∧
      ContDiffOn ℝ 2 (fun r : ℝ ↦ b + ∫ s in (1 : ℝ)..r, s * W s) (Set.Ioi 1) ∧
      ∀ r ∈ Set.Ioi (1 : ℝ),
        deriv (fun t : ℝ ↦ b + ∫ s in (1 : ℝ)..t, s * W s) r = r * W r ∧
        deriv (deriv (fun t : ℝ ↦ b + ∫ s in (1 : ℝ)..t, s * W s)) r = g (W r) := by
  let W_ext : ℝ → ℝ := fun s ↦ W (max 1 s)
  have hW_ext_cont : Continuous W_ext :=
    hW.1.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left 1 s
  have hintegrand_cont : Continuous (fun s : ℝ ↦ s * W_ext s) := continuous_id.mul hW_ext_cont
  let v : ℝ → ℝ := fun r ↦ b + ∫ s in (1 : ℝ)..r, s * W s
  let v_ext : ℝ → ℝ := fun r ↦ b + ∫ s in (1 : ℝ)..r, s * W_ext s
  have hv_ext_deriv : ∀ r : ℝ, HasDerivAt v_ext (r * W_ext r) r := by
    intro r
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hintegrand_cont.intervalIntegrable 1 r)
      hintegrand_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hintegrand_cont.continuousAt
    simpa [v_ext] using hftc.const_add b
  have hv_ext_c1 : ContDiff ℝ 1 v_ext := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun r ↦ (hv_ext_deriv r).differentiableAt, ?_⟩
    have hderiv_eq : deriv v_ext = fun r ↦ r * W_ext r := funext fun r ↦ (hv_ext_deriv r).deriv
    rw [hderiv_eq]
    exact hintegrand_cont
  have hv_eq_Ici : Set.EqOn v v_ext (Set.Ici 1) := by
    intro r hr
    simp only [v, v_ext, add_right_inj]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr] at hs
    simp [W_ext, max_eq_right hs.1]
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Ici 1) := hv_ext_c1.contDiffOn.congr hv_eq_Ici
  have hv_ev_Ioi : ∀ r ∈ Set.Ioi (1 : ℝ), v =ᶠ[𝓝 r] v_ext := by
    intro r hr
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    exact hv_eq_Ici (le_of_lt ht)
  have hv_deriv_Ioi : ∀ r ∈ Set.Ioi (1 : ℝ), HasDerivAt v (r * W r) r := by
    intro r hr
    have h := (hv_ext_deriv r).congr_of_eventuallyEq (hv_ev_Ioi r hr)
    simpa [W_ext, max_eq_right (le_of_lt hr)] using h
  have hv_dderiv_Ioi : ∀ r ∈ Set.Ioi (1 : ℝ),
      HasDerivAt (deriv v) (g (W r)) r := by
    intro r hr
    obtain ⟨_, hWdiff, hWode⟩ := hW.2.2 r hr
    have hr₀ : r ≠ 0 := by linarith [show (1 : ℝ) < r from hr]
    have hprod : HasDerivAt (fun t : ℝ ↦ t * W t) (1 * W r + r * deriv W r) r :=
      (hasDerivAt_id r).mul hWdiff.hasDerivAt
    have hval : 1 * W r + r * deriv W r = g (W r) := by
      rw [hWode]
      field_simp [hr₀]
      ring
    rw [hval] at hprod
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    exact (hv_deriv_Ioi t ht).deriv
  have hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 1) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun r hr ↦ (hv_deriv_Ioi r hr).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro h; cases h
    · rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun r hr ↦ (hv_dderiv_Ioi r hr).differentiableAt.differentiableWithinAt, ?_, ?_⟩
      · intro h; cases h
      · rw [contDiffOn_zero]
        have hcongr : Set.EqOn (deriv (deriv v)) (fun r ↦ g (W r)) (Set.Ioi 1) :=
          fun r hr ↦ (hv_dderiv_Ioi r hr).deriv
        refine (hg_cont.comp (hW.1.mono Set.Ioi_subset_Ici_self)
          (fun r hr ↦ (hW.2.2 r hr).1)).congr hcongr
  refine ⟨hv_c1, hv_c2, fun r hr ↦ ⟨(hv_deriv_Ioi r hr).deriv, (hv_dderiv_Ioi r hr).deriv⟩⟩

/-- Every solution `W` of the initial-value problem `\eqref{W}`–`\eqref{Wboun}` generates an
admissible radial solution `u(x) = b + ∫₁^{‖x‖} s W(s) ds` to `\eqref{ns1}`–`\eqref{ns2}`. -/
theorem exteriorRadialSolution_of_ode {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f) {g : ℝ → ℝ}
    {γ₀ α b : ℝ}
    (hg_mem : ∀ γ > γ₀, oneAndConst (g γ) γ ∈ Γ)
    (hg_eq : ∀ γ > γ₀, f (oneAndConst (g γ) γ) = 1)
    (hg_cont : ContinuousOn g (Set.Ioi γ₀))
    {W : ℝ → ℝ} (hW : IsRadialOdeSol g γ₀ α W) :
    IsExteriorRadialSolution n Γ f b
      (fun x : EuclideanSpace ℝ (Fin n) ↦ b + ∫ s in (1 : ℝ)..‖x‖, s * W s) := by
  let v : ℝ → ℝ := fun r ↦ b + ∫ s in (1 : ℝ)..r, s * W s
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v ‖x‖
  obtain ⟨hv_c1, hv_c2, hv_derivs⟩ := contDiffOn_radial_profile_of_ode hg_cont hW
  have hu_c1 : ContDiffOn ℝ 1 u (Set.univ \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x hx
    have hx1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact ((hv_c1 ‖x‖ hx1).comp x (contDiffAt_norm ℝ hx0).contDiffWithinAt
      fun y hy ↦ by simpa [Metric.mem_ball, dist_zero_right] using hy)
  have hu_c2 : ContDiffOn ℝ 2 u
      (Set.univ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x hx
    have hx1 : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact (contDiffAt_radial hx0 (hv_c2.contDiffAt (isOpen_Ioi.mem_nhds hx1))).contDiffWithinAt
  have hu_pde : ∀ x ∈ Set.univ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ (hu : ContDiffAt ℝ 2 u x),
        hessianEigenvalues u x hu ∈ Γ ∧ f (hessianEigenvalues u x hu) = 1 := by
    intro x hx hu_at
    have hx1 : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hr₀ : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hv_at : ContDiffAt ℝ 2 v ‖x‖ := hv_c2.contDiffAt (isOpen_Ioi.mem_nhds hx1)
    obtain ⟨σ, hσ⟩ := hessianEigenvalues_radial_perm hx0 hv_at hu_at
    obtain ⟨hd1, hd2⟩ := hv_derivs ‖x‖ hx1
    have hγ : γ₀ < W ‖x‖ := (hW.2.2 ‖x‖ hx1).1
    have heig : hessianEigenvalues u x hu_at =
        (oneAndConst (g (W ‖x‖)) (W ‖x‖)) ∘ σ := by
      rw [hσ, hd1, hd2]
      have hdiv : (‖x‖ * W ‖x‖) / ‖x‖ = W ‖x‖ := by field_simp [hr₀]
      rw [hdiv]
    rw [heig]
    have hmem : oneAndConst (g (W ‖x‖)) (W ‖x‖) ∈ Γ := hg_mem (W ‖x‖) hγ
    refine ⟨hf.1.2.2.1 σ _ hmem, ?_⟩
    rw [hf.2.2.2.2.1 σ _ (subset_closure hmem), hg_eq (W ‖x‖) hγ]
  refine ⟨⟨hu_c1, ⟨hu_c2, fun x hx hu_at ↦ (hu_pde x hx hu_at).1⟩, ⟨v, fun x _ ↦ rfl⟩⟩,
    fun x hx hu_at ↦ (hu_pde x hx hu_at).2, fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  simp [hx1]

/-- Any radial solution `u ∈ Φ` of `\eqref{ns1}`–`\eqref{ns2}` yields a solution `W(r) = u'(r)/r`
of the radial initial-value problem `\eqref{W}`–`\eqref{Wboun}` on `[1, ∞)` recovering `u`. -/
theorem ode_of_exteriorRadialSolution {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f) {g : ℝ → ℝ}
    {γ₀ b : ℝ}
    (h_slice : ∀ β γ : ℝ, oneAndConst β γ ∈ Γ → f (oneAndConst β γ) = 1 → γ₀ < γ ∧ β = g γ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsExteriorRadialSolution n Γ f b u) :
    ∃ (α : ℝ) (W : ℝ → ℝ),
      γ₀ ≤ α ∧ IsRadialOdeSol g γ₀ α W ∧
      ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ → u x = b + ∫ s in (1 : ℝ)..‖x‖, s * W s := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_sph : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [he₀]
  let v : ℝ → ℝ := fun r ↦ u (r • e₀)
  obtain ⟨v₀, hv₀⟩ := hu.1.2.2
  have hu_eq_v : ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ → u x = v ‖x‖ := by
    intro x hx1
    have hx_mem : x ∈ Set.univ \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hx1
    have hnorm : ‖‖x‖ • e₀‖ = ‖x‖ := by
      rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (norm_nonneg x)]
    have hxe_mem : ‖x‖ • e₀ ∈ Set.univ \ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, hnorm] using hx1
    rw [hv₀ x hx_mem]
    simp only [v]
    rw [hv₀ (‖x‖ • e₀) hxe_mem, hnorm]
  have hv1 : v 1 = b := by
    simpa [v] using hu.2.2 e₀ he₀_sph
  let line : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ r • e₀
  have hline_c1 : ContDiffOn ℝ 1 line (Set.Ici 1) :=
    (contDiff_id.smul contDiff_const).contDiffOn
  have hline_c2 : ContDiffOn ℝ 2 line (Set.Ioi 1) :=
    (contDiff_id.smul contDiff_const).contDiffOn
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Ici 1) := by
    refine hu.1.1.comp hline_c1 fun r hr ↦ ?_
    have hr1 : (1 : ℝ) ≤ r := hr
    have hnorm : ‖line r‖ = r := by
      simp [line, norm_smul, he₀, abs_of_pos (by linarith : (0 : ℝ) < r)]
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Metric.mem_ball, dist_zero_right, not_lt]
    rw [hnorm]
    exact hr1
  have hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 1) := by
    refine hu.1.2.1.1.comp hline_c2 fun r hr ↦ ?_
    have hr1 : (1 : ℝ) < r := hr
    have hnorm : ‖line r‖ = r := by
      simp [line, norm_smul, he₀, abs_of_pos (by linarith : (0 : ℝ) < r)]
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Metric.mem_closedBall, dist_zero_right,
      not_le]
    rw [hnorm]
    exact hr1
  let α : ℝ := derivWithin v (Set.Ici 1) 1
  let W : ℝ → ℝ := fun r ↦ if r = 1 then α else deriv v r / r
  have hW_eq_within : Set.EqOn W (fun r ↦ derivWithin v (Set.Ici 1) r / r) (Set.Ici 1) := by
    intro r hr
    by_cases hr1 : r = 1
    · subst hr1
      simp [W, α]
    · have hgt : r ∈ Set.Ioi (1 : ℝ) := lt_of_le_of_ne hr (Ne.symm hr1)
      have hdw : derivWithin v (Set.Ici 1) r = deriv v r := by
        rw [← derivWithin_of_isOpen isOpen_Ioi hgt]
        exact (derivWithin_subset Set.Ioi_subset_Ici_self (uniqueDiffOn_Ioi 1 r hgt)
          ((hv_c1 r hr).differentiableWithinAt one_ne_zero)).symm
      simp [W, hr1, hdw]
  have hW_cont : ContinuousOn W (Set.Ici 1) := by
    have hd_cont : ContinuousOn (derivWithin v (Set.Ici 1)) (Set.Ici 1) :=
      hv_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 1) le_rfl
    refine (hd_cont.div continuousOn_id fun r hr ↦ ?_).congr hW_eq_within
    have hr1 : (1 : ℝ) ≤ r := hr
    simp only [id_eq]
    linarith
  have hW_ode : ∀ r ∈ Set.Ioi (1 : ℝ),
      γ₀ < W r ∧ DifferentiableAt ℝ W r ∧ deriv W r = (g (W r) - W r) / r := by
    intro r hr
    have hr1 : (1 : ℝ) < r := hr
    have hr0 : r ≠ 0 := by linarith
    have hWr : W r = deriv v r / r := ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hr1)
    let x : EuclideanSpace ℝ (Fin n) := r • e₀
    have hx_norm : ‖x‖ = r := by
      simp [x, norm_smul, he₀, abs_of_pos (by linarith : (0 : ℝ) < r)]
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact hr0)
    have hx_ext : x ∈ Set.univ \ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, hx_norm] using hr1
    have hu_c2_at : ContDiffAt ℝ 2 u x :=
      hu.1.2.1.1.contDiffAt ((isOpen_univ.sdiff Metric.isClosed_closedBall).mem_nhds hx_ext)
    have hv_c2_at : ContDiffAt ℝ 2 v r := hv_c2.contDiffAt (isOpen_Ioi.mem_nhds hr)
    have hv_c2_norm : ContDiffAt ℝ 2 v ‖x‖ := by rwa [hx_norm]
    have hu_ev_rad : u =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin n) ↦ v ‖y‖ := by
      have hlt : ∀ᶠ y in 𝓝 x, 1 < ‖y‖ :=
        continuous_norm.continuousAt.eventually
          (isOpen_Ioi.mem_nhds (show (1 : ℝ) < ‖x‖ by rw [hx_norm]; exact hr1))
      filter_upwards [hlt] with y hy
      exact hu_eq_v y (le_of_lt hy)
    have hrad_c2_at : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ v ‖y‖) x :=
      hu_c2_at.congr_of_eventuallyEq hu_ev_rad.symm
    obtain ⟨σ, hσ⟩ := hessianEigenvalues_radial_perm hx0 hv_c2_norm hrad_c2_at
    have heig_eq : hessianEigenvalues u x hu_c2_at =
        (oneAndConst (deriv (deriv v) r) (deriv v r / r)) ∘ σ := by
      have hop : TauCeti.hessianOperator u x =
          TauCeti.hessianOperator (fun y ↦ v ‖y‖) x :=
        TauCeti.hessianOperator_congr_of_eventuallyEq hu_ev_rad
      have hev : hessianEigenvalues u x hu_c2_at =
          hessianEigenvalues (fun y ↦ v ‖y‖) x hrad_c2_at := by
        simp only [hessianEigenvalues_def]
        exact LinearMap.IsSymmetric.eigenvalues_congr
          (congrArg ContinuousLinearMap.toLinearMap hop) _ _ _
      rw [hev, hσ, hx_norm]
    have hvec_eq : oneAndConst (deriv (deriv v) r) (deriv v r / r) =
        (hessianEigenvalues u x hu_c2_at) ∘ (σ⁻¹ : Equiv.Perm (Fin n)) := by
      ext i; simp [heig_eq]
    have hmem_Γ : oneAndConst (deriv (deriv v) r) (deriv v r / r) ∈ Γ := by
      rw [hvec_eq]
      exact hf.1.2.2.1 (σ⁻¹ : Equiv.Perm (Fin n)) _ (hu.1.2.1.2 x hx_ext hu_c2_at)
    have hf_one : f (oneAndConst (deriv (deriv v) r) (deriv v r / r)) = 1 := by
      rw [hvec_eq, hf.2.2.2.2.1 (σ⁻¹ : Equiv.Perm (Fin n)) _
        (subset_closure (hu.1.2.1.2 x hx_ext hu_c2_at)), hu.2.1 x hx_ext hu_c2_at]
    obtain ⟨hγ_gt, hβ_eq⟩ := h_slice (deriv (deriv v) r) (deriv v r / r) hmem_Γ hf_one
    have hdv_diff : DifferentiableAt ℝ (deriv v) r :=
      (hv_c2_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
    have hquot : HasDerivAt (fun s : ℝ ↦ deriv v s / s)
        ((deriv (deriv v) r * r - deriv v r * 1) / r ^ 2) r :=
      hdv_diff.hasDerivAt.div (hasDerivAt_id r) hr0
    have hW_ev : W =ᶠ[𝓝 r] fun s : ℝ ↦ deriv v s / s := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hs)
    have hW_deriv : HasDerivAt W ((g (W r) - W r) / r) r := by
      refine (hquot.congr_of_eventuallyEq hW_ev).congr_deriv ?_
      rw [hWr, hβ_eq]
      field_simp [hr0]
    exact ⟨by rwa [hWr], hW_deriv.differentiableAt, hW_deriv.deriv⟩
  have hα_ge : γ₀ ≤ α := by
    have hlim : Tendsto W (𝓝[>] (1 : ℝ)) (𝓝 α) := by
      have hc := (hW_cont 1 (Set.mem_Ici.mpr le_rfl)).mono_left
        (nhdsWithin_mono 1 Set.Ioi_subset_Ici_self)
      simpa [W, α] using hc
    have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), γ₀ ≤ W r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact le_of_lt (hW_ode r hr).1
    exact ge_of_tendsto hlim hev
  have hu_int : ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ →
      u x = b + ∫ s in (1 : ℝ)..‖x‖, s * W s := by
    intro x hx1
    rw [hu_eq_v x hx1, ← hv1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx1
      (hv_c1.continuousOn.mono Set.Icc_subset_Ici_self)
      (fun r hr ↦ by
        have hgt : r ∈ Set.Ioi (1 : ℝ) := hr.1
        have hdiff : DifferentiableAt ℝ v r :=
          (hv_c1.differentiableOn one_ne_zero r (Set.Ioi_subset_Ici_self hgt)).differentiableAt
            (mem_nhds_iff.mpr ⟨Set.Ioi 1, Set.Ioi_subset_Ici_self, isOpen_Ioi, hgt⟩)
        have hWr : W r = deriv v r / r := ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt)
        have hr0 : r ≠ 0 := by linarith [show (1 : ℝ) < r from hgt]
        have hval : r * W r = deriv v r := by
          rw [hWr]
          field_simp [hr0]
        change HasDerivAt v (r * W r) r
        rw [hval]
        exact hdiff.hasDerivAt)
      (((continuousOn_id.mul hW_cont).mono
        (by rw [Set.uIcc_of_le hx1]; exact Set.Icc_subset_Ici_self)).intervalIntegrable)
    simp only [Pi.mul_apply, id_eq] at hftc
    linarith
  exact ⟨α, W, hα_ge, ⟨hW_cont, by simp [W, α], hW_ode⟩, hu_int⟩

end Papers.arxiv_2206_09095
