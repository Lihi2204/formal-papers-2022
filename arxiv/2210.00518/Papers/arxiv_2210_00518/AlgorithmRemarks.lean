module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat S. Mukhametzhanov, "High Precision
   Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed
   Neural Networks", arXiv:2210.00518 (2022-10-02), https://arxiv.org/abs/2210.00518v1. Original
   paper copyright (c) 2022 Marat S. Mukhametzhanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_00518.Algorithm
public import Papers.arxiv_2210_00518.InfinitesimalAlgebra

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Algorithm 1 Recovery, Tensor-Series Bridge, Heat Counterexample, and Remarks 1–3

Formalizes the remainder of Section 3 of Marat S. Mukhametzhanov, *High Precision Differentiation
Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed Neural Networks*
(`arXiv:2210.00518v1`, `pde_diff.tex`, Section 3, lines 119 and
156–188): exact recovery of time derivatives and Taylor jets by repaired Algorithm 1, the
tensor-series bridge across spatial evaluation grids, the heat-equation witness contrasting the
printed and repaired Algorithm 1 updates, and Remarks 1–3 on incremental spatial differentiation,
Taylor polynomial evaluation with quantitative remainder bounds, and factorial scaling.

## Main declarations (`Papers.arxiv_2210_00518.*`)

- **Recovery & tensor-series bridge**: `paperAlg_recovers_timeDerivs`,
  `paperAlg_recovers_taylorJet`, `paperAlg_tensor_series_bridge`.
- **Heat-equation witness**: `printedAlg1_heat_counterexample`.
- **Remark 1 (incremental spatial differentiation)**: `paperAlgJet_coeff_eq_of_lt`,
  `paperAlgJet_coeff_eq_zero_of_lt`, `incrementalSpatialDeriv`, `incrementalSpatialDeriv_def`,
  `incrementalSpatialDeriv_eq_ckSpatialDeriv_of_step`, `incrementalSpatialDeriv_eq_ckSpatialDeriv`.
- **Remarks 2–3 (Taylor evaluation, factorials, remainder)**: `paperAlgTaylorEval`,
  `paperAlgTaylorEval_def`, `paperAlgTaylorEval_eq_sum`, `paperAlgDeriv_eq_factorial_mul_coeff`,
  `paperAlgTaylorEval_eq_sum_deriv`, `paperAlgDeriv_step_factorial_factor`,
  `abs_sub_paperAlgTaylorEval_le`.

## Formalization notes

In `pde_diff.tex` (`arXiv:2210.00518v1`, Section 3, Algorithm 1,
lines 172–173), the spatial-derivative update lines shift the `(i - 1)`-th coefficient derivatives
by $\varepsilon^i$ (`printedAlg1UpdateDeriv`) rather than $\varepsilon^{i-1}$
(`repairedAlg1UpdateDeriv`). On the heat equation $U_t = 0.4 U_{xx}$ with $g(x) = \sin(\pi x)$ at
$x = 1/2$, `printedAlg1_heat_counterexample` proves under standard Lean axioms that
`printedAlg1Deriv` returns `0` at order `i = 2` for every `K : ℕ`, whereas the true second time
derivative, `paperAlgDeriv`, and the stateful repaired algorithm `repairedAlg1Deriv` all equal
`(0.4 * π^2)^2 ≠ 0` whenever `2 ≤ K`.
-/

public section

namespace Papers.arxiv_2210_00518

open Filter PaperLib Set TaylorJet
open scoped ContDiff Nat Topology

/-! ### 1. Exact Recovery, Tensor-Series Bridge, and Heat-Equation Witness -/

section ExactnessAndCounterexample

section PDEExactness

variable {Ω : Set (ℝ × ℝ)} {K M : ℕ}
  {F : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ → ℝ → Fin M → ℝ}
  {g : ℝ → Fin M → ℝ} {D : Set ℝ} {Y : ℝ × ℝ → Fin M → ℝ}

/-- Repaired Algorithm 1 recovers `∂_t^i Y(0, x₀)_j` for all `i ≤ K`. -/
theorem paperAlg_recovers_timeDerivs (hΩ : IsOpen Ω) {x₀ : ℝ} (hx₀ : (0, x₀) ∈ Ω)
    (hD : ∀ x, (0, x) ∈ Ω → x ∈ D) (hsol : IsFirstOrderPDESolutionOn F g 0 D Ω Y)
    (hY : ContDiffOn ℝ (K + 2 : ℕ) Y Ω)
    (hF : ContDiffAt ℝ K (fun q : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x₀), partialSnd Y (0, x₀), partialSnd (partialSnd Y) (0, x₀), 0, x₀))
    {i : ℕ} (hi : i ≤ K) (j : Fin M) :
    paperAlgDeriv F g K i x₀ j = iteratedDeriv i (fun t ↦ Y (t, x₀) j) 0 := by
  rw [isFirstOrderPDESolutionOn_def] at hsol
  rw [paperAlgDeriv_def]
  exact TaylorJet.ckTimeDeriv_eq_iteratedDeriv hΩ F g Y x₀ hx₀ hY
    (fun x hx ↦ hsol.1 x (hD x hx)) hsol.2 hF hi j

/-- Repaired Algorithm 1 at stage `K` equals `TaylorJet.taylorJet K (fun t ↦ Y (t, x₀) j) 0`. -/
theorem paperAlg_recovers_taylorJet (hΩ : IsOpen Ω) {x₀ : ℝ} (hx₀ : (0, x₀) ∈ Ω)
    (hD : ∀ x, (0, x) ∈ Ω → x ∈ D) (hsol : IsFirstOrderPDESolutionOn F g 0 D Ω Y)
    (hY : ContDiffOn ℝ (K + 2 : ℕ) Y Ω)
    (hF : ContDiffAt ℝ K (fun q : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x₀), partialSnd Y (0, x₀), partialSnd (partialSnd Y) (0, x₀), 0, x₀))
    (j : Fin M) :
    paperAlgJet F g K K x₀ j = TaylorJet.taylorJet K (fun t ↦ Y (t, x₀) j) 0 := by
  rw [isFirstOrderPDESolutionOn_def] at hsol
  rw [paperAlgJet_def]
  exact TaylorJet.ckJetIter_self_eq_taylorJet hΩ F g Y x₀ hx₀ hY
    (fun x hx ↦ hsol.1 x (hD x hx)) hsol.2 hF j

/-- Tensor-series bridge: evaluating `paperAlgJet` across a spatial grid `X : ι → ℝ` embeds into
`TensorSeries ι K` via `tensorSeriesEquiv ι K`, preserving coefficients, power-series expansion,
and exact Taylor jets on PDE solutions. -/
theorem paperAlg_tensor_series_bridge (hΩ : IsOpen Ω) {ι : Type*} (X : ι → ℝ)
    (hX : ∀ p : ι, (0, X p) ∈ Ω) (hD : ∀ x, (0, x) ∈ Ω → x ∈ D)
    (hsol : IsFirstOrderPDESolutionOn F g 0 D Ω Y) (hY : ContDiffOn ℝ (K + 2 : ℕ) Y Ω)
    (hF : ∀ p : ι, ContDiffAt ℝ K (fun q : (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, X p), partialSnd Y (0, X p), partialSnd (partialSnd Y) (0, X p), 0, X p))
    (j : Fin M) :
    let jetTensor : TensorSeries ι K :=
      tensorSeriesEquiv ι K (fun p ↦ paperAlgJet F g K K (X p) j)
    jetTensor = tensorSeriesEquiv ι K (fun p ↦ TaylorJet.taylorJet K (fun t ↦ Y (t, X p) j) 0) ∧
      jetTensor = ∑ r : Fin (K + 1), ofFiniteTensor (TruncatedPolynomial.coeff (r : ℕ) jetTensor) *
        TruncatedPolynomial.eps (ι → ℝ) K ^ (r : ℕ) ∧
      (∀ (r : ℕ), r ≤ K → ∀ p : ι,
        TruncatedPolynomial.coeff r jetTensor p =
          iteratedDeriv r (fun t ↦ Y (t, X p) j) 0 / (r ! : ℝ)) := by
  intro jetTensor
  have hjet : (fun p ↦ paperAlgJet F g K K (X p) j) =
      fun p ↦ TaylorJet.taylorJet K (fun t ↦ Y (t, X p) j) 0 := funext fun p ↦
    paperAlg_recovers_taylorJet hΩ (hX p) hD hsol hY (hF p) j
  refine ⟨by rw [← hjet], tensorSeries_eq_sum_coeff_mul_eps_pow jetTensor, fun r hr p ↦ ?_⟩
  dsimp only [jetTensor]
  rw [coeff_tensorSeriesEquiv, congrFun hjet p, TaylorJet.coeff_taylorJet_of_le hr]

end PDEExactness

private lemma deriv_const_fin1 (f : ℝ → ℝ) (t : ℝ) (_ : Fin 1) :
    deriv (fun s (_ : Fin 1) ↦ f s) t 0 = deriv f t := by
  classical
  by_cases hf : DifferentiableAt ℝ f t
  · rw [deriv_pi (fun _ ↦ hf)]
  · have hpi : ¬ DifferentiableAt ℝ (fun s (_ : Fin 1) ↦ f s) t := fun hd ↦ hf
      (((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).differentiableAt).comp t hd)
    rw [deriv_zero_of_not_differentiableAt hpi, deriv_zero_of_not_differentiableAt hf]; rfl

private lemma partialFst_const_fin1 (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (j : Fin 1) :
    partialFst (fun q (_ : Fin 1) ↦ U q) p j = partialFst U p := by
  fin_cases j; exact deriv_const_fin1 (fun s ↦ U (s, p.2)) p.1 0

private lemma partialSnd_const_fin1 (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (j : Fin 1) :
    partialSnd (fun q (_ : Fin 1) ↦ U q) p j = partialSnd U p := by
  fin_cases j; exact deriv_const_fin1 (fun ξ ↦ U (p.1, ξ)) p.2 0

/-- Heat-equation counterexample contrasting the literal printed Algorithm 1 shift update with the
repaired algorithm: on $U_t = 0.4 U_{xx}$, $g(x) = \sin(\pi x)$ at $x = 1/2$, `printedAlg1Deriv`
returns `0` at $i = 2$, whereas the true second time derivative, `paperAlgDeriv`, and
`repairedAlg1Deriv` all equal `(0.4 * π^2)^2 ≠ 0` whenever `2 ≤ K`. -/
theorem printedAlg1_heat_counterexample :
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ :=
      fun _ _ uxx _ _ j ↦ (0.4 : ℝ) * uxx j
    let g : ℝ → Fin 1 → ℝ := fun x _ ↦ Real.sin (Real.pi * x)
    let Y : ℝ × ℝ → Fin 1 → ℝ :=
      fun p _ ↦ Real.exp (-0.4 * Real.pi ^ 2 * p.1) * Real.sin (Real.pi * p.2)
    IsFirstOrderPDESolutionOn F g 0 univ univ Y ∧
      iteratedDeriv 2 (fun t ↦ Y (t, 1 / 2) 0) 0 = (0.4 * Real.pi ^ 2) ^ 2 ∧
      (0.4 * Real.pi ^ 2) ^ 2 ≠ 0 ∧
      (∀ K : ℕ, printedAlg1Deriv F g K 2 (1 / 2) 0 = 0) ∧
      (∀ {K : ℕ}, 2 ≤ K → paperAlgDeriv F g K 2 (1 / 2) 0 = (0.4 * Real.pi ^ 2) ^ 2) ∧
      (∀ {K : ℕ}, 2 ≤ K → repairedAlg1Deriv F g K 2 (1 / 2) 0 = (0.4 * Real.pi ^ 2) ^ 2) ∧
      (∀ K : ℕ, printedAlg1Deriv F g K 2 (1 / 2) 0 ≠
        iteratedDeriv 2 (fun t ↦ Y (t, 1 / 2) 0) 0) := by
  intro F g Y
  let c : ℝ := -0.4 * Real.pi ^ 2
  have hY_cd : ∀ K : ℕ, ContDiffOn ℝ (K + 2 : ℕ) Y univ := fun _ ↦ contDiffOn_pi.mpr fun _ ↦
    ((contDiff_const.mul contDiff_fst).exp.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))).contDiffOn
  have hg_cd : ContDiff ℝ 2 g := contDiff_pi.mpr fun _ ↦
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hsol : IsFirstOrderPDESolutionOn F g 0 univ univ Y := by
    rw [isFirstOrderPDESolutionOn_def]
    refine ⟨fun x _ ↦ by simp [Y, g], fun p _ ↦ ?_⟩
    ext j
    dsimp only [F]
    rw [partialFst_const_fin1, partialFst_def]
    dsimp only
    rw [(((hasDerivAt_id' p.1).const_mul (-0.4 * Real.pi ^ 2) |>.exp).mul_const _).deriv,
      TaylorJet.partialSnd_pi_apply isOpen_univ (((hY_cd 0).of_le (by norm_num)).partialSnd
        isOpen_univ) (mem_univ p) j,
      partialSnd_def,
      show (fun ξ ↦ partialSnd Y (p.1, ξ) j) =
          fun ξ ↦ Real.exp (-0.4 * Real.pi ^ 2 * p.1) * (Real.pi * Real.cos (Real.pi * ξ)) from
        funext fun ξ ↦ by
          rw [partialSnd_const_fin1, partialSnd_def]
          dsimp only
          rw [(((hasDerivAt_id' ξ).const_mul Real.pi |>.sin).const_mul _).deriv]
          ring,
      ((((hasDerivAt_id' p.2).const_mul Real.pi |>.cos).const_mul Real.pi).const_mul _).deriv]
    ring
  have hderiv2 : iteratedDeriv 2 (fun t ↦ Y (t, 1 / 2) 0) 0 = (0.4 * Real.pi ^ 2) ^ 2 := by
    rw [show (fun t ↦ Y (t, 1 / 2) 0) = fun t ↦ Real.exp (c * t) from funext fun t ↦ by
        simp only [Y, c, show Real.sin (Real.pi * (1 / 2)) = 1 by
          simpa [mul_comm, div_eq_mul_inv] using Real.sin_pi_div_two, mul_one],
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      show deriv (fun s ↦ Real.exp (c * s)) = fun t ↦ c * Real.exp (c * t) from funext fun t ↦
        by rw [(((hasDerivAt_id' t).const_mul c).exp).deriv, mul_comm]; simp,
      (by simpa [mul_comm] using (((hasDerivAt_id' 0).const_mul c).exp).const_mul c :
        HasDerivAt (fun t ↦ c * Real.exp (c * t)) (c * (c * Real.exp (c * 0))) 0).deriv]
    simp only [c, mul_zero, Real.exp_zero, mul_one]
    ring
  have hne : (0.4 * Real.pi ^ 2) ^ 2 ≠ 0 := by have := Real.pi_ne_zero; positivity
  have hprinted : ∀ K : ℕ, printedAlg1Deriv F g K 2 (1 / 2) 0 = 0 := fun K ↦ by
    rw [printedAlg1Deriv_succ_succ, printedAlg1Iter_one, printedAlg1UpdateDeriv_def,
      jetEvalRHS_eq_taylorJet]
    simp only [F]
    rw [TaylorJet.taylorJet_smul, TaylorJet.taylorJet_eval]
    simp
  have hpaper : ∀ {K : ℕ}, 2 ≤ K → paperAlgDeriv F g K 2 (1 / 2) 0 = (0.4 * Real.pi ^ 2) ^ 2 :=
    fun {K} hK ↦ by
      rw [paperAlg_recovers_timeDerivs isOpen_univ (mem_univ _) (fun _ _ ↦ mem_univ _) hsol
        (hY_cd K) ((contDiff_pi.mpr fun j ↦ by dsimp only [F]; fun_prop).contDiffAt) hK 0,
        hderiv2]
  have hrepaired :
      ∀ {K : ℕ}, 2 ≤ K → repairedAlg1Deriv F g K 2 (1 / 2) 0 = (0.4 * Real.pi ^ 2) ^ 2 :=
    fun {K} hK ↦ by
      rw [congrFun (congrFun (repairedAlg1Deriv_eq_paperAlgDeriv F g K hg_cd 2) (1 / 2)) 0,
        hpaper hK]
  exact ⟨hsol, hderiv2, hne, hprinted, hpaper, hrepaired,
    fun K ↦ by rw [hprinted K, hderiv2]; exact hne.symm⟩

end ExactnessAndCounterexample

/-! ### 2. Remarks 1–3: Incremental Differentiation, Taylor Evaluation, and Factorials -/

section Remarks

variable {M : ℕ} (F : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ) → ℝ → ℝ → Fin M → ℝ)
  (g : ℝ → Fin M → ℝ)

/-- Coefficient stability: coefficients of degree `m ≤ i` in `paperAlgJet` remain unchanged at
stage `i + 1`. -/
theorem paperAlgJet_coeff_eq_of_lt (K : ℕ) {m i : ℕ} (hmi : m ≤ i) (x : ℝ) (j : Fin M) :
    TruncatedPolynomial.coeff m (paperAlgJet F g K (i + 1) x j) =
      TruncatedPolynomial.coeff m (paperAlgJet F g K i x j) := by
  rw [paperAlgJet_def, paperAlgJet_def, TaylorJet.ckJetIter_succ, TruncatedPolynomial.coeff_add,
    TruncatedPolynomial.coeff_smul, TruncatedPolynomial.coeff_eps_pow,
    ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, add_zero]

/-- All coefficients of degree strictly greater than `i` vanish in `paperAlgJet F g K i x j`. -/
theorem paperAlgJet_coeff_eq_zero_of_lt (K : ℕ) : ∀ {i m : ℕ}, i < m → ∀ (x : ℝ) (j : Fin M),
    TruncatedPolynomial.coeff m (paperAlgJet F g K i x j) = 0
  | 0, _, hm, _, _ => by
    rw [paperAlgJet_def, TaylorJet.ckJetIter_zero, TruncatedPolynomial.coeff_algebraMap,
      ite_eq_right_iff.mpr (by omega)]
  | i + 1, _, hm, x, j => by
    rw [paperAlgJet_def, TaylorJet.ckJetIter_succ, TruncatedPolynomial.coeff_add,
      TruncatedPolynomial.coeff_smul, TruncatedPolynomial.coeff_eps_pow,
      ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, add_zero]
    exact paperAlgJet_coeff_eq_zero_of_lt K (by omega) x j

private lemma paperAlgJet_coeff_eq_of_le (K : ℕ) {m i l : ℕ} (hmi : m ≤ i) (hil : i ≤ l)
    (x : ℝ) (j : Fin M) :
    TruncatedPolynomial.coeff m (paperAlgJet F g K l x j) =
      TruncatedPolynomial.coeff m (paperAlgJet F g K i x j) := by
  induction l with
  | zero => obtain rfl := Nat.le_zero.mp hil; rfl
  | succ l ih =>
    exact if h : i = l + 1 then (by subst h; rfl) else
      have hil' : i ≤ l := Nat.lt_succ_iff.mp (lt_of_le_of_ne hil h)
      (paperAlgJet_coeff_eq_of_lt F g K (hmi.trans hil') x j).trans (ih hil')

omit F g in
/-- Incremental spatial differentiation: differentiates only the `ε^i` coefficient of `u` with
respect to `x` and adds `(deriv ...) · ε^i` to `uxPrev`. -/
@[expose] noncomputable def incrementalSpatialDeriv (K i : ℕ)
    (u uxPrev : ℝ → Fin M → TruncatedPolynomial ℝ K) (x : ℝ) (j : Fin M) :
    TruncatedPolynomial ℝ K :=
  uxPrev x j + deriv (fun ξ ↦ TruncatedPolynomial.coeff i (u ξ j)) x •
    (TruncatedPolynomial.eps ℝ K ^ i)

omit F g in
/-- Definitional characterization of `Papers.arxiv_2210_00518.incrementalSpatialDeriv`. -/
theorem incrementalSpatialDeriv_def (K i : ℕ) (u uxPrev : ℝ → Fin M → TruncatedPolynomial ℝ K)
    (x : ℝ) (j : Fin M) :
    incrementalSpatialDeriv K i u uxPrev x j = uxPrev x j +
      deriv (fun ξ ↦ TruncatedPolynomial.coeff i (u ξ j)) x •
        (TruncatedPolynomial.eps ℝ K ^ i) := rfl

omit F g in
/-- General incremental spatial differentiation correctness: if `uxPrev = ckSpatialDeriv K uPrev`,
`u` matches `uPrev` below `i`, `uPrev` vanishes at `i` and above, and `u` vanishes strictly above
`i`, then `incrementalSpatialDeriv K i u uxPrev = ckSpatialDeriv K u`. -/
theorem incrementalSpatialDeriv_eq_ckSpatialDeriv_of_step (K i : ℕ)
    {u uPrev uxPrev : ℝ → Fin M → TruncatedPolynomial ℝ K}
    (hprev : uxPrev = TaylorJet.ckSpatialDeriv K uPrev)
    (hagree : ∀ ξ j, ∀ r < i,
      TruncatedPolynomial.coeff r (u ξ j) = TruncatedPolynomial.coeff r (uPrev ξ j))
    (hvanish_prev : ∀ ξ j, ∀ r, i ≤ r → TruncatedPolynomial.coeff r (uPrev ξ j) = 0)
    (hvanish_curr : ∀ ξ j, ∀ r, i < r → TruncatedPolynomial.coeff r (u ξ j) = 0)
    (x : ℝ) (j : Fin M) :
    incrementalSpatialDeriv K i u uxPrev x j = TaylorJet.ckSpatialDeriv K u x j := by
  apply TruncatedPolynomial.ext; intro r hr
  rw [incrementalSpatialDeriv_def, TruncatedPolynomial.coeff_add, TruncatedPolynomial.coeff_smul,
    TruncatedPolynomial.coeff_eps_pow, hprev, TaylorJet.coeff_ckSpatialDeriv,
    ite_eq_left_iff.mpr (fun h ↦ absurd hr h), TaylorJet.coeff_ckSpatialDeriv,
    ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
  rcases lt_trichotomy r i with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (Nat.ne_of_lt hlt)), mul_zero, add_zero,
      show (fun ξ ↦ TruncatedPolynomial.coeff r (u ξ j)) = _ from funext fun ξ ↦ hagree ξ j r hlt]
  · rw [show (fun ξ ↦ TruncatedPolynomial.coeff r (uPrev ξ j)) = fun _ ↦ 0 from
        funext fun ξ ↦ hvanish_prev ξ j r le_rfl,
      deriv_const, zero_add, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hr⟩ h), mul_one]
  · rw [show (fun ξ ↦ TruncatedPolynomial.coeff r (uPrev ξ j)) = fun _ ↦ 0 from
        funext fun ξ ↦ hvanish_prev ξ j r (Nat.le_of_lt hgt),
      show (fun ξ ↦ TruncatedPolynomial.coeff r (u ξ j)) = fun _ ↦ 0 from
        funext fun ξ ↦ hvanish_curr ξ j r hgt,
      deriv_const, zero_add, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (Nat.ne_of_gt hgt)),
      mul_zero]

/-- First and second spatial derivatives on `paperAlgJet`: incremental differentiation at stage
`0`, stage `i + 1` for `u'`, and stage `i + 1` for `u''` matches `TaylorJet.ckSpatialDeriv`
identically. -/
theorem incrementalSpatialDeriv_eq_ckSpatialDeriv (K i : ℕ) (x : ℝ) (j : Fin M) :
    incrementalSpatialDeriv K 0 (paperAlgJet F g K 0) 0 x j =
        TaylorJet.ckSpatialDeriv K (paperAlgJet F g K 0) x j ∧
      incrementalSpatialDeriv K (i + 1) (paperAlgJet F g K (i + 1))
          (TaylorJet.ckSpatialDeriv K (paperAlgJet F g K i)) x j =
        TaylorJet.ckSpatialDeriv K (paperAlgJet F g K (i + 1)) x j ∧
      incrementalSpatialDeriv K (i + 1) (TaylorJet.ckSpatialDeriv K (paperAlgJet F g K (i + 1)))
          (TaylorJet.ckSpatialDeriv K (TaylorJet.ckSpatialDeriv K (paperAlgJet F g K i))) x j =
        TaylorJet.ckSpatialDeriv K (TaylorJet.ckSpatialDeriv K (paperAlgJet F g K (i + 1))) x j :=
  by
  refine ⟨?_, ?_, ?_⟩
  · apply TruncatedPolynomial.ext; intro r hr
    rw [incrementalSpatialDeriv_def, Pi.zero_apply, Pi.zero_apply, zero_add,
      TruncatedPolynomial.coeff_smul, TruncatedPolynomial.coeff_eps_pow,
      TaylorJet.coeff_ckSpatialDeriv, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
    cases r with
    | zero => rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hr⟩ h), mul_one]
    | succ r =>
      rw [show (fun ξ ↦ TruncatedPolynomial.coeff (r + 1) (paperAlgJet F g K 0 ξ j)) =
          fun _ ↦ 0 from funext fun ξ ↦ paperAlgJet_coeff_eq_zero_of_lt F g K (Nat.zero_lt_succ r)
            ξ j,
        deriv_const, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  · exact incrementalSpatialDeriv_eq_ckSpatialDeriv_of_step K (i + 1) rfl
      (fun ξ j' r hr ↦ paperAlgJet_coeff_eq_of_lt F g K (Nat.lt_succ_iff.mp hr) ξ j')
      (fun ξ j' r hr ↦ paperAlgJet_coeff_eq_zero_of_lt F g K
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hr) ξ j')
      (fun ξ j' r hr ↦ paperAlgJet_coeff_eq_zero_of_lt F g K hr ξ j') x j
  · exact incrementalSpatialDeriv_eq_ckSpatialDeriv_of_step K (i + 1) rfl
      (fun ξ j' r hr ↦ by
        rw [TaylorJet.coeff_ckSpatialDeriv, TaylorJet.coeff_ckSpatialDeriv]
        split_ifs <;> first | rfl |
          simp_rw [paperAlgJet_coeff_eq_of_lt F g K (Nat.lt_succ_iff.mp hr) _ j'])
      (fun ξ j' r hr ↦ by
        rw [TaylorJet.coeff_ckSpatialDeriv]
        split_ifs <;> first | rfl |
          simp_rw [paperAlgJet_coeff_eq_zero_of_lt F g K
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hr) _ j', deriv_const])
      (fun ξ j' r hr ↦ by
        rw [TaylorJet.coeff_ckSpatialDeriv]
        split_ifs <;> first | rfl |
          simp_rw [paperAlgJet_coeff_eq_zero_of_lt F g K hr _ j', deriv_const]) x j

/-- Taylor polynomial evaluation: evaluates `paperAlgJet F g K K x j` at `s : ℝ`. -/
@[expose] noncomputable def paperAlgTaylorEval (K : ℕ) (x : ℝ) (j : Fin M) (s : ℝ) : ℝ :=
  (paperAlgJet F g K K x j).eval s

/-- Definitional characterization of `Papers.arxiv_2210_00518.paperAlgTaylorEval`. -/
theorem paperAlgTaylorEval_def (K : ℕ) (x : ℝ) (j : Fin M) (s : ℝ) :
    paperAlgTaylorEval F g K x j s = (paperAlgJet F g K K x j).eval s := rfl

/-- Elementwise vector product formula: `paperAlgTaylorEval` equals `∑ i = 0..K, C_i * s^i` where
`C_i = coeff i (paperAlgJet F g K K x j)`. -/
theorem paperAlgTaylorEval_eq_sum (K : ℕ) (x : ℝ) (j : Fin M) (s : ℝ) :
    paperAlgTaylorEval F g K x j s = ∑ i ∈ Finset.range (K + 1),
      TruncatedPolynomial.coeff i (paperAlgJet F g K K x j) * s ^ i := by
  rw [paperAlgTaylorEval_def, TruncatedPolynomial.eval_def, Fin.sum_univ_eq_sum_range
    (fun i ↦ TruncatedPolynomial.coeff i (paperAlgJet F g K K x j) * s ^ i)]

/-- Factorial relation: for `i ≤ K`, `paperAlgDeriv F g K i x j` equals
`i! * coeff i (paperAlgJet F g K K x j)`. -/
theorem paperAlgDeriv_eq_factorial_mul_coeff (K : ℕ) {i : ℕ} (hi : i ≤ K) (x : ℝ) (j : Fin M) :
    paperAlgDeriv F g K i x j =
      (i ! : ℝ) * TruncatedPolynomial.coeff i (paperAlgJet F g K K x j) := by
  rw [paperAlgJet_coeff_eq_of_le F g K (le_refl i) hi x j]
  cases i with
  | zero =>
    rw [paperAlgDeriv_def, TaylorJet.ckTimeDeriv_zero, paperAlgJet_def,
      TaylorJet.ckJetIter_zero, TruncatedPolynomial.coeff_algebraMap,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp
  | succ m =>
    rw [paperAlgDeriv_def, TaylorJet.ckTimeDeriv_succ, paperAlgJet_def, TaylorJet.ckJetIter_succ,
      TruncatedPolynomial.coeff_add, TruncatedPolynomial.coeff_smul,
      TruncatedPolynomial.coeff_eps_pow, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hi⟩ h), mul_one,
      show TruncatedPolynomial.coeff (m + 1) (TaylorJet.ckJetIter F g K m x j) = 0 from
        paperAlgJet_coeff_eq_zero_of_lt F g K (Nat.lt_succ_self m) x j,
      zero_add, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Derivative form of the Taylor sum: `paperAlgTaylorEval` expands in terms of `paperAlgDeriv`
as `∑ i = 0..K, (paperAlgDeriv F g K i x j / i!) * s^i`. -/
theorem paperAlgTaylorEval_eq_sum_deriv (K : ℕ) (x : ℝ) (j : Fin M) (s : ℝ) :
    paperAlgTaylorEval F g K x j s =
      ∑ i ∈ Finset.range (K + 1), (paperAlgDeriv F g K i x j / (i ! : ℝ)) * s ^ i := by
  rw [paperAlgTaylorEval_eq_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [paperAlgDeriv_eq_factorial_mul_coeff F g K (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) x j]
  have hfi : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  field_simp

/-- Factorial scaling vs. Taylor coefficient: for `1 ≤ i ≤ K`, `paperAlgDeriv` saves
`(i - 1)! * F_{i-1}` whereas the Taylor coefficient `C_i` equals `F_{i-1} / i`. -/
theorem paperAlgDeriv_step_factorial_factor (K : ℕ) {i : ℕ} (hi₁ : 1 ≤ i) (hiK : i ≤ K)
    (x : ℝ) (j : Fin M) :
    let uPrev := paperAlgJet F g K (i - 1)
    let fPrev := TruncatedPolynomial.coeff (i - 1) (TaylorJet.jetEvalRHS K F (uPrev x)
      (TaylorJet.ckSpatialDeriv K uPrev x) (TaylorJet.ckSpatialDeriv K
        (TaylorJet.ckSpatialDeriv K uPrev) x) x j)
    paperAlgDeriv F g K i x j = ((i - 1)! : ℝ) * fPrev ∧
      TruncatedPolynomial.coeff i (paperAlgJet F g K K x j) = fPrev / (i : ℝ) ∧
      (i ! : ℝ) * TruncatedPolynomial.coeff i (paperAlgJet F g K K x j) =
        ((i - 1)! : ℝ) * fPrev := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, (Nat.sub_add_cancel hi₁).symm⟩
  have h1 : paperAlgDeriv F g K (m + 1) x j = (m ! : ℝ) * TruncatedPolynomial.coeff m
      (TaylorJet.jetEvalRHS K F (paperAlgJet F g K m x) (TaylorJet.ckSpatialDeriv K
        (paperAlgJet F g K m) x) (TaylorJet.ckSpatialDeriv K (TaylorJet.ckSpatialDeriv K
          (paperAlgJet F g K m)) x) x j) := rfl
  refine ⟨by simpa using h1, ?_, by
      rw [← paperAlgDeriv_eq_factorial_mul_coeff F g K hiK x j]; simpa using h1⟩
  rw [paperAlgJet_coeff_eq_of_le F g K (le_refl (m + 1)) hiK x j, paperAlgJet_def,
    TaylorJet.ckJetIter_succ, TruncatedPolynomial.coeff_add, TruncatedPolynomial.coeff_smul,
    TruncatedPolynomial.coeff_eps_pow, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hiK⟩ h), mul_one,
    show TruncatedPolynomial.coeff (m + 1) (TaylorJet.ckJetIter F g K m x j) = 0 from
      paperAlgJet_coeff_eq_zero_of_lt F g K (Nat.lt_succ_self m) x j,
    zero_add, smul_eq_mul, one_div, inv_mul_eq_div]
  rfl

end Remarks

/-- Quantitative Taylor remainder bound: along `uIcc 0 s × {x₀} ⊆ Ω` with
`|∂_t^(K+1) Y(τ, x₀)_j| ≤ M`, `paperAlgTaylorEval` approximates `Y(s, x₀)_j` within
`M * |s|^(K+1) / (K+1)!`. -/
theorem abs_sub_paperAlgTaylorEval_le {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K m : ℕ}
    {F : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ → ℝ → Fin m → ℝ} {g : ℝ → Fin m → ℝ}
    {D : Set ℝ} {Y : ℝ × ℝ → Fin m → ℝ} {x₀ s M : ℝ} {j : Fin m}
    (hseg : ∀ τ ∈ uIcc 0 s, (τ, x₀) ∈ Ω) (hD : ∀ x, (0, x) ∈ Ω → x ∈ D)
    (hsol : IsFirstOrderPDESolutionOn F g 0 D Ω Y) (hY : ContDiffOn ℝ (K + 2 : ℕ) Y Ω)
    (hF : ContDiffAt ℝ K (fun q : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × ℝ × ℝ ↦
        F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (Y (0, x₀), partialSnd Y (0, x₀), partialSnd (partialSnd Y) (0, x₀), 0, x₀))
    (hM : ∀ τ ∈ uIoo 0 s, |iteratedDeriv (K + 1) (fun t ↦ Y (t, x₀) j) τ| ≤ M) :
    |Y (s, x₀) j - paperAlgTaylorEval F g K x₀ j s| ≤ M * |s| ^ (K + 1) / ((K + 1)! : ℝ) := by
  rw [isFirstOrderPDESolutionOn_def] at hsol
  rw [paperAlgTaylorEval_def, paperAlgJet_def]
  exact TaylorJet.abs_sub_eval_ckJetIter_le hΩ F g Y x₀ s M j hseg hY
    (fun x hx ↦ hsol.1 x (hD x hx)) hsol.2 hF hM

end Papers.arxiv_2210_00518
