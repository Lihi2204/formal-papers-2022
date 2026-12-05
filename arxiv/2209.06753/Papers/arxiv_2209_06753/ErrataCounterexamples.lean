module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua W. Moore, Trevor C. Dale, Thomas E.
   Woolley, "Modelling polarity-driven laminar patterns in bilayer tissues with mixed signalling
   mechanisms", arXiv:2209.06753v1, https://arxiv.org/abs/2209.06753. Original paper copyright (c)
   2022 Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2209_06753.BilayerModel

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Steady-State and Contraction Sharpness Counterexamples for Bilayer IO Systems

This module constructs explicit finite-dimensional counterexamples on the canonical `IOSystem` and
connectivity matrix carriers from `Papers.«arxiv-2209.06753».BilayerModel` under standard Lean
axioms, establishing sharpness boundaries for the Section 2.2 steady-state and contraction claims
in `arXiv:2209.06753v1` (monotone-dynamics and interwoven-product counterexamples live in
`Papers.«arxiv-2209.06753».ErrataMonotoneCounterexamples`):

1. Converse steady-state correspondence (`counterexample_lemma_aux_ss_injective`).
2. Intracellular root and homogeneous steady-state uniqueness
   (`counterexample_lemma_exist_uni_HSS_invertible_jacobian`,
   `counterexample_lemma_exist_uni_HSS_multiple_hss`).
3. The `k = 1` Lipschitz contraction boundary (`counterexample_remark_lipschitz_one`).

## Main declarations

* `Papers.«arxiv-2209.06753».counterexample_lemma_aux_ss_injective`
* `Papers.«arxiv-2209.06753».counterexample_lemma_exist_uni_HSS_invertible_jacobian`
* `Papers.«arxiv-2209.06753».counterexample_lemma_exist_uni_HSS_multiple_hss`
* `Papers.«arxiv-2209.06753».counterexample_remark_lipschitz_one`

## Source correspondence

* `arXiv:2209.06753v1`, Section 2.2 (`\label{sec:large_Scale_instability}`, lines 355–413):
  Lemma 2.1 (`\label{lemma:aux_ss}`, line 372), Lemma 2.2 (`\label{lemma:exist_and_uni_HSS}`,
  lines 378 & 385–405), Remark 2.1 (lines 407–413).

## Formalization notes

* Lemma 2.1 (`arXiv:2209.06753v1`, line 372): injectivity of `S` does not rule out steady states
  of the IO system outside the image of `S` when `r < n`.
* Lemma 2.2 (`arXiv:2209.06753v1`, lines 378 & 385–405): row-wise scalar MVT evaluates rows of
  `∂f/∂x` at distinct intermediate points; neither fixed-`u₀` roots nor homogeneous steady states
  are unique without stronger monotonicity or contraction hypotheses.
* Remark 2.1 (`arXiv:2209.06753v1`, line 408): Lipschitz constant `k = 1` lies outside the Banach
  contraction regime `k ∈ [0, 1)`.
-/

public section

namespace Papers.arxiv_2209_06753

open Matrix Filter Set
open scoped Kronecker Matrix NNReal ContDiff Topology

/-! ### Shared matrix and scalar helpers -/

section SharedHelpers

private def swapTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

private lemma isIrreducible_pos_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j : Fin 2, 0 < M i j) : M.IsIrreducible := by
  refine ⟨fun i j ↦ (h i j).le, fun i j ↦ ?_⟩
  let _ := Matrix.toQuiver M
  exact ⟨(@Quiver.Hom.toPath _ (Matrix.toQuiver M) i j (PLift.up (h i j))), by simp⟩

private lemma isConnectivityMatrix_swapTwo : IsConnectivityMatrix swapTwoMatrix := by
  rw [isConnectivityMatrix_iff]
  have hnn : ∀ i j : Fin 2, 0 ≤ swapTwoMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [swapTwoMatrix]
  refine ⟨Matrix.mem_rowStochastic.mpr ⟨hnn, ?_⟩, ?_, hnn, ?_⟩
  · ext i; fin_cases i <;> norm_num [swapTwoMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · let _ := Matrix.toQuiver swapTwoMatrix
    have hedge : ∀ a b : Fin 2, a ≠ b → @Quiver.Hom (Fin 2) (Matrix.toQuiver swapTwoMatrix) a b :=
      fun a b h ↦ PLift.up (by fin_cases a <;> fin_cases b <;> simp_all [swapTwoMatrix])
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨((hedge 0 1 (by decide)).toPath).comp (hedge 1 0 (by decide)).toPath, by simp⟩
    · exact ⟨(hedge 0 1 (by decide)).toPath, by simp⟩
    · exact ⟨(hedge 1 0 (by decide)).toPath, by simp⟩
    · exact ⟨((hedge 1 0 (by decide)).toPath).comp (hedge 0 1 (by decide)).toPath, by simp⟩

private lemma swapTwo_rowSum : swapTwoMatrix *ᵥ 1 = 1 :=
  (Matrix.mem_rowStochastic.mp (isConnectivityMatrix_iff.mp isConnectivityMatrix_swapTwo).1).2

private lemma neg_two_lt_arctan (x : ℝ) : -2 < Real.arctan x := by
  linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four]

private lemma arctan_lt_two (x : ℝ) : Real.arctan x < 2 := by
  linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]

private lemma pi_fin_one_nonneg_norm_le {φ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hpos : ∀ t, 0 < φ t) (hlt : ∀ t, φ t ≤ B) (u : Fin 1 → ℝ) :
    0 ≤ (fun v : Fin 1 → ℝ ↦ ![φ (v 0)]) u ∧
      ‖(fun v : Fin 1 → ℝ ↦ ![φ (v 0)]) u‖ ≤ B := by
  refine ⟨fun j ↦ by fin_cases j; exact (hpos _).le, ?_⟩
  rw [pi_norm_le_iff_of_nonneg hB]
  intro j; fin_cases j
  simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos (hpos _)]
  exact hlt _

private lemma contDiff_coord {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} (i : ι) :
    ContDiff ℝ n (fun x : ι → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff

private lemma hasFDerivAt_mulVecLin_iff {ι κ : Type*} [Fintype ι] [Finite κ]
    {g : (ι → ℝ) → κ → ℝ} {J : Matrix κ ι ℝ} {x : ι → ℝ} :
    HasFDerivAt g (LinearMap.toContinuousLinearMap J.mulVecLin) x ↔
      ∀ i : κ, HasFDerivAt (fun y ↦ g y i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (LinearMap.toContinuousLinearMap J.mulVecLin)) x := by
  have := Fintype.ofFinite κ
  have hL : LinearMap.toContinuousLinearMap J.mulVecLin =
      ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp
        (LinearMap.toContinuousLinearMap J.mulVecLin) := by ext v i; rfl
  conv_lhs => rw [hL]
  exact hasFDerivAt_pi

private lemma hasDerivAt_ite_pos {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (s : ℝ) :
    HasDerivAt (fun x ↦ if 0 < x then f x else 0) (if 0 < s then f' s else 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.mono (Iio_mem_nhds hs) fun x hx ↦ by simp [not_lt.mpr hx.le]
    · simp [not_lt.mpr hs.le]
  · simp only [lt_irrefl, ↓reduceIte]
    have h0 := hasDerivAt_iff_isLittleO_nhds_zero.mp (hf'0 ▸ hf 0)
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
      (Asymptotics.isLittleO_iff.mp h0 hc).mono fun h hh ↦ ?_
    simp only [zero_add, lt_irrefl, ↓reduceIte, sub_zero, smul_zero, hf0] at hh ⊢
    split_ifs
    · exact hh
    · simpa using mul_nonneg hc.le (norm_nonneg h)
  · refine ((hf s).congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.mono (Ioi_mem_nhds hs) fun x hx ↦ by simp [hx]
    · simp [hs]

private lemma continuous_ite_pos {h : ℝ → ℝ} (hh : Continuous h) (h0 : h 0 = 0) :
    Continuous (fun x : ℝ ↦ if 0 < x then h x else 0) := by
  rw [continuous_iff_continuousAt]; intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) s).congr
      (Filter.Eventually.mono (Iio_mem_nhds hs) fun x hx ↦ by simp [not_lt.mpr hx.le])
  · rw [ContinuousAt, ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl _ h)),
      tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto h (𝓝 0) (𝓝 0) := by
      simpa [h0] using (hh.continuousAt (x := 0)).tendsto
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hlim)
    split_ifs <;> simp
  · exact hh.continuousAt.congr
      (Filter.Eventually.mono (Ioi_mem_nhds hs) fun x hx ↦ by simp [hx])

private def scalarRelaySystem (φ : ℝ → ℝ) : IOSystem (Fin 1) (Fin 1) :=
  { f := fun x u ↦ ![-x 0 + φ (u 0)]
    h := fun x ↦ x }

private lemma scalarRelaySystem_core {φ : ℝ → ℝ} (hcd : ContDiff ℝ 2 φ) (hmono : StrictMono φ) :
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ swapTwoMatrix
    let sys := scalarRelaySystem φ
    let S : (Fin 1 → ℝ) → Fin 1 → ℝ := fun u ↦ ![φ (u 0)]
    IsConnectivityMatrix (W 0) ∧
    ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ sys.f p.1 p.2) ∧
    ContDiff ℝ 2 sys.h ∧
    ContDiff ℝ 2 S ∧
    Function.Injective S ∧
    (∀ u x, sys.f x u = 0 ↔ x = S u) ∧
    (∀ c, φ c = c → sys.IsHomogeneousSteadyState W ![c]) ∧
    (∀ u x, HasFDerivAt (fun y ↦ sys.f y u)
      (LinearMap.toContinuousLinearMap (-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin) x) := by
  intro W sys S
  have hW_row : ∀ j : Fin 1, W j *ᵥ 1 = 1 := fun _ ↦ swapTwo_rowSum
  refine ⟨isConnectivityMatrix_swapTwo, ?_, contDiff_id, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_pi]; intro i; fin_cases i
    exact ((contDiff_coord (0 : Fin 1)).comp contDiff_fst).neg.add
      (hcd.comp ((contDiff_coord (0 : Fin 1)).comp contDiff_snd))
  · rw [contDiff_pi]; intro i; fin_cases i; exact hcd.comp (contDiff_coord (0 : Fin 1))
  · intro u₁ u₂ h; ext j; fin_cases j; exact hmono.injective (by simpa [S] using congr_fun h 0)
  · intro u x; constructor
    · intro h; ext i; fin_cases i
      have h0 := congr_fun h 0
      simp only [sys, scalarRelaySystem, Pi.zero_apply, Matrix.cons_val_zero] at h0
      simp only [S, Fin.zero_eta, Matrix.cons_val_zero]; linarith
    · rintro rfl; ext i; fin_cases i; simp [sys, scalarRelaySystem, S]
  · intro c hc
    rw [sys.isHomogeneousSteadyState_iff_f_eq_zero hW_row]
    ext i; fin_cases i; simp [sys, scalarRelaySystem, hc]
  · intro u x; rw [hasFDerivAt_mulVecLin_iff]; intro i; fin_cases i
    refine (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)).neg.add_const
      (φ (u 0))).congr_fderiv ?_
    ext v; simp

end SharedHelpers

/-! ### 1. Converse steady-state correspondence -/

section CounterexampleLemmaAuxSS

private noncomputable def arctanShift (t : ℝ) : ℝ := Real.arctan t + 2

private lemma arctanShift_pos (t : ℝ) : 0 < arctanShift t := by
  unfold arctanShift; linarith [neg_two_lt_arctan t]

private lemma arctanShift_lt_four (t : ℝ) : arctanShift t < 4 := by
  unfold arctanShift; linarith [arctan_lt_two t]

private lemma strictMono_arctanShift : StrictMono arctanShift :=
  fun _ _ h ↦ by unfold arctanShift; linarith [Real.arctan_strictMono h]

private lemma contDiff_arctanShift : ContDiff ℝ 2 arctanShift :=
  (Real.contDiff_arctan (n := 2)).add contDiff_const

/-- **Sharpness counterexample to converse steady-state correspondence**: with `Cell = Fin 2`,
`State = Fin 2`, `Chan = Fin 1` (`1 ≤ r < n`), symmetric row-stochastic irreducible `W 0`, smooth
(`C^2`) nonnegative kinetics `f` and bounded positive output `h`, globally injective `C^2`
steady-state branch `S : (Fin 1 → ℝ) → (Fin 2 → ℝ)` with `f(S u, u) = 0`, `T u = h(S u)`, and
Hurwitz-stable intracellular Jacobians `∂f/∂x = diag(-1, -2)` certified via `HasFDerivAt` on both
steady-state branches (`S u` and `xStar`), there exists a nonnegative homogeneous steady state `x*`
(`0 ≤ x*`) whose input `u* = ![u₀]` fails
`auxiliaryMap W T (homogeneousVec (Fin 2) u*) = homogeneousVec (Fin 2) u*`. -/
theorem counterexample_lemma_aux_ss_injective :
    ∃ (W : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (sys : IOSystem (Fin 2) (Fin 1))
      (S : (Fin 1 → ℝ) → Fin 2 → ℝ) (T : (Fin 1 → ℝ) → Fin 1 → ℝ)
      (xStar : Fin 2 → ℝ) (uStar : Fin 1 → ℝ),
      IsConnectivityMatrix (W 0) ∧
      ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ sys.f p.1 p.2) ∧
      ContDiff ℝ 2 sys.h ∧
      ContDiff ℝ 2 S ∧
      ContDiff ℝ 2 T ∧
      (∀ x, 0 ≤ sys.h x ∧ ‖sys.h x‖ ≤ 4) ∧
      (∀ u, 0 ≤ T u ∧ ‖T u‖ ≤ 4) ∧
      Function.Injective S ∧
      (∀ u, 0 ≤ S u) ∧
      (∀ u, sys.f (S u) u = 0) ∧
      (∀ u, T u = sys.h (S u)) ∧
      (Matrix.diagonal ![-1, -2]).IsHurwitzStable ∧
      (∀ u, HasFDerivAt (fun y ↦ sys.f y u)
        (LinearMap.toContinuousLinearMap (Matrix.diagonal ![-1, -2]).mulVecLin) (S u)) ∧
      HasFDerivAt (fun y ↦ sys.f y uStar)
        (LinearMap.toContinuousLinearMap (Matrix.diagonal ![-1, -2]).mulVecLin) xStar ∧
      0 ≤ xStar ∧
      0 ≤ uStar ∧
      sys.IsHomogeneousSteadyState W xStar ∧
      sys.inputVec W (homogeneousVec (Fin 2) xStar) = homogeneousVec (Fin 2) uStar ∧
      auxiliaryMap W T (homogeneousVec (Fin 2) uStar) ≠ homogeneousVec (Fin 2) uStar := by
  let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ swapTwoMatrix
  let sys : IOSystem (Fin 2) (Fin 1) :=
    { f := fun x u ↦ ![arctanShift (u 0) - x 0, -x 1 * (x 1 - 1) * (x 1 - 2)]
      h := fun x ↦ ![arctanShift (x 0 + x 1)] }
  let S : (Fin 1 → ℝ) → Fin 2 → ℝ := fun u ↦ ![arctanShift (u 0), 0]
  let T : (Fin 1 → ℝ) → Fin 1 → ℝ := fun u ↦ ![arctanShift (arctanShift (u 0))]
  let g : ℝ → ℝ := fun t ↦ arctanShift (arctanShift t + 2) - t
  have hg_cont : Continuous g :=
    (contDiff_arctanShift.continuous.comp
      (contDiff_arctanShift.continuous.add continuous_const)).sub continuous_id
  have hg4 : g 4 ≤ 0 := by unfold g; linarith [arctanShift_lt_four (arctanShift 4 + 2)]
  have hg0 : 0 ≤ g 0 := by unfold g; linarith [arctanShift_pos (arctanShift 0 + 2)]
  obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 4 by norm_num)
    hg_cont.continuousOn ⟨hg4, hg0⟩
  have hu₀_fix : arctanShift (arctanShift u₀ + 2) = u₀ := sub_eq_zero.mp hu₀_eq
  let xStar : Fin 2 → ℝ := ![arctanShift u₀, 2]
  let uStar : Fin 1 → ℝ := ![u₀]
  have hW_row : ∀ j : Fin 1, W j *ᵥ 1 = 1 := fun _ ↦ swapTwo_rowSum
  have hf_cd : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ sys.f p.1 p.2) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact (contDiff_arctanShift.comp ((contDiff_coord (0 : Fin 1)).comp contDiff_snd)).sub
        ((contDiff_coord (0 : Fin 2)).comp contDiff_fst)
    · have hx1 : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ p.1 1) :=
        (contDiff_coord (1 : Fin 2)).comp contDiff_fst
      exact (hx1.neg.mul (hx1.sub contDiff_const)).mul (hx1.sub contDiff_const)
  have hf_deriv : ∀ u (x : Fin 2 → ℝ), x 1 = 0 ∨ x 1 = 2 →
      HasFDerivAt (fun y ↦ sys.f y u)
        (LinearMap.toContinuousLinearMap (Matrix.diagonal ![-1, -2]).mulVecLin) x :=
    fun u x hx1 ↦ by
    rw [hasFDerivAt_mulVecLin_iff]; intro i
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    fin_cases i
    · refine ((hasFDerivAt_const (arctanShift (u 0)) x).sub p0.hasFDerivAt).congr_fderiv ?_
      ext v; simp [p0, Matrix.mulVec_diagonal]
    · have h1 := p1.hasFDerivAt (x := x)
      refine ((h1.neg.mul (h1.sub_const 1)).mul (h1.sub_const 2)).congr_fderiv ?_
      ext v; change _ = (Matrix.diagonal ![-1, -2] *ᵥ v) 1
      rcases hx1 with hx0 | hx2
      · simp [p1, hx0, Matrix.mulVec_diagonal]
      · simp [p1, hx2, Matrix.mulVec_diagonal]; norm_num
  have hh_cd : ContDiff ℝ 2 sys.h := by
    rw [contDiff_pi]; intro j; fin_cases j
    exact contDiff_arctanShift.comp
      ((contDiff_coord (0 : Fin 2)).add (contDiff_coord (1 : Fin 2)))
  have hS_cd : ContDiff ℝ 2 S := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_arctanShift.comp (contDiff_coord (0 : Fin 1))
    · exact contDiff_const
  have hT_cd : ContDiff ℝ 2 T := by
    rw [contDiff_pi]; intro j; fin_cases j
    exact contDiff_arctanShift.comp (contDiff_arctanShift.comp (contDiff_coord (0 : Fin 1)))
  have haux_ne :
      auxiliaryMap W T (homogeneousVec (Fin 2) uStar) ≠ homogeneousVec (Fin 2) uStar := by
    intro heq
    have h0 := congr_fun heq (0, 0)
    rw [auxiliaryMap_homogeneousVec hW_row] at h0
    simp only [homogeneousVec_apply, T, uStar, Matrix.cons_val_zero] at h0
    linarith [strictMono_arctanShift (show arctanShift u₀ < arctanShift u₀ + 2 by linarith),
      hu₀_fix]
  refine ⟨W, sys, S, T, xStar, uStar, isConnectivityMatrix_swapTwo, hf_cd, hh_cd, hS_cd, hT_cd,
    fun x ↦ ⟨fun j ↦ by fin_cases j; exact (arctanShift_pos _).le,
      by rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro j; fin_cases j
         simp [sys, Real.norm_eq_abs, abs_of_pos (arctanShift_pos _), (arctanShift_lt_four _).le]⟩,
    pi_fin_one_nonneg_norm_le (by norm_num) (fun _ ↦ arctanShift_pos _)
      (fun _ ↦ (arctanShift_lt_four _).le),
    fun u₁ u₂ h ↦ by
      ext j; fin_cases j
      exact strictMono_arctanShift.injective (by simpa [S] using congr_fun h 0),
    fun u i ↦ by
      fin_cases i
      · exact (arctanShift_pos _).le
      · simp [S],
    fun u ↦ by ext i; fin_cases i <;> simp [sys, S],
    fun u ↦ by ext j; fin_cases j; simp [sys, S, T],
    by rw [Matrix.isHurwitzStable_diagonal_iff]; intro i; fin_cases i <;> norm_num,
    fun u ↦ hf_deriv u (S u) (Or.inl (by simp [S])),
    hf_deriv uStar xStar (Or.inr (by simp [xStar])),
    fun i ↦ by
      fin_cases i
      · exact (arctanShift_pos _).le
      · norm_num [xStar],
    fun j ↦ by fin_cases j; exact hu₀_mem.1,
    (sys.isHomogeneousSteadyState_iff_f_eq_zero hW_row xStar).mpr
      (by ext i; fin_cases i <;> simp [sys, xStar, hu₀_fix]), ?_, haux_ne⟩
  rw [sys.inputVec_homogeneousVec hW_row]
  ext ⟨_, j⟩; fin_cases j; simp [sys, xStar, uStar, hu₀_fix]

end CounterexampleLemmaAuxSS

/-! ### 2. Intracellular root and homogeneous steady-state uniqueness boundaries -/

section CounterexampleLemmaExistUniHSS

private noncomputable def expTrigSystem : IOSystem (Fin 2) (Fin 1) where
  f x u := ![Real.exp (x 0) * Real.cos (x 1) - (1 + arctanShift (u 0)),
    Real.exp (x 0) * Real.sin (x 1)]
  h x := ![arctanShift (x 0)]

private noncomputable def expTrigBranch (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![Real.log (1 + arctanShift (u 0)), 0]

private noncomputable def expTrigTransfer (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  ![arctanShift (Real.log (1 + arctanShift (u 0)))]

private noncomputable def expTrigJac (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.exp (x 0) * Real.cos (x 1), -(Real.exp (x 0) * Real.sin (x 1))],
    ![Real.exp (x 0) * Real.sin (x 1), Real.exp (x 0) * Real.cos (x 1)]]

private noncomputable def expTrigBox : Set (Fin 2 → ℝ) := Set.Icc ![0, 0] ![2, 2 * Real.pi]

private lemma one_add_arctanShift_pos (t : ℝ) : 0 < 1 + arctanShift t := by
  linarith [arctanShift_pos t]

private lemma log_one_add_arctanShift_mem (t : ℝ) :
    0 ≤ Real.log (1 + arctanShift t) ∧ Real.log (1 + arctanShift t) ≤ 2 := by
  refine ⟨Real.log_nonneg (by linarith [arctanShift_pos t]), ?_⟩
  rw [Real.log_le_iff_le_exp (one_add_arctanShift_pos t)]
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hsq : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    have : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hexp2 : (5 : ℝ) < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  linarith [arctanShift_lt_four t]

private lemma expTrigSystem_contDiff :
    ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ expTrigSystem.f p.1 p.2) ∧
    ContDiff ℝ 2 expTrigSystem.h ∧
    ContDiff ℝ 2 expTrigBranch ∧
    ContDiff ℝ 2 expTrigTransfer := by
  have hf : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ expTrigSystem.f p.1 p.2) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact ((Real.contDiff_exp.comp ((contDiff_coord 0).comp contDiff_fst)).mul
        (Real.contDiff_cos.comp ((contDiff_coord 1).comp contDiff_fst))).sub
        (contDiff_const.add (contDiff_arctanShift.comp ((contDiff_coord 0).comp contDiff_snd)))
    · exact (Real.contDiff_exp.comp ((contDiff_coord 0).comp contDiff_fst)).mul
        (Real.contDiff_sin.comp ((contDiff_coord 1).comp contDiff_fst))
  have hh : ContDiff ℝ 2 expTrigSystem.h := by
    rw [contDiff_pi]; intro j; fin_cases j
    exact contDiff_arctanShift.comp (contDiff_coord 0)
  have hS : ContDiff ℝ 2 expTrigBranch := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact (contDiff_const.add (contDiff_arctanShift.comp (contDiff_coord 0))).log
        fun u ↦ (one_add_arctanShift_pos (u 0)).ne'
    · exact contDiff_const
  have hT : ContDiff ℝ 2 expTrigTransfer := by
    rw [contDiff_pi]; intro j; fin_cases j
    exact contDiff_arctanShift.comp
      ((contDiff_const.add (contDiff_arctanShift.comp (contDiff_coord 0))).log
        fun u ↦ (one_add_arctanShift_pos (u 0)).ne')
  exact ⟨hf, hh, hS, hT⟩

private lemma expTrigSystem_deriv_unit (u : Fin 1 → ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y ↦ expTrigSystem.f y u)
      (LinearMap.toContinuousLinearMap (expTrigJac x).mulVecLin) x ∧
    IsUnit (expTrigJac x) := by
  have hderiv : HasFDerivAt (fun y ↦ expTrigSystem.f y u)
      (LinearMap.toContinuousLinearMap (expTrigJac x).mulVecLin) x := by
    rw [hasFDerivAt_mulVecLin_iff]; intro i
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    fin_cases i
    · refine (((p0.hasFDerivAt (x := x)).exp.mul
        (p1.hasFDerivAt (x := x)).cos).sub_const (1 + arctanShift (u 0))).congr_fderiv ?_
      ext v; simp [p0, p1, expTrigJac, dotProduct, Fin.sum_univ_two]; ring
    · refine ((p0.hasFDerivAt (x := x)).exp.mul (p1.hasFDerivAt (x := x)).sin).congr_fderiv ?_
      ext v; simp [p0, p1, expTrigJac, dotProduct, Fin.sum_univ_two]; ring
  have hunit : IsUnit (expTrigJac x) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hdet : (expTrigJac x).det = Real.exp (x 0) * Real.exp (x 0) *
        (Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2) := by
      simp only [expTrigJac, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    rw [hdet, Real.cos_sq_add_sin_sq, mul_one]
    exact mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  exact ⟨hderiv, hunit⟩

private lemma expTrig_h_bound (x : Fin 2 → ℝ) :
    0 ≤ expTrigSystem.h x ∧ ‖expTrigSystem.h x‖ ≤ 4 :=
  pi_fin_one_nonneg_norm_le (by norm_num) (fun _ ↦ arctanShift_pos _)
    (fun _ ↦ (arctanShift_lt_four _).le) ![x 0]

private lemma expTrig_T_bound (u : Fin 1 → ℝ) :
    0 ≤ expTrigTransfer u ∧ ‖expTrigTransfer u‖ ≤ 4 :=
  pi_fin_one_nonneg_norm_le (by norm_num) (fun _ ↦ arctanShift_pos _)
    (fun _ ↦ (arctanShift_lt_four _).le) ![Real.log (1 + arctanShift (u 0))]

private lemma expTrigBranch_inj : Function.Injective expTrigBranch := fun u₁ u₂ h ↦ by
  ext j; fin_cases j
  have h0 := congr_fun h 0
  simp only [expTrigBranch, Matrix.cons_val_zero] at h0
  have hexp := congr_arg Real.exp h0
  rw [Real.exp_log (one_add_arctanShift_pos _),
    Real.exp_log (one_add_arctanShift_pos _)] at hexp
  dsimp; exact strictMono_arctanShift.injective (by linarith)

private lemma expTrigBranch_nonneg (u : Fin 1 → ℝ) : 0 ≤ expTrigBranch u := fun i ↦ by
  fin_cases i
  · exact (log_one_add_arctanShift_mem (u 0)).1
  · simp [expTrigBranch]

private lemma expTrigBranch_zero (u : Fin 1 → ℝ) : expTrigSystem.f (expTrigBranch u) u = 0 := by
  ext i; fin_cases i <;>
    simp [expTrigSystem, expTrigBranch, Real.exp_log (one_add_arctanShift_pos (u 0))]

private lemma expTrigTransfer_eq (u : Fin 1 → ℝ) :
    expTrigTransfer u = expTrigSystem.h (expTrigBranch u) := by
  ext j; fin_cases j; simp [expTrigSystem, expTrigBranch, expTrigTransfer]

private lemma expTrigBox_interior_nonempty : (interior expTrigBox).Nonempty := by
  refine ⟨![1, Real.pi], mem_interior.mpr ⟨Set.univ.pi fun i ↦ Set.Ioo ((![0, 0] : Fin 2 → ℝ) i)
    ((![2, 2 * Real.pi] : Fin 2 → ℝ) i), ?_, isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo,
    fun i _ ↦ by fin_cases i <;> simp [Real.pi_pos]⟩⟩
  intro z hz; exact ⟨fun i ↦ (hz i (Set.mem_univ i)).1.le, fun i ↦ (hz i (Set.mem_univ i)).2.le⟩

private lemma expTrigBox_nonneg : ∀ x ∈ expTrigBox, 0 ≤ x := fun _ hx i ↦ by
  have h0 := hx.1 i; fin_cases i <;> simpa using h0

private lemma expTrig_roots_in_box :
    let u₀ : Fin 1 → ℝ := ![0]
    let s₀ : ℝ := Real.log (1 + arctanShift 0)
    let x₁ : Fin 2 → ℝ := ![s₀, 0]
    let x₂ : Fin 2 → ℝ := ![s₀, 2 * Real.pi]
    0 ≤ u₀ ∧ x₁ ∈ expTrigBox ∧ x₂ ∈ expTrigBox ∧ x₁ ≠ x₂ ∧
      expTrigSystem.f x₁ u₀ = 0 ∧ expTrigSystem.f x₂ u₀ = 0 := by
  intro u₀ s₀ x₁ x₂
  obtain ⟨hs₀_nn, hs₀_le⟩ := log_one_add_arctanShift_mem 0
  refine ⟨fun j ↦ by fin_cases j; simp [u₀],
    ⟨fun i ↦ by fin_cases i <;> simp [x₁, s₀, hs₀_nn], fun i ↦ by
      fin_cases i
      · simpa [x₁, s₀] using hs₀_le
      · simp only [x₁, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity⟩,
    ⟨fun i ↦ by
      fin_cases i
      · simpa [x₂, s₀] using hs₀_nn
      · simp only [x₂, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity,
     fun i ↦ by fin_cases i <;> simp [x₂, s₀, hs₀_le]⟩,
    fun h ↦ by have h1 := congr_fun h 1
               simp only [x₁, x₂, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
               linarith [Real.pi_pos],
    by ext i; fin_cases i <;>
         simp [expTrigSystem, x₁, u₀, s₀, Real.exp_log (one_add_arctanShift_pos 0)],
    by ext i; fin_cases i <;>
         simp [expTrigSystem, x₂, u₀, s₀, Real.exp_log (one_add_arctanShift_pos 0)]⟩

/-- **Sharpness counterexample (part a) for intracellular root uniqueness**: in a full `C^2`
two-cell `IOSystem` with irreducible connectivity matrix `W`, bounded positive output `h`, and
globally injective `C^2` steady-state branch `S`, on the full-dimensional convex nonnegative box
`X = [0, 2] × [0, 2π] ⊆ {x | 0 ≤ x}` (with `(interior X).Nonempty`), an everywhere-invertible
intracellular Jacobian `∂f/∂x` (`det (Jf x) = exp (2 x₀) > 0`) does not prevent two distinct roots
`x₁ ≠ x₂` in `X` of `f(·, u₀) = 0` at `u₀ = ![0] ≥ 0`. -/
theorem counterexample_lemma_exist_uni_HSS_invertible_jacobian :
    ∃ (W : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (sys : IOSystem (Fin 2) (Fin 1))
      (S : (Fin 1 → ℝ) → Fin 2 → ℝ) (T : (Fin 1 → ℝ) → Fin 1 → ℝ)
      (X : Set (Fin 2 → ℝ)) (Jf : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (u₀ : Fin 1 → ℝ) (x₁ x₂ : Fin 2 → ℝ),
      IsConnectivityMatrix (W 0) ∧
      ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ sys.f p.1 p.2) ∧
      ContDiff ℝ 2 sys.h ∧
      ContDiff ℝ 2 S ∧
      ContDiff ℝ 2 T ∧
      (∀ x, 0 ≤ sys.h x ∧ ‖sys.h x‖ ≤ 4) ∧
      (∀ u, 0 ≤ T u ∧ ‖T u‖ ≤ 4) ∧
      Function.Injective S ∧
      (∀ u, 0 ≤ S u) ∧
      (∀ u, sys.f (S u) u = 0) ∧
      (∀ u, T u = sys.h (S u)) ∧
      Convex ℝ X ∧
      (interior X).Nonempty ∧
      (∀ x ∈ X, 0 ≤ x) ∧
      0 ≤ u₀ ∧
      (∀ u x, HasFDerivAt (fun y ↦ sys.f y u)
        (LinearMap.toContinuousLinearMap (Jf x).mulVecLin) x) ∧
      (∀ x, IsUnit (Jf x)) ∧
      x₁ ∈ X ∧ x₂ ∈ X ∧ x₁ ≠ x₂ ∧
      sys.f x₁ u₀ = 0 ∧ sys.f x₂ u₀ = 0 := by
  let s₀ : ℝ := Real.log (1 + arctanShift 0)
  have hcd := expTrigSystem_contDiff
  have hroots := expTrig_roots_in_box
  exact ⟨fun _ ↦ swapTwoMatrix, expTrigSystem, expTrigBranch, expTrigTransfer, expTrigBox,
    expTrigJac, ![0], ![s₀, 0], ![s₀, 2 * Real.pi],
    isConnectivityMatrix_swapTwo, hcd.1, hcd.2.1, hcd.2.2.1, hcd.2.2.2,
    expTrig_h_bound, expTrig_T_bound, expTrigBranch_inj, expTrigBranch_nonneg,
    expTrigBranch_zero, expTrigTransfer_eq, convex_Icc _ _, expTrigBox_interior_nonempty,
    expTrigBox_nonneg, hroots.1, fun u x ↦ (expTrigSystem_deriv_unit u x).1,
    fun x ↦ (expTrigSystem_deriv_unit ![0] x).2,
    hroots.2.1, hroots.2.2.1, hroots.2.2.2.1, hroots.2.2.2.2.1, hroots.2.2.2.2.2⟩

private noncomputable def arctanBistable (t : ℝ) : ℝ :=
  4 + (4 / Real.pi) * Real.arctan (t - 4)

/-- **Sharpness counterexample (part b) for homogeneous steady-state uniqueness**: even when
`f(·, u) = 0` has a unique intracellular root `x = S(u)`, `S` is globally injective, `∂f/∂x = -I`
is Hurwitz-stable and invertible everywhere, and `T` is `C^2`, bounded, positive, and strictly
increasing, the system admits two distinct nonnegative homogeneous steady states `![3]` and
`![4]`. -/
theorem counterexample_lemma_exist_uni_HSS_multiple_hss :
    ∃ (W : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (sys : IOSystem (Fin 1) (Fin 1))
      (S T : (Fin 1 → ℝ) → Fin 1 → ℝ) (x₁ x₂ : Fin 1 → ℝ),
      IsConnectivityMatrix (W 0) ∧
      ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ sys.f p.1 p.2) ∧
      ContDiff ℝ 2 sys.h ∧
      ContDiff ℝ 2 S ∧
      ContDiff ℝ 2 T ∧
      (∀ u, 0 ≤ T u ∧ ‖T u‖ ≤ 6) ∧
      Function.Injective S ∧
      (∀ u x, sys.f x u = 0 ↔ x = S u) ∧
      (∀ u, T u = sys.h (S u)) ∧
      ((-1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable ∧
      (∀ u x, HasFDerivAt (fun y ↦ sys.f y u)
        (LinearMap.toContinuousLinearMap (-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin) x) ∧
      0 ≤ x₁ ∧ 0 ≤ x₂ ∧ x₁ ≠ x₂ ∧
      sys.IsHomogeneousSteadyState W x₁ ∧
      sys.IsHomogeneousSteadyState W x₂ := by
  have hc_pos : (0 : ℝ) < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hcd : ContDiff ℝ 2 arctanBistable :=
    contDiff_const.add (contDiff_const.mul ((Real.contDiff_arctan (n := 2)).comp
      (contDiff_id.sub contDiff_const)))
  have hmono : StrictMono arctanBistable := fun _ _ h ↦ by
    unfold arctanBistable
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (Real.arctan_strictMono (sub_lt_sub_right h 4)) hc_pos) 4
  have hcore := scalarRelaySystem_core hcd hmono
  have hpos : ∀ t, 0 < arctanBistable t := fun t ↦ by
    have hlt := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan (t - 4)) hc_pos
    have heq : 4 / Real.pi * -(Real.pi / 2) = -2 := by field_simp [Real.pi_ne_zero]; ring
    unfold arctanBistable; linarith
  have hlt : ∀ t, arctanBistable t ≤ 6 := fun t ↦ by
    have hlt' := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (t - 4)) hc_pos
    have heq : 4 / Real.pi * (Real.pi / 2) = 2 := by field_simp [Real.pi_ne_zero]; ring
    unfold arctanBistable; linarith
  have hfix3 : arctanBistable 3 = 3 := by
    unfold arctanBistable
    rw [show (3 : ℝ) - 4 = -1 by norm_num, Real.arctan_neg, Real.arctan_one]
    field_simp [Real.pi_ne_zero]; ring
  exact ⟨fun _ ↦ swapTwoMatrix, scalarRelaySystem arctanBistable,
    fun u ↦ ![arctanBistable (u 0)], fun u ↦ ![arctanBistable (u 0)], ![3], ![4],
    hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.1,
    pi_fin_one_nonneg_norm_le (by norm_num) hpos hlt,
    hcore.2.2.2.2.1, hcore.2.2.2.2.2.1, fun _ ↦ rfl, Matrix.isHurwitzStable_neg_one,
    hcore.2.2.2.2.2.2.2,
    fun i ↦ by fin_cases i; norm_num, fun i ↦ by fin_cases i; norm_num,
    fun h ↦ by have h0 := congr_fun h 0; norm_num at h0,
    hcore.2.2.2.2.2.2.1 3 hfix3, hcore.2.2.2.2.2.2.1 4 (by simp [arctanBistable])⟩

end CounterexampleLemmaExistUniHSS

/-! ### 3. Lipschitz constant `k = 1` contraction boundary -/

section CounterexampleRemarkLipschitzOne

private noncomputable def arctanTail (s : ℝ) : ℝ :=
  if 0 < s then Real.arctan s - s else 0

private noncomputable def arctanTailDeriv (s : ℝ) : ℝ :=
  if 0 < s then -(s ^ 2 / (1 + s ^ 2)) else 0

private lemma hasDerivAt_arctanTail (s : ℝ) :
    HasDerivAt arctanTail (arctanTailDeriv s) s := by
  unfold arctanTail arctanTailDeriv
  exact hasDerivAt_ite_pos (f := fun x ↦ Real.arctan x - x)
    (f' := fun x ↦ -(x ^ 2 / (1 + x ^ 2))) (fun x ↦ by
      refine ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).congr_deriv ?_
      have hp : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp; ring) (by simp) (by simp) s

private lemma contDiff_arctanTail : ContDiff ℝ 2 arctanTail := by
  let d2 : ℝ → ℝ := fun s ↦ if 0 < s then -2 * s / (1 + s ^ 2) ^ 2 else 0
  have hd2 : ∀ s, HasDerivAt arctanTailDeriv (d2 s) s := fun s ↦ by
    unfold arctanTailDeriv
    exact hasDerivAt_ite_pos (f := fun x ↦ -(x ^ 2 / (1 + x ^ 2)))
      (f' := fun x ↦ -2 * x / (1 + x ^ 2) ^ 2) (fun x ↦ by
        have hp : 1 + x ^ 2 ≠ 0 := by positivity
        refine ((((hasDerivAt_id x).pow 2).div
          ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)) hp).neg).congr_deriv ?_
        dsimp; simp only [pow_one, mul_one, zero_add]; field_simp; ring) (by simp) (by simp) s
  have h0 : ContDiff ℝ (0 : WithTop ℕ∞) d2 :=
    contDiff_zero.mpr (continuous_ite_pos ((continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_pow 2)).pow 2) fun y ↦ by dsimp; positivity) (by simp))
  have h1 : ContDiff ℝ ((0 : ℕ) + 1) arctanTailDeriv :=
    contDiff_succ_iff_deriv.mpr ⟨fun s ↦ (hd2 s).differentiableAt, by simp,
      by rw [show deriv arctanTailDeriv = d2 from funext fun s ↦ (hd2 s).deriv]; exact h0⟩
  change ContDiff ℝ ((1 : ℕ) + 1) arctanTail
  exact contDiff_succ_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_arctanTail s).differentiableAt, by simp,
    by rw [show deriv arctanTail = arctanTailDeriv from
        funext fun s ↦ (hasDerivAt_arctanTail s).deriv]; exact h1⟩

private noncomputable def plateauArctan (t : ℝ) : ℝ :=
  t + arctanTail (t - 3) - arctanTail (2 - t)

private lemma plateauArctan_bounds (t : ℝ) : 0 < plateauArctan t ∧ plateauArctan t < 5 := by
  unfold plateauArctan arctanTail
  by_cases h1 : t < 2
  · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ by linarith),
      show 2 - t = -(t - 2) by ring, Real.arctan_neg]
    exact ⟨by linarith [neg_two_lt_arctan (t - 2)], by linarith [arctan_lt_two (t - 2)]⟩
  · push Not at h1
    by_cases h2 : t ≤ 3
    · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      exact ⟨by linarith, by linarith⟩
    · push Not at h2
      rw [ite_eq_left_iff.mpr (fun h ↦ by linarith), ite_eq_right_iff.mpr (fun h ↦ by linarith)]
      exact ⟨by linarith [neg_two_lt_arctan (t - 3)], by linarith [arctan_lt_two (t - 3)]⟩

private lemma hasDerivAt_plateauArctan (t : ℝ) :
    HasDerivAt plateauArctan (1 + arctanTailDeriv (t - 3) + arctanTailDeriv (2 - t)) t := by
  have hd1 := (hasDerivAt_arctanTail (t - 3)).comp t ((hasDerivAt_id t).sub_const (3 : ℝ))
  have hd2 :=
    (hasDerivAt_arctanTail (2 - t)).comp t ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t))
  exact (((hasDerivAt_id t).add hd1).sub hd2).congr_deriv (by ring)

private lemma deriv_plateauArctan_mem_Ioc (t : ℝ) :
    deriv plateauArctan t ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [(hasDerivAt_plateauArctan t).deriv]
  have hmem : ∀ x : ℝ, (x ^ 2 / (1 + x ^ 2)) ∈ Set.Ico (0 : ℝ) 1 := fun x ↦
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  unfold arctanTailDeriv
  split_ifs with h1 h2
  · linarith
  · have h := hmem (t - 3); exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · have h := hmem (2 - t); exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · norm_num

/-- **Sharpness counterexample to the `k = 1` Lipschitz contraction boundary**: an explicit
globally bounded, strictly increasing `C^2` transfer map `T : (Fin 1 → ℝ) → (Fin 1 → ℝ)` with
Euclidean Lipschitz constant `k = 1 ∈ Set.Ioc (0 : ℝ) 1` admits two distinct nonnegative
homogeneous steady states `![2]` and `![3]`. -/
theorem counterexample_remark_lipschitz_one :
    ∃ (W : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (sys : IOSystem (Fin 1) (Fin 1))
      (S T : (Fin 1 → ℝ) → Fin 1 → ℝ) (k : ℝ) (x₁ x₂ : Fin 1 → ℝ),
      IsConnectivityMatrix (W 0) ∧
      ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ sys.f p.1 p.2) ∧
      ContDiff ℝ 2 sys.h ∧
      ContDiff ℝ 2 S ∧
      ContDiff ℝ 2 T ∧
      (∀ u, 0 ≤ T u ∧ ‖T u‖ ≤ 5) ∧
      Function.Injective S ∧
      (∀ u x, sys.f x u = 0 ↔ x = S u) ∧
      (∀ u, T u = sys.h (S u)) ∧
      ((-1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitzStable ∧
      (∀ u x, HasFDerivAt (fun y ↦ sys.f y u)
        (LinearMap.toContinuousLinearMap (-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVecLin) x) ∧
      k ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∀ u v : Fin 1 → ℝ,
        ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (T u - T v)‖ ≤
          k * ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (u - v)‖) ∧
      0 ≤ x₁ ∧ 0 ≤ x₂ ∧ x₁ ≠ x₂ ∧
      sys.IsHomogeneousSteadyState W x₁ ∧
      sys.IsHomogeneousSteadyState W x₂ := by
  have hcd : ContDiff ℝ 2 plateauArctan :=
    (contDiff_id.add (contDiff_arctanTail.comp (contDiff_id.sub contDiff_const))).sub
      (contDiff_arctanTail.comp (contDiff_const.sub contDiff_id))
  have hmono : StrictMono plateauArctan := fun a b hab ↦ by
    obtain ⟨c, _, hslope⟩ := exists_deriv_eq_slope plateauArctan hab
      (fun x _ ↦ (hasDerivAt_plateauArctan x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_plateauArctan x).differentiableAt.differentiableWithinAt)
    have hc : 0 < deriv plateauArctan c := (deriv_plateauArctan_mem_Ioc c).1
    rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hab)] at hc
    exact sub_pos.mp hc
  have hLip1 : LipschitzWith (1 : ℝ≥0) plateauArctan := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hasDerivAt_plateauArctan t).differentiableAt) fun t ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      abs_of_pos (deriv_plateauArctan_mem_Ioc t).1, NNReal.coe_one]
    exact (deriv_plateauArctan_mem_Ioc t).2
  have hcore := scalarRelaySystem_core hcd hmono
  exact ⟨fun _ ↦ swapTwoMatrix, scalarRelaySystem plateauArctan,
    fun u ↦ ![plateauArctan (u 0)], fun u ↦ ![plateauArctan (u 0)], 1, ![2], ![3],
    hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.1,
    pi_fin_one_nonneg_norm_le (by norm_num) (fun t ↦ (plateauArctan_bounds t).1)
      (fun t ↦ (plateauArctan_bounds t).2.le),
    hcore.2.2.2.2.1, hcore.2.2.2.2.2.1, fun _ ↦ rfl, Matrix.isHurwitzStable_neg_one,
    hcore.2.2.2.2.2.2.2, ⟨zero_lt_one, le_rfl⟩,
    fun u v ↦ by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, Real.sqrt_sq_eq_abs]
      simpa [Real.dist_eq] using hLip1.dist_le_mul (u 0) (v 0),
    fun i ↦ by fin_cases i; norm_num, fun i ↦ by fin_cases i; norm_num,
    fun h ↦ by have h0 := congr_fun h 0; norm_num at h0,
    hcore.2.2.2.2.2.2.1 2 (by norm_num [plateauArctan, arctanTail]),
    hcore.2.2.2.2.2.2.1 3 (by norm_num [plateauArctan, arctanTail])⟩

end CounterexampleRemarkLipschitzOne

end Papers.arxiv_2209_06753
