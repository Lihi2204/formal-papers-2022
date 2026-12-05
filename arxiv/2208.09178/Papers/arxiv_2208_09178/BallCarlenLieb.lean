/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.LogSchur
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.SpecialFunctions.Exponential.Map

/-!
# Matrix-Log Derivative and Ball–Carlen–Lieb ($q = 2$) Entropy Inequality

This module establishes the second half of the analytic backbone for the `M`-qubit depolarizing
contraction bound (Appendix D, eq. (793)):

1. **First derivative of `cfc Real.log` and `-vonNeumannEntropy`**
   (`hasDerivAt_neg_vonNeumannEntropy`): using `TauCeti.Analysis.Matrix.Exponential`,
   differentiating `exp (log H(t))` identifies the derivative of `cfc Real.log` in the eigenbasis
   of `log H(t)`.
2. **Ball–Carlen–Lieb `q = 2` entropy inequality** (`ballCarlenLieb_q2`): for Hermitian `P, Q`
   with `P ± Q ≥ 0` and a unitary `Z` satisfying `Z P Zᴴ = P` and `Z Q Zᴴ = -Q`,
   `phiEnt (P + Q) - phiEnt P ≤ phiEnt Q + 2 * Tr(Q^2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
open Matrix Cslib.Quantum Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Step 3: Derivative of `cfc Real.log` and `-vonNeumannEntropy` -/

section MatrixLogDerivative

open scoped Matrix.Norms.L2Operator

omit [DecidableEq ι] in
/-- Helper: `HasDerivAt` of a matrix curve yields `HasDerivAt` of its real-part trace. -/
private theorem hasDerivAt_trace_re {H : ℝ → Matrix ι ι ℂ} {H' : Matrix ι ι ℂ} {t : ℝ}
    (hH : HasDerivAt H H' t) :
    HasDerivAt (fun s => (H s).trace.re) H'.trace.re t := by
  classical
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let L : Matrix ι ι ℂ →L[ℝ] ℝ :=
    (Complex.reLm.comp ((Matrix.traceLinearMap ι ℂ ℂ).restrictScalars ℝ)).toContinuousLinearMap
  have hL : ∀ M : Matrix ι ι ℂ, L M = M.trace.re := fun _ => rfl
  simpa only [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivAt t hH

omit [Fintype ι] [DecidableEq ι] in
/-- Under `Matrix.Norms.L2Operator`, entrywise differentiability of a matrix-valued curve
`H : ℝ → Matrix ι ι ℂ` implies Fréchet differentiability `HasDerivAt H H' t`. -/
private theorem hasDerivAt_matrix_of_entries [Finite ι]
    {H : ℝ → Matrix ι ι ℂ} {H' : Matrix ι ι ℂ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => H s i j) (H' i j) t) :
    HasDerivAt H H' t := by
  classical
  have := Fintype.ofFinite ι
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hdecomp : ∀ M : Matrix ι ι ℂ, M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℂ) := by
    intro M
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [hc]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hr]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hterm : ∀ i j, HasDerivAt (fun s => H s i j • Matrix.single i j (1 : ℂ))
      (H' i j • Matrix.single i j (1 : ℂ)) t := by
    intro i j
    let L : ℂ →L[ℝ] Matrix ι ι ℂ :=
      ((LinearMap.toSpanSingleton ℂ (Matrix ι ι ℂ) (Matrix.single i j (1 : ℂ))).restrictScalars
        ℝ).toContinuousLinearMap
    have hL : HasDerivAt (fun s => L (H s i j)) (L (H' i j)) t :=
      L.hasFDerivAt.comp_hasDerivAt t (h i j)
    simpa [L] using hL
  have hsum : HasDerivAt
      (fun s => ∑ i : ι, ∑ j : ι, H s i j • Matrix.single i j (1 : ℂ))
      (∑ i : ι, ∑ j : ι, H' i j • Matrix.single i j (1 : ℂ)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
  rw [← hdecomp H'] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hdecomp (H s))

/-- Differentiating `s ↦ cfc Real.log (H s)` along a curve of positive definite matrices on an
open interval `Ioo a b` yields `L'` satisfying `TauCeti.expFDeriv ℂ (log H(t)) L' = H'`. -/
private theorem exists_hasDerivAt_cfc_log {H : ℝ → Matrix ι ι ℂ} {H' : Matrix ι ι ℂ}
    {a b t : ℝ} (ht : t ∈ Set.Ioo a b) (hpos : ∀ s ∈ Set.Ioo a b, (H s).PosDef)
    (hH : HasDerivAt H H' t) :
    ∃ L' : Matrix ι ι ℂ,
      HasDerivAt (fun s => cfc Real.log (H s)) L' t ∧
      TauCeti.expFDeriv ℂ (cfc Real.log (H t)) L' = H' := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hcont_log : ContDiffOn ℝ 1 (cfc Real.log : Matrix ι ι ℂ → Matrix ι ι ℂ) {P | P.PosDef} :=
    (Matrix.contDiffOn_cfc_log (n := ι) (𝕜 := ℂ) (k := 1)).restrict_scalars ℝ
  have hdiff_within : DifferentiableWithinAt ℝ (cfc Real.log : Matrix ι ι ℂ → Matrix ι ι ℂ)
      {P | P.PosDef} (H t) :=
    (hcont_log (H t) (hpos t ht)).differentiableWithinAt (by norm_num)
  have hf' := hdiff_within.hasFDerivWithinAt
  have hmaps : Set.MapsTo H (Set.Ioo a b) {P | P.PosDef} := fun s hs => hpos s hs
  let L' : Matrix ι ι ℂ := fderivWithin ℝ (cfc Real.log) {P | P.PosDef} (H t) H'
  have hcomp_within : HasDerivWithinAt (fun s => cfc Real.log (H s)) L' (Set.Ioo a b) t :=
    hf'.comp_hasDerivWithinAt t hH.hasDerivWithinAt hmaps
  have hL_deriv : HasDerivAt (fun s => cfc Real.log (H s)) L' t :=
    hcomp_within.hasDerivAt (IsOpen.mem_nhds isOpen_Ioo ht)
  refine ⟨L', hL_deriv, ?_⟩
  have hexp_deriv : HasDerivAt (fun s => NormedSpace.exp (cfc Real.log (H s)))
      (TauCeti.expFDeriv ℂ (cfc Real.log (H t)) L') t := by
    have h1 := (TauCeti.hasFDerivAt_exp (𝕂 := ℂ) (cfc Real.log (H t))).restrictScalars ℝ
    exact h1.comp_hasDerivAt t hL_deriv
  have heq_ev : H =ᶠ[𝓝 t] fun s => NormedSpace.exp (cfc Real.log (H s)) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with s hs
    exact (hpos s hs).exp_cfc_log.symm
  exact (hexp_deriv.congr_of_eventuallyEq heq_ev).unique hH

/-- In the eigenbasis `V = hL.eigenvectorUnitary` of `L = cfc Real.log H`, if `H.PosDef` and
`TauCeti.expFDeriv ℂ L L' = Q`, then:
1. `H = V * diag(exp d_i) * Vᴴ`,
2. `(Vᴴ * L' * V)_{ij} = (dslope exp (d i) (d j))⁻¹ * (Vᴴ * Q * V)_{ij}`. -/
private theorem cfc_log_deriv_eigenbasis {H L' Q : Matrix ι ι ℂ} (hH : H.PosDef)
    (hEQ : TauCeti.expFDeriv ℂ (cfc Real.log H) L' = Q) :
    let L := cfc Real.log H
    have hL : L.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log H)
    let V : Matrix ι ι ℂ := (hL.eigenvectorUnitary : Matrix ι ι ℂ)
    let d := hL.eigenvalues
    H = V * diagonal (fun i => (Real.exp (d i) : ℂ)) * Vᴴ ∧
    ∀ i j, (Vᴴ * L' * V) i j =
      ((dslope Real.exp (d i) (d j) : ℝ)⁻¹ : ℂ) * (Vᴴ * Q * V) i j := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  intro L hL V d
  have hH_exp : H = V * diagonal (fun i => (Real.exp (d i) : ℂ)) * Vᴴ := by
    have h1 : H = NormedSpace.exp L := hH.exp_cfc_log.symm
    have h2 : NormedSpace.exp L = cfc Real.exp L :=
      (CFC.real_exp_eq_normedSpace_exp hL.isSelfAdjoint).symm
    have h3 : cfc Real.exp L = V * diagonal (fun i => (Real.exp (d i) : ℂ)) * Vᴴ := by
      rw [hL.cfc_eq Real.exp]
      unfold Matrix.IsHermitian.cfc
      simp [V, d, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
    rw [h1, h2, h3]
  refine ⟨hH_exp, fun i j => ?_⟩
  have heig := hL.expFDeriv_eigenbasis L'
  rw [hEQ] at heig
  have hij := congrFun (congrFun heig i) j
  simp only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    conjTranspose_conjTranspose, Matrix.of_apply] at hij
  have hd_pos : 0 < dslope Real.exp (d i) (d j) := Real.dslope_exp_pos (d i) (d j)
  have hV_eq : (Vᴴ * Q * V) i j =
      ((dslope Real.exp (d i) (d j) : ℝ) : ℂ) * (Vᴴ * L' * V) i j := hij
  rw [hV_eq, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hd_pos)), one_mul]

/-- Key trace cancellation: for `H.PosDef` and `TauCeti.expFDeriv ℂ (cfc Real.log H) L' = Q`,
`(H * L').trace = Q.trace` and `(H * H * L').trace = (H * Q).trace`. -/
private theorem trace_mul_cfc_log_deriv {H L' Q : Matrix ι ι ℂ} (hH : H.PosDef)
    (hEQ : TauCeti.expFDeriv ℂ (cfc Real.log H) L' = Q) :
    (H * L').trace = Q.trace ∧ (H * H * L').trace = (H * Q).trace := by
  let L := cfc Real.log H
  have hL : L.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log H)
  let V : Matrix ι ι ℂ := (hL.eigenvectorUnitary : Matrix ι ι ℂ)
  let d := hL.eigenvalues
  have hV'V : Vᴴ * V = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hL.eigenvectorUnitary.2
  obtain ⟨hH_exp, hentry⟩ := cfc_log_deriv_eigenbasis hH hEQ
  have hdiag_slope : ∀ i, dslope Real.exp (d i) (d i) = Real.exp (d i) := fun i => by
    rw [dslope_same, Real.deriv_exp]
  constructor
  · have h1 : (H * L').trace =
        (diagonal (fun i => (Real.exp (d i) : ℂ)) * (Vᴴ * L' * V)).trace := by
      conv_lhs => rw [hH_exp]
      calc
        (V * diagonal (fun i => (Real.exp (d i) : ℂ)) * Vᴴ * L').trace
          = (V * (diagonal (fun i => (Real.exp (d i) : ℂ)) * (Vᴴ * L'))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (diagonal (fun i => (Real.exp (d i) : ℂ)) * (Vᴴ * L') * V).trace :=
            Matrix.trace_mul_comm _ _
        _ = (diagonal (fun i => (Real.exp (d i) : ℂ)) * (Vᴴ * L' * V)).trace := by
            simp only [Matrix.mul_assoc]
    have h2 : Q.trace = (Vᴴ * Q * V).trace := by
      rw [Matrix.trace_mul_cycle, hVV', Matrix.one_mul]
    rw [h1, h2]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (Vᴴ * L' * V) i i = ((Real.exp (d i) : ℝ) : ℂ)⁻¹ * (Vᴴ * Q * V) i i := by
      simpa only [V, d, hdiag_slope i] using hentry i i
    rw [hi, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos (d i)))), one_mul]
  · have hH2 : H * H = V * diagonal (fun i => ((Real.exp (d i) ^ 2 : ℝ) : ℂ)) * Vᴴ := by
      conv_lhs => rw [hH_exp]
      have hmid : (V * diagonal (fun i => (Real.exp (d i) : ℂ)) * Vᴴ) *
          (V * diagonal (fun i => (Real.exp (d i) : ℂ)) * Vᴴ) =
          V * (diagonal (fun i => (Real.exp (d i) : ℂ)) * ((Vᴴ * V) *
            diagonal (fun i => (Real.exp (d i) : ℂ)))) * Vᴴ := by simp only [Matrix.mul_assoc]
      rw [hmid, hV'V, Matrix.one_mul, diagonal_mul_diagonal]
      congr 3; funext i; push_cast; ring
    have h1 : (H * H * L').trace =
        (diagonal (fun i => ((Real.exp (d i) ^ 2 : ℝ) : ℂ)) * (Vᴴ * L' * V)).trace := by
      conv_lhs => rw [hH2]
      calc
        (V * diagonal (fun i => ((Real.exp (d i) ^ 2 : ℝ) : ℂ)) * Vᴴ * L').trace
          = (V * (diagonal (fun i => ((Real.exp (d i) ^ 2 : ℝ) : ℂ)) * (Vᴴ * L'))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (diagonal (fun i => ((Real.exp (d i) ^ 2 : ℝ) : ℂ)) * (Vᴴ * L') * V).trace :=
            Matrix.trace_mul_comm _ _
        _ = (diagonal (fun i => ((Real.exp (d i) ^ 2 : ℝ) : ℂ)) * (Vᴴ * L' * V)).trace := by
            simp only [Matrix.mul_assoc]
    have h2 : (H * Q).trace =
        (diagonal (fun i => (Real.exp (d i) : ℂ)) * (Vᴴ * Q * V)).trace := by
      conv_lhs => rw [hH_exp]
      calc
        (V * diagonal (fun i => (Real.exp (d i) : ℂ)) * Vᴴ * Q).trace
          = (V * (diagonal (fun i => (Real.exp (d i) : ℂ)) * (Vᴴ * Q))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (diagonal (fun i => (Real.exp (d i) : ℂ)) * (Vᴴ * Q) * V).trace :=
            Matrix.trace_mul_comm _ _
        _ = (diagonal (fun i => (Real.exp (d i) : ℂ)) * (Vᴴ * Q * V)).trace := by
            simp only [Matrix.mul_assoc]
    rw [h1, h2]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (Vᴴ * L' * V) i i = ((Real.exp (d i) : ℝ) : ℂ)⁻¹ * (Vᴴ * Q * V) i i := by
      simpa only [V, d, hdiag_slope i] using hentry i i
    rw [hi, Complex.ofReal_pow, sq]
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos (d i)))]

/-- Derivative of `-vonNeumannEntropy (H t)` along a positive-definite curve `H` with entrywise
derivative `H'`: `d/dt (-S(H t)) = Tr(H' * log H(t)).re + Tr(H').re`. -/
theorem hasDerivAt_neg_vonNeumannEntropy {H : ℝ → Matrix ι ι ℂ} {H' : Matrix ι ι ℂ}
    {a b t : ℝ} (ht : t ∈ Set.Ioo a b) (hpos : ∀ s ∈ Set.Ioo a b, (H s).PosDef)
    (hH : ∀ i j, HasDerivAt (fun s => H s i j) (H' i j) t) :
    HasDerivAt (fun s => -(H s).vonNeumannEntropy)
      ((H' * cfc Real.log (H t)).trace.re + H'.trace.re) t := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hH' : HasDerivAt H H' t := hasDerivAt_matrix_of_entries hH
  obtain ⟨L', hL', hEQ⟩ := exists_hasDerivAt_cfc_log ht hpos hH'
  have hprod : HasDerivAt (fun s => H s * cfc Real.log (H s))
      (H' * cfc Real.log (H t) + H t * L') t := hH'.fun_mul hL'
  have htr := hasDerivAt_trace_re hprod
  have hval : (H' * cfc Real.log (H t) + H t * L').trace.re =
      (H' * cfc Real.log (H t)).trace.re + H'.trace.re := by
    simp only [trace_add, Complex.add_re, (trace_mul_cfc_log_deriv (hpos t ht) hEQ).1]
  rw [hval] at htr
  refine htr.congr_of_eventuallyEq ?_
  filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with s hs
  rw [(hpos s hs).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg,
    RCLike.re_to_complex]

/-! ### Step 4: Ball–Carlen–Lieb `q = 2` Entropy Inequality -/

private theorem dslope_exp_comm (a b : ℝ) : dslope Real.exp a b = dslope Real.exp b a := by
  by_cases h : a = b
  · subst h; rfl
  · rw [dslope_of_ne _ (Ne.symm h), dslope_of_ne _ h, slope_comm]

/-- The quadratic trace formula appearing in the second derivative of `Φ(t)`:
`(Q * L * Q + H * L' * Q).trace.re = ∑_{i,j} divDiffMulLog (exp d_i) (exp d_j) * |Q̃_{ij}|^2`. -/
private theorem trace_second_deriv_log_eq {H L' Q : Matrix ι ι ℂ}
    (hH : H.PosDef) (hQ : Q.IsHermitian)
    (hEQ : TauCeti.expFDeriv ℂ (cfc Real.log H) L' = Q) :
    let L := cfc Real.log H
    have hL : L.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log H)
    let V : Matrix ι ι ℂ := (hL.eigenvectorUnitary : Matrix ι ι ℂ)
    let d := hL.eigenvalues
    (Q * L * Q + H * L' * Q).trace.re =
      ∑ i, ∑ j, divDiffMulLog (Real.exp (d i)) (Real.exp (d j)) *
        Complex.normSq ((Vᴴ * Q * V) i j) := by
  intro L hL V d
  have hV'V : Vᴴ * V = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hL.eigenvectorUnitary.2
  obtain ⟨hH_exp, hentry⟩ := cfc_log_deriv_eigenbasis hH hEQ
  let Qt : Matrix ι ι ℂ := Vᴴ * Q * V
  have hQt_H : Qt.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [Qt, conjTranspose_mul, conjTranspose_conjTranspose, hQ.eq, Matrix.mul_assoc]
  have hQt_symm : ∀ i j, Complex.normSq (Qt i j) = Complex.normSq (Qt j i) := fun i j => by
    have hji : Qt j i = star (Qt i j) := by
      have := congrFun (congrFun hQt_H.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hji, Complex.star_def, Complex.normSq_conj]
  have hL_spec : L = V * diagonal (fun i => (d i : ℂ)) * Vᴴ := by
    simpa [V, d, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hL.spectral_theorem
  have hQ_eq : Q = V * Qt * Vᴴ := by
    calc
      Q = 1 * Q * 1 := by simp
      _ = (V * Vᴴ) * Q * (V * Vᴴ) := by rw [hVV']
      _ = V * Qt * Vᴴ := by simp only [Qt, Matrix.mul_assoc]
  have hQLQ : (Q * L * Q).trace.re = ∑ i, ∑ j, d i * Complex.normSq (Qt i j) := by
    have htr : (Q * L * Q).trace = (diagonal (fun i => (d i : ℂ)) * (Qt * Qt)).trace := by
      calc
        (Q * L * Q).trace = (L * (Q * Q)).trace := by
          rw [Matrix.trace_mul_comm (Q * L) Q, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Q * Q) L]
        _ = (V * diagonal (fun i => (d i : ℂ)) * Vᴴ * (V * (Qt * Qt) * Vᴴ)).trace := by
          rw [hL_spec, hQ_eq]
          have hQQ : V * Qt * Vᴴ * (V * Qt * Vᴴ) = V * (Qt * Qt) * Vᴴ := by
            calc
              V * Qt * Vᴴ * (V * Qt * Vᴴ) = V * Qt * (Vᴴ * V) * Qt * Vᴴ := by
                simp only [Matrix.mul_assoc]
              _ = V * (Qt * Qt) * Vᴴ := by rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [hQQ]
        _ = (V * (diagonal (fun i => (d i : ℂ)) * (Qt * Qt)) * Vᴴ).trace := by
          have hmid : V * diagonal (fun i => (d i : ℂ)) * Vᴴ * (V * (Qt * Qt) * Vᴴ) =
              V * (diagonal (fun i => (d i : ℂ)) * ((Vᴴ * V) * (Qt * Qt))) * Vᴴ := by
            simp only [Matrix.mul_assoc]
          rw [hmid, hV'V, Matrix.one_mul]
        _ = (diagonal (fun i => (d i : ℂ)) * (Qt * Qt)).trace := by
          rw [Matrix.trace_mul_cycle, hV'V, Matrix.one_mul]
    rw [htr]
    have hdm : ∀ i, (diagonal (fun i => (d i : ℂ)) * (Qt * Qt)) i i =
        (d i : ℂ) * (Qt * Qt) i i := fun i => Matrix.diagonal_mul _ _ i i
    simp only [Matrix.trace, Matrix.diag, hdm, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : Qt j i = star (Qt i j) := by
      have := congrFun (congrFun hQt_H.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hji, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hHL'Q : (H * L' * Q).trace.re =
      ∑ i, ∑ j, (Real.exp (d i) / dslope Real.exp (d i) (d j)) * Complex.normSq (Qt i j) := by
    have htr : (H * L' * Q).trace =
        (diagonal (fun i => (Real.exp (d i) : ℂ)) * ((Vᴴ * L' * V) * Qt)).trace := by
      calc
        (H * L' * Q).trace
          = (V * diagonal (fun i => (Real.exp (d i) : ℂ)) * Vᴴ * L' * (V * Qt * Vᴴ)).trace := by
            rw [hH_exp, ← hQ_eq]
        _ = (V * (diagonal (fun i => (Real.exp (d i) : ℂ)) * ((Vᴴ * L' * V) * Qt)) * Vᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (diagonal (fun i => (Real.exp (d i) : ℂ)) * ((Vᴴ * L' * V) * Qt)).trace := by
            rw [Matrix.trace_mul_cycle, hV'V, Matrix.one_mul]
    rw [htr]
    have hdm : ∀ i, (diagonal (fun i => (Real.exp (d i) : ℂ)) * ((Vᴴ * L' * V) * Qt)) i i =
        (Real.exp (d i) : ℂ) * ((Vᴴ * L' * V) * Qt) i i := fun i => Matrix.diagonal_mul _ _ i i
    have hmul_entry : ∀ i, ((Vᴴ * L' * V) * Qt) i i = ∑ j, (Vᴴ * L' * V) i j * Qt j i :=
      fun _ => rfl
    simp only [Matrix.trace, Matrix.diag, hdm, hmul_entry, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : Qt j i = star (Qt i j) := by
      have := congrFun (congrFun hQt_H.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hij : (Vᴴ * L' * V) i j =
        ((dslope Real.exp (d i) (d j) : ℝ)⁻¹ : ℂ) * Qt i j := by
      simpa only [V, d, Qt] using hentry i j
    rw [hij, hji, Complex.star_def]
    have hmul : (Real.exp (d i) : ℂ) *
        ((((dslope Real.exp (d i) (d j) : ℝ)⁻¹ : ℂ) * Qt i j) * (starRingEnd ℂ) (Qt i j)) =
        (((Real.exp (d i) / dslope Real.exp (d i) (d j)) * Complex.normSq (Qt i j) : ℝ) : ℂ) := by
      calc
        (Real.exp (d i) : ℂ) *
            ((((dslope Real.exp (d i) (d j) : ℝ)⁻¹ : ℂ) * Qt i j) * (starRingEnd ℂ) (Qt i j))
          = ((Real.exp (d i) : ℂ) * ((dslope Real.exp (d i) (d j) : ℝ)⁻¹ : ℂ)) *
              (Qt i j * (starRingEnd ℂ) (Qt i j)) := by ring
        _ = (((Real.exp (d i) / dslope Real.exp (d i) (d j)) *
              Complex.normSq (Qt i j) : ℝ) : ℂ) := by
            rw [Complex.mul_conj, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
              div_eq_mul_inv]
    rw [hmul, Complex.ofReal_re]
  rw [trace_add, Complex.add_re, hQLQ, hHL'Q]
  let f : ι → ι → ℝ := fun i j =>
    (d i + Real.exp (d i) / dslope Real.exp (d i) (d j)) * Complex.normSq (Qt i j)
  have hsum_f : (∑ i, ∑ j, d i * Complex.normSq (Qt i j)) +
      (∑ i, ∑ j, (Real.exp (d i) / dslope Real.exp (d i) (d j)) * Complex.normSq (Qt i j)) =
      ∑ i, ∑ j, f i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [f]; ring
  have hsymm : ∑ i, ∑ j, f i j = (1 / 2) * ((∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i)) := by
    have hswap : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := by rw [Finset.sum_comm]
    linarith
  rw [hsum_f, hsymm, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show f j i = (d j + Real.exp (d j) / dslope Real.exp (d j) (d i)) * Complex.normSq (Qt i j)
    by simp only [f, hQt_symm i j]]
  have halg :
      (1 / 2) * ((d i + Real.exp (d i) / dslope Real.exp (d i) (d j)) * Complex.normSq (Qt i j) +
      (d j + Real.exp (d j) / dslope Real.exp (d j) (d i)) * Complex.normSq (Qt i j)) =
      ((d i + d j) / 2 + (Real.exp (d i) + Real.exp (d j)) / (2 * dslope Real.exp (d i) (d j))) *
        Complex.normSq (Qt i j) := by
    rw [dslope_exp_comm (d j) (d i)]
    ring
  rw [halg]
  congr 1
  rw [divDiffMulLog_eq_ite]
  by_cases hij : d i = d j
  · have hexp_eq : Real.exp (d i) = Real.exp (d j) := congrArg Real.exp hij
    simp only [hexp_eq, ↓reduceIte, Real.log_exp]
    rw [hij, dslope_same, Real.deriv_exp]
    have hne : Real.exp (d j) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hne]
    ring
  · have hexp_ne : Real.exp (d i) ≠ Real.exp (d j) := fun h => hij (Real.exp_injective h)
    simp only [hexp_ne, ↓reduceIte, Real.log_exp]
    rw [dslope_of_ne _ (Ne.symm hij), slope_def_field]
    have h1 : d j - d i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    have h2 : Real.exp (d i) - Real.exp (d j) ≠ 0 := sub_ne_zero.mpr hexp_ne
    have h3 : Real.exp (d j) - Real.exp (d i) ≠ 0 := sub_ne_zero.mpr (Ne.symm hexp_ne)
    field_simp [h1, h2, h3]
    ring

/-- **Ball–Carlen–Lieb `q = 2` entropy inequality** (strictly positive case). -/
private theorem ballCarlenLieb_q2_posDef {P Q Z : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hadd : (P + Q).PosDef) (hsub : (P - Q).PosDef)
    (hZ : Z ∈ unitaryGroup ι ℂ) (hZP : Z * P * Zᴴ = P) (hZQ : Z * Q * Zᴴ = -Q) :
    phiEnt (P + Q) - phiEnt P ≤ phiEnt Q + 2 * (Q * Q).trace.re := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ (Matrix ι ι ℂ)
  by_cases hQ0 : Q = 0
  · subst hQ0; simp [phiEnt_zero]
  by_cases hEmpty : IsEmpty ι
  · exact absurd (Matrix.ext fun i => hEmpty.elim i) hQ0
  have : Nonempty ι := not_isEmpty_iff.mp hEmpty
  let H : ℝ → Matrix ι ι ℂ := fun t => P + (t : ℂ) • Q
  have hopen : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-1 - δ) (1 + δ), (H t).PosDef := by
    have hpos_min : ∀ A : Matrix ι ι ℂ, A.PosDef →
        ∃ m : ℝ, 0 < m ∧ (A - (m : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      intro A hA
      let m : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
      have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ => hA.eigenvalues_pos i
      refine ⟨m, hm_pos, ?_⟩
      let U := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
      have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
      have hspec : A = U * diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
      have h1 : (m : ℂ) • (1 : Matrix ι ι ℂ) = U * diagonal (fun _ => (m : ℂ)) * Uᴴ := by
        have hd : diagonal (fun _ : ι => (m : ℂ)) = (m : ℂ) • (1 : Matrix ι ι ℂ) := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      have hdiff : A - (m : ℂ) • (1 : Matrix ι ι ℂ) =
          U * diagonal (fun i => ((hA.isHermitian.eigenvalues i - m : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [hspec, h1]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.ofReal_sub]
      rw [hdiff]
      refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
      refine Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      simp only [Complex.ofReal_re]
      linarith [Finset.inf'_le hA.isHermitian.eigenvalues (Finset.mem_univ i)]
    obtain ⟨m₁, hm₁_pos, hm₁⟩ := hpos_min (P + Q) hadd
    obtain ⟨m₂, hm₂_pos, hm₂⟩ := hpos_min (P - Q) hsub
    let m : ℝ := min m₁ m₂
    have hm_pos : 0 < m := lt_min hm₁_pos hm₂_pos
    let M : ℝ := 1 + ∑ i, |hQ.eigenvalues i|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ i, |hQ.eigenvalues i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    have hQ_bound : ((M : ℂ) • (1 : Matrix ι ι ℂ) + Q).PosSemidef ∧
        ((M : ℂ) • (1 : Matrix ι ι ℂ) - Q).PosSemidef := by
      let U := (hQ.eigenvectorUnitary : Matrix ι ι ℂ)
      have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ.eigenvectorUnitary.2
      have hspec : Q = U * diagonal (fun i => (hQ.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hQ.spectral_theorem
      have h1 : (M : ℂ) • (1 : Matrix ι ι ℂ) = U * diagonal (fun _ => (M : ℂ)) * Uᴴ := by
        have hd : diagonal (fun _ : ι => (M : ℂ)) = (M : ℂ) • (1 : Matrix ι ι ℂ) := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      have hleM : ∀ i, |hQ.eigenvalues i| ≤ M := fun i => by
        have hle := Finset.single_le_sum (f := fun k => |hQ.eigenvalues k|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ i)
        linarith
      constructor
      · have heq : (M : ℂ) • (1 : Matrix ι ι ℂ) + Q =
            U * diagonal (fun i => ((M + hQ.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          conv_lhs => rw [h1, hspec]
          rw [← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.ofReal_add]
        rw [heq]
        refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
        refine Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨?_, rfl⟩
        simp only [Complex.ofReal_re]
        linarith [neg_abs_le (hQ.eigenvalues i), hleM i]
      · have heq : (M : ℂ) • (1 : Matrix ι ι ℂ) - Q =
            U * diagonal (fun i => ((M - hQ.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          conv_lhs => rw [h1, hspec]
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.ofReal_sub]
        rw [heq]
        refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
        refine Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨?_, rfl⟩
        simp only [Complex.ofReal_re]
        linarith [le_abs_self (hQ.eigenvalues i), hleM i]
    let δ : ℝ := m / (2 * M)
    have hδ_pos : 0 < δ := div_pos hm_pos (by linarith)
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    have hpsd_add_posdef : ∀ A B : Matrix ι ι ℂ, A.PosSemidef → B.PosDef → (A + B).PosDef := by
      intro A B hA hB
      exact ⟨hA.1.add hB.1, fun x hx => by
        have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * (A + B) i j * xj) =
            (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) +
            (x.sum fun i xi => x.sum fun j xj => star xi * B i j * xj) := by
          simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum_add]
        rw [hsum]
        exact add_pos_of_nonneg_of_pos (hA.2 x) (hB.2 hx)⟩
    have hpos_smul_one : ∀ c : ℝ, 0 < c → ((c : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := fun c hc => by
      have hsm : (c : ℂ) • (1 : Matrix ι ι ℂ) = c • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]; exact Matrix.PosDef.one.smul hc
    by_cases ht_ge : 1 < t
    · have hc_pos : 0 < m₁ - (t - 1) * M := by
        have h1 : (t - 1) * M < δ * M := mul_lt_mul_of_pos_right (by linarith [ht.2]) hM_pos
        have h2 : δ * M = m / 2 := by dsimp only [δ]; field_simp [ne_of_gt hM_pos]
        have h3 : m ≤ m₁ := min_le_left _ _
        linarith
      have hdecomp : H t = ((P + Q - (m₁ : ℂ) • (1 : Matrix ι ι ℂ)) +
          (t - 1) • ((M : ℂ) • (1 : Matrix ι ι ℂ) + Q)) +
          (((m₁ - (t - 1) * M : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
        ext i j
        simp only [H, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Complex.real_smul]
        push_cast; ring
      rw [hdecomp]
      exact hpsd_add_posdef _ _ (hm₁.add (hQ_bound.1.smul (by linarith)))
        (hpos_smul_one _ hc_pos)
    · by_cases ht_le : t < -1
      · have hc_pos : 0 < m₂ - (-1 - t) * M := by
          have h1 : (-1 - t) * M < δ * M := mul_lt_mul_of_pos_right (by linarith [ht.1]) hM_pos
          have h2 : δ * M = m / 2 := by dsimp only [δ]; field_simp [ne_of_gt hM_pos]
          have h3 : m ≤ m₂ := min_le_right _ _
          linarith
        have hdecomp : H t = ((P - Q - (m₂ : ℂ) • (1 : Matrix ι ι ℂ)) +
            (-1 - t) • ((M : ℂ) • (1 : Matrix ι ι ℂ) - Q)) +
            (((m₂ - (-1 - t) * M : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
          ext i j
          simp only [H, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, Complex.real_smul]
          push_cast; ring
        rw [hdecomp]
        exact hpsd_add_posdef _ _ (hm₂.add (hQ_bound.2.smul (by linarith)))
          (hpos_smul_one _ hc_pos)
      · push Not at ht_ge ht_le
        have hdecomp : H t = ((1 + t) / 2) • (P + Q) + ((1 - t) / 2) • (P - Q) := by
          ext i j
          simp only [H, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.real_smul]
          push_cast; ring
        rw [hdecomp]
        by_cases ht1 : t = 1
        · subst ht1; simpa using hadd
        · by_cases htm1 : t = -1
          · subst htm1; simpa using hsub
          · have hp1 : 0 < (1 + t) / 2 := by
              have : -1 < t := lt_of_le_of_ne ht_le (Ne.symm htm1); linarith
            have hp2 : 0 < (1 - t) / 2 := by
              have : t < 1 := lt_of_le_of_ne ht_ge ht1; linarith
            exact (hadd.smul hp1).add (hsub.smul hp2)
  obtain ⟨δ, hδ_pos, hH_pos⟩ := hopen
  have hH_sq_pos : ∀ t ∈ Set.Ioo (-1 - δ) (1 + δ), (H t * H t).PosDef := fun t ht => by
    have hpos := hH_pos t ht
    have hL : (cfc Real.log (H t)).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (H t))
    have h2L : ((2 : ℝ) • cfc Real.log (H t)).IsHermitian := by
      unfold Matrix.IsHermitian; simp [hL.eq]
    have hexp : NormedSpace.exp ((2 : ℝ) • cfc Real.log (H t)) = H t * H t := by
      rw [two_smul, NormedSpace.exp_add_of_commute (Commute.refl _), hpos.exp_cfc_log]
    rw [← hexp]
    exact h2L.posDef_exp
  let Φ : ℝ → ℝ := fun t => phiEnt (H t)
  let r : ℝ → ℝ := fun t => (H t * H t).trace.re
  let u : ℝ → ℝ := fun t => (H t * H t * cfc Real.log (H t)).trace.re
  have hΦ_eq : ∀ t ∈ Set.Ioo (-1 - δ) (1 + δ), Φ t = 2 * u t - r t * Real.log (r t) := by
    intro t ht
    have hpos := hH_pos t ht
    have hL : (cfc Real.log (H t)).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (H t))
    have h2L : ((2 : ℝ) • cfc Real.log (H t)).IsHermitian := by
      unfold Matrix.IsHermitian; simp [hL.eq]
    have hexp : NormedSpace.exp ((2 : ℝ) • cfc Real.log (H t)) = H t * H t := by
      rw [two_smul, NormedSpace.exp_add_of_commute (Commute.refl _), hpos.exp_cfc_log]
    have hcfc_sq : cfc Real.log (H t * H t) = (2 : ℝ) • cfc Real.log (H t) := by
      rw [← hexp, h2L.cfc_log_exp]
    have hvn : -(H t * H t).vonNeumannEntropy = 2 * u t := by
      rw [(hH_sq_pos t ht).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg,
        hcfc_sq]
      have hsm : (H t * H t) * ((2 : ℝ) • cfc Real.log (H t)) =
          ((2 : ℝ) : ℂ) • (H t * H t * cfc Real.log (H t)) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [hsm, trace_smul, RCLike.re_to_complex, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    unfold Φ
    rw [phiEnt_eq_neg_entropy_sub, hvn]
  have hr_pos : ∀ t ∈ Set.Ioo (-1 - δ) (1 + δ), 0 < r t := by
    intro t ht
    have hsq_pos := hH_sq_pos t ht
    have htr_re : r t = ∑ i, ((H t * H t) i i).re := by
      simp [r, Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [htr_re]
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    have hdi := hsq_pos.2 (x := Finsupp.single i (1 : ℂ)) (by simp)
    have hpos_c : 0 < (H t * H t) i i := by simpa using hdi
    exact (Complex.pos_iff.mp hpos_c).1
  have hH_deriv : ∀ t : ℝ, HasDerivAt H Q t := fun t => by
    refine hasDerivAt_matrix_of_entries fun i j => ?_
    have h1 : (fun s : ℝ => H s i j) = fun s : ℝ => P i j + (s : ℂ) * Q i j := by
      funext s; simp [H]
    rw [h1]
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h3 : HasDerivAt (fun s : ℝ => P i j + (s : ℂ) * Q i j) (0 + 1 * Q i j) t :=
      (hasDerivAt_const t (P i j)).fun_add (h2.mul_const (Q i j))
    simpa only [zero_add, one_mul] using h3
  let Φ' : ℝ → ℝ := fun t =>
    4 * (H t * cfc Real.log (H t) * Q).trace.re -
      2 * (H t * Q).trace.re * Real.log (r t)
  have hΦ_deriv : ∀ t ∈ Set.Ioo (-1 - δ) (1 + δ), HasDerivAt Φ (Φ' t) t := by
    intro t ht
    obtain ⟨L', hL', hEQ⟩ := exists_hasDerivAt_cfc_log ht hH_pos (hH_deriv t)
    have hH2_deriv : HasDerivAt (fun s => H s * H s) (Q * H t + H t * Q) t :=
      (hH_deriv t).fun_mul (hH_deriv t)
    have hu_deriv : HasDerivAt u (2 * (H t * cfc Real.log (H t) * Q).trace.re +
        (H t * Q).trace.re) t := by
      have hprod := hH2_deriv.fun_mul hL'
      have htr := hasDerivAt_trace_re hprod
      have hcomm : Commute (H t) (cfc Real.log (H t)) := by
        have hpos := hH_pos t ht
        have hL : (cfc Real.log (H t)).IsHermitian :=
          Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (H t))
        have hc : Commute (cfc Real.log (H t)) (H t) := by
          simpa [hpos.exp_cfc_log] using hL.commute_exp_iff.mpr (Commute.refl _)
        exact hc.symm
      have hval : ((Q * H t + H t * Q) * cfc Real.log (H t) + H t * H t * L').trace.re =
          2 * (H t * cfc Real.log (H t) * Q).trace.re + (H t * Q).trace.re := by
        simp only [Matrix.add_mul, trace_add, Complex.add_re]
        have h1 : (Q * H t * cfc Real.log (H t)).trace = (H t * cfc Real.log (H t) * Q).trace := by
          rw [Matrix.mul_assoc Q (H t), Matrix.trace_mul_comm Q]
        have h2 : (H t * Q * cfc Real.log (H t)).trace = (H t * cfc Real.log (H t) * Q).trace := by
          calc
            (H t * Q * cfc Real.log (H t)).trace
              = (cfc Real.log (H t) * (H t * Q)).trace := Matrix.trace_mul_comm _ _
            _ = ((cfc Real.log (H t) * H t) * Q).trace := by simp only [Matrix.mul_assoc]
            _ = (H t * cfc Real.log (H t) * Q).trace := by rw [hcomm.symm.eq]
        have h3 : (H t * H t * L').trace = (H t * Q).trace :=
          (trace_mul_cfc_log_deriv (hH_pos t ht) hEQ).2
        rw [h1, h2, h3]; ring
      rwa [hval] at htr
    have hr_deriv : HasDerivAt r (2 * (H t * Q).trace.re) t := by
      have htr := hasDerivAt_trace_re hH2_deriv
      have hval : (Q * H t + H t * Q).trace.re = 2 * (H t * Q).trace.re := by
        simp only [trace_add, Complex.add_re, Matrix.trace_mul_comm Q (H t)]; ring
      rwa [hval] at htr
    have hrlog_deriv : HasDerivAt (fun s => r s * Real.log (r s))
        (2 * (H t * Q).trace.re * (Real.log (r t) + 1)) t := by
      have h1 := hr_deriv.fun_mul (hr_deriv.log (ne_of_gt (hr_pos t ht)))
      have hmul : r t * (2 * (H t * Q).trace.re / r t) = 2 * (H t * Q).trace.re :=
        mul_div_cancel₀ _ (ne_of_gt (hr_pos t ht))
      have heq : 2 * (H t * Q).trace.re * Real.log (r t) +
          r t * (2 * (H t * Q).trace.re / r t) =
          2 * (H t * Q).trace.re * (Real.log (r t) + 1) := by rw [hmul]; ring
      rwa [heq] at h1
    have hcomb := (hu_deriv.const_mul 2).fun_sub hrlog_deriv
    have hval : 2 * (2 * (H t * cfc Real.log (H t) * Q).trace.re + (H t * Q).trace.re) -
        2 * (H t * Q).trace.re * (Real.log (r t) + 1) = Φ' t := by
      dsimp only [Φ']; ring
    rw [hval] at hcomb
    refine hcomb.congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo ht] with s hs
    exact hΦ_eq s hs
  have hΦ_even : ∀ t : ℝ, Φ (-t) = Φ t := fun t => by
    have hH_herm : (H t).IsHermitian := by
      unfold Matrix.IsHermitian; simp [H, hP.eq, hQ.eq]
    have hconj : Z * H t * Zᴴ = H (-t) := by
      simp only [H, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hZP, hZQ]
      ext i j; simp [Complex.ofReal_neg]
    dsimp only [Φ]
    rw [← hconj, phiEnt_conj_unitary hH_herm hZ]
  have hΦ'0 : Φ' 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
    have hd1 : HasDerivAt Φ (Φ' 0) 0 := hΦ_deriv 0 h0_mem
    have hd1' : HasDerivAt Φ (Φ' 0) (-0) := by simpa using hd1
    have hd2 : HasDerivAt (fun t => Φ (-t)) (-Φ' 0) 0 := by
      have h := hd1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa only [Function.comp_def, mul_neg_one] using h
    have hd2' : HasDerivAt Φ (-Φ' 0) 0 :=
      hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hΦ_even s).symm)
    have heq := hd1.unique hd2'
    linarith
  let C : ℝ := 2 * phiEnt Q + 4 * (Q * Q).trace.re
  have hΦ'_deriv_le : ∀ t ∈ Set.Ioo (-1 - δ) (1 + δ), ∃ d2 : ℝ, HasDerivAt Φ' d2 t ∧ d2 ≤ C := by
    intro t ht
    obtain ⟨L', hL', hEQ⟩ := exists_hasDerivAt_cfc_log ht hH_pos (hH_deriv t)
    have h1 : HasDerivAt (fun s => (H s * cfc Real.log (H s) * Q).trace.re)
        ((Q * cfc Real.log (H t) * Q + H t * L' * Q).trace.re) t := by
      have hprod := ((hH_deriv t).fun_mul hL').fun_mul (hasDerivAt_const t Q)
      have htr := hasDerivAt_trace_re hprod
      have hval : ((Q * cfc Real.log (H t) + H t * L') * Q +
          H t * cfc Real.log (H t) * 0).trace.re =
          (Q * cfc Real.log (H t) * Q + H t * L' * Q).trace.re := by
        simp only [Matrix.mul_zero, add_zero, Matrix.add_mul]
      rwa [hval] at htr
    have hHQ_deriv : HasDerivAt (fun s => (H s * Q).trace.re) ((Q * Q).trace.re) t := by
      have hprod := (hH_deriv t).fun_mul (hasDerivAt_const t Q)
      have htr := hasDerivAt_trace_re hprod
      have hval : (Q * Q + H t * 0).trace.re = (Q * Q).trace.re := by
        simp only [Matrix.mul_zero, add_zero]
      rwa [hval] at htr
    have hr_deriv : HasDerivAt r (2 * (H t * Q).trace.re) t := by
      have hH2 := (hH_deriv t).fun_mul (hH_deriv t)
      have htr := hasDerivAt_trace_re hH2
      have hval : (Q * H t + H t * Q).trace.re = 2 * (H t * Q).trace.re := by
        simp only [trace_add, Complex.add_re, Matrix.trace_mul_comm Q (H t)]; ring
      rwa [hval] at htr
    have h2 : HasDerivAt (fun s => (H s * Q).trace.re * Real.log (r s))
        ((Q * Q).trace.re * Real.log (r t) +
          (H t * Q).trace.re * (2 * (H t * Q).trace.re / r t)) t :=
      hHQ_deriv.fun_mul (hr_deriv.log (ne_of_gt (hr_pos t ht)))
    have htot : HasDerivAt Φ'
        (4 * (Q * cfc Real.log (H t) * Q + H t * L' * Q).trace.re -
          2 * ((Q * Q).trace.re * Real.log (r t) +
            (H t * Q).trace.re * (2 * (H t * Q).trace.re / r t))) t := by
      have h := (h1.const_mul 4).fun_sub (h2.const_mul 2)
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      dsimp only [Φ']; ring
    refine ⟨_, htot, ?_⟩
    have hquad := trace_second_deriv_log_eq (hH_pos t ht) hQ hEQ
    set L := cfc Real.log (H t)
    have hL : L.IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log (H t))
    set V : Matrix ι ι ℂ := (hL.eigenvectorUnitary : Matrix ι ι ℂ)
    set d := hL.eigenvalues
    set Qt : Matrix ι ι ℂ := Vᴴ * Q * V
    have hV'V : Vᴴ * V = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
    have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hL.eigenvectorUnitary.2
    have hQt_H : Qt.IsHermitian := by
      unfold Matrix.IsHermitian
      simp only [Qt, conjTranspose_mul, conjTranspose_conjTranspose, hQ.eq, Matrix.mul_assoc]
    have hQt_tr : (Qt * Qt).trace.re = (Q * Q).trace.re := by
      have hsq : Qt * Qt = Vᴴ * (Q * Q) * V := by
        calc
          Qt * Qt = Vᴴ * Q * (V * Vᴴ) * Q * V := by simp only [Qt, Matrix.mul_assoc]
          _ = Vᴴ * (Q * Q) * V := by rw [hVV', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hsq, Matrix.trace_mul_cycle, hVV', Matrix.one_mul]
    have hQ2_pos : 0 < (Q * Q).trace.re := by
      rw [← sum_normSq_eq_trace_sq hQ]
      have hex : ∃ i j, Q i j ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hQ0 (Matrix.ext fun i j => hno i j)
      obtain ⟨i₀, j₀, hij₀⟩ := hex
      have h1' : Complex.normSq (Q i₀ j₀) ≤ ∑ j, Complex.normSq (Q i₀ j) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j₀)
      have h2' : (∑ j, Complex.normSq (Q i₀ j)) ≤ ∑ i, ∑ j, Complex.normSq (Q i j) :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
          (Finset.mem_univ i₀)
      exact lt_of_lt_of_le (Complex.normSq_pos.mpr hij₀) (h1'.trans h2')
    have hrt_eq : r t = ∑ i, Real.exp (d i) ^ 2 := by
      obtain ⟨hH_exp, _⟩ := cfc_log_deriv_eigenbasis (hH_pos t ht) hEQ
      have hH2 : H t * H t = V * diagonal (fun i => ((Real.exp (d i) ^ 2 : ℝ) : ℂ)) * Vᴴ := by
        conv_lhs => rw [hH_exp]
        have hmid : (V * diagonal (fun i => (Real.exp (d i) : ℂ)) * Vᴴ) *
            (V * diagonal (fun i => (Real.exp (d i) : ℂ)) * Vᴴ) =
            V * (diagonal (fun i => (Real.exp (d i) : ℂ)) * ((Vᴴ * V) *
              diagonal (fun i => (Real.exp (d i) : ℂ)))) * Vᴴ := by simp only [Matrix.mul_assoc]
        rw [hmid, hV'V, Matrix.one_mul, diagonal_mul_diagonal]
        congr 3; funext i; push_cast; ring
      dsimp only [r]
      rw [hH2, Matrix.trace_mul_cycle, hV'V, Matrix.one_mul, trace_diagonal, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    let p : ι → ℝ := fun i => Real.exp (d i) ^ 2 / r t
    have hp_pos : ∀ i, 0 < p i := fun i => div_pos (sq_pos_of_pos (Real.exp_pos _)) (hr_pos t ht)
    have hp_sum : ∑ i, p i = 1 := by
      simp only [p, ← Finset.sum_div, ← hrt_eq]
      exact div_self (ne_of_gt (hr_pos t ht))
    have hstep2 : ∑ i, ∑ j, divDiffMulLog (Real.exp (d i)) (Real.exp (d j)) *
          Complex.normSq (Qt i j) ≤
        (Q * Q).trace.re + (1 / 2) * (Q * Q).trace.re * Real.log (r t) +
          (1 / 2) * ∑ i, ∑ j, Complex.normSq (Qt i j) * Real.log ((p i + p j) / 2) := by
      have hpt : ∀ i j, divDiffMulLog (Real.exp (d i)) (Real.exp (d j)) * Complex.normSq (Qt i j) ≤
          (1 + (1 / 2) * Real.log (r t) + (1 / 2) * Real.log ((p i + p j) / 2)) *
            Complex.normSq (Qt i j) := by
        intro i j
        refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
        have hle := divDiffMulLog_le (Real.exp_pos (d i)) (Real.exp_pos (d j))
        have hfac : (Real.exp (d i) ^ 2 + Real.exp (d j) ^ 2) / 2 = r t * ((p i + p j) / 2) := by
          dsimp only [p]; field_simp [ne_of_gt (hr_pos t ht)]
        rw [hfac, Real.log_mul (ne_of_gt (hr_pos t ht)) (by linarith [hp_pos i, hp_pos j])] at hle
        linarith
      have hsum_le :
          (∑ i, ∑ j, divDiffMulLog (Real.exp (d i)) (Real.exp (d j)) * Complex.normSq (Qt i j)) ≤
          ∑ i, ∑ j, (1 + (1 / 2) * Real.log (r t) + (1 / 2) * Real.log ((p i + p j) / 2)) *
            Complex.normSq (Qt i j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      have hQt_norm : ∑ i, ∑ j, Complex.normSq (Qt i j) = (Q * Q).trace.re := by
        rw [sum_normSq_eq_trace_sq hQt_H, hQt_tr]
      have hrhs_eq : (∑ i, ∑ j,
            (1 + (1 / 2) * Real.log (r t) + (1 / 2) * Real.log ((p i + p j) / 2)) *
              Complex.normSq (Qt i j)) =
          (Q * Q).trace.re + (1 / 2) * (Q * Q).trace.re * Real.log (r t) +
            (1 / 2) * ∑ i, ∑ j, Complex.normSq (Qt i j) * Real.log ((p i + p j) / 2) := by
        have hsplit : ∀ i j,
            (1 + (1 / 2) * Real.log (r t) + (1 / 2) * Real.log ((p i + p j) / 2)) *
              Complex.normSq (Qt i j) =
            (1 + (1 / 2) * Real.log (r t)) * Complex.normSq (Qt i j) +
              (1 / 2) * (Complex.normSq (Qt i j) * Real.log ((p i + p j) / 2)) := fun i j => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hQt_norm]
        ring
      linarith
    have hstep1 : ∑ i, ∑ j, Complex.normSq (Qt i j) * Real.log ((p i + p j) / 2) ≤ phiEnt Q := by
      let c : ℝ := Real.sqrt (Q * Q).trace.re
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hQ2_pos
      have hc2 : c ^ 2 = (Q * Q).trace.re := Real.sq_sqrt (le_of_lt hQ2_pos)
      let Qhat : Matrix ι ι ℂ := ((c⁻¹ : ℝ) : ℂ) • Qt
      have hQhat_H : Qhat.IsHermitian := by
        unfold Matrix.IsHermitian
        simp [Qhat, hQt_H.eq]
      have hQhat_tr : (Qhat * Qhat).trace.re = 1 := by
        have hsq : Qhat * Qhat = ((c⁻¹ ^ 2 : ℝ) : ℂ) • (Qt * Qt) := by
          ext i j
          simp only [Qhat, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        rw [hsq, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hQt_tr, inv_pow, hc2, inv_mul_cancel₀ (ne_of_gt hQ2_pos)]
      have hls := log_schur_entropy_le hp_pos hp_sum hQhat_H hQhat_tr
      have hls_mul := mul_le_mul_of_nonneg_left hls (le_of_lt hQ2_pos)
      have hlhs_eq : (Q * Q).trace.re *
          ∑ i, ∑ j, Complex.normSq (Qhat i j) * Real.log ((p i + p j) / 2) =
          ∑ i, ∑ j, Complex.normSq (Qt i j) * Real.log ((p i + p j) / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Qhat, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]
        have h1' : (Q * Q).trace.re * (c⁻¹ * c⁻¹) = 1 := by
          rw [← hc2]; field_simp [ne_of_gt hc_pos]
        calc
          (Q * Q).trace.re * (c⁻¹ * c⁻¹ * Complex.normSq (Qt i j) * Real.log ((p i + p j) / 2))
            = ((Q * Q).trace.re * (c⁻¹ * c⁻¹)) *
                (Complex.normSq (Qt i j) * Real.log ((p i + p j) / 2)) := by ring
          _ = Complex.normSq (Qt i j) * Real.log ((p i + p j) / 2) := by rw [h1', one_mul]
      have hrhs_eq : (Q * Q).trace.re * -(Qhat * Qhat).vonNeumannEntropy = phiEnt Q := by
        rw [← phiEnt_of_trace_sq_eq_one hQhat_tr, ← hc2]
        have hQt_eq : Qt = (c : ℂ) • Qhat := by
          ext i j
          simp only [Qhat, Matrix.smul_apply, smul_eq_mul]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hc_pos),
            Complex.ofReal_one, one_mul]
        have hphi1 : phiEnt Qt = c ^ 2 * phiEnt Qhat := by
          conv_lhs => rw [hQt_eq]
          exact phiEnt_smul_of_nonneg hQhat_H (le_of_lt hc_pos)
        have hphi2 : phiEnt Qt = phiEnt Q := by
          have hVstar : Vᴴ ∈ unitaryGroup ι ℂ := by
            rw [Matrix.mem_unitaryGroup_iff]
            simpa [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose] using hV'V
          have hQt' : Qt = Vᴴ * Q * (Vᴴ)ᴴ := by simp [Qt, conjTranspose_conjTranspose]
          rw [hQt', phiEnt_conj_unitary hQ hVstar]
        linarith
      linarith
    have hsq_nn : 0 ≤ (H t * Q).trace.re * (2 * (H t * Q).trace.re / r t) := by
      have : (H t * Q).trace.re * (2 * (H t * Q).trace.re / r t) =
          2 * (H t * Q).trace.re ^ 2 / r t := by ring
      rw [this]
      exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt (hr_pos t ht))
    dsimp only [C]
    linarith [hquad, hstep2, hstep1, hsq_nn]
  let ψ : ℝ → ℝ := fun t => Φ t - (C / 2) * t ^ 2
  let ψ' : ℝ → ℝ := fun t => Φ' t - C * t
  have hsub_oo : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-1 - δ) (1 + δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t ht => by
    have h1 := hΦ_deriv t (hsub_oo ht)
    have h2 : HasDerivAt (fun s : ℝ => (C / 2) * s ^ 2) (C * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (C / 2)
      have heq : C / 2 * ((2 : ℕ) * t ^ (2 - 1)) = C * t := by push_cast; ring
      rwa [heq] at hp
    exact h1.fun_sub h2
  have hψ'_anti : AntitoneOn ψ' (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => by
        obtain ⟨d2, hd2, _⟩ := hΦ'_deriv_le t (hsub_oo ht)
        exact (hd2.fun_sub ((hasDerivAt_id t).const_mul C)).continuousAt.continuousWithinAt)
      (fun t ht => by
        obtain ⟨d2, hd2, _⟩ := hΦ'_deriv_le t (hsub_oo (interior_subset ht))
        exact (hd2.fun_sub ((hasDerivAt_id t).const_mul C)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨d2, hd2, hd2_le⟩ := hΦ'_deriv_le t (hsub_oo (interior_subset ht))
        have hsub_d : HasDerivAt ψ' (d2 - C) t := by
          simpa using hd2.fun_sub ((hasDerivAt_id t).const_mul C)
        rw [hsub_d.deriv]
        linarith)
  have hψ'_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ' t ≤ 0 := fun t ht => by
    have h0 : ψ' 0 = 0 := by simp [ψ', hΦ'0]
    rw [← h0]
    exact hψ'_anti (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
  have hψ_anti : AntitoneOn ψ (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hψ_deriv t (interior_subset ht)).deriv]
        exact hψ'_nonpos t (interior_subset ht))
  have h10 : ψ 1 ≤ ψ 0 :=
    hψ_anti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hH1 : H 1 = P + Q := by simp [H]
  have hH0 : H 0 = P := by simp [H]
  dsimp only [ψ, Φ, C] at h10
  rw [hH1, hH0] at h10
  linarith

end MatrixLogDerivative

/-- **Ball–Carlen–Lieb `q = 2` entropy inequality** (general positive-semidefinite case):
for Hermitian `P, Q` with `P + Q ≥ 0`, `P - Q ≥ 0`, and a unitary `Z` satisfying
`Z P Zᴴ = P` and `Z Q Zᴴ = -Q`,
`phiEnt (P + Q) - phiEnt P ≤ phiEnt Q + 2 * Tr(Q^2)`. -/
theorem ballCarlenLieb_q2 {P Q Z : Matrix ι ι ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hadd : (P + Q).PosSemidef) (hsub : (P - Q).PosSemidef)
    (hZ : Z ∈ unitaryGroup ι ℂ) (hZP : Z * P * Zᴴ = P) (hZQ : Z * Q * Zᴴ = -Q) :
    phiEnt (P + Q) - phiEnt P ≤ phiEnt Q + 2 * (Q * Q).trace.re := by
  have hZ1 : Z * (1 : Matrix ι ι ℂ) * Zᴴ = 1 := by
    rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hZ]
  have hpsd_add_posdef : ∀ A B : Matrix ι ι ℂ, A.PosSemidef → B.PosDef → (A + B).PosDef := by
    intro A B hA hB
    exact ⟨hA.1.add hB.1, fun x hx => by
      have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * (A + B) i j * xj) =
          (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) +
          (x.sum fun i xi => x.sum fun j xj => star xi * B i j * xj) := by
        simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum_add]
      rw [hsum]
      exact add_pos_of_nonneg_of_pos (hA.2 x) (hB.2 hx)⟩
  let Pε : ℝ → Matrix ι ι ℂ := fun ε => P + (ε : ℂ) • (1 : Matrix ι ι ℂ)
  have hstep : ∀ ε : ℝ, 0 < ε →
      phiEnt (Pε ε + Q) - phiEnt (Pε ε) ≤ phiEnt Q + 2 * (Q * Q).trace.re := by
    intro ε hε
    have hPε_H : (Pε ε).IsHermitian := by
      unfold Matrix.IsHermitian; simp [Pε, hP.eq]
    have hε1 : ((ε : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
      have hsm : (ε : ℂ) • (1 : Matrix ι ι ℂ) = ε • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]; exact Matrix.PosDef.one.smul hε
    have haddε : (Pε ε + Q).PosDef := by
      have heq : Pε ε + Q = (P + Q) + (ε : ℂ) • (1 : Matrix ι ι ℂ) := by dsimp only [Pε]; abel
      rw [heq]; exact hpsd_add_posdef _ _ hadd hε1
    have hsubε : (Pε ε - Q).PosDef := by
      have heq : Pε ε - Q = (P - Q) + (ε : ℂ) • (1 : Matrix ι ι ℂ) := by dsimp only [Pε]; abel
      rw [heq]; exact hpsd_add_posdef _ _ hsub hε1
    have hZPε : Z * Pε ε * Zᴴ = Pε ε := by
      simp only [Pε, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hZP, hZ1]
    exact ballCarlenLieb_q2_posDef hPε_H hQ haddε hsubε hZ hZPε hZQ
  have hcont_phi : ∀ A : Matrix ι ι ℂ, A.IsHermitian →
      Tendsto (fun ε : ℝ => phiEnt (A + (ε : ℂ) • (1 : Matrix ι ι ℂ))) (𝓝[>] 0) (𝓝 (phiEnt A)) := by
    intro A hA
    let f : ℝ → Matrix ι ι ℂ := fun ε =>
      (A + (ε : ℂ) • (1 : Matrix ι ι ℂ)) * (A + (ε : ℂ) • (1 : Matrix ι ι ℂ))
    have hf_cont : Continuous f := by
      have hlin : Continuous (fun ε : ℝ => A + (ε : ℂ) • (1 : Matrix ι ι ℂ)) :=
        continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
      exact hlin.mul hlin
    have hf0 : f 0 = A * A := by simp [f]
    have hf_herm : ∀ ε : ℝ, (f ε).IsHermitian := fun ε => by
      have hε : (A + (ε : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
        unfold Matrix.IsHermitian; simp [hA.eq]
      unfold Matrix.IsHermitian; rw [conjTranspose_mul, hε.eq]
    have hA2_H : (A * A).IsHermitian := by
      unfold Matrix.IsHermitian; rw [conjTranspose_mul, hA.eq]
    have hvn_lim : Tendsto (fun ε : ℝ => -(f ε).vonNeumannEntropy) (𝓝[>] 0)
        (𝓝 (-(A * A).vonNeumannEntropy)) := by
      have h1 : Tendsto f (𝓝[>] 0) (𝓝[{M : Matrix ι ι ℂ | M.IsHermitian}] (A * A)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall hf_herm⟩
        have h0 := (hf_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [hf0] at h0
      exact ((Matrix.continuousOn_vonNeumannEntropy (A * A) hA2_H).tendsto.comp h1).neg
    have htr_cont : Continuous (fun ε : ℝ => (f ε).trace.re) := by
      have htr : Continuous (fun M : Matrix ι ι ℂ => M.trace) := by
        unfold Matrix.trace Matrix.diag
        fun_prop
      exact Complex.continuous_re.comp (htr.comp hf_cont)
    have htrlog_lim : Tendsto (fun ε : ℝ => (f ε).trace.re * Real.log ((f ε).trace.re)) (𝓝[>] 0)
        (𝓝 ((A * A).trace.re * Real.log ((A * A).trace.re))) := by
      have h0 := ((Real.continuous_mul_log.comp htr_cont).continuousAt (x := (0 : ℝ))).tendsto
      have h0' := h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa only [Function.comp_def, hf0] using h0'
    exact hvn_lim.sub htrlog_lim
  have hlim1 : Tendsto (fun ε : ℝ => phiEnt (Pε ε + Q)) (𝓝[>] 0) (𝓝 (phiEnt (P + Q))) := by
    have heq : (fun ε : ℝ => phiEnt (Pε ε + Q)) =
        fun ε : ℝ => phiEnt ((P + Q) + (ε : ℂ) • (1 : Matrix ι ι ℂ)) := by
      funext ε; congr 1; dsimp only [Pε]; abel
    rw [heq]
    exact hcont_phi (P + Q) (hP.add hQ)
  have hlim2 : Tendsto (fun ε : ℝ => phiEnt (Pε ε)) (𝓝[>] 0) (𝓝 (phiEnt P)) :=
    hcont_phi P hP
  exact le_of_tendsto (hlim1.sub hlim2) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hstep ε hε)

end Papers.arxiv_2208_09178

end
