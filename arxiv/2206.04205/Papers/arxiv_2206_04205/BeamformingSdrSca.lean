module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Li, Wanming Hao, Fuhui Zhou, Shouyi
   Yang, Naofal Al-Dhahir, "Min-Max Latency Optimization for IRS-aided Cell-Free Mobile Edge
   Computing Systems", arXiv:2206.04205 (v1), https://arxiv.org/abs/2206.04205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2206_04205.MudOptimization
public import Papers.arxiv_2206_04205.SystemModel

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# IRS Reflecting Beamforming via SDR and Alternating Monotonicity

This module formalizes the quadratic-linear channel expansion, semidefinite relaxation (SDR),
and Proposition 2 alternating monotonicity and convergence of *Min-Max Latency Optimization for
IRS-aided Cell-Free Mobile Edge Computing Systems* (`arXiv:2206.04205v1`), establishing:
1. The quadratic-linear expansion of received signal power in the IRS phase-shift vector `v`
   (`Eq. (21)`, `main.tex` lines 385–387), together with Hermitian positive semidefiniteness of
   `C_{k,j} = a_{k,j} a_{k,j}^H`.
2. Homogenization (`P3.4` to `P3.5`, `OptJ` / `Eq. (23a)`), rank-one matrix lifting `V = v̄ v̄^H`
   (`OptK1`–`OptK4`), semidefinite relaxation (`P3.5` to `P3.7`), and convexity of `P3.7`.
3. Monotonic non-increase and convergence of the maximum edge latency along alternating
   minimization in Algorithm 2 (`Proposition 2`, Appendix B).

## Main declarations
- `irsPhaseVec`, `steeringCrossVec`, `directChannelCoeff`, `quadChannelMatrix`, `linearCrossVec`,
  `quadChannelMatrix_posSemidef`, `receivedSignalPower_eq_quad_linear`: quadratic-linear signal
  power decomposition (`Eq. (21)`).
- `homogPhaseVec`, `homogChannelMatrix`, `homog_quad_form_eq`, `rankOneLift`,
  `trace_homog_lift_eq`, `rankOneLift_diag_eq_one`, `rankOneLift_posSemidef`,
  `isFeasibleP3_4_iff_p3_5`, `isFeasibleP3_5_iff_p3_6`, `isFeasibleP3_5_implies_p3_7_sdr`,
  `isConvex_feasibleP3_7`: homogenization, rank-one equivalence, SDR relaxation, and convexity.
- `maxEdgeLatency`, `proposition2_alg2_monotone`, `proposition2_alg2_seq_antitone`,
  `proposition2_alg2_seq_converges`: Proposition 2 monotonicity and convergence of Algorithm 2.

## Source correspondence
- `main.tex` Section III-B2 (`Eq. (21)`, `OptI`, `OptJ`, `OptK`, `OptLL`, lines 378–441):
  quadratic-linear expansion and SDR.
- `main.tex` Proposition 2 & Appendix B (lines 442–461, 708–710): Algorithm 2 monotonicity and
  convergence.
-/

public section

namespace Papers.arxiv_2206_04205

open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder

section QuadraticLinearExpansion

/-- Stacked IRS reflecting vector `v = [e^{j θ_{1,1}}, ..., e^{j θ_{I,N}}]^T ∈ ℂ^{I × N}`
with unit reflection amplitudes (`main.tex` line 382). -/
noncomputable def irsPhaseVec {I N : ℕ} (θ : Fin I → Fin N → ℝ) : Fin I × Fin N → ℂ :=
  fun p => Complex.exp (Complex.I * (θ p.1 p.2 : ℂ))

theorem irsPhaseVec_def {I N : ℕ} (θ : Fin I → Fin N → ℝ) :
    irsPhaseVec θ = fun p => Complex.exp (Complex.I * (θ p.1 p.2 : ℂ)) := by
  unfold irsPhaseVec
  rfl

@[simp]
theorem irsPhaseVec_apply {I N : ℕ} (θ : Fin I → Fin N → ℝ) (p : Fin I × Fin N) :
    irsPhaseVec θ p = Complex.exp (Complex.I * (θ p.1 p.2 : ℂ)) := by
  rw [irsPhaseVec_def]

/-- Unit-modulus constraint `|v_n|^2 = 1` on every coordinate (`OptI2`). -/
def IsUnitModulusVec {ι : Type*} (v : ι → ℂ) : Prop :=
  ∀ i, ‖v i‖ ^ 2 = 1

theorem isUnitModulusVec_def {ι : Type*} (v : ι → ℂ) :
    IsUnitModulusVec v ↔ ∀ i, ‖v i‖ ^ 2 = 1 := by
  unfold IsUnitModulusVec
  rfl

theorem isUnitModulusVec_irsPhaseVec {I N : ℕ} (θ : Fin I → Fin N → ℝ) :
    IsUnitModulusVec (irsPhaseVec θ) := by
  rw [isUnitModulusVec_def]
  intro p
  rw [irsPhaseVec_apply, Complex.norm_exp_I_mul_ofReal, one_pow]

/-- Cascaded steering vector `a_{k,j} = √P_t diag(h_{r,j}^H) G^H w_k ∈ ℂ^{I × N}`
(`main.tex` line 382, corrected to index `h_{r,j}` as in line 389). -/
noncomputable def steeringCrossVec {K B I M N : ℕ} (P_t : ℝ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) : Fin I × Fin N → ℂ :=
  fun p => (Real.sqrt P_t : ℂ) * star (h_r j p.1 p.2) *
    ∑ bm : Fin B × Fin M, star (G_bs bm.1 p.1 bm.2 p.2) * (w k).ofLp bm

theorem steeringCrossVec_def {K B I M N : ℕ} (P_t : ℝ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) :
    steeringCrossVec P_t G_bs h_r w k j =
      fun p => (Real.sqrt P_t : ℂ) * star (h_r j p.1 p.2) *
        ∑ bm : Fin B × Fin M, star (G_bs bm.1 p.1 bm.2 p.2) * (w k).ofLp bm := by
  unfold steeringCrossVec
  rfl

@[simp]
theorem steeringCrossVec_apply {K B I M N : ℕ} (P_t : ℝ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) (p : Fin I × Fin N) :
    steeringCrossVec P_t G_bs h_r w k j p =
      (Real.sqrt P_t : ℂ) * star (h_r j p.1 p.2) *
        ∑ bm : Fin B × Fin M, star (G_bs bm.1 p.1 bm.2 p.2) * (w k).ofLp bm := by
  rw [steeringCrossVec_def]

/-- Direct-link complex gain `d_{k,j} = √P_t w_k^H h_{d,j} ∈ ℂ` (`main.tex` line 382). -/
noncomputable def directChannelCoeff {K B M : ℕ} (P_t : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) : ℂ :=
  (Real.sqrt P_t : ℂ) * ⟪w k, WithLp.toLp 2 (stackedDirectChannel h_d j)⟫_ℂ

theorem directChannelCoeff_def {K B M : ℕ} (P_t : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) :
    directChannelCoeff P_t h_d w k j =
      (Real.sqrt P_t : ℂ) * ⟪w k, WithLp.toLp 2 (stackedDirectChannel h_d j)⟫_ℂ := by
  unfold directChannelCoeff
  rfl

/-- Rank-one quadratic channel matrix `C_{k,j} = a_{k,j} a_{k,j}^H` (`main.tex` line 389). -/
def quadChannelMatrix {ι : Type*} (a : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec a (star a)

theorem quadChannelMatrix_def {ι : Type*} (a : ι → ℂ) :
    quadChannelMatrix a = Matrix.vecMulVec a (star a) := by
  unfold quadChannelMatrix
  rfl

@[simp]
theorem quadChannelMatrix_apply {ι : Type*} (a : ι → ℂ) (p q : ι) :
    quadChannelMatrix a p q = a p * star (a q) := by
  rw [quadChannelMatrix_def, Matrix.vecMulVec_apply, Pi.star_apply]

/-- Positive semidefiniteness `C_{k,j} = a_{k,j} a_{k,j}^H ⪰ 0`. -/
theorem quadChannelMatrix_posSemidef {ι : Type*} [Finite ι] (a : ι → ℂ) :
    (quadChannelMatrix a).PosSemidef := by
  rw [quadChannelMatrix_def]
  exact Matrix.posSemidef_vecMulVec_self_star a

theorem quadChannelMatrix_isHermitian {ι : Type*} [Finite ι] (a : ι → ℂ) :
    (quadChannelMatrix a).IsHermitian :=
  (quadChannelMatrix_posSemidef a).isHermitian

/-- Linear cross-term vector `u_{k,j} = d_{k,j} a_{k,j}` (`main.tex` line 389). -/
def linearCrossVec {ι : Type*} (d : ℂ) (a : ι → ℂ) : ι → ℂ :=
  d • a

theorem linearCrossVec_def {ι : Type*} (d : ℂ) (a : ι → ℂ) :
    linearCrossVec d a = d • a := by
  unfold linearCrossVec
  rfl

@[simp]
theorem linearCrossVec_apply {ι : Type*} (d : ℂ) (a : ι → ℂ) (p : ι) :
    linearCrossVec d a p = d * a p := by
  rw [linearCrossVec_def, Pi.smul_apply, smul_eq_mul]

/-- Quadratic-linear form `v^H C v + 2 Re{v^H u} + |d|^2` in the phase vector `v`. -/
noncomputable def quadLinearSignalTerm {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (d : ℂ) (v : ι → ℂ) : ℝ :=
  ((star v) ⬝ᵥ ((quadChannelMatrix a).mulVec v)).re +
    2 * ((star v) ⬝ᵥ (linearCrossVec d a)).re + ‖d‖ ^ 2

theorem quadLinearSignalTerm_def {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (d : ℂ) (v : ι → ℂ) :
    quadLinearSignalTerm a d v =
      ((star v) ⬝ᵥ ((quadChannelMatrix a).mulVec v)).re +
        2 * ((star v) ⬝ᵥ (linearCrossVec d a)).re + ‖d‖ ^ 2 := by
  unfold quadLinearSignalTerm
  rfl

theorem quadLinearSignalTerm_eq_norm_sq {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (d : ℂ) (v : ι → ℂ) :
    quadLinearSignalTerm a d v = ‖d + (star a) ⬝ᵥ v‖ ^ 2 := by
  rw [quadLinearSignalTerm_def]
  set s : ℂ := (star a) ⬝ᵥ v
  have hstar_s : star s = ∑ i : ι, star (v i) * a i := by
    dsimp only [s]
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
  have hquad : (star v) ⬝ᵥ ((quadChannelMatrix a).mulVec v) = star s * s := by
    rw [hstar_s]
    dsimp only [s]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, quadChannelMatrix_apply]
    calc ∑ i, star (v i) * ∑ j, a i * star (a j) * v j
        = ∑ i, ∑ j, (star (v i) * a i) * (star (a j) * v j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i, star (v i) * a i) * ∑ j, star (a j) * v j := by
          rw [Finset.sum_mul_sum]
  have hlin : (star v) ⬝ᵥ (linearCrossVec d a) = star s * d := by
    rw [hstar_s]
    simp only [dotProduct, Pi.star_apply, linearCrossVec_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hre : 2 * ((star s * d).re : ℂ) = star s * d + s * star d := by
    have hconj := Complex.add_conj (star s * d)
    simp only [starRingEnd_apply, star_mul, star_star] at hconj
    push_cast at hconj
    calc 2 * ((star s * d).re : ℂ) = star s * d + star d * s := hconj.symm
      _ = star s * d + s * star d := by ring
  have hs_re : ((star s * s).re : ℂ) = star s * s := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re (‖s‖ ^ 2)]
  have hcast :
      (((star v) ⬝ᵥ ((quadChannelMatrix a).mulVec v)).re +
        2 * ((star v) ⬝ᵥ (linearCrossVec d a)).re + ‖d‖ ^ 2 : ℝ) =
      ((‖d + s‖ ^ 2 : ℝ) : ℂ) := by
    rw [hquad, hlin, Complex.sq_norm (d + s), Complex.sq_norm d]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, hs_re, hre]
    simp only [starRingEnd_apply, map_add]
    ring
  exact Complex.ofReal_injective hcast

private lemma stackedEffectiveChannel_inner_eq {K B I M N : ℕ} (P_t : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) :
    (Real.sqrt P_t : ℂ) *
      ⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ =
    directChannelCoeff P_t h_d w k j +
      (star (steeringCrossVec P_t G_bs h_r w k j)) ⬝ᵥ (irsPhaseVec θ) := by
  rw [directChannelCoeff_def]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    steeringCrossVec_apply, irsPhaseVec_apply]
  rw [Finset.mul_sum, Finset.mul_sum]
  have hrefl :
      (∑ bm : Fin B × Fin M, (Real.sqrt P_t : ℂ) *
        ((∑ i : Fin I, ∑ n : Fin N,
          (∑ m : Fin N, G_bs bm.1 i bm.2 m *
            if m = n then Complex.exp (Complex.I * (θ i m : ℂ)) else 0) * h_r j i n) *
          star ((w k).ofLp bm))) =
      ∑ p : Fin I × Fin N,
        star ((Real.sqrt P_t : ℂ) * star (h_r j p.1 p.2) *
          ∑ bm : Fin B × Fin M, star (G_bs bm.1 p.1 bm.2 p.2) * (w k).ofLp bm) *
          Complex.exp (Complex.I * (θ p.1 p.2 : ℂ)) := by
    have h1 :
        (∑ bm : Fin B × Fin M, (Real.sqrt P_t : ℂ) *
          ((∑ i : Fin I, ∑ n : Fin N,
            (∑ m : Fin N, G_bs bm.1 i bm.2 m *
              if m = n then Complex.exp (Complex.I * (θ i m : ℂ)) else 0) * h_r j i n) *
            star ((w k).ofLp bm))) =
        ∑ bm : Fin B × Fin M, ∑ p : Fin I × Fin N,
          (Real.sqrt P_t : ℂ) * G_bs bm.1 p.1 bm.2 p.2 *
            Complex.exp (Complex.I * (θ p.1 p.2 : ℂ)) * h_r j p.1 p.2 *
            star ((w k).ofLp bm) := by
      refine Finset.sum_congr rfl fun bm _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte]
        ring
      · intro m _ hm
        simp [hm]
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [star_mul, star_sum, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bm _ => by ring
  calc ∑ bm : Fin B × Fin M,
        (Real.sqrt P_t : ℂ) *
          (stackedEffectiveChannel h_d G_bs h_r θ j bm * star ((w k).ofLp bm))
      = ∑ bm : Fin B × Fin M,
          ((Real.sqrt P_t : ℂ) * (h_d j bm.1 bm.2 * star ((w k).ofLp bm)) +
           (Real.sqrt P_t : ℂ) *
            ((∑ i : Fin I, ∑ n : Fin N,
              (∑ m : Fin N, G_bs bm.1 i bm.2 m *
                if m = n then Complex.exp (Complex.I * (θ i m : ℂ)) else 0) * h_r j i n) *
              star ((w k).ofLp bm))) := by
          refine Finset.sum_congr rfl fun bm _ => ?_
          rw [stackedEffectiveChannel_apply, effectiveChannel_def]
          simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            irsDiagMatrix_def, Matrix.diagonal_apply]
          ring
    _ = (∑ bm : Fin B × Fin M,
          (Real.sqrt P_t : ℂ) * (h_d j bm.1 bm.2 * star ((w k).ofLp bm))) +
        (∑ bm : Fin B × Fin M, (Real.sqrt P_t : ℂ) *
          ((∑ i : Fin I, ∑ n : Fin N,
            (∑ m : Fin N, G_bs bm.1 i bm.2 m *
              if m = n then Complex.exp (Complex.I * (θ i m : ℂ)) else 0) * h_r j i n) *
            star ((w k).ofLp bm))) :=
          Finset.sum_add_distrib
    _ = (∑ bm : Fin B × Fin M,
          (Real.sqrt P_t : ℂ) *
            (stackedDirectChannel h_d j bm * star ((w k).ofLp bm))) +
        ∑ p : Fin I × Fin N,
          star ((Real.sqrt P_t : ℂ) * star (h_r j p.1 p.2) *
            ∑ bm : Fin B × Fin M, star (G_bs bm.1 p.1 bm.2 p.2) * (w k).ofLp bm) *
            Complex.exp (Complex.I * (θ p.1 p.2 : ℂ)) := by
          rw [hrefl]
          congr 1
          refine Finset.sum_congr rfl fun bm _ => ?_
          rw [stackedDirectChannel_apply]

/-- Quadratic-linear expansion of received signal power (`Eq. (21)`, `main.tex` lines 382–389):
`P_t |w_k^H (h_{d,j} + G Θ h_{r,j})|^2 = v^H C_{k,j} v + 2 Re{v^H u_{k,j}} + |d_{k,j}|^2`. -/
theorem receivedSignalPower_eq_quad_linear {K B I M N : ℕ}
    {P_t : ℝ} (hP : 0 ≤ P_t)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) :
    receivedSignalPower P_t h_d G_bs h_r θ w k j =
      ((star (irsPhaseVec θ)) ⬝ᵥ
        ((quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j)).mulVec
          (irsPhaseVec θ))).re +
      2 * ((star (irsPhaseVec θ)) ⬝ᵥ
        (linearCrossVec (directChannelCoeff P_t h_d w k j)
          (steeringCrossVec P_t G_bs h_r w k j))).re +
      ‖directChannelCoeff P_t h_d w k j‖ ^ 2 := by
  rw [← quadLinearSignalTerm_def, quadLinearSignalTerm_eq_norm_sq, receivedSignalPower_def,
    ← stackedEffectiveChannel_inner_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg P_t), mul_pow, Real.sq_sqrt hP]

end QuadraticLinearExpansion

section HomogenizationAndSdr

/-- Homogenized phase vector `v̄ = [v; 1] ∈ ℂ^{ι + 1}` (`main.tex` line 415). -/
def homogPhaseVec {ι : Type*} (v : ι → ℂ) : Option ι → ℂ
  | some i => v i
  | none => 1

theorem homogPhaseVec_def {ι : Type*} (v : ι → ℂ) :
    homogPhaseVec v = fun o => match o with | some i => v i | none => 1 := by
  unfold homogPhaseVec
  rfl

@[simp]
theorem homogPhaseVec_apply_some {ι : Type*} (v : ι → ℂ) (i : ι) :
    homogPhaseVec v (some i) = v i := by
  rw [homogPhaseVec_def]

@[simp]
theorem homogPhaseVec_apply_none {ι : Type*} (v : ι → ℂ) :
    homogPhaseVec v none = 1 := by
  rw [homogPhaseVec_def]

theorem isUnitModulusVec_homogPhaseVec {ι : Type*} (v : ι → ℂ) :
    IsUnitModulusVec (homogPhaseVec v) ↔ IsUnitModulusVec v := by
  rw [isUnitModulusVec_def, isUnitModulusVec_def]
  refine ⟨fun h i => h (some i), fun h o => ?_⟩
  cases o with
  | some i => exact h i
  | none => simp

/-- Homogenized Hermitian channel matrix `R_{k,j} = [[C_{k,j}, u_{k,j}], [u_{k,j}^H, 0]]`
(`main.tex` line 412). -/
def homogChannelMatrix {ι : Type*} (C : Matrix ι ι ℂ) (u : ι → ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  Matrix.of fun o₁ o₂ => match o₁, o₂ with
    | some i, some j => C i j
    | some i, none => u i
    | none, some j => star (u j)
    | none, none => 0

theorem homogChannelMatrix_def {ι : Type*} (C : Matrix ι ι ℂ) (u : ι → ℂ) :
    homogChannelMatrix C u = Matrix.of fun o₁ o₂ => match o₁, o₂ with
      | some i, some j => C i j
      | some i, none => u i
      | none, some j => star (u j)
      | none, none => 0 := by
  unfold homogChannelMatrix
  rfl

@[simp]
theorem homogChannelMatrix_apply_some_some {ι : Type*} (C : Matrix ι ι ℂ) (u : ι → ℂ) (i j : ι) :
    homogChannelMatrix C u (some i) (some j) = C i j := by
  rw [homogChannelMatrix_def, Matrix.of_apply]

@[simp]
theorem homogChannelMatrix_apply_some_none {ι : Type*} (C : Matrix ι ι ℂ) (u : ι → ℂ) (i : ι) :
    homogChannelMatrix C u (some i) none = u i := by
  rw [homogChannelMatrix_def, Matrix.of_apply]

@[simp]
theorem homogChannelMatrix_apply_none_some {ι : Type*} (C : Matrix ι ι ℂ) (u : ι → ℂ) (j : ι) :
    homogChannelMatrix C u none (some j) = star (u j) := by
  rw [homogChannelMatrix_def, Matrix.of_apply]

@[simp]
theorem homogChannelMatrix_apply_none_none {ι : Type*} (C : Matrix ι ι ℂ) (u : ι → ℂ) :
    homogChannelMatrix C u none none = 0 := by
  rw [homogChannelMatrix_def, Matrix.of_apply]

theorem homogChannelMatrix_isHermitian {ι : Type*} {C : Matrix ι ι ℂ} (hC : C.IsHermitian)
    (u : ι → ℂ) :
    (homogChannelMatrix C u).IsHermitian := by
  ext o₁ o₂
  cases o₁ <;> cases o₂
  · simp only [Matrix.conjTranspose_apply, homogChannelMatrix_apply_none_none, star_zero]
  · simp only [Matrix.conjTranspose_apply, homogChannelMatrix_apply_some_none,
      homogChannelMatrix_apply_none_some]
  · simp only [Matrix.conjTranspose_apply, homogChannelMatrix_apply_none_some,
      homogChannelMatrix_apply_some_none, star_star]
  · simp only [Matrix.conjTranspose_apply, homogChannelMatrix_apply_some_some]
    exact hC.apply _ _

/-- Homogenized quadratic form identity (`OptJ` / `Eq. (23a)`, `main.tex` line 406):
`Re(v̄^H R_{k,j} v̄) = Re(v^H C_{k,j} v) + 2 Re(v^H u_{k,j})`. -/
theorem homog_quad_form_eq {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℂ) (u : ι → ℂ) (v : ι → ℂ) :
    ((star (homogPhaseVec v)) ⬝ᵥ
      ((homogChannelMatrix C u).mulVec (homogPhaseVec v))).re =
      ((star v) ⬝ᵥ (C.mulVec v)).re + 2 * ((star v) ⬝ᵥ u).re := by
  rw [dotProduct, Fintype.sum_option]
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Fintype.sum_option,
    homogPhaseVec_apply_none, homogPhaseVec_apply_some,
    homogChannelMatrix_apply_none_none, homogChannelMatrix_apply_none_some,
    homogChannelMatrix_apply_some_none, homogChannelMatrix_apply_some_some,
    star_one, one_mul, mul_one, zero_add, mul_add, Finset.sum_add_distrib]
  have hconj_sum :
      (∑ j : ι, star (u j) * v j).re = (∑ i : ι, star (v i) * u i).re := by
    have hstar : star (∑ i : ι, star (v i) * u i) = ∑ j : ι, star (u j) * v j := by
      simp only [star_sum, star_mul, star_star]
    rw [← hstar, Complex.star_def, Complex.conj_re]
  rw [Complex.add_re, Complex.add_re]
  linarith

/-- Rank-one lifted Hermitian matrix `V = v̄ v̄^H` (`main.tex` line 420). -/
def rankOneLift {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec v (star v)

theorem rankOneLift_def {ι : Type*} (v : ι → ℂ) :
    rankOneLift v = Matrix.vecMulVec v (star v) := by
  unfold rankOneLift
  rfl

@[simp]
theorem rankOneLift_apply {ι : Type*} (v : ι → ℂ) (i j : ι) :
    rankOneLift v i j = v i * star (v j) := by
  rw [rankOneLift_def, Matrix.vecMulVec_apply, Pi.star_apply]

/-- Trace-quadratic identity `Tr(R_{k,j} (v̄ v̄^H)) = v̄^H R_{k,j} v̄` (`OptK1`). -/
theorem trace_homog_lift_eq {ι : Type*} [Fintype ι]
    (R : Matrix ι ι ℂ) (v : ι → ℂ) :
    Matrix.trace (R * rankOneLift v) = (star v) ⬝ᵥ (R.mulVec v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneLift_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Unit diagonal constraint `V_{n,n} = 1` for a rank-one lift of a unit-modulus vector
(`OptK2`). -/
theorem rankOneLift_diag_eq_one {ι : Type*} {v : ι → ℂ} (hv : IsUnitModulusVec v) (i : ι) :
    rankOneLift v i i = 1 := by
  rw [rankOneLift_apply, mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    (isUnitModulusVec_def v).mp hv i, Complex.ofReal_one]

/-- Positive semidefiniteness `V = v̄ v̄^H ⪰ 0` (`OptK3`). -/
theorem rankOneLift_posSemidef {ι : Type*} [Finite ι] (v : ι → ℂ) :
    (rankOneLift v).PosSemidef := by
  rw [rankOneLift_def]
  exact Matrix.posSemidef_vecMulVec_self_star v

/-- Feasibility set of the phase-beamforming problem `P3.4` (`OptI`, `main.tex` lines 392–397). -/
def IsFeasibleP3_4 {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) (v : Fin I × Fin N → ℂ) : Prop :=
  IsUnitModulusVec v ∧
    ∀ k : Fin K,
      ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
        ((∑ j ∈ Finset.univ.erase k,
          quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
            (directChannelCoeff P_t h_d w k j) v) + σ_sq) ≤
      quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k k)
        (directChannelCoeff P_t h_d w k k) v

theorem isFeasibleP3_4_def {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) (v : Fin I × Fin N → ℂ) :
    IsFeasibleP3_4 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t v ↔
      IsUnitModulusVec v ∧
        ∀ k : Fin K,
          ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
            ((∑ j ∈ Finset.univ.erase k,
              quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
                (directChannelCoeff P_t h_d w k j) v) + σ_sq) ≤
          quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k k)
            (directChannelCoeff P_t h_d w k k) v := by
  unfold IsFeasibleP3_4
  rfl

/-- Bridge between `P3` (`IsFeasibleP3` for fixed valid `w`) and `P3.4` (`IsFeasibleP3_4` over
unit-modulus phase vectors `v ∈ ℂ^{I × N}`, `main.tex` lines 382–397). -/
theorem isFeasibleP3_iff_p3_4 {K B I M N : ℕ}
    {B_bw P_t σ_sq : ℝ} (hB : 0 < B_bw) (hP : 0 < P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    {w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)} (hw : IsValidMudMatrix w)
    {t : ℝ} (hℓ : ∀ k, 0 < ℓ k) (hfe : ∀ k, 0 < f_e k)
    (ht : ∀ k, (ℓ k : ℝ) * c k / f_e k < t) :
    (∃ θ, IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ t) ↔
      (∃ v, IsFeasibleP3_4 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t v) := by
  have h_quad_to_p34 : ∀ θ,
      (∀ k,
        (1 + 1 / ((2 : ℝ) ^ ((ℓ k : ℝ) /
          (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1)) *
          (P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2) ≥
        P_t * ∑ j : Fin K,
          ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2 + σ_sq) ↔
      (∀ k,
        ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
          ((∑ j ∈ Finset.univ.erase k,
            quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
              (directChannelCoeff P_t h_d w k j) (irsPhaseVec θ)) + σ_sq) ≤
        quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k k)
          (directChannelCoeff P_t h_d w k k) (irsPhaseVec θ)) := by
    intro θ
    refine forall_congr' fun k => ?_
    set τ := (ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))
    have hτ_pos : 0 < τ := div_pos (Nat.cast_pos.mpr (hℓ k)) (mul_pos hB (sub_pos.mpr (ht k)))
    have hα_pos : 0 < (2 : ℝ) ^ τ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hτ_pos)
    have hterm : ∀ j : Fin K,
        quadLinearSignalTerm (steeringCrossVec P_t G_bs h_r w k j)
          (directChannelCoeff P_t h_d w k j) (irsPhaseVec θ) =
        P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2 := by
      intro j
      rw [quadLinearSignalTerm_def, ← receivedSignalPower_eq_quad_linear hP.le,
        receivedSignalPower_def]
    simp only [hterm]
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    set S_k := P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2
    set I_k := (∑ j ∈ Finset.univ.erase k,
      P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2) + σ_sq
    have hsplit : (1 + 1 / ((2 : ℝ) ^ τ - 1)) * S_k = S_k + S_k / ((2 : ℝ) ^ τ - 1) := by ring
    constructor
    · intro hge
      have h1 : I_k ≤ S_k / ((2 : ℝ) ^ τ - 1) := by linarith
      exact (le_div_iff₀' hα_pos).mp h1
    · intro hle
      have h1 : I_k ≤ S_k / ((2 : ℝ) ^ τ - 1) := (le_div_iff₀' hα_pos).mpr hle
      linarith
  refine ⟨fun ⟨θ, hp3⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩
  · rw [isFeasibleP3_def] at hp3
    refine ⟨irsPhaseVec θ, isUnitModulusVec_irsPhaseVec θ, ?_⟩
    refine (h_quad_to_p34 θ).mp fun k => ?_
    exact (edgeLatency_le_iff_quad_sinr hB hP hσ h_d G_bs h_r θ w c ℓ f_e k
      (hℓ k) (ht k)).mp ⟨(hp3.2.2.1 k (hℓ k)).1, hp3.2.2.2 k⟩
  · rw [isFeasibleP3_4_def] at hv
    let θ : Fin I → Fin N → ℝ := fun i n => wrapPhaseTwoPi (Complex.arg (v (i, n)))
    have hθ_valid : IsValidPhaseShifts θ := by
      rw [isValidPhaseShifts_def]
      intro i n
      exact ⟨wrapPhaseTwoPi_nonneg _, wrapPhaseTwoPi_lt_two_pi _⟩
    have hv_eq : irsPhaseVec θ = v := by
      ext ⟨i, n⟩
      rw [irsPhaseVec_apply]
      dsimp only [θ]
      rw [exp_I_mul_wrapPhaseTwoPi, mul_comm Complex.I]
      have hunit_sq := (isUnitModulusVec_def v).mp hv.1 (i, n)
      have hnorm_one : ‖v (i, n)‖ = 1 := by nlinarith [norm_nonneg (v (i, n))]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (v (i, n))
      rw [hnorm_one, Complex.ofReal_one, one_mul] at hpolar
      exact hpolar
    refine ⟨θ, ?_⟩
    rw [isFeasibleP3_def]
    have hquad : ∀ k,
        (1 + 1 / ((2 : ℝ) ^ ((ℓ k : ℝ) /
          (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1)) *
          (P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2) ≥
        P_t * ∑ j : Fin K,
          ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2 + σ_sq := by
      refine (h_quad_to_p34 θ).mpr ?_
      rw [hv_eq]
      exact hv.2
    have hres : ∀ k,
        0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧
          edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
            (c k) (f_e k) (ℓ k) ≤ t := fun k =>
      (edgeLatency_le_iff_quad_sinr hB hP hσ h_d G_bs h_r θ w c ℓ f_e k
        (hℓ k) (ht k)).mpr (hquad k)
    exact ⟨hθ_valid, hw, fun k _ => ⟨(hres k).1, hfe k⟩, fun k => (hres k).2⟩

/-- Feasibility set of the homogenized problem `P3.5` (`OptJ`, `main.tex` lines 404–409). -/
def IsFeasibleP3_5 {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) (v_bar : Option (Fin I × Fin N) → ℂ) : Prop :=
  IsUnitModulusVec v_bar ∧
    ∀ k : Fin K,
      ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
        ((∑ j ∈ Finset.univ.erase k,
          (((star v_bar) ⬝ᵥ
            ((homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
              (linearCrossVec (directChannelCoeff P_t h_d w k j)
                (steeringCrossVec P_t G_bs h_r w k j))).mulVec v_bar)).re +
            ‖directChannelCoeff P_t h_d w k j‖ ^ 2)) + σ_sq) ≤
      ((star v_bar) ⬝ᵥ
        ((homogChannelMatrix
          (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k k))
          (linearCrossVec (directChannelCoeff P_t h_d w k k)
            (steeringCrossVec P_t G_bs h_r w k k))).mulVec v_bar)).re +
        ‖directChannelCoeff P_t h_d w k k‖ ^ 2

theorem isFeasibleP3_5_def {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) (v_bar : Option (Fin I × Fin N) → ℂ) :
    IsFeasibleP3_5 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t v_bar ↔
      IsUnitModulusVec v_bar ∧
        ∀ k : Fin K,
          ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
            ((∑ j ∈ Finset.univ.erase k,
              (((star v_bar) ⬝ᵥ
                ((homogChannelMatrix
                  (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
                  (linearCrossVec (directChannelCoeff P_t h_d w k j)
                    (steeringCrossVec P_t G_bs h_r w k j))).mulVec v_bar)).re +
                ‖directChannelCoeff P_t h_d w k j‖ ^ 2)) + σ_sq) ≤
          ((star v_bar) ⬝ᵥ
            ((homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k k))
              (linearCrossVec (directChannelCoeff P_t h_d w k k)
                (steeringCrossVec P_t G_bs h_r w k k))).mulVec v_bar)).re +
            ‖directChannelCoeff P_t h_d w k k‖ ^ 2 := by
  unfold IsFeasibleP3_5
  rfl

/-- Exact feasibility equivalence between `P3.4` (`OptI`) and homogenized `P3.5` (`OptJ`)
(`main.tex` lines 402–419). -/
theorem isFeasibleP3_4_iff_p3_5 {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) :
    (∃ v, IsFeasibleP3_4 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t v) ↔
      (∃ v_bar, IsFeasibleP3_5 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t v_bar) := by
  refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨v_bar, hv_bar⟩ => ?_⟩
  · rw [isFeasibleP3_4_def] at hv
    refine ⟨homogPhaseVec v, ?_⟩
    rw [isFeasibleP3_5_def]
    refine ⟨(isUnitModulusVec_homogPhaseVec v).mpr hv.1, fun k => ?_⟩
    have hk := hv.2 k
    simp only [homog_quad_form_eq, ← quadLinearSignalTerm_def]
    exact hk
  · rw [isFeasibleP3_5_def] at hv_bar
    have hunit := (isUnitModulusVec_def v_bar).mp hv_bar.1
    have hc_norm : ‖v_bar none‖ = 1 := by
      have hsq := hunit none
      nlinarith [norm_nonneg (v_bar none)]
    have hc_ne : v_bar none ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
    let v : Fin I × Fin N → ℂ := fun p => v_bar (some p) / v_bar none
    refine ⟨v, ?_⟩
    rw [isFeasibleP3_4_def]
    refine ⟨(isUnitModulusVec_def v).mpr fun p => ?_, fun k => ?_⟩
    · dsimp only [v]
      rw [norm_div, hc_norm, div_one]
      exact hunit (some p)
    · have hk := hv_bar.2 k
      have hscale : ∀ R : Matrix (Option (Fin I × Fin N)) (Option (Fin I × Fin N)) ℂ,
          ((star (homogPhaseVec v)) ⬝ᵥ (R.mulVec (homogPhaseVec v))).re =
            ((star v_bar) ⬝ᵥ (R.mulVec v_bar)).re := by
        intro R
        have hv_eq : homogPhaseVec v = (v_bar none)⁻¹ • v_bar := by
          ext o
          cases o with
          | some p =>
            simp only [homogPhaseVec_apply_some, Pi.smul_apply, smul_eq_mul, v, div_eq_mul_inv,
              mul_comm]
          | none =>
            simp only [homogPhaseVec_apply_none, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc_ne]
        rw [hv_eq]
        have hdot :
            (star ((v_bar none)⁻¹ • v_bar)) ⬝ᵥ (R.mulVec ((v_bar none)⁻¹ • v_bar)) =
              ((v_bar none)⁻¹ * star (v_bar none)⁻¹) * ((star v_bar) ⬝ᵥ (R.mulVec v_bar)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
            star_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun o₁ _ => ?_
          refine Finset.sum_congr rfl fun o₂ _ => by ring
        have hmul : v_bar none * star (v_bar none) = 1 := by
          rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hc_norm,
            one_pow, Complex.ofReal_one]
        have hunit_inv : (v_bar none)⁻¹ * star (v_bar none)⁻¹ = 1 := by
          have hstar_ne : star (v_bar none) ≠ 0 := star_ne_zero.mpr hc_ne
          rw [star_inv₀]
          calc (v_bar none)⁻¹ * (star (v_bar none))⁻¹
              = ((v_bar none)⁻¹ * (star (v_bar none))⁻¹) *
                  (v_bar none * star (v_bar none)) := by
                  rw [hmul, mul_one]
            _ = ((v_bar none)⁻¹ * v_bar none) *
                  ((star (v_bar none))⁻¹ * star (v_bar none)) := by
                  ring
            _ = 1 := by
                  rw [inv_mul_cancel₀ hc_ne, inv_mul_cancel₀ hstar_ne, one_mul]
        rw [hdot, hunit_inv, one_mul]
      simp only [quadLinearSignalTerm_def, ← homog_quad_form_eq, hscale]
      exact hk

/-- Semidefinite relaxation (SDR) feasibility set `P3.7` (`OptLL`, `main.tex` lines 432–439). -/
def IsFeasibleP3_7 {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ)
    (V : Matrix (Option (Fin I × Fin N)) (Option (Fin I × Fin N)) ℂ) : Prop :=
  V.PosSemidef ∧
    (∀ o : Option (Fin I × Fin N), V o o = 1) ∧
    ∀ k : Fin K,
      ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
        ((∑ j ∈ Finset.univ.erase k,
          ((Matrix.trace
            (homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
              (linearCrossVec (directChannelCoeff P_t h_d w k j)
                (steeringCrossVec P_t G_bs h_r w k j)) * V)).re +
            ‖directChannelCoeff P_t h_d w k j‖ ^ 2)) + σ_sq) ≤
      (Matrix.trace
        (homogChannelMatrix
          (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k k))
          (linearCrossVec (directChannelCoeff P_t h_d w k k)
            (steeringCrossVec P_t G_bs h_r w k k)) * V)).re +
        ‖directChannelCoeff P_t h_d w k k‖ ^ 2

theorem isFeasibleP3_7_def {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ)
    (V : Matrix (Option (Fin I × Fin N)) (Option (Fin I × Fin N)) ℂ) :
    IsFeasibleP3_7 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t V ↔
      V.PosSemidef ∧
        (∀ o : Option (Fin I × Fin N), V o o = 1) ∧
        ∀ k : Fin K,
          ((2 : ℝ) ^ ((ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1) *
            ((∑ j ∈ Finset.univ.erase k,
              ((Matrix.trace
                (homogChannelMatrix
                  (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
                  (linearCrossVec (directChannelCoeff P_t h_d w k j)
                    (steeringCrossVec P_t G_bs h_r w k j)) * V)).re +
                ‖directChannelCoeff P_t h_d w k j‖ ^ 2)) + σ_sq) ≤
          (Matrix.trace
            (homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k k))
              (linearCrossVec (directChannelCoeff P_t h_d w k k)
                (steeringCrossVec P_t G_bs h_r w k k)) * V)).re +
            ‖directChannelCoeff P_t h_d w k k‖ ^ 2 := by
  unfold IsFeasibleP3_7
  rfl

/-- Rank-one matrix-lifted problem `P3.6` (`OptK`, `main.tex` lines 421–429), extending `P3.7`
with the non-convex constraint `Matrix.rank V = 1`. -/
def IsFeasibleP3_6 {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ)
    (V : Matrix (Option (Fin I × Fin N)) (Option (Fin I × Fin N)) ℂ) : Prop :=
  IsFeasibleP3_7 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t V ∧ V.rank = 1

theorem isFeasibleP3_6_def {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ)
    (V : Matrix (Option (Fin I × Fin N)) (Option (Fin I × Fin N)) ℂ) :
    IsFeasibleP3_6 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t V ↔
      IsFeasibleP3_7 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t V ∧ V.rank = 1 := by
  unfold IsFeasibleP3_6
  rfl

theorem isFeasibleP3_6_imp_p3_7 {K B I M N : ℕ}
    {B_bw P_t σ_sq : ℝ}
    {h_d : Fin K → Fin B → Fin M → ℂ}
    {G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ}
    {h_r : Fin K → Fin I → Fin N → ℂ}
    {c : Fin K → ℝ} {ℓ : Fin K → ℕ} {f_e : Fin K → ℝ}
    {w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)}
    {t : ℝ} {V : Matrix (Option (Fin I × Fin N)) (Option (Fin I × Fin N)) ℂ}
    (h : IsFeasibleP3_6 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t V) :
    IsFeasibleP3_7 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t V :=
  ((isFeasibleP3_6_def ..).mp h).1

private lemma rankOneLift_rank_eq_one {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (hv : IsUnitModulusVec v) (i₀ : ι) :
    (rankOneLift v).rank = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [rankOneLift_def]
    exact Matrix.rank_vecMulVec_le v (star v)
  · by_contra hlt
    have hr0 : (rankOneLift v).rank = 0 := by omega
    have hbot : LinearMap.range (rankOneLift v).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    let e₀ : ι → ℂ := fun i => if i = i₀ then 1 else 0
    have hmem : (rankOneLift v) *ᵥ e₀ ∈ LinearMap.range (rankOneLift v).mulVecLin := ⟨e₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h_entry := congr_fun hmem i₀
    simp only [Matrix.mulVec, dotProduct, rankOneLift_apply, e₀, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h_entry
    have hdiag : v i₀ * star (v i₀) = 1 := by
      have hd := rankOneLift_diag_eq_one hv i₀
      rwa [rankOneLift_apply] at hd
    rw [hdiag] at h_entry
    exact one_ne_zero h_entry

private lemma psd_rank_one_diag_one_exists_vecMulVec {ι : Type*} [Fintype ι] [Nonempty ι]
    {V : Matrix ι ι ℂ} (hpsd : V.PosSemidef) (hdiag : ∀ o, V o o = 1) (hrank : V.rank = 1) :
    ∃ v_bar : ι → ℂ, IsUnitModulusVec v_bar ∧ V = rankOneLift v_bar := by
  classical
  obtain ⟨o₀⟩ := ‹Nonempty ι›
  have hcol : ∀ j : ι, ∃ c : ℂ, c • V.col o₀ = V.col j := by
    have hfin1 : Module.finrank ℂ (Submodule.span ℂ (Set.range V.col)) = 1 := by
      rwa [← Matrix.rank_eq_finrank_span_cols]
    have hco_ne : (⟨V.col o₀, Submodule.subset_span ⟨o₀, rfl⟩⟩ :
        Submodule.span ℂ (Set.range V.col)) ≠ 0 := by
      intro h0
      have h00 : V o₀ o₀ = 0 := congr_fun (congrArg Subtype.val h0) o₀
      rw [hdiag o₀] at h00
      exact one_ne_zero h00
    have hspan : ∀ x : Submodule.span ℂ (Set.range V.col),
        ∃ c : ℂ, c • (⟨V.col o₀, Submodule.subset_span ⟨o₀, rfl⟩⟩ :
          Submodule.span ℂ (Set.range V.col)) = x := by
      have hbasis := finrank_eq_one_iff_of_ne_zero' (K := ℂ)
        (⟨V.col o₀, Submodule.subset_span ⟨o₀, rfl⟩⟩ : Submodule.span ℂ (Set.range V.col))
        hco_ne
      exact (hbasis.mp hfin1)
    intro j
    obtain ⟨c, hc⟩ := hspan ⟨V.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  let v_bar : ι → ℂ := fun i => V i o₀
  have h_eq : V = rankOneLift v_bar := by
    ext i j
    obtain ⟨c, hc⟩ := hcol j
    have hcj_o₀ : c * V o₀ o₀ = V o₀ j := by
      simpa [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using congr_fun hc o₀
    rw [hdiag o₀, mul_one] at hcj_o₀
    have hcj_i : c * V i o₀ = V i j := by
      simpa [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using congr_fun hc i
    have hherm_o₀ : star (V j o₀) = V o₀ j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hpsd.isHermitian o₀) j
    rw [rankOneLift_apply]
    dsimp only [v_bar]
    rw [hherm_o₀, ← hcj_o₀, ← hcj_i, mul_comm]
  have hunit : IsUnitModulusVec v_bar := by
    rw [isUnitModulusVec_def]
    intro i
    have hd := hdiag i
    rw [h_eq, rankOneLift_apply, mul_comm, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow] at hd
    exact Complex.ofReal_injective hd
  exact ⟨v_bar, hunit, h_eq⟩

/-- Exact equivalence between homogenized `P3.5` (`OptJ`) and rank-one SDP `P3.6` (`OptK`,
`main.tex` lines 420–429). -/
theorem isFeasibleP3_5_iff_p3_6 {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) :
    (∃ v_bar, IsFeasibleP3_5 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t v_bar) ↔
      (∃ V, IsFeasibleP3_6 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t V) := by
  refine ⟨fun ⟨v_bar, hv_bar⟩ => ?_, fun ⟨V, hV⟩ => ?_⟩
  · rw [isFeasibleP3_5_def] at hv_bar
    refine ⟨rankOneLift v_bar, ?_⟩
    rw [isFeasibleP3_6_def, isFeasibleP3_7_def]
    refine ⟨⟨rankOneLift_posSemidef v_bar, fun o => rankOneLift_diag_eq_one hv_bar.1 o,
      fun k => ?_⟩, rankOneLift_rank_eq_one hv_bar.1 none⟩
    have hk := hv_bar.2 k
    simp only [trace_homog_lift_eq]
    exact hk
  · rw [isFeasibleP3_6_def, isFeasibleP3_7_def] at hV
    rcases hV with ⟨⟨hpsd, hdiag, hcons⟩, hrank⟩
    obtain ⟨v_bar, hunit, rfl⟩ := psd_rank_one_diag_one_exists_vecMulVec hpsd hdiag hrank
    refine ⟨v_bar, ?_⟩
    rw [isFeasibleP3_5_def]
    refine ⟨hunit, fun k => ?_⟩
    have hk := hcons k
    simp only [trace_homog_lift_eq] at hk
    exact hk

/-- SDR relaxation soundness (`main.tex` lines 420–440): any feasible unit-modulus vector `v̄`
for `P3.5` lifts via `V = v̄ v̄^H` to a feasible PSD matrix for the relaxed problem `P3.7`. -/
theorem isFeasibleP3_5_implies_p3_7_sdr {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) {v_bar : Option (Fin I × Fin N) → ℂ}
    (h_feas : IsFeasibleP3_5 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t v_bar) :
    IsFeasibleP3_7 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t (rankOneLift v_bar) := by
  rw [isFeasibleP3_5_def] at h_feas
  rw [isFeasibleP3_7_def]
  refine ⟨rankOneLift_posSemidef v_bar, fun o => rankOneLift_diag_eq_one h_feas.1 o, fun k => ?_⟩
  have hk := h_feas.2 k
  simp only [trace_homog_lift_eq]
  exact hk

/-- Convexity of the SDR feasible set `P3.7` (`main.tex` line 440): for fixed `(w, t)`, the set
of `P3.7`-feasible PSD matrices `V` is convex in the real vector space of complex matrices. -/
theorem isConvex_feasibleP3_7 {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (t : ℝ) :
    Convex ℝ {V : Matrix (Option (Fin I × Fin N)) (Option (Fin I × Fin N)) ℂ |
      IsFeasibleP3_7 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w t V} := by
  rintro V₁ hV₁ V₂ hV₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isFeasibleP3_7_def] at hV₁ hV₂ ⊢
  rcases hV₁ with ⟨hpsd₁, hdiag₁, hcons₁⟩
  rcases hV₂ with ⟨hpsd₂, hdiag₂, hcons₂⟩
  have hsmul_psd : ∀ (r : ℝ) {M : Matrix (Option (Fin I × Fin N)) (Option (Fin I × Fin N)) ℂ},
      0 ≤ r → M.PosSemidef → (r • M).PosSemidef := by
    intro r M hr hM
    have hsmul_eq : r • M = (r : ℂ) • M := by
      ext i j
      simp [Complex.real_smul]
    rw [hsmul_eq]
    have hr_c : (0 : ℂ) ≤ (r : ℂ) := Complex.zero_le_real.mpr hr
    exact hM.smul hr_c
  refine ⟨(hsmul_psd a ha hpsd₁).add (hsmul_psd b hb hpsd₂), fun o => ?_, fun k => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hdiag₁ o, hdiag₂ o, mul_one]
    exact_mod_cast hab
  · have htr_comb : ∀ (R : Matrix (Option (Fin I × Fin N)) (Option (Fin I × Fin N)) ℂ),
        (Matrix.trace (R * (a • V₁ + b • V₂))).re =
          a * (Matrix.trace (R * V₁)).re + b * (Matrix.trace (R * V₂)).re := by
      intro R
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul]
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    simp only [htr_comb]
    have h1 := mul_le_mul_of_nonneg_left (hcons₁ k) ha
    have h2 := mul_le_mul_of_nonneg_left (hcons₂ k) hb
    have hsum_split :
        (∑ j ∈ Finset.univ.erase k,
          (a * (Matrix.trace (homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
              (linearCrossVec (directChannelCoeff P_t h_d w k j)
                (steeringCrossVec P_t G_bs h_r w k j)) * V₁)).re +
            b * (Matrix.trace (homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
              (linearCrossVec (directChannelCoeff P_t h_d w k j)
                (steeringCrossVec P_t G_bs h_r w k j)) * V₂)).re +
            ‖directChannelCoeff P_t h_d w k j‖ ^ 2)) + σ_sq =
        a * ((∑ j ∈ Finset.univ.erase k,
          ((Matrix.trace (homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
              (linearCrossVec (directChannelCoeff P_t h_d w k j)
                (steeringCrossVec P_t G_bs h_r w k j)) * V₁)).re +
            ‖directChannelCoeff P_t h_d w k j‖ ^ 2)) + σ_sq) +
        b * ((∑ j ∈ Finset.univ.erase k,
          ((Matrix.trace (homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
              (linearCrossVec (directChannelCoeff P_t h_d w k j)
                (steeringCrossVec P_t G_bs h_r w k j)) * V₂)).re +
            ‖directChannelCoeff P_t h_d w k j‖ ^ 2)) + σ_sq) := by
      have hterm_eq : ∀ j ∈ Finset.univ.erase k,
          a * (Matrix.trace (homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
              (linearCrossVec (directChannelCoeff P_t h_d w k j)
                (steeringCrossVec P_t G_bs h_r w k j)) * V₁)).re +
            b * (Matrix.trace (homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
              (linearCrossVec (directChannelCoeff P_t h_d w k j)
                (steeringCrossVec P_t G_bs h_r w k j)) * V₂)).re +
            ‖directChannelCoeff P_t h_d w k j‖ ^ 2 =
          a * ((Matrix.trace (homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
              (linearCrossVec (directChannelCoeff P_t h_d w k j)
                (steeringCrossVec P_t G_bs h_r w k j)) * V₁)).re +
            ‖directChannelCoeff P_t h_d w k j‖ ^ 2) +
          b * ((Matrix.trace (homogChannelMatrix
              (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k j))
              (linearCrossVec (directChannelCoeff P_t h_d w k j)
                (steeringCrossVec P_t G_bs h_r w k j)) * V₂)).re +
            ‖directChannelCoeff P_t h_d w k j‖ ^ 2) := fun j _ => by
        linear_combination -‖directChannelCoeff P_t h_d w k j‖ ^ 2 * hab
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      linear_combination -σ_sq * hab
    rw [hsum_split]
    have hrhs_eq :
        a * (Matrix.trace (homogChannelMatrix
            (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k k))
            (linearCrossVec (directChannelCoeff P_t h_d w k k)
              (steeringCrossVec P_t G_bs h_r w k k)) * V₁)).re +
          b * (Matrix.trace (homogChannelMatrix
            (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k k))
            (linearCrossVec (directChannelCoeff P_t h_d w k k)
              (steeringCrossVec P_t G_bs h_r w k k)) * V₂)).re +
          ‖directChannelCoeff P_t h_d w k k‖ ^ 2 =
        a * ((Matrix.trace (homogChannelMatrix
            (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k k))
            (linearCrossVec (directChannelCoeff P_t h_d w k k)
              (steeringCrossVec P_t G_bs h_r w k k)) * V₁)).re +
          ‖directChannelCoeff P_t h_d w k k‖ ^ 2) +
        b * ((Matrix.trace (homogChannelMatrix
            (quadChannelMatrix (steeringCrossVec P_t G_bs h_r w k k))
            (linearCrossVec (directChannelCoeff P_t h_d w k k)
              (steeringCrossVec P_t G_bs h_r w k k)) * V₂)).re +
          ‖directChannelCoeff P_t h_d w k k‖ ^ 2) := by
      linear_combination -‖directChannelCoeff P_t h_d w k k‖ ^ 2 * hab
    rw [hrhs_eq, mul_add, mul_left_comm _ a, mul_left_comm _ b]
    exact add_le_add h1 h2

end HomogenizationAndSdr

section PropositionTwo

/-- Maximum edge computation latency `max_{k ∈ K} D_k^e(w_k, θ, ℓ_k, f_k^e)` (`main.tex` lines
464, 709). -/
noncomputable def maxEdgeLatency {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun k =>
    edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
      (c k) (f_e k) (ℓ k)

theorem maxEdgeLatency_def {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) :
    maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ =
      Finset.sup' Finset.univ Finset.univ_nonempty fun k =>
        edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
          (c k) (f_e k) (ℓ k) := by
  unfold maxEdgeLatency
  rfl

theorem maxEdgeLatency_le_iff {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) (t : ℝ) :
    maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ ≤ t ↔
      ∀ k : Fin K,
        edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
          (c k) (f_e k) (ℓ k) ≤ t := by
  rw [maxEdgeLatency_def]
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

theorem maxEdgeLatency_nonneg {K I B M N : ℕ} [Nonempty (Fin K)]
    {B_bw P_t σ_sq : ℝ} (hB : 0 ≤ B_bw) (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    {c : Fin K → ℝ} (ℓ : Fin K → ℕ) {f_e : Fin K → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hfe : ∀ k, 0 ≤ f_e k)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) :
    0 ≤ maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ := by
  obtain ⟨k₀⟩ := ‹Nonempty (Fin K)›
  rw [maxEdgeLatency_def]
  exact le_trans
    (edgeLatency_nonneg (achievableRate_nonneg hB hP hσ h_d G_bs h_r θ w k₀)
      (hc k₀) (hfe k₀) (Nat.cast_nonneg _))
    (Finset.le_sup' (f := fun k =>
      edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
        (c k) (f_e k) (ℓ k)) (Finset.mem_univ k₀))

/-- **Proposition 2** (`main.tex` lines 444–446 & Appendix B lines 708–710): along Algorithm 2's
alternating minimization over `W` (`P3.1`) and `θ` (`P3.4`), if `(w_curr, θ_curr)` is feasible
for `P3` at its achieved latency, `θ_next` yields a `P3`-feasible phase update minimizing `P3`
over `θ'` at `w_curr`, and `w_next` minimizes `P3.1` among `P3.1`-feasible MUD matrices at
`θ_next`, then the Appendix B chain holds:
`maxEdgeLatency ... w_next θ_next ≤ maxEdgeLatency ... w_curr θ_next` and
`maxEdgeLatency ... w_curr θ_next ≤ maxEdgeLatency ... w_curr θ_curr`. -/
theorem proposition2_alg2_monotone {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    {w_curr w_next : Fin K → EuclideanSpace ℂ (Fin B × Fin M)}
    {θ_curr θ_next : Fin I → Fin N → ℝ}
    (h_theta_opt : ∀ θ',
      IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ'
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ') →
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_next ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ')
    (h_curr_p3 :
      IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_curr
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_curr))
    (h_mid_p3 :
      IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_next
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_next))
    (h_w_opt : ∀ w',
      IsFeasibleP3_1 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ_next w'
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w' θ_next) →
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_next θ_next ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w' θ_next) :
    maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_next θ_next ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_next ∧
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_next ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w_curr θ_curr := by
  exact ⟨h_w_opt w_curr ((isFeasibleP3_iff_validPhase_and_p3_1 ..).mp h_mid_p3).2,
    h_theta_opt θ_curr h_curr_p3⟩

/-- Sequence-level Corollary of Proposition 2: any sequence `(W^{(n)}, θ^{(n)})` generated by
Algorithm 2 has an antitone objective sequence `n ↦ maxEdgeLatency ... (W^{(n)}) (θ^{(n)})`. -/
theorem proposition2_alg2_seq_antitone {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w_seq : ℕ → Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ_seq : ℕ → Fin I → Fin N → ℝ)
    (h_p3 : ∀ n,
      IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq n)
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq n)))
    (h_mid_p3 : ∀ n,
      IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq (n + 1))
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq (n + 1))))
    (h_theta_opt : ∀ n θ',
      IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) θ'
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) θ') →
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq (n + 1)) ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) θ')
    (h_w_opt : ∀ n w',
      IsFeasibleP3_1 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (θ_seq (n + 1)) w'
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w' (θ_seq (n + 1))) →
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq (n + 1)) (θ_seq (n + 1)) ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w' (θ_seq (n + 1))) :
    Antitone (fun n => maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq n)) :=
  antitone_nat_of_succ_le fun n =>
    let h := proposition2_alg2_monotone B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e
      (h_theta_opt n) (h_p3 n) (h_mid_p3 n) (h_w_opt n)
    le_trans h.1 h.2

/-- Convergence corollary of Proposition 2 (`main.tex` line 442): the antitone, non-negative
maximum edge latency sequence generated by Algorithm 2 converges to its infimum. -/
theorem proposition2_alg2_seq_converges {K I B M N : ℕ} [Nonempty (Fin K)]
    {B_bw P_t σ_sq : ℝ} (hB : 0 ≤ B_bw) (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    {c : Fin K → ℝ} (ℓ : Fin K → ℕ) {f_e : Fin K → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hfe : ∀ k, 0 ≤ f_e k)
    (w_seq : ℕ → Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ_seq : ℕ → Fin I → Fin N → ℝ)
    (h_p3 : ∀ n,
      IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq n)
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq n)))
    (h_mid_p3 : ∀ n,
      IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq (n + 1))
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq (n + 1))))
    (h_theta_opt : ∀ n θ',
      IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) θ'
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) θ') →
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq (n + 1)) ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) θ')
    (h_w_opt : ∀ n w',
      IsFeasibleP3_1 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (θ_seq (n + 1)) w'
        (maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w' (θ_seq (n + 1))) →
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq (n + 1)) (θ_seq (n + 1)) ≤
        maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w' (θ_seq (n + 1))) :
    Filter.Tendsto
      (fun n => maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq n))
      Filter.atTop
      (nhds (⨅ n, maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq n))) := by
  have h_anti := proposition2_alg2_seq_antitone B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e
    w_seq θ_seq h_p3 h_mid_p3 h_theta_opt h_w_opt
  have h_bdd : BddBelow (Set.range (fun n =>
      maxEdgeLatency B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e (w_seq n) (θ_seq n))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact maxEdgeLatency_nonneg hB hP hσ h_d G_bs h_r ℓ hc hfe (w_seq n) (θ_seq n)
  exact tendsto_atTop_ciInf h_anti h_bdd

end PropositionTwo

end Papers.arxiv_2206_04205
