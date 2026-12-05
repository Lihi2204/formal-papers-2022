module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Matrix.StrongSubadditivity

/-!
# Quantum entropies, strong subadditivity, and block-diagonal states

This module establishes the binary-logarithm quantum entropy primitives, strong subadditivity,
weak monotonicity, block-diagonal classical–quantum state identities, and canonical correlated
states used throughout the formalization of Mamindlapally and Winter (`arXiv:2202.02184`,
Sections 2–3).

## Main definitions

* `binaryEntropy`: binary Shannon entropy `H₂(x) = -x log₂ x - (1 - x) log₂(1 - x)`.
* `afwFunc`: the Alicki–Fannes–Winter continuity function
  `g(x) = (x + 1) log₂(x + 1) - x log₂ x`.
* `condEntropy`, `coherentInfo`, `mutualInfo`, `condMutualInfo`: bipartite and tripartite
  quantum information quantities in bits.
* `blockDiagState`: classical–quantum block-diagonal density matrix `∑_a p_a |a⟩⟨a| ⊗ ρ_a`.
* `classicalCorrState`, `maxEntangledState`: canonical perfectly correlated classical and
  maximally entangled quantum states.

## Main results

* `vonNeumannEntropy_strongSubadditivity`, `weakMonotonicity`: strong subadditivity and weak
  monotonicity of von Neumann entropy in bits.
* `vonNeumannEntropy_blockDiagState`, `condEntropy_concave_sum`, `condEntropy_sum_smul_le`:
  entropy formulas, concavity, and almost-convexity for classical–quantum mixtures.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum
open Matrix hiding vonNeumannEntropy partialTraceLeft partialTraceRight
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Binary entropy and the Alicki–Fannes–Winter function -/

/-- Binary Shannon entropy `H₂(x) = -x log₂ x - (1 - x) log₂(1 - x)` in bits. -/
def binaryEntropy (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

/-- The Alicki–Fannes–Winter continuity function `g(x) = (x + 1) log₂(x + 1) - x log₂ x`. -/
def afwFunc (x : ℝ) : ℝ :=
  (x + 1) * Real.logb 2 (x + 1) - x * Real.logb 2 x

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

theorem binaryEntropy_eq_div (x : ℝ) :
    binaryEntropy x = Real.binEntropy x / Real.log 2 := by
  simp [binaryEntropy]

theorem binaryEntropy_eq (x : ℝ) :
    binaryEntropy x = -(x * Real.logb 2 x) - (1 - x) * Real.logb 2 (1 - x) := by
  rw [binaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog, Real.logb]
  ring

@[simp]
theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy, Real.binEntropy_zero]

@[simp]
theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy, Real.binEntropy_one]

theorem binaryEntropy_one_sub (x : ℝ) : binaryEntropy (1 - x) = binaryEntropy x := by
  simp [binaryEntropy, Real.binEntropy_one_sub]

theorem binaryEntropy_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binaryEntropy x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) log_two_pos.le

theorem binaryEntropy_le_one (x : ℝ) : binaryEntropy x ≤ 1 := by
  rw [binaryEntropy, div_le_one log_two_pos]
  exact Real.binEntropy_le_log_two

@[fun_prop]
theorem continuous_binaryEntropy : Continuous binaryEntropy :=
  Real.binEntropy_continuous.div_const _

theorem concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have h1 : ConcaveOn ℝ (Set.Icc 0 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset (fun x hx => hx.1) (convex_Icc 0 1)
  have h2 : ConcaveOn ℝ (Set.Icc 0 1) (fun x : ℝ => Real.negMulLog (1 - x)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1y : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
    simpa only [smul_eq_mul, hlin] using h1.2 h1x h1y ha hb hab
  have hsum : ConcaveOn ℝ (Set.Icc 0 1) Real.binEntropy := by
    have heq : Real.binEntropy = Real.negMulLog + fun x => Real.negMulLog (1 - x) := by
      funext x; exact Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub x
    rw [heq]
    exact h1.add h2
  have hdiv : binaryEntropy = fun x => (Real.log 2)⁻¹ • Real.binEntropy x := by
    funext x
    simp [binaryEntropy, div_eq_inv_mul]
  rw [hdiv]
  exact hsum.smul (inv_nonneg.mpr log_two_pos.le)

@[simp]
theorem afwFunc_zero : afwFunc 0 = 0 := by
  simp [afwFunc]

theorem afwFunc_eq_binaryEntropy {x : ℝ} (hx : 0 ≤ x) :
    afwFunc x = (1 + x) * binaryEntropy (x / (1 + x)) := by
  by_cases hx0 : x = 0
  · subst hx0; simp [afwFunc]
  · have h1x : 0 < 1 + x := by linarith
    have h1sub : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp [h1x.ne']; ring
    rw [binaryEntropy_eq, h1sub, Real.logb_div hx0 h1x.ne', Real.logb_div one_ne_zero h1x.ne',
      Real.logb_one]
    have hmul : (1 + x) * (x / (1 + x)) = x := mul_div_cancel₀ x h1x.ne'
    have hmul1 : (1 + x) * (1 / (1 + x)) = 1 := mul_div_cancel₀ 1 h1x.ne'
    rw [afwFunc]
    calc
      (x + 1) * Real.logb 2 (x + 1) - x * Real.logb 2 x
          = -((1 + x) * (x / (1 + x)) * (Real.logb 2 x - Real.logb 2 (1 + x))) -
            (1 + x) * (1 / (1 + x)) * (0 - Real.logb 2 (1 + x)) := by
              rw [hmul, hmul1, add_comm x 1]; ring
      _ = (1 + x) * (-(x / (1 + x) * (Real.logb 2 x - Real.logb 2 (1 + x))) -
            1 / (1 + x) * (0 - Real.logb 2 (1 + x))) := by ring

private theorem afwFunc_eq_div_log_two (x : ℝ) :
    afwFunc x = ((x + 1) * Real.log (x + 1) - x * Real.log x) / Real.log 2 := by
  simp only [afwFunc, Real.logb]
  ring

private theorem hasDerivAt_afwFunc {x : ℝ} (hx : 0 < x) :
    HasDerivAt afwFunc (Real.logb 2 ((x + 1) / x)) x := by
  have hx1 : 0 < x + 1 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ => (t + 1) * Real.log (t + 1)) (Real.log (x + 1) + 1) x := by
    have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
    have h2 : HasDerivAt (fun t : ℝ => Real.log (t + 1)) ((x + 1)⁻¹ * 1) x :=
      HasDerivAt.comp x (Real.hasDerivAt_log hx1.ne') h1
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hx1.ne']
  have hd2 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    refine ((hasDerivAt_id x).mul h2).congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hx.ne']
  have hd : HasDerivAt (fun t : ℝ => ((t + 1) * Real.log (t + 1) - t * Real.log t) / Real.log 2)
      ((Real.log (x + 1) + 1 - (Real.log x + 1)) / Real.log 2) x :=
    (hd1.sub hd2).div_const (Real.log 2)
  have heq : (fun t : ℝ => ((t + 1) * Real.log (t + 1) - t * Real.log t) / Real.log 2) =
      afwFunc := funext fun t => (afwFunc_eq_div_log_two t).symm
  rw [heq] at hd
  refine hd.congr_deriv ?_
  rw [Real.logb, Real.log_div hx1.ne' hx.ne']
  ring

@[fun_prop]
theorem continuousOn_afwFunc : ContinuousOn afwFunc (Set.Ici 0) := by
  have h1 : ContinuousOn (fun x : ℝ => (x + 1) * Real.log (x + 1)) (Set.Ici 0) := by
    refine (continuous_id.add continuous_const).continuousOn.mul ?_
    exact Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
      fun x hx => by
        simp only [Set.mem_Ici] at hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith
  have h2 : ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Ici 0) :=
    Real.continuous_mul_log.continuousOn
  have heq : Set.EqOn afwFunc
      (fun x => ((x + 1) * Real.log (x + 1) - x * Real.log x) / Real.log 2) (Set.Ici 0) :=
    fun x _ => afwFunc_eq_div_log_two x
  exact ((h1.sub h2).div_const _).congr heq

theorem strictMonoOn_afwFunc : StrictMonoOn afwFunc (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_afwFunc ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_afwFunc hx).deriv]
  have hgt : 1 < (x + 1) / x := by
    rw [one_lt_div hx]
    linarith
  exact Real.logb_pos (by norm_num) hgt

theorem afwFunc_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : afwFunc x ≤ afwFunc y :=
  strictMonoOn_afwFunc.monotoneOn hx (hx.trans hxy) hxy

theorem afwFunc_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ afwFunc x := by
  rw [← afwFunc_zero]
  exact afwFunc_mono le_rfl hx

theorem concaveOn_afwFunc : ConcaveOn ℝ (Set.Ici 0) afwFunc := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuousOn_afwFunc ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_afwFunc hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [(hasDerivAt_afwFunc hx).deriv, (hasDerivAt_afwFunc hy).deriv]
    have hy0 : (0 : ℝ) < y := hy
    have hpos : (0 : ℝ) < (y + 1) / y := div_pos (by linarith) hy0
    refine Real.logb_le_logb_of_le (by norm_num) hpos ?_
    rw [div_le_div_iff₀ hy0 hx]
    nlinarith

theorem binaryEntropy_le_afwFunc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryEntropy x ≤ afwFunc x := by
  rw [afwFunc_eq_binaryEntropy hx0]
  have h1x : 0 < 1 + x := by linarith
  have hconc := concaveOn_binaryEntropy.2
    (⟨hx0, hx1⟩ : x ∈ Set.Icc (0 : ℝ) 1)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (show 0 ≤ (1 : ℝ) / (1 + x) by positivity)
    (show 0 ≤ x / (1 + x) by positivity)
    (by field_simp [h1x.ne'])
  simp only [smul_eq_mul, mul_zero, add_zero, binaryEntropy_zero] at hconc
  have harg : 1 / (1 + x) * x = x / (1 + x) := by ring
  rw [harg] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc h1x.le
  have hcancel : (1 + x) * (1 / (1 + x) * binaryEntropy x) = binaryEntropy x := by
    field_simp [h1x.ne']
  linarith

/-! ### Bridges between `Cslib.Quantum` and `TauCeti` matrix entropies -/

section Bridges

variable {ι κ : Type*}

private theorem cslib_vonNeumannEntropy_eq_matrix_div_log_two [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    Cslib.Quantum.vonNeumannEntropy ρ = Matrix.vonNeumannEntropy ρ / Real.log 2 := by
  rw [Cslib.Quantum.vonNeumannEntropy, hρ.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
  rfl

private theorem cslib_partialTraceLeft_eq_matrix [Fintype ι] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Cslib.Quantum.partialTraceLeft ρ = Matrix.partialTraceLeft ρ := by
  ext k₁ k₂
  simp [Cslib.Quantum.partialTraceLeft_apply, Matrix.partialTraceLeft_apply]

private theorem cslib_partialTraceRight_eq_matrix [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Cslib.Quantum.partialTraceRight ρ = Matrix.partialTraceRight ρ := by
  ext i₁ i₂
  simp [Cslib.Quantum.partialTraceRight_apply, Matrix.partialTraceRight_apply]

/-- Reindexing a Hermitian matrix by an equivalence preserves its von Neumann entropy. -/
theorem vonNeumannEntropy_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    Cslib.Quantum.vonNeumannEntropy (Matrix.reindex e e ρ) =
      Cslib.Quantum.vonNeumannEntropy ρ := by
  let V : Matrix κ ι ℂ := Matrix.of fun k i => if e i = k then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ k : κ, Vᴴ i k * V k j =
        ∑ k : κ, if e i = k ∧ e j = k then (1 : ℂ) else 0 := by
      refine sum_congr rfl fun k _ => ?_
      simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hi : e i = k <;> by_cases hj : e j = k <;> simp [hi, hj]
    rw [this]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e i ≠ e j := fun h => hij (e.injective h)
      simp only [hij, ite_false]
      exact Finset.sum_eq_zero fun k _ => by
        by_cases hi : e i = k
        · subst hi; simp [hne.symm]
        · simp [hi]
  have hconj : Matrix.reindex e e ρ = V * ρ * Vᴴ := by
    ext k₁ k₂
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, V, Matrix.conjTranspose_apply, Matrix.of_apply]
    have h1 : ∀ x : ι, (∑ y : ι, (if e y = k₁ then (1 : ℂ) else 0) * ρ y x) =
        ρ (e.symm k₁) x := fun x => by
      rw [Finset.sum_eq_single (e.symm k₁)]
      · simp
      · intro y _ hy
        have : e y ≠ k₁ := fun h => hy (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · simp
    simp_rw [h1]
    rw [Finset.sum_eq_single (e.symm k₂)]
    · simp
    · intro x _ hx
      have : e x ≠ k₂ := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · simp
  rw [hconj, vonNeumannEntropy_conj_isometry hV hρ]

theorem isDensityMatrix_reindex [Fintype ι] [Fintype κ] (e : ι ≃ κ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Matrix.reindex e e ρ) := by
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.reindex_apply] using hρ.posSemidef.submatrix e.symm
  · calc
      (Matrix.reindex e e ρ).trace = ∑ k : κ, ρ (e.symm k) (e.symm k) := rfl
      _ = ∑ i : ι, ρ i i := e.symm.sum_comp (fun i => ρ i i)
      _ = 1 := hρ.trace_eq_one

theorem isDensityMatrix_nonempty [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have ht := hρ.trace_eq_one
  rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at ht
  exact zero_ne_one ht

end Bridges

/-! ### Conditional entropy, coherent information, mutual information, and SSA -/

section QuantumInfoQuantities

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- Conditional von Neumann entropy `S(A | B)_ρ = S(AB)_ρ - S(B)_ρ` in bits. -/
def condEntropy (ρ : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy ρ -
    Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ)

/-- Coherent information `I(A ⟩ B)_ρ = -S(A | B)_ρ = S(B)_ρ - S(AB)_ρ` in bits. -/
def coherentInfo (ρ : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  -condEntropy ρ

/-- Quantum mutual information `I(A : B)_ρ = S(A)_ρ + S(B)_ρ - S(AB)_ρ` in bits. -/
def mutualInfo (ρ : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) +
    Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) -
    Cslib.Quantum.vonNeumannEntropy ρ

/-- Quantum conditional mutual information
`I(A : C | B)_ρ = S(AB)_ρ + S(BC)_ρ - S(B)_ρ - S(ABC)_ρ` in bits for `ρ` on `(A × B) × C`. -/
def condMutualInfo (ρ : Matrix ((ι × κ) × μ) ((ι × κ) × μ) ℂ) : ℝ :=
  Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) +
    Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft
      (Matrix.reindex (Equiv.prodAssoc ι κ μ) (Equiv.prodAssoc ι κ μ) ρ)) -
    Cslib.Quantum.vonNeumannEntropy
      (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight ρ)) -
    Cslib.Quantum.vonNeumannEntropy ρ

theorem condEntropy_eq_sub (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    condEntropy ρ =
      Cslib.Quantum.vonNeumannEntropy ρ -
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) := by
  simp [condEntropy]

theorem coherentInfo_eq_neg_condEntropy (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    coherentInfo ρ = -condEntropy ρ := by
  simp [coherentInfo]

theorem mutualInfo_eq (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    mutualInfo ρ =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) +
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) -
        Cslib.Quantum.vonNeumannEntropy ρ := by
  simp [mutualInfo]

theorem coherentInfo_eq_sub (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    coherentInfo ρ =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) -
        Cslib.Quantum.vonNeumannEntropy ρ := by
  rw [coherentInfo, condEntropy]; ring

theorem mutualInfo_eq_sub_condEntropy (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    mutualInfo ρ =
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) - condEntropy ρ := by
  rw [mutualInfo, condEntropy]; ring

theorem mutualInfo_comm {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.IsHermitian) :
    mutualInfo (Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) ρ) = mutualInfo ρ := by
  rw [mutualInfo, mutualInfo, vonNeumannEntropy_reindex (Equiv.prodComm ι κ) hρ]
  have hR : Cslib.Quantum.partialTraceRight
      (Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) ρ) =
      Cslib.Quantum.partialTraceLeft ρ := by
    ext k₁ k₂; simp [Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceLeft_apply]
  have hL : Cslib.Quantum.partialTraceLeft
      (Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) ρ) =
      Cslib.Quantum.partialTraceRight ρ := by
    ext i₁ i₂; simp [Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceLeft_apply]
  rw [hR, hL]; ring

theorem mutualInfo_nonneg {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ mutualInfo ρ := by
  rw [mutualInfo]
  linarith [vonNeumannEntropy_subadditivity hρ]

theorem condEntropy_le_left {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    condEntropy ρ ≤ Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) := by
  rw [condEntropy]
  linarith [vonNeumannEntropy_subadditivity hρ]

theorem condEntropy_le_logb_card {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    condEntropy ρ ≤ Real.logb 2 (Fintype.card ι) :=
  (condEntropy_le_left hρ).trans (vonNeumannEntropy_le_logb_card hρ.partialTraceRight)

theorem neg_logb_card_le_condEntropy {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    -Real.logb 2 (Fintype.card ι) ≤ condEntropy ρ := by
  rw [condEntropy]
  have hal := vonNeumannEntropy_arakiLieb hρ
  have hub := vonNeumannEntropy_le_logb_card hρ.partialTraceRight
  linarith

theorem mutualInfo_le_two_mul_left {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    mutualInfo ρ ≤ 2 * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) := by
  rw [mutualInfo]
  linarith [vonNeumannEntropy_arakiLieb hρ]

theorem mutualInfo_le_two_mul_right {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    mutualInfo ρ ≤ 2 * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft ρ) := by
  have hcomm := mutualInfo_comm hρ.posSemidef.isHermitian
  have h := mutualInfo_le_two_mul_left (isDensityMatrix_reindex (Equiv.prodComm ι κ) hρ)
  have hR : Cslib.Quantum.partialTraceRight
      (Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) ρ) =
      Cslib.Quantum.partialTraceLeft ρ := by
    ext k₁ k₂; simp [Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceLeft_apply]
  rw [hcomm, hR] at h
  exact h

/-- **Strong subadditivity of von Neumann entropy** in bits (`S(ABC) + S(B) ≤ S(AB) + S(BC)`). -/
theorem vonNeumannEntropy_strongSubadditivity {ρ : Matrix ((ι × κ) × μ) ((ι × κ) × μ) ℂ}
    (hρ : ρ.PosSemidef) :
    Cslib.Quantum.vonNeumannEntropy ρ +
        Cslib.Quantum.vonNeumannEntropy
          (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight ρ)) ≤
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) +
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft
          (Matrix.reindex (Equiv.prodAssoc ι κ μ) (Equiv.prodAssoc ι κ μ) ρ)) := by
  have hssa := hρ.vonNeumannEntropy_strong_subadditivity
  have hρ_assoc :
      (Matrix.reindex (Equiv.prodAssoc ι κ μ) (Equiv.prodAssoc ι κ μ) ρ).PosSemidef := by
    simpa only [Matrix.reindex_apply] using hρ.submatrix (Equiv.prodAssoc ι κ μ).symm
  rw [cslib_vonNeumannEntropy_eq_matrix_div_log_two hρ.isHermitian,
    cslib_partialTraceRight_eq_matrix, cslib_partialTraceLeft_eq_matrix,
    cslib_partialTraceLeft_eq_matrix,
    cslib_vonNeumannEntropy_eq_matrix_div_log_two hρ.partialTraceRight.partialTraceLeft.isHermitian,
    cslib_vonNeumannEntropy_eq_matrix_div_log_two hρ.partialTraceRight.isHermitian,
    cslib_vonNeumannEntropy_eq_matrix_div_log_two hρ_assoc.partialTraceLeft.isHermitian,
    ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right hssa log_two_pos.le

/-- Nonnegativity of quantum conditional mutual information `I(A : C | B)_ρ ≥ 0`. -/
theorem condMutualInfo_nonneg {ρ : Matrix ((ι × κ) × μ) ((ι × κ) × μ) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ condMutualInfo ρ := by
  rw [condMutualInfo]
  linarith [vonNeumannEntropy_strongSubadditivity hρ]

/-- Conditioning reduces conditional entropy: `S(A | BC)_ρ ≤ S(A | B)_ρ`. -/
theorem condEntropy_le_partialTraceRight {ρ : Matrix (ι × (κ × μ)) (ι × (κ × μ)) ℂ}
    (hρ : ρ.PosSemidef) :
    condEntropy ρ ≤
      condEntropy (Cslib.Quantum.partialTraceRight
        (Matrix.reindex (Equiv.prodAssoc ι κ μ).symm (Equiv.prodAssoc ι κ μ).symm ρ)) := by
  let ρ' := Matrix.reindex (Equiv.prodAssoc ι κ μ).symm (Equiv.prodAssoc ι κ μ).symm ρ
  have hρ' : ρ'.PosSemidef := by
    simpa only [ρ', Matrix.reindex_apply] using hρ.submatrix (Equiv.prodAssoc ι κ μ).symm.symm
  have hssa := vonNeumannEntropy_strongSubadditivity hρ'
  have hre : Matrix.reindex (Equiv.prodAssoc ι κ μ) (Equiv.prodAssoc ι κ μ) ρ' = ρ := by
    ext ⟨i, k, m⟩ ⟨i', k', m'⟩; rfl
  rw [hre, vonNeumannEntropy_reindex (Equiv.prodAssoc ι κ μ).symm hρ.isHermitian] at hssa
  rw [condEntropy, condEntropy]
  linarith

/-- Adding a conditioning system increases coherent information: `I(A ⟩ B)_ρ ≤ I(A ⟩ BC)_ρ`. -/
theorem coherentInfo_partialTraceRight_le {ρ : Matrix (ι × (κ × μ)) (ι × (κ × μ)) ℂ}
    (hρ : ρ.PosSemidef) :
    coherentInfo (Cslib.Quantum.partialTraceRight
        (Matrix.reindex (Equiv.prodAssoc ι κ μ).symm (Equiv.prodAssoc ι κ μ).symm ρ)) ≤
      coherentInfo ρ := by
  rw [coherentInfo, coherentInfo]
  linarith [condEntropy_le_partialTraceRight hρ]

/-- Tracing out a subsystem on the right decreases mutual information:
`I(A : B)_ρ ≤ I(A : BC)_ρ`. -/
theorem mutualInfo_partialTraceRight_le {ρ : Matrix (ι × (κ × μ)) (ι × (κ × μ)) ℂ}
    (hρ : ρ.PosSemidef) :
    mutualInfo (Cslib.Quantum.partialTraceRight
        (Matrix.reindex (Equiv.prodAssoc ι κ μ).symm (Equiv.prodAssoc ι κ μ).symm ρ)) ≤
      mutualInfo ρ := by
  have h1 := condEntropy_le_partialTraceRight hρ
  have hmarg : Cslib.Quantum.partialTraceRight
      (Cslib.Quantum.partialTraceRight
        (Matrix.reindex (Equiv.prodAssoc ι κ μ).symm (Equiv.prodAssoc ι κ μ).symm ρ)) =
      Cslib.Quantum.partialTraceRight ρ := by
    ext i₁ i₂
    simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.prodAssoc_apply, Fintype.sum_prod_type]
  rw [mutualInfo_eq_sub_condEntropy, mutualInfo_eq_sub_condEntropy, hmarg]
  linarith

/-- **Weak monotonicity of von Neumann entropy**: `S(A | B)_ρ + S(A | C)_ρ ≥ 0` for any
tripartite density matrix `ρ` on `(A × B) × C`. -/
theorem weakMonotonicity {ρ : Matrix ((ι × κ) × μ) ((ι × κ) × μ) ℂ}
    (hρ : IsDensityMatrix ρ) :
    0 ≤ condEntropy (Cslib.Quantum.partialTraceRight ρ) +
      condEntropy (Cslib.Quantum.partialTraceRight
        (Matrix.reindex
          ((Equiv.prodAssoc ι κ μ).trans
            (((Equiv.refl ι).prodCongr (Equiv.prodComm κ μ)).trans
              (Equiv.prodAssoc ι μ κ).symm))
          ((Equiv.prodAssoc ι κ μ).trans
            (((Equiv.refl ι).prodCongr (Equiv.prodComm κ μ)).trans
              (Equiv.prodAssoc ι μ κ).symm)) ρ)) := by
  let D := (ι × κ) × μ
  let S := CFC.sqrt ρ
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hS_sq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  let Ψ : EuclideanSpace ℂ (D × D) := WithLp.toLp 2 fun pq => S pq.1 pq.2
  have hΨ_R : Cslib.Quantum.partialTraceRight (pureState Ψ) = ρ := by
    rw [partialTraceRight_pureState_eq_coefficients, show coefficients Ψ = S from rfl,
      hS_herm, hS_sq]
  have hΨ_norm : ‖Ψ‖ = 1 := by
    have hsq : ‖Ψ‖ ^ 2 = 1 := by
      have htr : ∑ pq : D × D, ‖S pq.1 pq.2‖ ^ 2 = (S * Sᴴ).trace.re := by
        rw [Fintype.sum_prod_type, Matrix.trace, Complex.re_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        refine sum_congr rfl fun q _ => ?_
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Ψ, hS_herm, hS_sq, hρ.trace_eq_one, Complex.one_re] using htr
    nlinarith [norm_nonneg Ψ]
  let eACD : ((ι × μ) × D) × κ ≃ D × D :=
    { toFun := fun ⟨⟨⟨i, m⟩, d⟩, k⟩ => ⟨⟨⟨i, k⟩, m⟩, d⟩
      invFun := fun ⟨⟨⟨i, k⟩, m⟩, d⟩ => ⟨⟨⟨i, m⟩, d⟩, k⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  let Φ₁ : EuclideanSpace ℂ (((ι × μ) × D) × κ) := WithLp.toLp 2 fun p => Ψ.ofLp (eACD p)
  have hΦ₁_norm : ‖Φ₁‖ = 1 := by
    have hsq : ‖Φ₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have := eACD.sum_comp (fun p => ‖Ψ.ofLp p‖ ^ 2)
      rw [← EuclideanSpace.norm_sq_eq, hΨ_norm, one_pow] at this
      exact this
    nlinarith [norm_nonneg Φ₁]
  let ρACD := Cslib.Quantum.partialTraceRight (pureState Φ₁)
  have hρACD_dens : IsDensityMatrix ρACD := (isDensityMatrix_pureState hΦ₁_norm).partialTraceRight
  have hS_ACD_eq_B : Cslib.Quantum.vonNeumannEntropy ρACD =
      Cslib.Quantum.vonNeumannEntropy
        (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.partialTraceRight ρ)) := by
    rw [vonNeumannEntropy_partialTrace_pureState_eq Φ₁]
    congr 1
    ext k₁ k₂
    simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
      ← hΨ_R, pureState_apply, Φ₁, eACD, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  let eAB : (ι × κ) × (μ × D) ≃ D × D :=
    { toFun := fun ⟨⟨i, k⟩, ⟨m, d⟩⟩ => ⟨⟨⟨i, k⟩, m⟩, d⟩
      invFun := fun ⟨⟨⟨i, k⟩, m⟩, d⟩ => ⟨⟨i, k⟩, ⟨m, d⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  let Φ₂ : EuclideanSpace ℂ ((ι × κ) × (μ × D)) := WithLp.toLp 2 fun p => Ψ.ofLp (eAB p)
  have hS_AB_eq_CD :
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight ρ) =
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft
          (Matrix.reindex (Equiv.prodAssoc ι μ D) (Equiv.prodAssoc ι μ D) ρACD)) := by
    have hL : Cslib.Quantum.partialTraceRight (pureState Φ₂) =
        Cslib.Quantum.partialTraceRight ρ := by
      ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
      simp only [Cslib.Quantum.partialTraceRight_apply, ← hΨ_R, pureState_apply, Φ₂, eAB,
        Equiv.coe_fn_mk, Fintype.sum_prod_type]
    have hR : Cslib.Quantum.partialTraceLeft (pureState Φ₂) =
        Cslib.Quantum.partialTraceLeft
          (Matrix.reindex (Equiv.prodAssoc ι μ D) (Equiv.prodAssoc ι μ D) ρACD) := by
      ext ⟨m₁, d₁⟩ ⟨m₂, d₂⟩
      simp only [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, ρACD,
        pureState_apply, Φ₁, Φ₂, eACD, eAB, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    rw [← hL, vonNeumannEntropy_partialTrace_pureState_eq Φ₂, hR]
  have hssa := vonNeumannEntropy_strongSubadditivity hρACD_dens.posSemidef
  let eAC := (Equiv.prodAssoc ι κ μ).trans
    (((Equiv.refl ι).prodCongr (Equiv.prodComm κ μ)).trans (Equiv.prodAssoc ι μ κ).symm)
  have hAC_eq : Cslib.Quantum.partialTraceRight ρACD =
      Cslib.Quantum.partialTraceRight (Matrix.reindex eAC eAC ρ) := by
    ext ⟨i₁, m₁⟩ ⟨i₂, m₂⟩
    simp only [Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      ρACD, ← hΨ_R, pureState_apply, Φ₁, eACD, Equiv.coe_fn_mk]
    rw [Finset.sum_comm]
    rfl
  rw [condEntropy, condEntropy, ← hAC_eq, ← hS_ACD_eq_B]
  linarith [hssa, hS_AB_eq_CD]

end QuantumInfoQuantities

/-! ### Classical–quantum block-diagonal states and concavity/almost-convexity -/

section BlockDiag

variable {α ι κ : Type*}

/-- Block-diagonal classical–quantum matrix `∑_a p_a |a⟩⟨a| ⊗ ρ_a` on `α × ι`. -/
def blockDiagState [DecidableEq α] (p : α → ℝ) (ρ : α → Matrix ι ι ℂ) :
    Matrix (α × ι) (α × ι) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then (p x.1 : ℂ) * ρ x.1 x.2 y.2 else 0

@[simp]
theorem blockDiagState_apply [DecidableEq α] (p : α → ℝ) (ρ : α → Matrix ι ι ℂ)
    (a b : α) (i j : ι) :
    blockDiagState p ρ (a, i) (b, j) = if a = b then (p a : ℂ) * ρ a i j else 0 := by
  simp [blockDiagState]

private theorem posSemidef_single_one [DecidableEq α] (a : α) :
    (Matrix.single a a (1 : ℂ) : Matrix α α ℂ).PosSemidef := by
  have h : (Matrix.single a a (1 : ℂ) : Matrix α α ℂ) =
      pureState (WithLp.toLp 2 (Pi.single a (1 : ℂ))) := by
    ext b c
    simp only [pureState_apply, Matrix.single_apply, Pi.single_apply]
    by_cases hb : b = a <;> by_cases hc : c = a
    · subst hb hc; simp
    · subst hb; simp [hc, Ne.symm hc]
    · subst hc; simp [hb, Ne.symm hb]
    · simp [hb, hc, Ne.symm hb]
  rw [h]
  exact posSemidef_pureState _

theorem posSemidef_blockDiagState [Finite α] [DecidableEq α]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) {ρ : α → Matrix ι ι ℂ} (hρ : ∀ a, (ρ a).PosSemidef) :
    (blockDiagState p ρ).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  have heq : blockDiagState p ρ =
      ∑ a : α, (p a : ℝ) • ((Matrix.single a a (1 : ℂ)) ⊗ₖ ρ a) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.sum_apply, blockDiagState_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp [Complex.real_smul]
      · intro c _ hc
        simp [Matrix.kroneckerMap_apply, hc]
      · simp
    · simp only [hab, ite_false]
      exact (Finset.sum_eq_zero fun c _ => by
        by_cases hca : c = a
        · subst hca; simp [Matrix.kroneckerMap_apply, hab]
        · simp [Matrix.kroneckerMap_apply, hca]).symm
  rw [heq]
  exact posSemidef_sum _ fun a _ => ((posSemidef_single_one a).kronecker (hρ a)).smul (hp a)

theorem isDensityMatrix_blockDiagState [Fintype α] [DecidableEq α] [Fintype ι]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {ρ : α → Matrix ι ι ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    IsDensityMatrix (blockDiagState p ρ) := by
  refine ⟨posSemidef_blockDiagState hp0 fun a => (hρ a).posSemidef, ?_⟩
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, blockDiagState_apply, ite_true, ← Finset.mul_sum]
  have htr (a : α) : ∑ i : ι, ρ a i i = 1 := (hρ a).trace_eq_one
  simp_rw [htr, mul_one, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]

theorem partialTraceLeft_blockDiagState [Fintype α] [DecidableEq α]
    (p : α → ℝ) (ρ : α → Matrix ι ι ℂ) :
    Cslib.Quantum.partialTraceLeft (blockDiagState p ρ) = ∑ a : α, p a • ρ a := by
  ext i j
  simp [Cslib.Quantum.partialTraceLeft_apply, Matrix.sum_apply, Complex.real_smul]

theorem partialTraceRight_blockDiagState [DecidableEq α] [Fintype ι]
    (p : α → ℝ) {ρ : α → Matrix ι ι ℂ} (hρ : ∀ a, (ρ a).trace = 1) :
    Cslib.Quantum.partialTraceRight (blockDiagState p ρ) = Matrix.diagonal fun a => (p a : ℂ) := by
  ext a b
  rw [Cslib.Quantum.partialTraceRight_apply]
  by_cases hab : a = b
  · subst hab
    simp only [blockDiagState_apply, ite_true, ← Finset.mul_sum, Matrix.diagonal_apply_eq]
    rw [show (∑ i : ι, ρ a i i) = (ρ a).trace from rfl, hρ a, mul_one]
  · simp [hab]

/-- Von Neumann entropy of a block-diagonal classical–quantum state
`S(∑_a p_a |a⟩⟨a| ⊗ ρ_a) = H(p) + ∑_a p_a S(ρ_a)` in bits. -/
theorem vonNeumannEntropy_blockDiagState [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (p : α → ℝ) {ρ : α → Matrix ι ι ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    Cslib.Quantum.vonNeumannEntropy (blockDiagState p ρ) =
      (∑ a : α, Real.negMulLog (p a)) / Real.log 2 +
        ∑ a : α, p a * Cslib.Quantum.vonNeumannEntropy (ρ a) := by
  let U (a : α) : Matrix ι ι ℂ := (hρ a).posSemidef.isHermitian.eigenvectorUnitary
  let ev (a : α) : ι → ℝ := (hρ a).posSemidef.isHermitian.eigenvalues
  let V : Matrix (α × ι) (α × ι) ℂ :=
    Matrix.of fun x y => if x.1 = y.1 then U x.1 x.2 y.2 else 0
  have hV : Vᴴ * V = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, ite_true, Matrix.one_apply,
          Prod.mk.injEq, true_and]
        have hUa : (U a)ᴴ * U a = 1 := Unitary.coe_star_mul_self _
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hUa i) j
      · intro c _ hc; simp [V, Matrix.conjTranspose_apply, hc]
      · simp
    · rw [Matrix.one_apply_ne (by simp [hab])]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hca : c = a
      · subst hca; simp [V, Matrix.conjTranspose_apply, hab]
      · simp [V, Matrix.conjTranspose_apply, hca]
  let D : Matrix (α × ι) (α × ι) ℂ :=
    Matrix.diagonal fun x => ((p x.1 * ev x.1 x.2 : ℝ) : ℂ)
  have hdiag : blockDiagState p ρ = V * D * Vᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [blockDiagState_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    have hmulV : ∀ (c : α) (k : ι), (V * D) (a, i) (c, k) =
        if a = c then U a i k * ((p a * ev a k : ℝ) : ℂ) else 0 := fun c k => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single k]
        · by_cases hac : a = c
          · subst hac; simp [V, D]
          · simp [V, D, hac]
        · intro k' _ hk'; simp [D, hk']
        · simp
      · intro c' _ hc'; exact Finset.sum_eq_zero fun k' _ => by simp [D, hc']
      · simp
    simp_rw [hmulV]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      rw [Finset.sum_eq_single a]
      · simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, ite_true, Complex.ofReal_mul]
        have hij : ρ a i j = (U a * Matrix.diagonal (fun k => (ev a k : ℂ)) * (U a)ᴴ) i j :=
          congrFun (congrFun (hρ a).posSemidef.isHermitian.spectral_theorem i) j
        rw [hij, Matrix.mul_apply, Finset.mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_diagonal]
        simp only [Matrix.conjTranspose_apply]
        ring
      · intro c _ hc; simp [hc.symm]
      · simp
    · simp only [hab, ite_false]
      refine (Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun k _ => ?_).symm
      by_cases hac : a = c
      · subst hac; simp [V, Matrix.conjTranspose_apply, Ne.symm hab]
      · simp [hac]
  have hD_herm : D.IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext x; simp
  rw [hdiag, vonNeumannEntropy_conj_isometry hV hD_herm, vonNeumannEntropy_diagonal,
    Fintype.sum_prod_type]
  have hinner (a : α) :
      ∑ i : ι, Real.negMulLog (p a * ev a i) =
        Real.negMulLog (p a) + p a * ∑ i : ι, Real.negMulLog (ev a i) := by
    have hsum_ev : ∑ i : ι, ev a i = 1 := by
      have ht := (hρ a).posSemidef.isHermitian.trace_eq_sum_eigenvalues
      rw [(hρ a).trace_eq_one] at ht
      change (1 : ℂ) = ∑ i, (ev a i : ℂ) at ht
      exact_mod_cast ht.symm
    have hterm (i : ι) :
        Real.negMulLog (p a * ev a i) =
          Real.negMulLog (p a) * ev a i + p a * Real.negMulLog (ev a i) := by
      rw [Real.negMulLog_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_ev, mul_one]
  simp_rw [hinner, Finset.sum_add_distrib, add_div, Finset.sum_div]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [vonNeumannEntropy_eq_sum_eigenvalues (hρ a).posSemidef.isHermitian, mul_div_assoc]

/-- Conditional entropy of a quantum system given a classical register in a block-diagonal state:
`S(Q | X) = ∑_a p_a S(ρ_a)`. -/
theorem condEntropy_blockDiagState_swap [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) {ρ : α → Matrix ι ι ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    condEntropy (Matrix.reindex (Equiv.prodComm α ι) (Equiv.prodComm α ι) (blockDiagState p ρ)) =
      ∑ a : α, p a * Cslib.Quantum.vonNeumannEntropy (ρ a) := by
  have hL : Cslib.Quantum.partialTraceLeft
      (Matrix.reindex (Equiv.prodComm α ι) (Equiv.prodComm α ι) (blockDiagState p ρ)) =
      Matrix.diagonal fun a => (p a : ℂ) := by
    have : Cslib.Quantum.partialTraceLeft
        (Matrix.reindex (Equiv.prodComm α ι) (Equiv.prodComm α ι) (blockDiagState p ρ)) =
        Cslib.Quantum.partialTraceRight (blockDiagState p ρ) := by
      ext a b; simp [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceRight_apply]
    rw [this, partialTraceRight_blockDiagState p fun a => (hρ a).trace_eq_one]
  rw [condEntropy, vonNeumannEntropy_reindex (Equiv.prodComm α ι)
      (posSemidef_blockDiagState hp0 fun a => (hρ a).posSemidef).isHermitian,
    vonNeumannEntropy_blockDiagState p hρ, hL, vonNeumannEntropy_diagonal]
  ring

/-- Almost-convexity of von Neumann entropy in bits:
`S(∑_a p_a ρ_a) ≤ H(p) + ∑_a p_a S(ρ_a)`. -/
theorem vonNeumannEntropy_sum_smul_le [Fintype α] [Fintype ι] [DecidableEq ι]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) {ρ : α → Matrix ι ι ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    Cslib.Quantum.vonNeumannEntropy (∑ a : α, p a • ρ a) ≤
      (∑ a : α, Real.negMulLog (p a)) / Real.log 2 +
        ∑ a : α, p a * Cslib.Quantum.vonNeumannEntropy (ρ a) := by
  have hsum_psd : (∑ a : α, p a • ρ a).PosSemidef :=
    posSemidef_sum _ fun a _ => (hρ a).posSemidef.smul (hp0 a)
  rw [cslib_vonNeumannEntropy_eq_matrix_div_log_two hsum_psd.isHermitian]
  have htau := Matrix.vonNeumannEntropy_sum_smul_le Finset.univ (p := p) (ρ := ρ)
    (fun a _ => hp0 a) (fun a _ => (hρ a).posSemidef)
  have htr (a : α) : RCLike.re (ρ a).trace = 1 := by
    rw [(hρ a).trace_eq_one]; simp
  simp_rw [htr, mul_one] at htau
  rw [Finset.sum_add_distrib] at htau
  have hdiv := div_le_div_of_nonneg_right htau log_two_pos.le
  rw [add_div, Finset.sum_div] at hdiv
  have hmatch : ∑ a : α, p a * (ρ a).vonNeumannEntropy / Real.log 2 =
      ∑ a : α, p a * Cslib.Quantum.vonNeumannEntropy (ρ a) := by
    refine sum_congr rfl fun a _ => ?_
    rw [cslib_vonNeumannEntropy_eq_matrix_div_log_two (hρ a).posSemidef.isHermitian, mul_div_assoc]
  linarith

/-- Concavity of von Neumann entropy in bits:
`∑_a p_a S(ρ_a) ≤ S(∑_a p_a ρ_a)`. -/
theorem sum_mul_vonNeumannEntropy_le [Fintype α] [Fintype ι] [DecidableEq ι]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {ρ : α → Matrix ι ι ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    ∑ a : α, p a * Cslib.Quantum.vonNeumannEntropy (ρ a) ≤
      Cslib.Quantum.vonNeumannEntropy (∑ a : α, p a • ρ a) := by
  have hsum_psd : (∑ a : α, p a • ρ a).PosSemidef :=
    posSemidef_sum _ fun a _ => (hρ a).posSemidef.smul (hp0 a)
  rw [cslib_vonNeumannEntropy_eq_matrix_div_log_two hsum_psd.isHermitian]
  have htau := Matrix.sum_mul_vonNeumannEntropy_le Finset.univ (p := p) (ρ := ρ)
    (fun a _ => hp0 a) hp1 (fun a _ => (hρ a).posSemidef)
  have hdiv := div_le_div_of_nonneg_right htau log_two_pos.le
  rw [Finset.sum_div] at hdiv
  have hmatch : ∑ a : α, p a * (ρ a).vonNeumannEntropy / Real.log 2 =
      ∑ a : α, p a * Cslib.Quantum.vonNeumannEntropy (ρ a) := by
    refine sum_congr rfl fun a _ => ?_
    rw [cslib_vonNeumannEntropy_eq_matrix_div_log_two (hρ a).posSemidef.isHermitian, mul_div_assoc]
  linarith

/-- Conditional entropy of a classical register given a quantum register is nonnegative:
`S(X | Q) ≥ 0` for any block-diagonal classical–quantum state `blockDiagState p ρ`. -/
theorem condEntropy_blockDiagState_nonneg [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) {ρ : α → Matrix ι ι ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    0 ≤ condEntropy (blockDiagState p ρ) := by
  rw [condEntropy, vonNeumannEntropy_blockDiagState p hρ, partialTraceLeft_blockDiagState]
  linarith [vonNeumannEntropy_sum_smul_le hp0 hρ]

/-- Concavity of conditional von Neumann entropy under convex combinations of bipartite states. -/
theorem condEntropy_concave_sum [Fintype α] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {ρ : α → Matrix (ι × κ) (ι × κ) ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    ∑ a : α, p a * condEntropy (ρ a) ≤ condEntropy (∑ a : α, p a • ρ a) := by
  classical
  let τ : Matrix (α × (ι × κ)) (α × (ι × κ)) ℂ := blockDiagState p ρ
  have hτ : IsDensityMatrix τ := isDensityMatrix_blockDiagState hp0 hp1 hρ
  let e : (ι × (κ × α)) ≃ (α × (ι × κ)) :=
    { toFun := fun ⟨i, k, a⟩ => ⟨a, i, k⟩
      invFun := fun ⟨a, i, k⟩ => ⟨i, k, a⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let τ' : Matrix (ι × (κ × α)) (ι × (κ × α)) ℂ := Matrix.reindex e.symm e.symm τ
  have hτ' : IsDensityMatrix τ' := isDensityMatrix_reindex e.symm hτ
  have hssa := condEntropy_le_partialTraceRight hτ'.posSemidef
  have hS_τ' : Cslib.Quantum.vonNeumannEntropy τ' =
      (∑ a : α, Real.negMulLog (p a)) / Real.log 2 +
        ∑ a : α, p a * Cslib.Quantum.vonNeumannEntropy (ρ a) := by
    rw [vonNeumannEntropy_reindex e.symm hτ.posSemidef.isHermitian,
      vonNeumannEntropy_blockDiagState p hρ]
  have hL_τ' : Cslib.Quantum.partialTraceLeft τ' =
      Matrix.reindex (Equiv.prodComm α κ) (Equiv.prodComm α κ)
        (blockDiagState p fun a => Cslib.Quantum.partialTraceLeft (ρ a)) := by
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
    simp only [τ', τ, Cslib.Quantum.partialTraceLeft_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, e]
    by_cases ha : a₁ = a₂
    · subst ha; simp [Finset.mul_sum]
    · simp [ha]
  have hSL_τ' : Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft τ') =
      (∑ a : α, Real.negMulLog (p a)) / Real.log 2 +
        ∑ a : α, p a * Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (ρ a)) := by
    rw [hL_τ', vonNeumannEntropy_reindex (Equiv.prodComm α κ)
        (posSemidef_blockDiagState hp0 fun a => (hρ a).partialTraceLeft.posSemidef).isHermitian,
      vonNeumannEntropy_blockDiagState p fun a => (hρ a).partialTraceLeft]
  have hR_τ' : Cslib.Quantum.partialTraceRight
      (Matrix.reindex (Equiv.prodAssoc ι κ α).symm (Equiv.prodAssoc ι κ α).symm τ') =
      ∑ a : α, p a • ρ a := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp [τ', τ, Cslib.Quantum.partialTraceRight_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.sum_apply, blockDiagState_apply, e, Complex.real_smul]
  rw [hR_τ', condEntropy, hS_τ', hSL_τ'] at hssa
  have hdiff :
      ∑ a : α, p a * condEntropy (ρ a) =
        ∑ a : α, p a * Cslib.Quantum.vonNeumannEntropy (ρ a) -
          ∑ a : α, p a *
            Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (ρ a)) := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [condEntropy]; ring
  linarith

/-- Almost-convexity of conditional von Neumann entropy under convex combinations:
`S(A | B)_{∑ p_a ρ_a} ≤ ∑ p_a S(A | B)_{ρ_a} + H(p)`. -/
theorem condEntropy_sum_smul_le [Fintype α] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {ρ : α → Matrix (ι × κ) (ι × κ) ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    condEntropy (∑ a : α, p a • ρ a) ≤
      ∑ a : α, p a * condEntropy (ρ a) + (∑ a : α, Real.negMulLog (p a)) / Real.log 2 := by
  have h1 := vonNeumannEntropy_sum_smul_le hp0 hρ
  have h2 := sum_mul_vonNeumannEntropy_le hp0 hp1 (fun a => (hρ a).partialTraceLeft)
  have hL : Cslib.Quantum.partialTraceLeft (∑ a : α, p a • ρ a) =
      ∑ a : α, p a • Cslib.Quantum.partialTraceLeft (ρ a) := by
    rw [partialTraceLeft_sum]
    refine sum_congr rfl fun a _ => ?_
    ext k₁ k₂; simp [Cslib.Quantum.partialTraceLeft_apply, Finset.mul_sum, Complex.real_smul]
  have hdiff :
      ∑ a : α, p a * condEntropy (ρ a) =
        ∑ a : α, p a * Cslib.Quantum.vonNeumannEntropy (ρ a) -
          ∑ a : α, p a *
            Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (ρ a)) := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [condEntropy]; ring
  rw [condEntropy, hL]
  linarith

end BlockDiag

/-! ### Canonical perfectly correlated classical and maximally entangled states -/

section CanonicalStates

variable {ι : Type*}

/-- Perfectly correlated classical state `Φ̄^{MM̂} = (1/|M|) ∑_m |m⟩⟨m| ⊗ |m⟩⟨m|`. -/
@[expose] def classicalCorrState (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι × ι) (ι × ι) ℂ :=
  blockDiagState (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (fun m : ι => Matrix.single m m 1)

theorem classicalCorrState_apply [Fintype ι] [DecidableEq ι] (a b c d : ι) :
    classicalCorrState ι (a, b) (c, d) =
      if a = c ∧ a = b ∧ a = d then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  rw [classicalCorrState, blockDiagState_apply]
  by_cases hac : a = c
  · subst hac
    simp only [ite_true, true_and, Matrix.single_apply, mul_ite, mul_one, mul_zero,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  · simp [hac]

theorem isDensityMatrix_single [Fintype ι] [DecidableEq ι] (m : ι) :
    IsDensityMatrix (Matrix.single m m (1 : ℂ)) := by
  have h : Matrix.single m m (1 : ℂ) = pureState (WithLp.toLp 2 (Pi.single m (1 : ℂ))) := by
    ext i j
    simp only [pureState_apply, Matrix.single_apply, Pi.single_apply]
    by_cases hi : i = m <;> by_cases hj : j = m
    · subst hi hj; simp
    · subst hi; simp [hj, Ne.symm hj]
    · subst hj; simp [hi, Ne.symm hi]
    · simp [hi, hj, Ne.symm hi]
  rw [h]
  refine isDensityMatrix_pureState ?_
  have hsq : ‖(WithLp.toLp 2 (Pi.single m (1 : ℂ)) : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single m (1 : ℂ)) : EuclideanSpace ℂ ι)]

theorem vonNeumannEntropy_single [Fintype ι] [DecidableEq ι] (m : ι) :
    Cslib.Quantum.vonNeumannEntropy (Matrix.single m m (1 : ℂ)) = 0 := by
  have h : Matrix.single m m (1 : ℂ) = pureState (WithLp.toLp 2 (Pi.single m (1 : ℂ))) := by
    ext i j
    simp only [pureState_apply, Matrix.single_apply, Pi.single_apply]
    by_cases hi : i = m <;> by_cases hj : j = m
    · subst hi hj; simp
    · subst hi; simp [hj, Ne.symm hj]
    · subst hj; simp [hi, Ne.symm hi]
    · simp [hi, hj, Ne.symm hi]
  rw [h]
  refine vonNeumannEntropy_pureState ?_
  have hsq : ‖(WithLp.toLp 2 (Pi.single m (1 : ℂ)) : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single m (1 : ℂ)) : EuclideanSpace ℂ ι)]

theorem isDensityMatrix_classicalCorrState [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix (classicalCorrState ι) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact isDensityMatrix_blockDiagState (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by simp [hc]) isDensityMatrix_single

theorem partialTraceRight_classicalCorrState [Fintype ι] [DecidableEq ι] :
    Cslib.Quantum.partialTraceRight (classicalCorrState ι) =
      (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  rw [classicalCorrState, partialTraceRight_blockDiagState _ fun m =>
    (isDensityMatrix_single m).trace_eq_one]
  ext i j
  by_cases h : i = j <;> simp [h]

theorem partialTraceLeft_classicalCorrState [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Cslib.Quantum.partialTraceLeft (classicalCorrState ι) =
      (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  rw [classicalCorrState, partialTraceLeft_blockDiagState]
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst h
    rw [Finset.sum_eq_single i]
    · simp [Complex.real_smul]
    · intro k _ hk; simp [hk]
    · simp
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hki : k = i
      · subst hki; simp [h]
      · simp [hki]

theorem vonNeumannEntropy_classicalCorrState [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Cslib.Quantum.vonNeumannEntropy (classicalCorrState ι) = Real.logb 2 (Fintype.card ι) := by
  rw [classicalCorrState,
    vonNeumannEntropy_blockDiagState _ isDensityMatrix_single]
  simp_rw [vonNeumannEntropy_single, mul_zero, Finset.sum_const_zero, add_zero]
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv,
    Real.logb]
  field_simp [hc.ne']

theorem mutualInfo_classicalCorrState [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    mutualInfo (classicalCorrState ι) = Real.logb 2 (Fintype.card ι) := by
  rw [mutualInfo, partialTraceRight_classicalCorrState, partialTraceLeft_classicalCorrState,
    vonNeumannEntropy_maximallyMixed, vonNeumannEntropy_classicalCorrState]
  ring

/-- Maximally entangled density matrix `Φ^{RX} = |Φ⟩⟨Φ|` on `ι × ι`. -/
@[expose] def maxEntangledState (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι × ι) (ι × ι) ℂ :=
  pureState (maxEntangled ι)

theorem maxEntangledState_apply [Fintype ι] [DecidableEq ι] (a b c d : ι) :
    maxEntangledState ι (a, b) (c, d) =
      if a = b ∧ c = d then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  rw [maxEntangledState, pureState_apply, maxEntangled_apply, maxEntangled_apply]
  by_cases h1 : a = b <;> by_cases h2 : c = d
  · simp only [h1, h2, and_self, ite_true, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem isDensityMatrix_maxEntangledState [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix (maxEntangledState ι) :=
  isDensityMatrix_pureState (norm_maxEntangled (ι := ι))

theorem partialTraceRight_maxEntangledState [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Cslib.Quantum.partialTraceRight (maxEntangledState ι) =
      (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  ext i j
  rw [Cslib.Quantum.partialTraceRight_apply, maxEntangledState]
  simp only [pureState_apply, maxEntangled_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, mul_one]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, Complex.star_def]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
    · intro k _ hk; simp [hk.symm]
    · simp
  · simp only [hij, ite_false, mul_zero]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]

theorem partialTraceLeft_maxEntangledState [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Cslib.Quantum.partialTraceLeft (maxEntangledState ι) =
      (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  ext i j
  rw [Cslib.Quantum.partialTraceLeft_apply, maxEntangledState]
  simp only [pureState_apply, maxEntangled_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, mul_one]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, Complex.star_def]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
    · intro k _ hk; simp [hk]
    · simp
  · simp only [hij, ite_false, mul_zero]
    exact Finset.sum_eq_zero fun k _ => by
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

theorem vonNeumannEntropy_maxEntangledState [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Cslib.Quantum.vonNeumannEntropy (maxEntangledState ι) = 0 :=
  vonNeumannEntropy_pureState (norm_maxEntangled (ι := ι))

theorem mutualInfo_maxEntangledState [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    mutualInfo (maxEntangledState ι) = 2 * Real.logb 2 (Fintype.card ι) := by
  rw [mutualInfo, partialTraceRight_maxEntangledState, partialTraceLeft_maxEntangledState,
    vonNeumannEntropy_maximallyMixed, vonNeumannEntropy_maxEntangledState]
  ring

theorem coherentInfo_maxEntangledState [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    coherentInfo (maxEntangledState ι) = Real.logb 2 (Fintype.card ι) := by
  rw [coherentInfo_eq_sub, partialTraceLeft_maxEntangledState, vonNeumannEntropy_maximallyMixed,
    vonNeumannEntropy_maxEntangledState, sub_zero]

end CanonicalStates

end Papers.arxiv_2202_02184
