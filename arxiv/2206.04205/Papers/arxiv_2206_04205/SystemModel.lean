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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# IRS-Aided Cell-Free MEC System Model and Min-Max Latency Formulation

This module formalizes Section II of *Min-Max Latency Optimization for IRS-aided Cell-Free
Mobile Edge Computing Systems* (`arXiv:2206.04205v1`), establishing:
1. The multi-BS, multi-IRS, multi-WD block-fading communication model, diagonal and
   block-diagonal phase-shift reflection matrices, stacked effective channels, and the
   multi-BS signal detection stacking identity.
2. Received SINR and Shannon achievable offloading rate.
3. Local, edge, and overall partial-offloading computation latency functions.
4. The min-max latency optimization problem `P0` and its epigraph reformulation `P1`, together
   with their exact feasibility and infimum equivalence.

## Main declarations
- `IsValidPhaseShifts`, `irsDiagMatrix`, `irsBlockMatrix`: IRS phase shifts and unit-modulus
  diagonal reflection matrices.
- `effectiveChannel`, `stackedEffectiveChannel`, `stackedEffectiveChannel_eq_mulVec`: per-BS
  and stacked effective channels and block-matrix representation.
- `detectedSignal_eq_stacked`: equivalence between distributed BS signal combining and the
  centralized stacked inner product.
- `sinr`, `achievableRate`: received SINR and achievable offloading rate.
- `localLatency`, `edgeLatency`, `overallLatency`: partial computation offloading latencies.
- `IsFeasibleP0`, `IsFeasibleP1`, `isFeasibleP1_iff`, `p0_inf_eq_p1_inf`: optimization
  formulations and epigraph equivalence.

## Source correspondence
- `main.tex` Section II-A (`Eq02`, `Eq01`, lines 163–194): communication model and SINR/rate.
- `main.tex` Section II-B (`Eq6`, lines 196–210): local and edge computing latency models.
- `main.tex` Section II-C (`OptA`, `OptB`, lines 212–231): min-max problems `P0` and `P1`.

## Formalization Notes
- `main.tex` uses `B` both for the number of base stations (`\mathcal{B} = \{1,\dots,B\}`) and
  for system bandwidth in `Eq01`; we denote the number of base stations by `B : ℕ` and the
  bandwidth in Hz by `B_bw : ℝ`.
-/

public section

namespace Papers.arxiv_2206_04205

open scoped InnerProductSpace Matrix ComplexConjugate

section CommunicationModel

/-- Phase-shift feasibility constraint `0 ≤ θ i n < 2 * π` for every IRS `i` and reflecting
element `n` (`OptA1`). -/
def IsValidPhaseShifts {I N : ℕ} (θ : Fin I → Fin N → ℝ) : Prop :=
  ∀ i n, 0 ≤ θ i n ∧ θ i n < 2 * Real.pi

theorem isValidPhaseShifts_def {I N : ℕ} (θ : Fin I → Fin N → ℝ) :
    IsValidPhaseShifts θ ↔ ∀ i n, 0 ≤ θ i n ∧ θ i n < 2 * Real.pi := by
  unfold IsValidPhaseShifts
  rfl

/-- Diagonal reflection matrix `Θ_i = diag(exp(j θ_{i,1}), ..., exp(j θ_{i,N}))` of the `i`-th
IRS with unit reflection amplitudes (`β_{i,n} = 1`). -/
noncomputable def irsDiagMatrix {I N : ℕ} (θ : Fin I → Fin N → ℝ) (i : Fin I) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n => Complex.exp (Complex.I * (θ i n : ℂ))

theorem irsDiagMatrix_def {I N : ℕ} (θ : Fin I → Fin N → ℝ) (i : Fin I) :
    irsDiagMatrix θ i = Matrix.diagonal fun n => Complex.exp (Complex.I * (θ i n : ℂ)) := by
  unfold irsDiagMatrix
  rfl

@[simp]
theorem irsDiagMatrix_apply_same {I N : ℕ} (θ : Fin I → Fin N → ℝ) (i : Fin I) (n : Fin N) :
    irsDiagMatrix θ i n n = Complex.exp (Complex.I * (θ i n : ℂ)) := by
  simp [irsDiagMatrix_def]

@[simp]
theorem irsDiagMatrix_apply_ne {I N : ℕ} (θ : Fin I → Fin N → ℝ) (i : Fin I)
    {n m : Fin N} (h : n ≠ m) :
    irsDiagMatrix θ i n m = 0 := by
  simp [irsDiagMatrix_def, h]

/-- Block-diagonal IRS reflection matrix `Θ = diag(Θ_1, ..., Θ_I)` indexed by `Fin I × Fin N`. -/
noncomputable def irsBlockMatrix {I N : ℕ} (θ : Fin I → Fin N → ℝ) :
    Matrix (Fin I × Fin N) (Fin I × Fin N) ℂ :=
  Matrix.diagonal fun p => Complex.exp (Complex.I * (θ p.1 p.2 : ℂ))

theorem irsBlockMatrix_def {I N : ℕ} (θ : Fin I → Fin N → ℝ) :
    irsBlockMatrix θ = Matrix.diagonal fun p => Complex.exp (Complex.I * (θ p.1 p.2 : ℂ)) := by
  unfold irsBlockMatrix
  rfl

@[simp]
theorem irsBlockMatrix_apply_same {I N : ℕ} (θ : Fin I → Fin N → ℝ) (p : Fin I × Fin N) :
    irsBlockMatrix θ p p = Complex.exp (Complex.I * (θ p.1 p.2 : ℂ)) := by
  simp [irsBlockMatrix_def]

@[simp]
theorem irsBlockMatrix_apply_ne {I N : ℕ} (θ : Fin I → Fin N → ℝ)
    {p q : Fin I × Fin N} (h : p ≠ q) :
    irsBlockMatrix θ p q = 0 := by
  simp [irsBlockMatrix_def, h]

/-- Unit-modulus property of diagonal entries of `irsBlockMatrix`. -/
theorem norm_irsBlockMatrix_diag {I N : ℕ} (θ : Fin I → Fin N → ℝ) (p : Fin I × Fin N) :
    ‖irsBlockMatrix θ p p‖ = 1 := by
  rw [irsBlockMatrix_apply_same]
  exact Complex.norm_exp_I_mul_ofReal (θ p.1 p.2)

/-- Wrap any real angle `φ` into `[0, 2π)` via `φ - 2π ⌊φ / (2π)⌋`. -/
noncomputable def wrapPhaseTwoPi (φ : ℝ) : ℝ :=
  φ - 2 * Real.pi * ↑⌊φ / (2 * Real.pi)⌋

theorem wrapPhaseTwoPi_def (φ : ℝ) :
    wrapPhaseTwoPi φ = φ - 2 * Real.pi * ↑⌊φ / (2 * Real.pi)⌋ := by
  unfold wrapPhaseTwoPi
  rfl

theorem wrapPhaseTwoPi_nonneg (φ : ℝ) : 0 ≤ wrapPhaseTwoPi φ := by
  rw [wrapPhaseTwoPi_def]
  have hle : (⌊φ / (2 * Real.pi)⌋ : ℝ) ≤ φ / (2 * Real.pi) :=
    Int.floor_le (φ / (2 * Real.pi))
  have hmul : (⌊φ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ φ :=
    (le_div_iff₀ Real.two_pi_pos).mp hle
  linarith

theorem wrapPhaseTwoPi_lt_two_pi (φ : ℝ) : wrapPhaseTwoPi φ < 2 * Real.pi := by
  rw [wrapPhaseTwoPi_def]
  have hlt : φ / (2 * Real.pi) < (⌊φ / (2 * Real.pi)⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one (φ / (2 * Real.pi))
  have hmul : φ < ((⌊φ / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).mp hlt
  linarith

theorem exp_I_mul_wrapPhaseTwoPi (φ : ℝ) :
    Complex.exp (Complex.I * (wrapPhaseTwoPi φ : ℂ)) = Complex.exp (Complex.I * (φ : ℂ)) := by
  rw [wrapPhaseTwoPi_def]
  set k : ℤ := ⌊φ / (2 * Real.pi)⌋
  have h_eq : Complex.I * ((φ - 2 * Real.pi * ↑k : ℝ) : ℂ) =
      Complex.I * (φ : ℂ) + ((-k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h_eq]
  exact (Complex.exp_periodic.int_mul (-k)) (Complex.I * (φ : ℂ))

/-- Stacked direct channel vector `h_{d,k} ∈ ℂ^{B × M}` from WD `k` to all `B` base stations. -/
def stackedDirectChannel {K B M : ℕ} (h_d : Fin K → Fin B → Fin M → ℂ) (k : Fin K) :
    Fin B × Fin M → ℂ :=
  fun bm => h_d k bm.1 bm.2

@[simp]
theorem stackedDirectChannel_apply {K B M : ℕ} (h_d : Fin K → Fin B → Fin M → ℂ)
    (k : Fin K) (b : Fin B) (m : Fin M) :
    stackedDirectChannel h_d k (b, m) = h_d k b m := by
  unfold stackedDirectChannel
  rfl

/-- Stacked WD-to-IRS channel vector `h_{r,k} ∈ ℂ^{I × N}` from WD `k` to all `I` IRSs. -/
def stackedReflectChannel {K I N : ℕ} (h_r : Fin K → Fin I → Fin N → ℂ) (k : Fin K) :
    Fin I × Fin N → ℂ :=
  fun in_ => h_r k in_.1 in_.2

@[simp]
theorem stackedReflectChannel_apply {K I N : ℕ} (h_r : Fin K → Fin I → Fin N → ℂ)
    (k : Fin K) (i : Fin I) (n : Fin N) :
    stackedReflectChannel h_r k (i, n) = h_r k i n := by
  unfold stackedReflectChannel
  rfl

/-- Stacked IRS-to-BS channel matrix `G ∈ ℂ^{(B × M) × (I × N)}` formed from blocks `G_{b,i}`. -/
def stackedChannelMatrix {B I M N : ℕ}
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin B × Fin M) (Fin I × Fin N) ℂ :=
  Matrix.of fun bm in_ => G_bs bm.1 in_.1 bm.2 in_.2

@[simp]
theorem stackedChannelMatrix_apply {B I M N : ℕ}
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ) (b : Fin B) (m : Fin M)
    (i : Fin I) (n : Fin N) :
    stackedChannelMatrix G_bs (b, m) (i, n) = G_bs b i m n := by
  unfold stackedChannelMatrix
  rfl

/-- Combined effective channel `h_{b,k} = h_{d,b,k} + ∑_i G_{b,i} Θ_i h_{r,i,k}` from WD `k`
to BS `b`. -/
noncomputable def effectiveChannel {K B I M N : ℕ}
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ) (b : Fin B) (k : Fin K) : Fin M → ℂ :=
  h_d k b + ∑ i : Fin I, (G_bs b i * irsDiagMatrix θ i).mulVec (h_r k i)

theorem effectiveChannel_def {K B I M N : ℕ}
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ) (b : Fin B) (k : Fin K) :
    effectiveChannel h_d G_bs h_r θ b k =
      h_d k b + ∑ i : Fin I, (G_bs b i * irsDiagMatrix θ i).mulVec (h_r k i) := by
  unfold effectiveChannel
  rfl

/-- Stacked effective channel `h_k ∈ ℂ^{B × M}` across all `B` base stations. -/
noncomputable def stackedEffectiveChannel {K B I M N : ℕ}
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ) (k : Fin K) : Fin B × Fin M → ℂ :=
  fun bm => effectiveChannel h_d G_bs h_r θ bm.1 k bm.2

@[simp]
theorem stackedEffectiveChannel_apply {K B I M N : ℕ}
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ) (k : Fin K) (b : Fin B) (m : Fin M) :
    stackedEffectiveChannel h_d G_bs h_r θ k (b, m) = effectiveChannel h_d G_bs h_r θ b k m := by
  unfold stackedEffectiveChannel
  rfl

/-- Block-matrix identity `h_k = h_{d,k} + G Θ h_{r,k}` (`main.tex` line 184). -/
theorem stackedEffectiveChannel_eq_mulVec {K B I M N : ℕ}
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ) (k : Fin K) :
    stackedEffectiveChannel h_d G_bs h_r θ k =
      stackedDirectChannel h_d k +
        (stackedChannelMatrix G_bs * irsBlockMatrix θ).mulVec (stackedReflectChannel h_r k) := by
  ext ⟨b, m⟩
  simp only [stackedEffectiveChannel_apply, effectiveChannel_def, Pi.add_apply,
    Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, stackedDirectChannel_apply,
    irsDiagMatrix_def, irsBlockMatrix_def, Matrix.diagonal_apply]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single n, Finset.sum_eq_single (i, n)]
  · simp [mul_assoc]
  · intro q _ hq
    simp [hq]
  · intro hn
    exact absurd (Finset.mem_univ _) hn
  · intro n' _ hn'
    simp [hn']
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- Stacked multi-user detection (MUD) vector `w_k ∈ ℂ^{B × M}` obtained by stacking per-BS
MUD vectors `w_{b,k} ∈ ℂ^M` (`main.tex` line 184). -/
noncomputable def stackedMudVec {K B M : ℕ}
    (w_bs : Fin K → Fin B → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    EuclideanSpace ℂ (Fin B × Fin M) :=
  WithLp.toLp 2 fun bm => w_bs k bm.1 bm.2

@[simp]
theorem stackedMudVec_apply {K B M : ℕ}
    (w_bs : Fin K → Fin B → EuclideanSpace ℂ (Fin M)) (k : Fin K) (b : Fin B) (m : Fin M) :
    (stackedMudVec w_bs k).ofLp (b, m) = w_bs k b m := by
  unfold stackedMudVec
  rfl

/-- Squared Euclidean norm of the stacked MUD vector decomposes across base stations. -/
theorem norm_sq_stackedMudVec {K B M : ℕ}
    (w_bs : Fin K → Fin B → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    ‖stackedMudVec w_bs k‖ ^ 2 = ∑ b : Fin B, ‖w_bs k b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [stackedMudVec_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [EuclideanSpace.norm_sq_eq]

/-- Unit-norm detection vector constraint `‖w_k‖^2 ≤ 1` for every WD `k` (`OptA5`). -/
def IsValidMudMatrix {K B M : ℕ} (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) : Prop :=
  ∀ k, ‖w k‖ ^ 2 ≤ 1

theorem isValidMudMatrix_def {K B M : ℕ} (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) :
    IsValidMudMatrix w ↔ ∀ k, ‖w k‖ ^ 2 ≤ 1 := by
  unfold IsValidMudMatrix
  rfl

/-- Distributed per-BS detected signal `∑_b w_{b,k}^H [√P_t ∑_j h_{b,j} s_j + n_b]`. -/
noncomputable def detectedSignalBs {K B I M N : ℕ} (P_t : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w_bs : Fin K → Fin B → EuclideanSpace ℂ (Fin M))
    (s : Fin K → ℂ) (n_bs : Fin B → Fin M → ℂ) (k : Fin K) : ℂ :=
  ∑ b : Fin B, ⟪w_bs k b, WithLp.toLp 2 (fun m =>
    (Real.sqrt P_t : ℂ) * ∑ j : Fin K, effectiveChannel h_d G_bs h_r θ b j m * s j +
      n_bs b m)⟫_ℂ

/-- Centralized stacked detected signal `w_k^H [√P_t ∑_j h_j s_j + n]`. -/
noncomputable def detectedSignalStacked {K B I M N : ℕ} (P_t : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (s : Fin K → ℂ) (n_vec : Fin B × Fin M → ℂ) (k : Fin K) : ℂ :=
  ⟪w k, WithLp.toLp 2 (fun bm =>
    (Real.sqrt P_t : ℂ) * ∑ j : Fin K, stackedEffectiveChannel h_d G_bs h_r θ j bm * s j +
      n_vec bm)⟫_ℂ

/-- Equivalence between distributed BS signal combining and centralized stacked combining
(`main.tex` Eq. (3), lines 178–181). -/
theorem detectedSignal_eq_stacked {K B I M N : ℕ} (P_t : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w_bs : Fin K → Fin B → EuclideanSpace ℂ (Fin M))
    (s : Fin K → ℂ) (n_bs : Fin B → Fin M → ℂ) (k : Fin K) :
    detectedSignalBs P_t h_d G_bs h_r θ w_bs s n_bs k =
      detectedSignalStacked P_t h_d G_bs h_r θ (stackedMudVec w_bs) s
        (fun bm => n_bs bm.1 bm.2) k := by
  unfold detectedSignalBs detectedSignalStacked
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    stackedMudVec_apply, stackedEffectiveChannel_apply, Fintype.sum_prod_type]

/-- Received signal power `P_t |w_k^H (h_{d,j} + G Θ h_{r,j})|^2` from WD `j` at detector `w_k`. -/
noncomputable def receivedSignalPower {K B I M N : ℕ} (P_t : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) : ℝ :=
  P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2

theorem receivedSignalPower_def {K B I M N : ℕ} (P_t : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) :
    receivedSignalPower P_t h_d G_bs h_r θ w k j =
      P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2 := by
  unfold receivedSignalPower
  rfl

theorem receivedSignalPower_nonneg {K B I M N : ℕ} {P_t : ℝ} (hP : 0 ≤ P_t)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) :
    0 ≤ receivedSignalPower P_t h_d G_bs h_r θ w k j :=
  mul_nonneg hP (sq_nonneg _)

/-- Multi-user interference plus noise power `P_t ∑_{j ≠ k} |w_k^H h_j|^2 + σ^2`. -/
noncomputable def interferenceNoisePower {K B I M N : ℕ} (P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, receivedSignalPower P_t h_d G_bs h_r θ w k j) + σ_sq

theorem interferenceNoisePower_def {K B I M N : ℕ} (P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) :
    interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k =
      (∑ j ∈ Finset.univ.erase k, receivedSignalPower P_t h_d G_bs h_r θ w k j) + σ_sq := by
  unfold interferenceNoisePower
  rfl

theorem interferenceNoisePower_pos {K B I M N : ℕ} {P_t σ_sq : ℝ}
    (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) :
    0 < interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k := by
  rw [interferenceNoisePower_def]
  have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase k, receivedSignalPower P_t h_d G_bs h_r θ w k j :=
    Finset.sum_nonneg fun j _ => receivedSignalPower_nonneg hP h_d G_bs h_r θ w k j
  linarith

/-- Received SINR `γ_k(w_k, θ)` for WD `k` (`Eq02`). -/
noncomputable def sinr {K B I M N : ℕ} (P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) : ℝ :=
  receivedSignalPower P_t h_d G_bs h_r θ w k k /
    interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k

theorem sinr_def {K B I M N : ℕ} (P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) :
    sinr P_t σ_sq h_d G_bs h_r θ w k =
      receivedSignalPower P_t h_d G_bs h_r θ w k k /
        interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k := by
  unfold sinr
  rfl

theorem sinr_nonneg {K B I M N : ℕ} {P_t σ_sq : ℝ}
    (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) :
    0 ≤ sinr P_t σ_sq h_d G_bs h_r θ w k :=
  div_nonneg (receivedSignalPower_nonneg hP h_d G_bs h_r θ w k k)
    (interferenceNoisePower_pos hP hσ h_d G_bs h_r θ w k).le

/-- Achievable uplink offloading rate `R_k(w_k, θ) = B_bw * log_2(1 + γ_k(w_k, θ))` (`Eq01`). -/
noncomputable def achievableRate {K B I M N : ℕ} (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) : ℝ :=
  B_bw * Real.logb 2 (1 + sinr P_t σ_sq h_d G_bs h_r θ w k)

theorem achievableRate_def {K B I M N : ℕ} (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) :
    achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k =
      B_bw * Real.logb 2 (1 + sinr P_t σ_sq h_d G_bs h_r θ w k) := by
  unfold achievableRate
  rfl

theorem achievableRate_nonneg {K B I M N : ℕ} {B_bw P_t σ_sq : ℝ}
    (hB : 0 ≤ B_bw) (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) :
    0 ≤ achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k := by
  rw [achievableRate_def]
  refine mul_nonneg hB (Real.logb_nonneg (by norm_num) ?_)
  linarith [sinr_nonneg hP hσ h_d G_bs h_r θ w k]

/-- Shannon rate `B_bw * log_2(1 + γ)` is monotone in SINR `γ ≥ 0` for `B_bw > 0`. -/
theorem shannonRate_mono {B_bw γ₁ γ₂ : ℝ} (hB : 0 < B_bw) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    B_bw * Real.logb 2 (1 + γ₁) ≤ B_bw * Real.logb 2 (1 + γ₂) := by
  refine mul_le_mul_of_nonneg_left ?_ hB.le
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

end CommunicationModel

section ComputingModel

/-- Local computation latency `D_k^l(ℓ_k) = (L_k - ℓ_k) * c_k / f_k^l` (`main.tex` line 199). -/
noncomputable def localLatency (L_k : ℕ) (c_k f_l ℓ : ℝ) : ℝ :=
  ((L_k : ℝ) - ℓ) * c_k / f_l

theorem localLatency_def (L_k : ℕ) (c_k f_l ℓ : ℝ) :
    localLatency L_k c_k f_l ℓ = ((L_k : ℝ) - ℓ) * c_k / f_l := by
  unfold localLatency
  rfl

theorem localLatency_nonneg {L_k : ℕ} {c_k f_l ℓ : ℝ}
    (hc : 0 ≤ c_k) (hf : 0 < f_l) (hℓ : ℓ ≤ L_k) :
    0 ≤ localLatency L_k c_k f_l ℓ :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr hℓ) hc) hf.le

theorem localLatency_anti {L_k : ℕ} {c_k f_l ℓ₁ ℓ₂ : ℝ}
    (hc : 0 ≤ c_k) (hf : 0 < f_l) (hℓ : ℓ₁ ≤ ℓ₂) :
    localLatency L_k c_k f_l ℓ₂ ≤ localLatency L_k c_k f_l ℓ₁ := by
  rw [localLatency_def, localLatency_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hc) hf.le

/-- Edge offloading plus processing latency `D_k^e(ℓ_k, f_k^e) = ℓ_k / R_k + ℓ_k * c_k / f_k^e`
(`main.tex` line 200). -/
noncomputable def edgeLatency (R_k c_k f_e ℓ : ℝ) : ℝ :=
  ℓ / R_k + ℓ * c_k / f_e

theorem edgeLatency_def (R_k c_k f_e ℓ : ℝ) :
    edgeLatency R_k c_k f_e ℓ = ℓ / R_k + ℓ * c_k / f_e := by
  unfold edgeLatency
  rfl

theorem edgeLatency_nonneg {R_k c_k f_e ℓ : ℝ}
    (hR : 0 ≤ R_k) (hc : 0 ≤ c_k) (hf : 0 ≤ f_e) (hℓ : 0 ≤ ℓ) :
    0 ≤ edgeLatency R_k c_k f_e ℓ :=
  add_nonneg (div_nonneg hℓ hR) (div_nonneg (mul_nonneg hℓ hc) hf)

theorem edgeLatency_mono {R_k c_k f_e ℓ₁ ℓ₂ : ℝ}
    (hR : 0 ≤ R_k) (hc : 0 ≤ c_k) (hf : 0 ≤ f_e) (hℓ : ℓ₁ ≤ ℓ₂) :
    edgeLatency R_k c_k f_e ℓ₁ ≤ edgeLatency R_k c_k f_e ℓ₂ := by
  rw [edgeLatency_def, edgeLatency_def]
  exact add_le_add (div_le_div_of_nonneg_right hℓ hR)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hℓ hc) hf)

/-- Overall partial-offloading latency `D_k = max(D_k^l, D_k^e)` (`Eq6`). -/
noncomputable def overallLatency (R_k : ℝ) (L_k : ℕ) (c_k f_l f_e ℓ : ℝ) : ℝ :=
  max (localLatency L_k c_k f_l ℓ) (edgeLatency R_k c_k f_e ℓ)

theorem overallLatency_def (R_k : ℝ) (L_k : ℕ) (c_k f_l f_e ℓ : ℝ) :
    overallLatency R_k L_k c_k f_l f_e ℓ =
      max (localLatency L_k c_k f_l ℓ) (edgeLatency R_k c_k f_e ℓ) := by
  unfold overallLatency
  rfl

theorem overallLatency_nonneg {R_k : ℝ} {L_k : ℕ} {c_k f_l f_e ℓ : ℝ}
    (hc : 0 ≤ c_k) (hf : 0 < f_l) (hℓ : ℓ ≤ L_k) :
    0 ≤ overallLatency R_k L_k c_k f_l f_e ℓ :=
  le_max_of_le_left (localLatency_nonneg hc hf hℓ)

end ComputingModel

section ProblemFormulation

/-- Joint constraint set of problem `P0` (`OptA1`–`OptA5`), including domain positivity guards
preventing division by zero when a user offloads a positive amount of data (`0 < ℓ k`). -/
def IsFeasibleP0 {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (f_total_e : ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) : Prop :=
  IsValidPhaseShifts θ ∧
    (∀ k, ℓ k ≤ L k) ∧
    (∑ k : Fin K, f_e k ≤ f_total_e) ∧
    (∀ k, 0 ≤ f_e k) ∧
    IsValidMudMatrix w ∧
    (∀ k, 0 < ℓ k → 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧ 0 < f_e k)

theorem isFeasibleP0_def {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (f_total_e : ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) :
    IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ f_e w θ ↔
      IsValidPhaseShifts θ ∧
        (∀ k, ℓ k ≤ L k) ∧
        (∑ k : Fin K, f_e k ≤ f_total_e) ∧
        (∀ k, 0 ≤ f_e k) ∧
        IsValidMudMatrix w ∧
        (∀ k, 0 < ℓ k → 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧ 0 < f_e k) := by
  unfold IsFeasibleP0
  rfl

/-- Maximum WD latency `max_{k ∈ K} D_k(w_k, θ, ℓ_k, f_k^e)` (`OptA` objective). -/
noncomputable def maxOverallLatency {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun k =>
    overallLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
      (L k) (c k) (f_l k) (f_e k) (ℓ k)

theorem maxOverallLatency_def {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) :
    maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ f_e w θ =
      Finset.sup' Finset.univ Finset.univ_nonempty fun k =>
        overallLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
          (L k) (c k) (f_l k) (f_e k) (ℓ k) := by
  unfold maxOverallLatency
  rfl

/-- Maximum local computation latency `max_{k ∈ K} D_k^l(ℓ_k)`. -/
noncomputable def maxLocalLatency {K : ℕ} [Nonempty (Fin K)]
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (ℓ : Fin K → ℕ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun k =>
    localLatency (L k) (c k) (f_l k) (ℓ k)

theorem maxLocalLatency_def {K : ℕ} [Nonempty (Fin K)]
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (ℓ : Fin K → ℕ) :
    maxLocalLatency L c f_l ℓ =
      Finset.sup' Finset.univ Finset.univ_nonempty fun k =>
        localLatency (L k) (c k) (f_l k) (ℓ k) := by
  unfold maxLocalLatency
  rfl

/-- `maxOverallLatency` equals `max (maxLocalLatency) (max_{k} edgeLatency)`. -/
theorem maxOverallLatency_eq_max_local_edge {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) :
    maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ f_e w θ =
      max (maxLocalLatency L c f_l ℓ)
        (Finset.sup' Finset.univ Finset.univ_nonempty fun k =>
          edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
            (c k) (f_e k) (ℓ k)) := by
  rw [maxOverallLatency_def, maxLocalLatency_def]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro k _
    rw [overallLatency_def]
    exact max_le_max
      (Finset.le_sup' (f := fun j => localLatency (L j) (c j) (f_l j) (ℓ j)) (Finset.mem_univ k))
      (Finset.le_sup' (f := fun j => edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w j)
        (c j) (f_e j) (ℓ j)) (Finset.mem_univ k))
  · refine max_le ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro k _
      exact le_trans (le_max_left _ _) (Finset.le_sup' (f := fun j =>
        overallLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w j)
          (L j) (c j) (f_l j) (f_e j) (ℓ j)) (Finset.mem_univ k))
    · rw [Finset.sup'_le_iff]
      intro k _
      exact le_trans (le_max_right _ _) (Finset.le_sup' (f := fun j =>
        overallLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w j)
          (L j) (c j) (f_l j) (f_e j) (ℓ j)) (Finset.mem_univ k))

theorem maxOverallLatency_nonneg {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) {c f_l : Fin K → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hfl : ∀ k, 0 < f_l k)
    {ℓ : Fin K → ℕ} (hℓ : ∀ k, ℓ k ≤ L k)
    (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) :
    0 ≤ maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ f_e w θ := by
  obtain ⟨k₀⟩ := ‹Nonempty (Fin K)›
  rw [maxOverallLatency_def]
  exact le_trans (overallLatency_nonneg (hc k₀) (hfl k₀) (Nat.cast_le.mpr (hℓ k₀)))
    (Finset.le_sup' (f := fun k =>
      overallLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
        (L k) (c k) (f_l k) (f_e k) (ℓ k)) (Finset.mem_univ k₀))

/-- Epigraph constraint set of problem `P1` (`OptB1`–`OptB2`). -/
def IsFeasibleP1 {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) (t : ℝ) : Prop :=
  IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ f_e w θ ∧
    ∀ k, overallLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
      (L k) (c k) (f_l k) (f_e k) (ℓ k) ≤ t

theorem isFeasibleP1_def {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) (t : ℝ) :
    IsFeasibleP1 B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ f_e w θ t ↔
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ f_e w θ ∧
        ∀ k, overallLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
          (L k) (c k) (f_l k) (f_e k) (ℓ k) ≤ t := by
  unfold IsFeasibleP1
  rfl

/-- Equivalence between `P1` epigraph feasibility and `P0` feasibility with `max_k D_k ≤ t`. -/
theorem isFeasibleP1_iff {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) (t : ℝ) :
    IsFeasibleP1 B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ f_e w θ t ↔
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ f_e w θ ∧
        maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ f_e w θ ≤ t := by
  unfold IsFeasibleP1 maxOverallLatency
  simp only [Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

/-- Exact epigraph infimum equivalence between `P0` and `P1` (`main.tex` lines 224–231). -/
theorem p0_inf_eq_p1_inf {K I B M N : ℕ} [Nonempty (Fin K)]
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) {c f_l : Fin K → ℝ} (f_total_e : ℝ)
    (hc : ∀ k, 0 ≤ c k) (hfl : ∀ k, 0 < f_l k)
    (h_feas : ∃ (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
      (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) (θ : Fin I → Fin N → ℝ),
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ f_e w θ) :
    sInf {v : ℝ | ∃ (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
      (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) (θ : Fin I → Fin N → ℝ),
      IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ f_e w θ ∧
      v = maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ f_e w θ} =
    sInf {t : ℝ | ∃ (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
      (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) (θ : Fin I → Fin N → ℝ),
      IsFeasibleP1 B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ f_e w θ t} := by
  let S₀ := {v : ℝ | ∃ (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) (θ : Fin I → Fin N → ℝ),
    IsFeasibleP0 B_bw P_t σ_sq h_d G_bs h_r L f_total_e ℓ f_e w θ ∧
    v = maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ f_e w θ}
  let S₁ := {t : ℝ | ∃ (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) (θ : Fin I → Fin N → ℝ),
    IsFeasibleP1 B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ f_e w θ t}
  have h_bdd : BddBelow S₀ := by
    refine ⟨0, ?_⟩
    rintro v ⟨ℓ, f_e, w, θ, h0, rfl⟩
    exact maxOverallLatency_nonneg B_bw P_t σ_sq h_d G_bs h_r L hc hfl
      ((isFeasibleP0_def ..).mp h0).2.1 f_e w θ
  have hS₀_ne : S₀.Nonempty := by
    rcases h_feas with ⟨ℓ, f_e, w, θ, h⟩
    exact ⟨_, ℓ, f_e, w, θ, h, rfl⟩
  have hS₁_ne : S₁.Nonempty := by
    rcases h_feas with ⟨ℓ, f_e, w, θ, h⟩
    refine ⟨maxOverallLatency B_bw P_t σ_sq h_d G_bs h_r L c f_l ℓ f_e w θ, ℓ, f_e, w, θ, ?_⟩
    exact (isFeasibleP1_iff ..).mpr ⟨h, le_rfl⟩
  have hS₁_bdd : BddBelow S₁ := by
    refine ⟨0, ?_⟩
    rintro t ⟨ℓ, f_e, w, θ, ht⟩
    rcases (isFeasibleP1_iff ..).mp ht with ⟨hf, hle⟩
    exact le_trans (maxOverallLatency_nonneg B_bw P_t σ_sq h_d G_bs h_r L hc hfl
      ((isFeasibleP0_def ..).mp hf).2.1 f_e w θ) hle
  refine le_antisymm ?_ ?_
  · refine le_csInf hS₁_ne ?_
    rintro t ⟨ℓ, f_e, w, θ, ht⟩
    rcases (isFeasibleP1_iff ..).mp ht with ⟨hf, hle⟩
    exact le_trans (csInf_le h_bdd ⟨ℓ, f_e, w, θ, hf, rfl⟩) hle
  · refine le_csInf hS₀_ne ?_
    rintro v ⟨ℓ, f_e, w, θ, hf, rfl⟩
    refine csInf_le hS₁_bdd ⟨ℓ, f_e, w, θ, ?_⟩
    exact (isFeasibleP1_iff ..).mpr ⟨hf, le_rfl⟩

end ProblemFormulation

end Papers.arxiv_2206_04205
