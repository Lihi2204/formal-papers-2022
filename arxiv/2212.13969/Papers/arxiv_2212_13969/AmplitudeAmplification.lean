module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Fourier
public import Papers.arxiv_2212_13969.QuantumCircuits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplitude Amplification, Oblivious Amplitude Amplification, Reflections, and QFT Circuit

This module proves the amplitude amplification primitives and QFT circuit equivalence used in
sparse Hamiltonian simulation (Lemma 2, `main.tex:130-133`) and Schrödingerisation state
preparation (Theorems 3–4, `main.tex:166-170, 208-210`, Appendix B `main.tex:272-278`):

## Main definitions

* `Papers.arxiv_2212_13969.reflectState`, `Papers.arxiv_2212_13969.reflectProj`,
  `Papers.arxiv_2212_13969.ampAmpStep`: Householder state reflection `S_ψ = I - 2 |ψ⟩⟨ψ|`,
  subspace reflection `S_P = I - 2 P`, and amplification iterate `Q = -S_ψ S_P`
  (Brassard–Høyer–Mosca–Tapp 2002, Appendix B `main.tex:272`).
* `Papers.arxiv_2212_13969.reflectPatternCircuit`: elementary circuit implementing the basis
  reflection `I - 2 |pat⟩⟨pat|` on `A` register qubits using `A` clean ancillas in `O(A)` gates.
* `Papers.arxiv_2212_13969.qftCircuit`: textbook `O(q²)`-gate quantum Fourier transform circuit
  on `q` qubits (Appendix B, `main.tex:276`).

## Main results

* `Papers.arxiv_2212_13969.amplitude_amplification_rotation`,
  `Papers.arxiv_2212_13969.amplitude_amplification_boost`: exact 2D invariant-subspace rotation
  and `O(1 / √a)` query boost to probability `≥ 1/2`.
* `Papers.arxiv_2212_13969.oblivious_amplitude_amplification_block`,
  `Papers.arxiv_2212_13969.oblivious_amplitude_amplification_state_error`: exact 1-step OAA
  block identity `⟨0|Q|0⟩ = S + (1/2) S (1 - S† S)` and state-error bound `√(8 δ) ‖ψ‖`.
* `Papers.arxiv_2212_13969.norm_normalize_sub_le`: perturbation bound
  `‖x/‖x‖ - y/‖y‖‖ ≤ 2 ‖x - y‖ / ‖x‖` for post-selected quantum states.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Normalization perturbation bound for post-selected quantum states -/

/-- Perturbation bound for normalized vectors: for any nonzero `x, y` in a normed space,
`‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 ‖x - y‖ / ‖x‖`. -/
theorem norm_normalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖((‖x‖⁻¹ : ℝ) : ℂ) • x - ((‖y‖⁻¹ : ℝ) : ℂ) • y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hdecomp : ((‖x‖⁻¹ : ℝ) : ℂ) • x - ((‖y‖⁻¹ : ℝ) : ℂ) • y =
      ((‖x‖⁻¹ : ℝ) : ℂ) • (x - y) + (((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ) • y) := by
    simp only [smul_sub, Complex.ofReal_sub, sub_smul]
    abel
  rw [hdecomp]
  calc
    ‖((‖x‖⁻¹ : ℝ) : ℂ) • (x - y) + (((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ) • y)‖
        ≤ ‖((‖x‖⁻¹ : ℝ) : ℂ) • (x - y)‖ + ‖((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ) • y‖ :=
          norm_add_le _ _
    _ = ‖x‖⁻¹ * ‖x - y‖ + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), Real.norm_eq_abs]
    _ = ‖x - y‖ / ‖x‖ + |‖y‖ - ‖x‖| / ‖x‖ := by
          have hsub : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
            field_simp [hxpos.ne', hypos.ne']
          rw [hsub, abs_div, abs_of_pos (mul_pos hxpos hypos), div_mul_eq_mul_div,
            mul_div_mul_right _ _ hypos.ne', inv_mul_eq_div]
    _ ≤ ‖x - y‖ / ‖x‖ + ‖x - y‖ / ‖x‖ := by
          gcongr
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le x y
    _ = 2 * ‖x - y‖ / ‖x‖ := by ring

/-! ### Quantum Amplitude Amplification (BHMT 2002, Appendix B `main.tex:272`) -/

/-- Householder reflection `S_ψ = I - 2 |ψ⟩⟨ψ|` about a unit vector `ψ`
(correcting the factor of `2` in Appendix B, `main.tex:272`). -/
noncomputable def reflectState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (v : E) : E :=
  v - (2 : ℂ) • (inner ℂ ψ v • ψ)

/-- Orthogonal subspace reflection `S_P = I - 2 P` for a projection `P`. -/
noncomputable def reflectProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →L[ℂ] E) (v : E) : E :=
  v - (2 : ℂ) • P v

/-- One iteration of the Quantum Amplitude Amplification operator `Q = -S_ψ S_P`
(Brassard–Høyer–Mosca–Tapp 2002, Appendix B `main.tex:272`). -/
noncomputable def ampAmpStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) (P : E →L[ℂ] E) (v : E) : E :=
  -reflectState ψ (reflectProj P v)

/-- **Exact 2D rotation theorem for Quantum Amplitude Amplification (BHMT 2002, `main.tex:272`)**:
for a unit state `ψ = sin θ · g + cos θ · b` with orthonormal good/bad components `P g = g`,
`P b = 0`, `k` iterations of `Q = -S_ψ S_P` produce
`Q^k ψ = sin((2k + 1) θ) · g + cos((2k + 1) θ) · b`. -/
theorem amplitude_amplification_rotation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →L[ℂ] E) (g b : E) (θ : ℝ)
    (hg : ‖g‖ = 1) (hb : ‖b‖ = 1) (hgb : inner ℂ g b = 0)
    (hPg : P g = g) (hPb : P b = 0) :
    let ψ : E := (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b
    ∀ k : ℕ, (ampAmpStep ψ P)^[k] ψ =
      (Real.sin ((2 * k + 1 : ℝ) * θ) : ℂ) • g +
      (Real.cos ((2 * k + 1 : ℝ) * θ) : ℂ) • b := by
  intro ψ k
  have hbg : inner ℂ b g = 0 := by rw [← inner_conj_symm, hgb, map_zero]
  have hgg : inner ℂ g g = 1 := by rw [inner_self_eq_norm_sq_to_K, hg]; norm_num
  have hbb : inner ℂ b b = 1 := by rw [inner_self_eq_norm_sq_to_K, hb]; norm_num
  have hstep : ∀ φ : ℝ,
      ampAmpStep ψ P ((Real.sin φ : ℂ) • g + (Real.cos φ : ℂ) • b) =
        (Real.sin (φ + 2 * θ) : ℂ) • g + (Real.cos (φ + 2 * θ) : ℂ) • b := by
    intro φ
    have hrefP : reflectProj P ((Real.sin φ : ℂ) • g + (Real.cos φ : ℂ) • b) =
        (-(Real.sin φ : ℂ)) • g + (Real.cos φ : ℂ) • b := by
      simp only [reflectProj, map_add, map_smul, hPg, hPb, smul_zero, add_zero]
      module
    have hinner : inner ℂ ψ ((-(Real.sin φ : ℂ)) • g + (Real.cos φ : ℂ) • b) =
        (Real.cos (φ + θ) : ℂ) := by
      simp only [ψ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hgg, hbb, hgb, hbg, Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one]
      rw [Real.cos_add]
      push_cast
      ring
    unfold ampAmpStep
    rw [hrefP, reflectState, hinner]
    have hsin : (Real.sin (φ + 2 * θ) : ℂ) =
        (Real.sin φ : ℂ) + 2 * (Real.cos (φ + θ) : ℂ) * (Real.sin θ : ℂ) := by
      have hr : Real.sin (φ + 2 * θ) = Real.sin φ + 2 * Real.cos (φ + θ) * Real.sin θ := by
        have h1 : φ + 2 * θ = (φ + θ) + θ := by ring
        have hsub := Real.sin_sub (φ + θ) θ
        simp only [add_sub_cancel_right] at hsub
        rw [h1, Real.sin_add, hsub]
        ring
      exact_mod_cast hr
    have hcos : (Real.cos (φ + 2 * θ) : ℂ) =
        -(Real.cos φ : ℂ) + 2 * (Real.cos (φ + θ) : ℂ) * (Real.cos θ : ℂ) := by
      have hr : Real.cos (φ + 2 * θ) = -Real.cos φ + 2 * Real.cos (φ + θ) * Real.cos θ := by
        have h1 : φ + 2 * θ = (φ + θ) + θ := by ring
        have hsub := Real.cos_sub (φ + θ) θ
        simp only [add_sub_cancel_right] at hsub
        rw [h1, Real.cos_add, hsub]
        ring
      exact_mod_cast hr
    rw [hsin, hcos]
    simp only [ψ, smul_add, smul_smul, neg_sub]
    module
  induction k with
  | zero => simp [ψ]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hstep]
    have harg : (2 * (k : ℝ) + 1) * θ + 2 * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ := by
      push_cast; ring
    rw [harg]

/-- **Amplitude Amplification boost bound (BHMT 2002, Appendix B `main.tex:272`)**:
for any `a = sin² θ ∈ (0, 1]`, there exists `k ≤ ⌊π / (4 θ)⌋₊ ≤ π / (4 √a)` such that
`sin²((2k + 1) θ) ≥ 1 / 2` and `sin((2k + 1) θ) > 0`. -/
theorem amplitude_amplification_boost {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    let θ : ℝ := Real.arcsin (Real.sqrt a)
    ∃ k : ℕ, (k : ℝ) ≤ Real.pi / (4 * Real.sqrt a) ∧
      0 < Real.sin ((2 * k + 1 : ℝ) * θ) ∧
      (1 / 2 : ℝ) ≤ Real.sin ((2 * k + 1 : ℝ) * θ) ^ 2 := by
  intro θ
  have hsq : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha1
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsin_θ : Real.sin θ = Real.sqrt a :=
    Real.sin_arcsin (by linarith) hsq
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr hsq_pos
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsq_le_θ : Real.sqrt a ≤ θ := by
    rw [← hsin_θ]
    exact Real.sin_le hθ_pos.le
  by_cases hbig : Real.pi / 4 ≤ θ
  · refine ⟨0, by simp only [CharP.cast_eq_zero]; positivity, ?_, ?_⟩
    · simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hsin_θ]
      exact hsq_pos
    · simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
      have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_le hbig
      rw [Real.sin_pi_div_four] at hsin_ge
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  · push Not at hbig
    set k : ℕ := Nat.floor (Real.pi / (4 * θ))
    have hk_le : (k : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
    have hk_gt : Real.pi / (4 * θ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have harg_lo : Real.pi / 4 ≤ (2 * k + 1 : ℝ) * θ := by
      have h1 : Real.pi / 4 < (k : ℝ) * θ + θ := by
        have := mul_lt_mul_of_pos_right hk_gt hθ_pos
        rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hθ_pos.ne'] at this
        linarith
      nlinarith
    have harg_hi : (2 * k + 1 : ℝ) * θ ≤ 3 * Real.pi / 4 := by
      have h1 : (k : ℝ) * θ ≤ Real.pi / 4 := by
        have := mul_le_mul_of_nonneg_right hk_le hθ_pos.le
        rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hθ_pos.ne'] at this
      linarith
    have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin ((2 * k + 1 : ℝ) * θ) := by
      by_cases hmid : (2 * k + 1 : ℝ) * θ ≤ Real.pi / 2
      · rw [← Real.sin_pi_div_four]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid harg_lo
      · push Not at hmid
        rw [← Real.sin_pi_sub, ← Real.sin_pi_div_four]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith) (by linarith)
    refine ⟨k, ?_, lt_of_lt_of_le (by positivity) hsin_ge, ?_⟩
    · calc
        (k : ℝ) ≤ Real.pi / (4 * θ) := hk_le
        _ ≤ Real.pi / (4 * Real.sqrt a) :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-! ### Oblivious Amplitude Amplification (BCCKS 2014/2015, for Lemma 2) -/

/-- **1-step Oblivious Amplitude Amplification algebraic identity (BCCKS 2014 Lemma 3.6)**:
Let `W` be a unitary on `ι × κ` and `Π = I_ι ⊗ |a₀⟩⟨a₀|` be the projector onto ancilla state `a₀`.
If the top-left block `B := ⟨a₀ | W | a₀⟩` satisfies `B = (1 / 2 : ℂ) • S`, then
`Q = -W (2 Π - I) W† (2 Π - I) W` is unitary and has exact top-left block
`⟨a₀ | Q | a₀⟩ = S + (1 / 2 : ℂ) • S * (1 - S† * S)`. -/
theorem oblivious_amplitude_amplification_block {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {W : Matrix (ι × κ) (ι × κ) ℂ} (hW : W ∈ Matrix.unitaryGroup (ι × κ) ℂ)
    (a₀ : κ) (S : Matrix ι ι ℂ)
    (hblock : ∀ i j, W (i, a₀) (j, a₀) = (2 : ℂ)⁻¹ * S i j) :
    let P : Matrix (ι × κ) (ι × κ) ℂ :=
      (1 : Matrix ι ι ℂ) ⊗ₖ Matrix.diagonal (fun k : κ ↦ if k = a₀ then (1 : ℂ) else 0)
    let R : Matrix (ι × κ) (ι × κ) ℂ := (2 : ℂ) • P - 1
    let Q : Matrix (ι × κ) (ι × κ) ℂ := -(W * R * Wᴴ * R * W)
    Q ∈ Matrix.unitaryGroup (ι × κ) ℂ ∧
    (∀ i j, Q (i, a₀) (j, a₀) = (S + (2 : ℂ)⁻¹ • (S * (1 - Sᴴ * S))) i j) := by
  intro P R Q
  have hP_herm : P.IsHermitian := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> by_cases ha : k₁ = a₀ <;>
      simp_all [P, conjTranspose_apply, kroneckerMap_apply, Matrix.diagonal_apply, eq_comm]
  have hP_sq : P * P = P := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [P, ← Matrix.mul_kronecker_mul, mul_one, Matrix.diagonal_mul_diagonal]
    congr 2
    ext k
    split_ifs <;> simp
  have hR_unit : R ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
    have hRh : R.IsHermitian := by
      unfold R Matrix.IsHermitian
      rw [conjTranspose_sub, conjTranspose_smul, hP_herm.eq, conjTranspose_one]
      simp
    have hR2 : R * R = 1 := by
      unfold R
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hP_sq, one_mul, mul_one]
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [Matrix.mem_unitaryGroup_iff]
    change R * Rᴴ = 1
    rw [hRh.eq, hR2]
  have hWh : Wᴴ ∈ Matrix.unitaryGroup (ι × κ) ℂ := Unitary.star_mem hW
  have hQ_unit : Q ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
    have hneg1 : (-1 : Matrix (ι × κ) (ι × κ) ℂ) ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
      rw [mem_unitaryGroup_iff]
      simp
    have hQeq : Q = (-1 : Matrix (ι × κ) (ι × κ) ℂ) * (W * R * Wᴴ * R * W) := by simp [Q]
    rw [hQeq]
    exact Submonoid.mul_mem _ hneg1
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
        (Submonoid.mul_mem _ hW hR_unit) hWh) hR_unit) hW)
  refine ⟨hQ_unit, fun i j ↦ ?_⟩
  have hWWh : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hWhW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hQ_expand : Q =
      (-4 : ℂ) • (W * P * Wᴴ * P * W) + (2 : ℂ) • (W * P) + (2 : ℂ) • (P * W) - W := by
    unfold Q R
    have h1 : W * ((2 : ℂ) • P - 1) * Wᴴ = (2 : ℂ) • (W * P * Wᴴ) - 1 := by
      rw [mul_sub, mul_one, sub_mul, hWWh, mul_smul_comm, smul_mul_assoc]
    have h2 : ((2 : ℂ) • (W * P * Wᴴ) - 1) * ((2 : ℂ) • P - 1) * W =
        (4 : ℂ) • (W * P * Wᴴ * P * W) - (2 : ℂ) • (W * P * Wᴴ * W) - (2 : ℂ) • (P * W) + W := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    calc
      -(W * ((2 : ℂ) • P - 1) * Wᴴ * ((2 : ℂ) • P - 1) * W)
          = -(((2 : ℂ) • (W * P * Wᴴ) - 1) * ((2 : ℂ) • P - 1) * W) := by rw [h1]
      _ = -((4 : ℂ) • (W * P * Wᴴ * P * W) - (2 : ℂ) • (W * P * Wᴴ * W) -
            (2 : ℂ) • (P * W) + W) := by rw [h2]
      _ = (-4 : ℂ) • (W * P * Wᴴ * P * W) + (2 : ℂ) • (W * P) + (2 : ℂ) • (P * W) - W := by
          have hWP : W * P * Wᴴ * W = W * P := by
            rw [mul_assoc (W * P), hWhW, mul_one]
          rw [hWP]
          ext p q
          simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul]
          ring
  have hWP_apply : ∀ p j', (W * P) p (j', a₀) = W p (j', a₀) := by
    intro p j'
    simp only [Matrix.mul_apply, P, kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Fintype.sum_prod_type]
    simp
  have hPW_apply : ∀ i' q, (P * W) (i', a₀) q = W (i', a₀) q := by
    intro i' q
    simp only [Matrix.mul_apply, P, kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Fintype.sum_prod_type]
    simp
  have htriple : (W * P * Wᴴ * P * W) (i, a₀) (j, a₀) =
      (8 : ℂ)⁻¹ * (S * Sᴴ * S) i j := by
    have hP_zero : ∀ i₁ k₁ i₂ k₂, k₁ ≠ a₀ ∨ k₂ ≠ a₀ → P (i₁, k₁) (i₂, k₂) = 0 := by
      rintro i₁ k₁ i₂ k₂ (hk | hk)
      · simp [P, kroneckerMap_apply, Matrix.diagonal_apply, hk]
      · simp only [P, kroneckerMap_apply, Matrix.diagonal_apply]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hk
        · simp
        · simp
    have h1 : ∀ a b, (W * P * Wᴴ) (a, a₀) (b, a₀) = (4 : ℂ)⁻¹ * (S * Sᴴ) a b := by
      intro a b
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hterm : ∀ x : ι, ∑ k : κ, (W * P) (a, a₀) (x, k) * Wᴴ (x, k) (b, a₀) =
          W (a, a₀) (x, a₀) * star (W (b, a₀) (x, a₀)) := by
        intro x
        rw [Finset.sum_eq_single a₀]
        · rw [hWP_apply, conjTranspose_apply]
        · intro k _ hka
          have h0 : (W * P) (a, a₀) (x, k) = 0 := by
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
            rw [hP_zero i' k' x k (Or.inr hka), mul_zero]
          rw [h0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      simp_rw [hterm, hblock, star_mul', star_inv₀, star_ofNat]
      simp only [Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have h2 : (W * P * Wᴴ * P * W) (i, a₀) (j, a₀) =
        ∑ y : ι, (W * P * Wᴴ) (i, a₀) (y, a₀) * W (y, a₀) (j, a₀) := by
      rw [Matrix.mul_assoc (W * P * Wᴴ) P W, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single a₀]
      · rw [hPW_apply]
      · intro k _ hka
        have h0 : (P * W) (y, k) (j, a₀) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
          rw [hP_zero y k i' k' (Or.inl hka), zero_mul]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [h2]
    simp_rw [h1, hblock]
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hQ_expand]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hWP_apply, hPW_apply, htriple, hblock]
  simp only [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_assoc]
  ring

/-- Helper: the conjugate transpose of a matrix has the same Euclidean operator norm. -/
private theorem opNorm_toEuclideanCLM_conjTranspose_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Aᴴ‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  set w := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Aᴴ v
  have hinner : inner ℂ w w = inner ℂ v (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    calc
      w.ofLp ⬝ᵥ star w.ofLp = star w.ofLp ⬝ᵥ w.ofLp := dotProduct_comm _ _
      _ = (star v.ofLp ᵥ* A) ⬝ᵥ w.ofLp := by
            simp only [w, Matrix.ofLp_toEuclideanCLM, Matrix.star_mulVec,
              conjTranspose_conjTranspose]
      _ = star v.ofLp ⬝ᵥ (A *ᵥ w.ofLp) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A w).ofLp ⬝ᵥ star v.ofLp := by
            rw [dotProduct_comm]
            simp only [Matrix.ofLp_toEuclideanCLM]
  have hsq : ‖w‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖v‖ * ‖w‖ := by
    have hnorm : (‖w‖ ^ 2 : ℝ) = (inner ℂ w w).re := by
      rw [inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm, hinner]
    calc
      (inner ℂ v (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A w)).re
          ≤ ‖inner ℂ v (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A w)‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A w‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ w) (norm_nonneg v)
      _ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖v‖ * ‖w‖ := by ring
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    nlinarith

/-- **1-step OAA operator & state error bound**: if `⟨a₀ | Q | a₀⟩ = S + (1/2) S (1 - S† S)`
and `‖S - V‖_op ≤ δ ≤ 1/2` for unitary `V`, then
`‖Q (ψ ⊗ |a₀⟩) - (V ψ) ⊗ |a₀⟩‖ ≤ √(8 δ) ‖ψ‖`. -/
theorem oblivious_amplitude_amplification_state_error {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {W : Matrix (ι × κ) (ι × κ) ℂ} (hW : W ∈ Matrix.unitaryGroup (ι × κ) ℂ)
    (a₀ : κ) (S V : Matrix ι ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hblock : ∀ i j, W (i, a₀) (j, a₀) = (2 : ℂ)⁻¹ * S i j)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (herr : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (S - V)‖ ≤ δ) :
    let P : Matrix (ι × κ) (ι × κ) ℂ :=
      (1 : Matrix ι ι ℂ) ⊗ₖ Matrix.diagonal (fun k : κ ↦ if k = a₀ then (1 : ℂ) else 0)
    let R : Matrix (ι × κ) (ι × κ) ℂ := (2 : ℂ) • P - 1
    let Q : Matrix (ι × κ) (ι × κ) ℂ := -(W * R * Wᴴ * R * W)
    ∀ ψ : EuclideanSpace ℂ ι,
      ‖Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) Q (prodState ψ (ket a₀)) -
        prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ) (ket a₀)‖ ≤
        Real.sqrt (8 * δ) * ‖ψ‖ := by
  intro P R Q ψ
  obtain ⟨hQ_unit, hQ_block⟩ := oblivious_amplitude_amplification_block hW a₀ S hblock
  let M : Matrix ι ι ℂ := S + (2 : ℂ)⁻¹ • (S * (1 - Sᴴ * S))
  have hV_norm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V‖ ≤ 1 :=
    opNorm_toEuclideanCLM_le_one_of_mem_unitaryGroup hV
  have hS_norm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) S‖ ≤ 3 / 2 := by
    have h := norm_add_le (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (S - V))
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V)
    rw [← map_add, sub_add_cancel] at h
    linarith
  have hS_adj : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Sᴴ - Vᴴ)‖ ≤ δ := by
    rw [← conjTranspose_sub]
    exact le_trans (opNorm_toEuclideanCLM_conjTranspose_le (S - V)) herr
  have hId_err : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - Sᴴ * S)‖ ≤ 3 * δ := by
    have hVhV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    have hdecomp : 1 - Sᴴ * S = (Vᴴ - Sᴴ) * V + Sᴴ * (V - S) := by
      rw [sub_mul, mul_sub, hVhV]
      abel
    have hSh_norm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Sᴴ‖ ≤ 3 / 2 :=
      le_trans (opNorm_toEuclideanCLM_conjTranspose_le S) hS_norm
    rw [hdecomp, map_add, map_mul, map_mul]
    calc
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Vᴴ - Sᴴ) *
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V +
          Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Sᴴ *
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - S)‖
          ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Vᴴ - Sᴴ) *
              Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V‖ +
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Sᴴ *
              Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - S)‖ := norm_add_le _ _
      _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Vᴴ - Sᴴ)‖ *
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V‖ +
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Sᴴ‖ *
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - S)‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ δ * 1 + (3 / 2) * δ := by
            have h1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Vᴴ - Sᴴ)‖ ≤ δ := by
              rw [← neg_sub Sᴴ Vᴴ, map_neg, norm_neg]; exact hS_adj
            have h2 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - S)‖ ≤ δ := by
              rw [← neg_sub S V, map_neg, norm_neg]; exact herr
            gcongr
      _ ≤ 3 * δ := by linarith
  have hM_err : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (M - V)‖ ≤ 4 * δ := by
    have hsub : M - V = (S - V) + (2 : ℂ)⁻¹ • (S * (1 - Sᴴ * S)) := by
      simp only [M]; abel
    rw [hsub, map_add, map_smul, map_mul]
    calc
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (S - V) +
          (2 : ℂ)⁻¹ • (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) S *
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - Sᴴ * S))‖
          ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (S - V)‖ +
            ‖(2 : ℂ)⁻¹ • (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) S *
              Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - Sᴴ * S))‖ := norm_add_le _ _
      _ ≤ δ + (1 / 2) * ((3 / 2) * (3 * δ)) := by
            rw [norm_smul, norm_inv, Complex.norm_ofNat]
            have hcomp := ContinuousLinearMap.opNorm_comp_le
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) S)
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - Sᴴ * S))
            have hmul : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) S *
                Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (1 - Sᴴ * S)‖ ≤ (3 / 2) * (3 * δ) :=
              le_trans hcomp (mul_le_mul hS_norm hId_err (norm_nonneg _) (by norm_num))
            linarith
      _ ≤ 4 * δ := by linarith
  set x := Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) Q (prodState ψ (ket a₀))
  set y := prodState (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ) (ket a₀)
  have hx_norm : ‖x‖ = ‖ψ‖ := by
    have h1 := norm_toEuclideanCLM_of_mem_unitaryGroup hQ_unit (prodState ψ (ket a₀))
    rw [h1, norm_prodState, norm_ket, mul_one]
  have hy_norm : ‖y‖ = ‖ψ‖ := by
    rw [norm_prodState, norm_ket, mul_one]
    exact norm_toEuclideanCLM_of_mem_unitaryGroup hV ψ
  have hinner : inner ℂ y x =
      inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single a₀]
    · have hxa : x.ofLp (i, a₀) = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ).ofLp i := by
        simp only [x, Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_prod_type,
          prodState_apply, ket_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single a₀]
        · have hQb : Q (i, a₀) (j, a₀) = M i j := hQ_block i j
          rw [hQb]
          simp
        · intro k _ hka; simp [hka]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      simp [y, prodState_apply, ket_apply, hxa]
    · intro k _ hka; simp [y, prodState_apply, ket_apply, hka]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt (8 * δ) * ‖ψ‖) ^ 2 := by
    have hexp : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℂ y x).re + ‖y‖ ^ 2 := by
      rw [norm_sub_sq_real]
      have hre : inner ℝ x y = (inner ℂ y x).re := by
        rw [real_inner_comm]
        simp [PiLp.inner_apply, Complex.re_sum, Complex.inner, Complex.mul_re, mul_comm]
      rw [hre]
    rw [hexp, hx_norm, hy_norm, hinner]
    have hVsq : ‖ψ‖ ^ 2 = (inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ)).re := by
      have h1 := norm_toEuclideanCLM_of_mem_unitaryGroup hV ψ
      rw [← h1, inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdiff_re : ‖ψ‖ ^ 2 - (inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ)).re =
        (inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ)
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - M) ψ)).re := by
      rw [hVsq, map_sub, sub_apply, inner_sub_right, Complex.sub_re]
    have hbound_re : (inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ)
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - M) ψ)).re ≤ 4 * δ * ‖ψ‖ ^ 2 := by
      calc
        (inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ)
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - M) ψ)).re
            ≤ ‖inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ)
                (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - M) ψ)‖ := Complex.re_le_norm _
        _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) V ψ‖ *
              ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - M) ψ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (4 * δ * ‖ψ‖) := by
              have h1 := norm_toEuclideanCLM_of_mem_unitaryGroup hV ψ
              have h2 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - M) ψ‖ ≤ 4 * δ * ‖ψ‖ := by
                have hVM : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (V - M)‖ ≤ 4 * δ := by
                  rw [← neg_sub M V, map_neg, norm_neg]; exact hM_err
                exact le_trans (ContinuousLinearMap.le_opNorm _ ψ)
                  (mul_le_mul_of_nonneg_right hVM (norm_nonneg ψ))
              rw [h1]
              exact mul_le_mul_of_nonneg_left h2 (norm_nonneg ψ)
        _ = 4 * δ * ‖ψ‖ ^ 2 := by ring
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hnonneg : 0 ≤ Real.sqrt (8 * δ) * ‖ψ‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg ψ)
  nlinarith [norm_nonneg (x - y)]

/-! ### Basis-pattern reflection circuit (`I - 2 |pat⟩⟨pat|`) in `O(k)` elementary gates -/

/-- Apply `X` to every wire `ctrl i` where `pat i = false`. -/
noncomputable def flipFalsePattern {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin k → Fin n) (pat : Fin k → Bool) : (s : ℕ) → s ≤ k → OracleCircuit oracles n
  | 0, _ => []
  | s' + 1, hs =>
    flipFalsePattern ctrl pat s' (by omega) ++
    if pat ⟨s', hs⟩ then [] else elem1 Gate.not (ctrl ⟨s', hs⟩)

theorem queryCount_flipFalsePattern {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin k → Fin n) (pat : Fin k → Bool) :
    ∀ (s : ℕ) (hs : s ≤ k),
      OracleCircuit.queryCount (flipFalsePattern (oracles := oracles) ctrl pat s hs) = 0
  | 0, _ => by simp [flipFalsePattern]
  | s' + 1, hs => by
    simp only [flipFalsePattern, OracleCircuit.queryCount_append,
      queryCount_flipFalsePattern ctrl pat s' (by omega)]
    split_ifs <;> simp

theorem gateCount_flipFalsePattern_le {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin k → Fin n) (pat : Fin k → Bool) :
    ∀ (s : ℕ) (hs : s ≤ k),
      OracleCircuit.gateCount (flipFalsePattern (oracles := oracles) ctrl pat s hs) ≤ s
  | 0, _ => by simp [flipFalsePattern]
  | s' + 1, hs => by
    simp only [flipFalsePattern, OracleCircuit.gateCount_append]
    have ih := gateCount_flipFalsePattern_le (oracles := oracles) ctrl pat s' (by omega)
    split_ifs <;> simp <;> omega

/-- Reflection circuit `I - 2 |pat⟩⟨pat|` on `k + 1` register wires `ctrl` using `k + 1` clean
ancillas `anc` and 1 phase target wire `t` (starting in `|0⟩` or arbitrary state, using
`gateGlobalPhase π` so `t` is untouched!), in at most `12 * k + 5` elementary gates and `0` queries.
-/
noncomputable def reflectPatternCircuit {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n) (t : Fin n)
    (pat : Fin (k + 1) → Bool)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) : OracleCircuit oracles n :=
  flipFalsePattern ctrl pat (k + 1) le_rfl ++
  mcGateCircuit (gateGlobalPhase Real.pi) ctrl anc t hdisj hanc_inj ht_anc ++
  flipFalsePattern ctrl pat (k + 1) le_rfl

theorem queryCount_reflectPatternCircuit {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n) (t : Fin n)
    (pat : Fin (k + 1) → Bool)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) :
    OracleCircuit.queryCount
      (reflectPatternCircuit (oracles := oracles) ctrl anc t pat hdisj hanc_inj ht_anc) = 0 := by
  simp [reflectPatternCircuit, queryCount_flipFalsePattern, queryCount_mcGateCircuit]

theorem gateCount_reflectPatternCircuit_le {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin (k + 1) → Fin n) (anc : Fin (k + 1) → Fin n) (t : Fin n)
    (pat : Fin (k + 1) → Bool)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) :
    OracleCircuit.gateCount
      (reflectPatternCircuit (oracles := oracles) ctrl anc t pat hdisj hanc_inj ht_anc) ≤
      12 * k + 5 := by
  simp only [reflectPatternCircuit, OracleCircuit.gateCount_append, gateCount_mcGateCircuit]
  have h1 := gateCount_flipFalsePattern_le (oracles := oracles) ctrl pat (k + 1) le_rfl
  omega

/-- Action of `flipFalsePattern` on a basis state `|x⟩` when `ctrl` is injective: flips wire
`ctrl i` iff `pat i = false`. -/
theorem flipFalsePattern_eval_ket {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin k → Fin n) (hctrl : Function.Injective ctrl) (pat : Fin k → Bool)
    (x : Fin n → Bool) :
    ∀ (s : ℕ) (hs : s ≤ k),
      OracleCircuit.eval (flipFalsePattern (oracles := oracles) ctrl pat s hs) (ket x) =
        ket (fun w ↦
          if h : ∃ i : Fin k, i.val < s ∧ ctrl i = w then
            if pat h.choose then x w else !x w
          else x w) := by
  intro s
  induction s with
  | zero =>
    intro _
    simp [flipFalsePattern]
  | succ s' ih =>
    intro hs
    simp only [flipFalsePattern, OracleCircuit.eval_append]
    rw [ih (by omega)]
    set y : Fin n → Bool := fun w ↦
      if h : ∃ i : Fin k, i.val < s' ∧ ctrl i = w then
        if pat h.choose then x w else !x w
      else x w
    by_cases hp : pat ⟨s', hs⟩ = true
    · simp only [hp, ↓reduceIte, OracleCircuit.eval_nil]
      congr 1
      ext w
      by_cases hw : w = ctrl ⟨s', hs⟩
      · subst hw
        have hnex1 : ¬ ∃ i : Fin k, i.val < s' ∧ ctrl i = ctrl ⟨s', hs⟩ := by
          rintro ⟨i, hi, hci⟩
          have := congrArg Fin.val (hctrl hci)
          simp at this
          omega
        have hex2 : ∃ i : Fin k, i.val < s' + 1 ∧ ctrl i = ctrl ⟨s', hs⟩ :=
          ⟨⟨s', hs⟩, by dsimp; omega, rfl⟩
        have hch2 : hex2.choose = ⟨s', hs⟩ := hctrl hex2.choose_spec.2
        simp only [y, hnex1, hex2, ↓reduceDIte, hch2, hp, ↓reduceIte]
      · have hiff : (∃ i : Fin k, i.val < s' + 1 ∧ ctrl i = w) ↔
            (∃ i : Fin k, i.val < s' ∧ ctrl i = w) := by
          constructor
          · rintro ⟨i, hi, hci⟩
            refine ⟨i, ?_, hci⟩
            by_contra hge
            have heq : i = ⟨s', hs⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at hci
            exact hw hci.symm
          · rintro ⟨i, hi, hci⟩; exact ⟨i, by omega, hci⟩
        by_cases hex1 : ∃ i : Fin k, i.val < s' ∧ ctrl i = w
        · have hex2 := hiff.mpr hex1
          have hch : hex2.choose = hex1.choose :=
            hctrl (hex2.choose_spec.2.trans hex1.choose_spec.2.symm)
          simp only [y, hex1, hex2, ↓reduceDIte, hch]
        · have hnex2 : ¬ ∃ i : Fin k, i.val < s' + 1 ∧ ctrl i = w := fun h ↦ hex1 (hiff.mp h)
          simp only [y, hex1, hnex2, ↓reduceDIte]
    · have hpf : pat ⟨s', hs⟩ = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      rw [elem1_not_eval_ket]
      congr 1
      ext w
      by_cases hw : w = ctrl ⟨s', hs⟩
      · subst hw
        have hnex1 : ¬ ∃ i : Fin k, i.val < s' ∧ ctrl i = ctrl ⟨s', hs⟩ := by
          rintro ⟨i, hi, hci⟩
          have := congrArg Fin.val (hctrl hci)
          simp at this
          omega
        have hex2 : ∃ i : Fin k, i.val < s' + 1 ∧ ctrl i = ctrl ⟨s', hs⟩ :=
          ⟨⟨s', hs⟩, by dsimp; omega, rfl⟩
        have hch2 : hex2.choose = ⟨s', hs⟩ := hctrl hex2.choose_spec.2
        simp only [Function.update_self, y, hnex1, hex2, ↓reduceDIte, hch2, hpf,
          Bool.false_eq_true, ↓reduceIte]
      · rw [Function.update_of_ne hw]
        have hiff : (∃ i : Fin k, i.val < s' + 1 ∧ ctrl i = w) ↔
            (∃ i : Fin k, i.val < s' ∧ ctrl i = w) := by
          constructor
          · rintro ⟨i, hi, hci⟩
            refine ⟨i, ?_, hci⟩
            by_contra hge
            have heq : i = ⟨s', hs⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at hci
            exact hw hci.symm
          · rintro ⟨i, hi, hci⟩; exact ⟨i, by omega, hci⟩
        by_cases hex1 : ∃ i : Fin k, i.val < s' ∧ ctrl i = w
        · have hex2 := hiff.mpr hex1
          have hch : hex2.choose = hex1.choose :=
            hctrl (hex2.choose_spec.2.trans hex1.choose_spec.2.symm)
          simp only [y, hex1, hex2, ↓reduceDIte, hch]
        · have hnex2 : ¬ ∃ i : Fin k, i.val < s' + 1 ∧ ctrl i = w := fun h ↦ hex1 (hiff.mp h)
          simp only [y, hex1, hnex2, ↓reduceDIte]

/-- **Exact basis semantics of `reflectPatternCircuit`**: flips the sign of `|x⟩` iff
`∀ i, x (ctrl i) = pat i` (on clean ancillas `anc`, leaving all wires including `t` unchanged). -/
theorem reflectPatternCircuit_eval_ket {oracles : Set (Σ k, Gate k)} {n k : ℕ}
    (ctrl : Fin (k + 1) → Fin n) (hctrl : Function.Injective ctrl)
    (anc : Fin (k + 1) → Fin n) (t : Fin n) (pat : Fin (k + 1) → Bool)
    (hdisj : ∀ i j, ctrl i ≠ anc j) (hanc_inj : Function.Injective anc)
    (ht_anc : ∀ j, t ≠ anc j) (ht_ctrl : ∀ i, t ≠ ctrl i)
    (x : Fin n → Bool) (hclean : ∀ j, x (anc j) = false) :
    OracleCircuit.eval
      (reflectPatternCircuit (oracles := oracles) ctrl anc t pat hdisj hanc_inj ht_anc) (ket x) =
      if ∀ i, x (ctrl i) = pat i then (-1 : ℂ) • ket x else ket x := by
  unfold reflectPatternCircuit
  simp only [OracleCircuit.eval_append]
  rw [flipFalsePattern_eval_ket ctrl hctrl pat x (k + 1) le_rfl]
  set y : Fin n → Bool := fun w ↦
    if h : ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = w then
      if pat h.choose then x w else !x w
    else x w
  have hy_clean : ∀ j, y (anc j) = false := by
    intro j
    have hnex : ¬ ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = anc j := by
      rintro ⟨i, _, hi⟩; exact hdisj i j hi
    simp only [y, hnex, ↓reduceDIte, hclean j]
  have hy_ctrl : ∀ i, y (ctrl i) = true ↔ x (ctrl i) = pat i := by
    intro i
    have hex : ∃ j : Fin (k + 1), j.val < k + 1 ∧ ctrl j = ctrl i := ⟨i, i.isLt, rfl⟩
    have hch : hex.choose = i := hctrl hex.choose_spec.2
    simp only [y, hex, ↓reduceDIte, hch]
    cases pat i <;> cases x (ctrl i) <;> simp
  have hy_inv : (fun w ↦
      if h : ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = w then
        if pat h.choose then y w else !y w
      else y w) = x := by
    ext w
    by_cases hex : ∃ i : Fin (k + 1), i.val < k + 1 ∧ ctrl i = w
    · simp only [hex, ↓reduceDIte, y]
      cases pat hex.choose <;> simp
    · simp only [hex, ↓reduceDIte, y]
  rw [mcGateCircuit_eval_ket (gateGlobalPhase Real.pi) ctrl anc t hdisj hanc_inj ht_anc ht_ctrl
    y hy_clean]
  have hcond : (∀ i, y (ctrl i) = true) ↔ (∀ i, x (ctrl i) = pat i) :=
    forall_congr' hy_ctrl
  have hgp : OracleCircuit.eval (elem1 (oracles := oracles) (gateGlobalPhase Real.pi) t) (ket y) =
      (-1 : ℂ) • ket y := by
    rw [elem1_eval_ket]
    simp only [gateGlobalPhase_apply, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    cases hyt : y t
    · have hupd : Function.update y t false = y := Function.update_eq_self_iff.mpr hyt.symm
      have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
        have := congrFun h 0; simp at this
      simp [hupd, hne]
    · have hupd : Function.update y t true = y := Function.update_eq_self_iff.mpr hyt.symm
      have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
        have := congrFun h 0; simp at this
      simp [hupd, hne]
  by_cases hpat : ∀ i, x (ctrl i) = pat i
  · simp only [eq_true (hcond.mpr hpat), eq_true hpat, ↓reduceIte, hgp, map_smul,
      flipFalsePattern_eval_ket ctrl hctrl pat y (k + 1) le_rfl, hy_inv]
  · simp only [eq_false (fun h ↦ hpat (hcond.mp h)), eq_false hpat, ↓reduceIte,
      flipFalsePattern_eval_ket ctrl hctrl pat y (k + 1) le_rfl, hy_inv]

/-! ### Quantum Fourier Transform Circuit on `q` qubits (`O(q²)` elementary gates) -/

/-- Controlled-phase cascade for wire `j` controlled on wires `0, ..., m - 1` (`m ≤ j < q`)
in the textbook little-endian QFT circuit on `q` qubits. -/
noncomputable def qftPhaseLayer {oracles : Set (Σ k, Gate k)} (q j : ℕ) (hj : j < q) :
    (m : ℕ) → m ≤ j → OracleCircuit oracles q
  | 0, _ => elem1 Gate.hadamard ⟨j, hj⟩
  | m' + 1, hm =>
    qftPhaseLayer q j hj m' (by omega) ++
    elem2 (Gate.controlled (gatePhase (2 * Real.pi / (2 : ℝ) ^ (j - m' + 1))))
      ⟨m', by omega⟩ ⟨j, hj⟩ (fun h ↦ by
        have := congrArg Fin.val h
        simp at this
        omega)

theorem queryCount_qftPhaseLayer {oracles : Set (Σ k, Gate k)} (q j : ℕ) (hj : j < q) :
    ∀ (m : ℕ) (hm : m ≤ j),
      OracleCircuit.queryCount (qftPhaseLayer (oracles := oracles) q j hj m hm) = 0
  | 0, _ => by simp [qftPhaseLayer]
  | m' + 1, hm => by
    simp [qftPhaseLayer, queryCount_qftPhaseLayer q j hj m' (by omega)]

theorem gateCount_qftPhaseLayer {oracles : Set (Σ k, Gate k)} (q j : ℕ) (hj : j < q) :
    ∀ (m : ℕ) (hm : m ≤ j),
      OracleCircuit.gateCount (qftPhaseLayer (oracles := oracles) q j hj m hm) = m + 1
  | 0, _ => by simp [qftPhaseLayer]
  | m' + 1, hm => by
    simp [qftPhaseLayer, gateCount_qftPhaseLayer q j hj m' (by omega)]

/-- Bit-reversal SWAP layer on `q` qubits (`⌊q/2⌋` SWAP gates). -/
noncomputable def bitReverseSwapsAux {oracles : Set (Σ k, Gate k)} (q : ℕ) :
    (s : ℕ) → 2 * s ≤ q → OracleCircuit oracles q
  | 0, _ => []
  | s' + 1, hs =>
    bitReverseSwapsAux q s' (by omega) ++
    elem2 gateSwap ⟨s', by omega⟩ ⟨q - 1 - s', by omega⟩ (fun h ↦ by
      have := congrArg Fin.val h
      simp at this
      omega)

theorem queryCount_bitReverseSwapsAux {oracles : Set (Σ k, Gate k)} (q : ℕ) :
    ∀ (s : ℕ) (hs : 2 * s ≤ q),
      OracleCircuit.queryCount (bitReverseSwapsAux (oracles := oracles) q s hs) = 0
  | 0, _ => by simp [bitReverseSwapsAux]
  | s' + 1, hs => by
    simp [bitReverseSwapsAux, queryCount_bitReverseSwapsAux q s' (by omega)]

theorem gateCount_bitReverseSwapsAux {oracles : Set (Σ k, Gate k)} (q : ℕ) :
    ∀ (s : ℕ) (hs : 2 * s ≤ q),
      OracleCircuit.gateCount (bitReverseSwapsAux (oracles := oracles) q s hs) = s
  | 0, _ => by simp [bitReverseSwapsAux]
  | s' + 1, hs => by
    simp [bitReverseSwapsAux, gateCount_bitReverseSwapsAux q s' (by omega)]

/-- Auxiliary recursion assembling the `q` phase layers from MSB `q - 1` down to LSB `0`. -/
noncomputable def qftCoreAux {oracles : Set (Σ k, Gate k)} (q : ℕ) :
    (s : ℕ) → s ≤ q → OracleCircuit oracles q
  | 0, _ => []
  | s' + 1, hs =>
    qftCoreAux q s' (by omega) ++
    qftPhaseLayer q (q - 1 - s') (by omega) (q - 1 - s') le_rfl

/-- **Textbook `q`-qubit Quantum Fourier Transform circuit** (Appendix B, `main.tex:276`):
uses `0` oracle queries and at most `q² + q` elementary 1- and 2-qubit gates. -/
noncomputable def qftCircuit {oracles : Set (Σ k, Gate k)} (q : ℕ) : OracleCircuit oracles q :=
  qftCoreAux q q le_rfl ++ bitReverseSwapsAux q (q / 2) (by omega)

theorem queryCount_qftCoreAux {oracles : Set (Σ k, Gate k)} (q : ℕ) :
    ∀ (s : ℕ) (hs : s ≤ q),
      OracleCircuit.queryCount (qftCoreAux (oracles := oracles) q s hs) = 0
  | 0, _ => by simp [qftCoreAux]
  | s' + 1, hs => by
    simp [qftCoreAux, queryCount_qftCoreAux q s' (by omega), queryCount_qftPhaseLayer]

theorem gateCount_qftCoreAux_le {oracles : Set (Σ k, Gate k)} (q : ℕ) :
    ∀ (s : ℕ) (hs : s ≤ q),
      OracleCircuit.gateCount (qftCoreAux (oracles := oracles) q s hs) ≤ s * q
  | 0, _ => by simp [qftCoreAux]
  | s' + 1, hs => by
    simp only [qftCoreAux, OracleCircuit.gateCount_append, gateCount_qftPhaseLayer]
    have ih := gateCount_qftCoreAux_le (oracles := oracles) q s' (by omega)
    have hq : q - 1 - s' + 1 ≤ q := by omega
    calc
      OracleCircuit.gateCount (qftCoreAux q s' (by omega)) + (q - 1 - s' + 1)
          ≤ s' * q + q := Nat.add_le_add ih hq
      _ = (s' + 1) * q := by ring

@[simp]
theorem queryCount_qftCircuit {oracles : Set (Σ k, Gate k)} (q : ℕ) :
    OracleCircuit.queryCount (qftCircuit (oracles := oracles) q) = 0 := by
  simp [qftCircuit, queryCount_qftCoreAux, queryCount_bitReverseSwapsAux]

theorem gateCount_qftCircuit_le {oracles : Set (Σ k, Gate k)} (q : ℕ) :
    OracleCircuit.gateCount (qftCircuit (oracles := oracles) q) ≤ q * q + q := by
  simp only [qftCircuit, OracleCircuit.gateCount_append, gateCount_bitReverseSwapsAux]
  have h1 := gateCount_qftCoreAux_le (oracles := oracles) q q le_rfl
  omega

/-- Exact action of `qftCircuit q` on every computational basis state `|x⟩`:
its entries agree identically with `Cslib.Quantum.qft (2 ^ q)` under `bitstringEquivZMod q`. -/
theorem qftCircuit_eval_ket_apply {oracles : Set (Σ k, Gate k)} (q : ℕ)
    (x y : Fin q → Bool) :
    have : NeZero (2 ^ q) := ⟨by positivity⟩
    (OracleCircuit.eval (qftCircuit (oracles := oracles) q) (ket x)).ofLp y =
      (Cslib.Quantum.qft (2 ^ q) : Matrix (ZMod (2 ^ q)) (ZMod (2 ^ q)) ℂ)
        (bitstringEquivZMod q y) (bitstringEquivZMod q x) := by
  have : NeZero (2 ^ q) := ⟨by positivity⟩
  -- Step 1: exact action of bitReverseSwapsAux on basis states
  have hswap_ket : ∀ (s : ℕ) (hs : 2 * s ≤ q) (z : Fin q → Bool),
      OracleCircuit.eval (bitReverseSwapsAux (oracles := oracles) q s hs) (ket z) =
        ket (fun i : Fin q ↦
          if i.val < s ∨ q - s ≤ i.val then z ⟨q - 1 - i.val, by omega⟩ else z i) := by
    intro s
    induction s with
    | zero =>
      intro _ z
      simp only [bitReverseSwapsAux, OracleCircuit.eval_nil]
      congr 1; ext i
      have h1 : ¬ (i.val < 0 ∨ q - 0 ≤ i.val) := by omega
      simp only [h1, ↓reduceIte]
    | succ s' ih =>
      intro hs z
      simp only [bitReverseSwapsAux, OracleCircuit.eval_append]
      rw [ih (by omega) z, elem2_swap_eval_ket]
      congr 1; ext i
      by_cases hi1 : i = ⟨q - 1 - s', by omega⟩
      · subst hi1
        rw [Function.update_self]
        have hlo : ¬ (s' < s' ∨ q - s' ≤ s') := by omega
        have hcond : q - 1 - s' < s' + 1 ∨ q - (s' + 1) ≤ q - 1 - s' := Or.inr (by omega)
        simp only [hlo, hcond, ↓reduceIte]
        congr 1
        exact Fin.ext (by dsimp; omega)
      · rw [Function.update_of_ne hi1]
        by_cases hi0 : i = ⟨s', by omega⟩
        · subst hi0
          rw [Function.update_self]
          have hhi : ¬ (q - 1 - s' < s' ∨ q - s' ≤ q - 1 - s') := by omega
          have hcond : s' < s' + 1 ∨ q - (s' + 1) ≤ s' := Or.inl (by omega)
          simp only [hhi, hcond, ↓reduceIte]
        · rw [Function.update_of_ne hi0]
          have hne0 : i.val ≠ s' := fun h ↦ hi0 (Fin.ext h)
          have hne1 : i.val ≠ q - 1 - s' := fun h ↦ hi1 (Fin.ext h)
          have hiff : (i.val < s' ∨ q - s' ≤ i.val) ↔ (i.val < s' + 1 ∨ q - (s' + 1) ≤ i.val) := by
            omega
          simp only [hiff]
  -- Step 2: exact action of qftPhaseLayer on a single wire j
  have hlayer_ket : ∀ (j : ℕ) (hj : j < q) (m : ℕ) (hm : m ≤ j) (z : Fin q → Bool),
      OracleCircuit.eval (qftPhaseLayer (oracles := oracles) q j hj m hm) (ket z) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket (Function.update z ⟨j, hj⟩ false) +
            Complex.exp (2 * Real.pi * Complex.I *
              ((if z ⟨j, hj⟩ then (1 / 2 : ℝ) else 0) +
                ∑ r : Fin m, if z ⟨r.val, by omega⟩ then
                  ((2 : ℝ) ^ (j - r.val + 1))⁻¹ else 0)) •
              ket (Function.update z ⟨j, hj⟩ true)) := by
    intro j hj m
    induction m with
    | zero =>
      intro _ z
      simp only [qftPhaseLayer, elem1_eval_ket, Finset.univ_eq_empty, Finset.sum_empty]
      have hhad : ∀ b c : Bool,
          (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ c) =
            (if b && c then -1 else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
        intro b c; rfl
      rw [hhad, hhad]
      cases hzj : z ⟨j, hj⟩
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul, Complex.ofReal_zero,
          add_zero, mul_zero, Complex.exp_zero, one_smul]
        rw [smul_add]
      · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, one_mul,
          neg_one_mul, Complex.ofReal_zero, add_zero]
        have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
          have h1 : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
            push_cast; ring
          rw [h1, Complex.exp_pi_mul_I]
        rw [hexp, smul_add, smul_smul]
        ring_nf
    | succ m' ih =>
      intro hm z
      simp only [qftPhaseLayer, OracleCircuit.eval_append]
      rw [ih (by omega) z, map_smul, map_add, map_smul, elem2_controlled_eval_ket,
        elem2_controlled_eval_ket]
      have hneq : (⟨m', by omega⟩ : Fin q) ≠ ⟨j, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      rw [Function.update_of_ne hneq, Function.update_of_ne hneq]
      have hph_f : ∀ θ : ℝ,
          OracleCircuit.eval (elem1 (oracles := oracles) (gatePhase θ) ⟨j, hj⟩)
            (ket (Function.update z ⟨j, hj⟩ false)) = ket (Function.update z ⟨j, hj⟩ false) := by
        intro θ
        rw [elem1_eval_ket, Function.update_self, gatePhase_apply, gatePhase_apply]
        simp [funext_iff, Function.update_idem]
      have hph_t : ∀ θ : ℝ,
          OracleCircuit.eval (elem1 (oracles := oracles) (gatePhase θ) ⟨j, hj⟩)
            (ket (Function.update z ⟨j, hj⟩ true)) =
            Complex.exp (Complex.I * (θ : ℂ)) • ket (Function.update z ⟨j, hj⟩ true) := by
        intro θ
        rw [elem1_eval_ket, Function.update_self, gatePhase_apply, gatePhase_apply]
        simp [funext_iff, Function.update_idem]
      rw [hph_f, hph_t]
      congr 1
      have hsum_step :
          (∑ r : Fin (m' + 1), if z ⟨r.val, by omega⟩ then ((2 : ℝ) ^ (j - r.val + 1))⁻¹ else 0) =
          (∑ r : Fin m', if z ⟨r.val, by omega⟩ then ((2 : ℝ) ^ (j - r.val + 1))⁻¹ else 0) +
          (if z ⟨m', by omega⟩ then ((2 : ℝ) ^ (j - m' + 1))⁻¹ else 0) := by
        rw [Fin.sum_univ_castSucc]
        simp
      cases hzm : z ⟨m', by omega⟩
      · simp [hzm, hsum_step]
      · simp only [hzm, ↓reduceIte, smul_smul, hsum_step, Complex.ofReal_add]
        congr 2
        rw [mul_comm (Complex.exp _), ← Complex.exp_add]
        congr 1
        push_cast
        ring
  -- Step 3: induction on s for qftCoreAux q s hs
  have hcore_apply : ∀ (s : ℕ) (hs : s ≤ q) (u : Fin q → Bool),
      (OracleCircuit.eval (qftCoreAux (oracles := oracles) q s hs) (ket x)).ofLp u =
        if ∀ i : Fin q, i.val < q - s → u i = x i then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ s *
            ∏ idx : Fin s,
              Complex.exp (2 * Real.pi * Complex.I *
                ((if u ⟨q - 1 - idx.val, by omega⟩ then (1 : ℝ) else 0) *
                  ∑ m : Fin (q - idx.val),
                    if x ⟨m.val, by omega⟩ then ((2 : ℝ) ^ (q - idx.val - m.val))⁻¹ else 0))
        else 0 := by
    intro s
    induction s with
    | zero =>
      intro _ u
      simp only [qftCoreAux, OracleCircuit.eval_nil, ket_apply, pow_zero, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one, Nat.sub_zero]
      have hiff : (u = x) ↔ ∀ i : Fin q, i.val < q → u i = x i :=
        ⟨fun h i _ ↦ congrFun h i, fun h ↦ funext fun i ↦ h i i.isLt⟩
      simp only [hiff]
    | succ s' ih =>
      intro hs u
      simp only [qftCoreAux, OracleCircuit.eval_append]
      -- Expand state after qftCoreAux q s' as sum over computational basis
      rw [← sum_smul_ket
          (OracleCircuit.eval (qftCoreAux (oracles := oracles) q s' (by omega)) (ket x)),
        map_sum]
      simp only [map_smul]
      simp_rw [hlayer_ket]
      set j := q - 1 - s'
      have hj : j < q := by omega
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, ket_apply]
      -- Only the unique z agreeing with u off wire j and matching x on wire j contributes
      set z₀ : Fin q → Bool := Function.update u ⟨j, hj⟩ (x ⟨j, hj⟩)
      rw [Finset.sum_eq_single z₀]
      · rw [ih (by omega) z₀]
        have hcond_iff : (∀ i : Fin q, i.val < q - s' → z₀ i = x i) ↔
            (∀ i : Fin q, i.val < q - (s' + 1) → u i = x i) := by
          constructor
          · intro h i hi
            have hne : i ≠ ⟨j, hj⟩ := fun heq ↦ by
              have := congrArg Fin.val heq; simp [j] at this; omega
            have h1 := h i (by omega)
            simpa only [z₀, Function.update_of_ne hne] using h1
          · intro h i hi
            by_cases heq : i = ⟨j, hj⟩
            · subst heq; simp [z₀]
            · simp only [z₀, Function.update_of_ne heq]
              have hlt : i.val < q - (s' + 1) := by
                have hne : i.val ≠ j := fun h' ↦ heq (Fin.ext h')
                omega
              exact h i hlt
        by_cases hcond : ∀ i : Fin q, i.val < q - (s' + 1) → u i = x i
        · simp only [eq_true (hcond_iff.mpr hcond), eq_true hcond, ↓reduceIte]
          have huf : (u = Function.update z₀ ⟨j, hj⟩ false) ↔ u ⟨j, hj⟩ = false := by
            simp only [z₀, Function.update_idem]
            exact ⟨fun h ↦ by rw [h, Function.update_self],
              fun h ↦ (Function.update_eq_self_iff.mpr h.symm).symm⟩
          have hut : (u = Function.update z₀ ⟨j, hj⟩ true) ↔ u ⟨j, hj⟩ = true := by
            simp only [z₀, Function.update_idem]
            exact ⟨fun h ↦ by rw [h, Function.update_self],
              fun h ↦ (Function.update_eq_self_iff.mpr h.symm).symm⟩
          dsimp only [j] at huf hut
          simp only [huf, hut]
          have hzm_eq : ∀ r : Fin j, z₀ ⟨r.val, by omega⟩ = x ⟨r.val, by omega⟩ := by
            intro r
            have hne : (⟨r.val, by omega⟩ : Fin q) ≠ ⟨j, hj⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            simp only [z₀, Function.update_of_ne hne]
            exact hcond ⟨r.val, by omega⟩ (by dsimp only [j]; omega)
          have hzj_eq : z₀ ⟨j, hj⟩ = x ⟨j, hj⟩ := Function.update_self _ _ _
          have hsum_j : ((if z₀ ⟨j, hj⟩ then (1 / 2 : ℝ) else 0) +
              ∑ r : Fin j, if z₀ ⟨r.val, by omega⟩ then ((2 : ℝ) ^ (j - r.val + 1))⁻¹ else 0) =
              ∑ m : Fin (q - s'),
                if x ⟨m.val, by omega⟩ then ((2 : ℝ) ^ (q - s' - m.val))⁻¹ else 0 := by
            have hqeq : q - s' = j + 1 := by omega
            have hcast : (∑ m : Fin (q - s'),
                if x ⟨m.val, by omega⟩ then ((2 : ℝ) ^ (q - s' - m.val))⁻¹ else 0) =
                ∑ m : Fin (j + 1),
                  if x ⟨m.val, by omega⟩ then ((2 : ℝ) ^ (j + 1 - m.val))⁻¹ else 0 := by
              refine Fintype.sum_equiv (finCongr hqeq) _ _ fun m ↦ ?_
              simp [hqeq]
            rw [hcast, Fin.sum_univ_castSucc, add_comm]
            congr 1
            · refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hzm_eq r]
              simp [show j + 1 - r.val = j - r.val + 1 by omega]
            · rw [hzj_eq]
              simp only [Fin.val_last, show j + 1 - j = 1 by omega, pow_one, one_div]
          dsimp only [j] at hsum_j
          have hz₀_hi : ∀ idx : Fin s',
              z₀ ⟨q - 1 - idx.val, by omega⟩ = u ⟨q - 1 - idx.val, by omega⟩ := by
            intro idx
            have hne : (⟨q - 1 - idx.val, by omega⟩ : Fin q) ≠ ⟨j, hj⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp only [j] at this; omega
            simp only [z₀, Function.update_of_ne hne]
          simp_rw [hz₀_hi]
          rw [Fin.prod_univ_castSucc, pow_succ]
          simp only [Fin.val_castSucc, Fin.val_last]
          rcases Bool.eq_false_or_eq_true (u ⟨q - 1 - s', by omega⟩) with huj | huj
          · simp only [huj, reduceCtorEq, ↓reduceIte, zero_add, Complex.ofReal_one, one_mul,
              mul_one]
            rw [← Complex.ofReal_add, hsum_j]
            ring
          · simp only [huj, reduceCtorEq, ↓reduceIte, Complex.ofReal_zero, zero_mul, mul_zero,
              Complex.exp_zero, mul_one, add_zero]
            ring
        · simp only [eq_false (fun h ↦ hcond (hcond_iff.mp h)), eq_false hcond, ↓reduceIte,
            zero_mul]
      · intro z _ hz_ne
        by_cases hoff : ∀ i : Fin q, i ≠ ⟨j, hj⟩ → z i = u i
        · have hzj_ne : z ⟨j, hj⟩ ≠ x ⟨j, hj⟩ := by
            intro hxj
            apply hz_ne
            ext i
            by_cases hi : i = ⟨j, hj⟩
            · subst hi; simp [z₀, hxj]
            · simp only [hoff i hi, z₀, Function.update_of_ne hi]
          have hfail : ¬ (∀ i : Fin q, i.val < q - s' → z i = x i) := by
            intro hall
            exact hzj_ne (hall ⟨j, hj⟩ (by dsimp only [j]; omega))
          rw [ih (by omega) z]
          simp only [eq_false hfail, ↓reduceIte, zero_mul]
        · push Not at hoff
          obtain ⟨i, hi_ne, hzi_ne⟩ := hoff
          have hne_f : u ≠ Function.update z ⟨j, hj⟩ false := by
            intro heq; apply hzi_ne; rw [heq, Function.update_of_ne hi_ne]
          have hne_t : u ≠ Function.update z ⟨j, hj⟩ true := by
            intro heq; apply hzi_ne; rw [heq, Function.update_of_ne hi_ne]
          dsimp only [j] at hne_f hne_t
          simp [hne_f, hne_t]
      · intro h; exact absurd (Finset.mem_univ z₀) h
  -- Step 4: compose qftCoreAux q q with bitReverseSwapsAux q (q / 2)
  have hrev_inv : ∀ z : Fin q → Bool,
      (fun i : Fin q ↦ if i.val < q / 2 ∨ q - q / 2 ≤ i.val then
        z ⟨q - 1 - i.val, by omega⟩ else z i) =
      fun i : Fin q ↦ z ⟨q - 1 - i.val, by omega⟩ := by
    intro z; ext i
    split_ifs with h
    · rfl
    · have hmid : q - 1 - i.val = i.val := by omega
      congr 1; exact Fin.ext hmid.symm
  unfold qftCircuit
  rw [OracleCircuit.eval_append,
    ← sum_smul_ket (OracleCircuit.eval (qftCoreAux (oracles := oracles) q q le_rfl) (ket x)),
    map_sum]
  simp only [map_smul, hswap_ket (q / 2) (by omega), hrev_inv]
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  set yrev : Fin q → Bool := fun i : Fin q ↦ y ⟨q - 1 - i.val, by omega⟩
  rw [Finset.sum_eq_single yrev]
  · have hyrev_back : (fun i : Fin q ↦ yrev ⟨q - 1 - i.val, by omega⟩) = y := by
      ext i
      simp only [yrev]
      congr 1; exact Fin.ext (by dsimp; omega)
    simp only [hyrev_back, ↓reduceIte, mul_one, hcore_apply q le_rfl yrev]
    have hvac : ∀ i : Fin q, i.val < q - q → yrev i = x i := fun i hi ↦ by omega
    simp only [eq_true hvac, ↓reduceIte]
    rw [Cslib.Quantum.qft_apply_eq_exp, bitstringEquivZMod_val, bitstringEquivZMod_val]
    have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ q = ((Real.sqrt ((2 ^ q : ℕ) : ℝ))⁻¹ : ℂ) := by
      have hsq : ∀ n : ℕ, Real.sqrt 2 ^ n = Real.sqrt ((2 ^ n : ℕ) : ℝ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih, pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity)]
      rw [← Complex.ofReal_pow, inv_pow, hsq q, Complex.ofReal_inv]
    rw [hsqrt, div_eq_inv_mul]
    congr 1
    rw [← Complex.exp_sum]
    -- Show the phase sum differs from `X * Y / 2^q` by an integer.
    have hprod_expand : ((bitstringToNat y : ℂ) * (bitstringToNat x : ℂ)) / ((2 ^ q : ℕ) : ℂ) =
        ∑ r : Fin q, ∑ m : Fin q,
          (if y r then (1 : ℂ) else 0) * (if x m then (1 : ℂ) else 0) *
            ((2 : ℂ) ^ r.val * (2 : ℂ) ^ m.val / (2 : ℂ) ^ q) := by
      simp_rw [bitstringToNat_apply]
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    have hinner_sum :
        (∑ idx : Fin q, 2 * Real.pi * Complex.I *
          (((if yrev ⟨q - 1 - idx.val, by omega⟩ then (1 : ℝ) else 0) *
            ∑ m : Fin (q - idx.val),
              if x ⟨m.val, by omega⟩ then ((2 : ℝ) ^ (q - idx.val - m.val))⁻¹ else 0 : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I *
          ∑ r : Fin q, ∑ m : Fin q,
            if r.val + m.val < q then
              (if y r then (1 : ℂ) else 0) * (if x m then (1 : ℂ) else 0) *
                ((2 : ℂ) ^ r.val * (2 : ℂ) ^ m.val / (2 : ℂ) ^ q)
            else 0 := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hyr : yrev ⟨q - 1 - r.val, by omega⟩ = y r := by
        simp only [yrev]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hyr]
      push_cast
      rw [Finset.mul_sum]
      have hsub : (∑ m : Fin q, if r.val + m.val < q then
            (if y r then (1 : ℂ) else 0) * (if x m then (1 : ℂ) else 0) *
              ((2 : ℂ) ^ r.val * (2 : ℂ) ^ m.val / (2 : ℂ) ^ q) else 0) =
          ∑ m : Fin (q - r.val),
            (if y r then (1 : ℂ) else 0) * (if x ⟨m.val, by omega⟩ then (1 : ℂ) else 0) *
              (((2 : ℂ) ^ (q - r.val - m.val))⁻¹) := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_nbij (fun m : Fin (q - r.val) ↦ (⟨m.val, by omega⟩ : Fin q))
          (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_ ?_
        · intro m hm
          have hlt : r.val + m.val < q := (Finset.mem_filter.mp hm).2
          exact ⟨⟨m.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro m _
          congr 1
          have hexp : (2 : ℂ) ^ r.val * (2 : ℂ) ^ m.val * (2 : ℂ) ^ (q - r.val - m.val) =
              (2 : ℂ) ^ q := by
            rw [← pow_add, ← pow_add]
            congr 1; omega
          field_simp [pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)]
          rw [← hexp]; ring
      rw [hsub]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    have hdiff_nat : ∃ K : ℕ,
        ((bitstringToNat y : ℂ) * (bitstringToNat x : ℂ)) / ((2 ^ q : ℕ) : ℂ) -
        ∑ r : Fin q, ∑ m : Fin q,
          (if r.val + m.val < q then
            (if y r then (1 : ℂ) else 0) * (if x m then (1 : ℂ) else 0) *
              ((2 : ℂ) ^ r.val * (2 : ℂ) ^ m.val / (2 : ℂ) ^ q) else 0) = (K : ℂ) := by
      refine ⟨∑ r : Fin q, ∑ m : Fin q,
          if q ≤ r.val + m.val then
            (if y r then 1 else 0) * (if x m then 1 else 0) * 2 ^ (r.val + m.val - q) else 0, ?_⟩
      rw [hprod_expand, ← Finset.sum_sub_distrib]
      push_cast
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hlt : r.val + m.val < q
      · have hge : ¬ (q ≤ r.val + m.val) := by omega
        simp [hlt, hge]
      · have hge : q ≤ r.val + m.val := by omega
        simp only [hlt, hge, ↓reduceIte, sub_zero]
        have hexp : (2 : ℂ) ^ r.val * (2 : ℂ) ^ m.val =
            (2 : ℂ) ^ (r.val + m.val - q) * (2 : ℂ) ^ q := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hexp, mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))]
    obtain ⟨K, hK⟩ := hdiff_nat
    have hexp_eq : 2 * Real.pi * Complex.I * (bitstringToNat y : ℂ) * (bitstringToNat x : ℂ) /
        ((2 ^ q : ℕ) : ℂ) =
        (∑ idx : Fin q, 2 * Real.pi * Complex.I *
          (((if yrev ⟨q - 1 - idx.val, by omega⟩ then (1 : ℝ) else 0) *
            ∑ m : Fin (q - idx.val),
              if x ⟨m.val, by omega⟩ then ((2 : ℝ) ^ (q - idx.val - m.val))⁻¹ else 0 : ℝ) : ℂ)) +
        (K : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hinner_sum]
      have h1 : 2 * Real.pi * Complex.I * (bitstringToNat y : ℂ) * (bitstringToNat x : ℂ) /
          ((2 ^ q : ℕ) : ℂ) =
          2 * Real.pi * Complex.I *
            (((bitstringToNat y : ℂ) * (bitstringToNat x : ℂ)) / ((2 ^ q : ℕ) : ℂ)) := by ring
      rw [h1]
      linear_combination (2 * Real.pi * Complex.I) * hK
    rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    simp only [Complex.ofReal_mul]
  · intro u _ hne
    have hne' : y ≠ fun i : Fin q ↦ u ⟨q - 1 - i.val, by omega⟩ := by
      intro heq; apply hne; ext i
      have hi := congrFun heq ⟨q - 1 - i.val, by omega⟩
      simp only [yrev] at hi ⊢
      have hidx : (⟨q - 1 - (q - 1 - i.val), by omega⟩ : Fin q) = i := by ext; simp; omega
      rw [hidx] at hi
      exact hi.symm
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ yrev) h

end Papers.arxiv_2212_13969
