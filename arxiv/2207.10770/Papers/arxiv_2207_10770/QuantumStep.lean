module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Çalıkyılmaz, Sadi Turgut, "Quantum
   search in sets with prior knowledge", arXiv:2207.10770, https://arxiv.org/abs/2207.10770.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2207_10770.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1: Quantum Search Step Mechanics and Born Probabilities

Formalizes Section 2.1 (`main.tex:110-168`) of Umut Çalıkyılmaz and Sadi Turgut,
*"Quantum search in sets with prior knowledge"* (`arXiv:2207.10770`).

## Main results

* `Papers.arxiv_2207_10770.norm_nonSolutionState_eq_one` and
  `Papers.arxiv_2207_10770.initialState_eq_decomp`: unit norm and orthogonal decomposition of
  the initial state into `|s⟩` and `|ns⟩` (Eq. (2), `main.tex:124`).
* `Papers.arxiv_2207_10770.reflectionOp_conj_of_prepare`: Footnote 1 (`main.tex:135`)
  conjugation identity `R_ψ = G (I - 2|v⟩⟨v|) G†` for a state-preparation unitary `G`.
* `Papers.arxiv_2207_10770.groverIterate_apply_plane` and
  `Papers.arxiv_2207_10770.groverIterate_pow_initialState`: invariant 2D plane spanned by `|s⟩`
  and `|ns⟩` and exact state after `m` iterations of `G = R_ψ O` (`main.tex:137-144`), tracking
  the explicit `(-1)^m` global phase from `R_ψ = I - 2|ψ⟩⟨ψ|`.
* `Papers.arxiv_2207_10770.amplitude_eq_sin_finalAngle_div`: recovering `c_i` from `θ_i`
  (Eq. (7), `main.tex:148,167`).
* `Papers.arxiv_2207_10770.stepSuccessProb_eq_sin_sq` and
  `Papers.arxiv_2207_10770.stepFailProb_eq_cos_sq`: Born-rule success and failure probabilities
  `sin² θ_i` and `cos² θ_i` (Eqs. (8)–(9), `main.tex:155-165`), valid for all
  normalized real nonnegative amplitudes including the boundary values `c_i = 0` and `c_i = 1`.
* `Papers.arxiv_2207_10770.uniform_grover_success_baseline`: bridge to upstream
  `Cslib.Quantum.grover_success` for uniform amplitudes (`main.tex:100,196`).
-/

public section

namespace Papers.arxiv_2207_10770

open Finset Real
open scoped InnerProductSpace

noncomputable section

/-! ### Decomposition into Solution and Non-Solution States -/

/-- Squared norm of `nonSolutionState c s` is `1` whenever `c` is normalized and `c s ^ 2 < 1`
(Eq. (2), `main.tex:124`). -/
theorem norm_sq_nonSolutionState {N : ℕ} {c : Fin N → ℝ} (hc : ∑ i : Fin N, c i ^ 2 = 1)
    {s : Fin N} (hs : c s ^ 2 < 1) :
    ‖nonSolutionState c s‖ ^ 2 = 1 := by
  have hpos : 0 < 1 - c s ^ 2 := sub_pos.mpr hs
  have hsum_erase : ∑ i ∈ Finset.univ.erase s, c i ^ 2 = 1 - c s ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ c i ^ 2) (Finset.mem_univ s)
    linarith
  rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    nonSolutionState_ofLp_self, norm_zero, zero_pow two_ne_zero, zero_add]
  have hterm :
      ∑ i ∈ Finset.univ.erase s, ‖(nonSolutionState c s).ofLp i‖ ^ 2 =
        (1 - c s ^ 2)⁻¹ * ∑ i ∈ Finset.univ.erase s, c i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [nonSolutionState_ofLp_ne c (Finset.ne_of_mem_erase hi), Complex.norm_real,
      Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
  rw [hterm, hsum_erase, inv_mul_cancel₀ hpos.ne']

/-- Unit norm `‖|ns⟩‖ = 1` of the non-solution state (Eq. (2), `main.tex:124`). -/
theorem norm_nonSolutionState_eq_one {N : ℕ} {c : Fin N → ℝ} (hc : ∑ i : Fin N, c i ^ 2 = 1)
    {s : Fin N} (hs : c s ^ 2 < 1) :
    ‖nonSolutionState c s‖ = 1 := by
  have hsq := norm_sq_nonSolutionState hc hs
  nlinarith [norm_nonneg (nonSolutionState c s)]

/-- Decomposition `|ψ⟩ = c_s |s⟩ + √(1 - c_s²) |ns⟩` (`main.tex:124,137`). -/
theorem initialState_eq_decomp {N : ℕ} (c : Fin N → ℝ) {s : Fin N} (hs : c s ^ 2 < 1) :
    initialState c =
      (c s : ℂ) • Cslib.Quantum.ket s +
        (Real.sqrt (1 - c s ^ 2) : ℂ) • nonSolutionState c s := by
  have hsqrt_ne : Real.sqrt (1 - c s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr hs)).ne'
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, initialState_ofLp,
    Cslib.Quantum.ket_apply]
  by_cases his : i = s
  · subst his
    simp [nonSolutionState_ofLp_self]
  · simp only [his, ↓reduceIte, nonSolutionState_ofLp_ne c his]
    have hmul : Real.sqrt (1 - c s ^ 2) * ((Real.sqrt (1 - c s ^ 2))⁻¹ * c i) = c i := by
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
    simp only [mul_zero, zero_add]
    exact_mod_cast hmul.symm

/-- `sin(initialAngle c s) = c s` for `c s ∈ [-1, 1]`. -/
theorem sin_initialAngle {N : ℕ} {c : Fin N → ℝ} {s : Fin N}
    (hlo : -1 ≤ c s) (hhi : c s ≤ 1) :
    Real.sin (initialAngle c s) = c s := by
  rw [initialAngle_eq_arcsin]
  exact Real.sin_arcsin hlo hhi

/-- `cos(initialAngle c s) = √(1 - c s ^ 2)`. -/
theorem cos_initialAngle {N : ℕ} (c : Fin N → ℝ) (s : Fin N) :
    Real.cos (initialAngle c s) = Real.sqrt (1 - c s ^ 2) := by
  rw [initialAngle_eq_arcsin]
  exact Real.cos_arcsin (c s)

/-- Eq. (5) (`main.tex:139`): `φ_s = arcsin |⟨ψ | s⟩| = arcsin c_s` for `0 ≤ c s`. -/
theorem initialAngle_eq_arcsin_norm_inner {N : ℕ} {c : Fin N → ℝ} {s : Fin N} (h0 : 0 ≤ c s) :
    initialAngle c s = Real.arcsin ‖⟪initialState c, Cslib.Quantum.ket s⟫_ℂ‖ := by
  have hinner : ⟪initialState c, Cslib.Quantum.ket s⟫_ℂ = (c s : ℂ) := by
    rw [← inner_conj_symm, inner_ket_initialState, Complex.conj_ofReal]
  rw [initialAngle_eq_arcsin, hinner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]

/-- Trigonometric form `|ψ⟩ = sin φ_s |s⟩ + cos φ_s |ns⟩` of the initial state
(`main.tex:137-139`). -/
theorem initialState_eq_sin_cos {N : ℕ} {c : Fin N → ℝ} {s : Fin N}
    (h0 : 0 ≤ c s) (h1 : c s < 1) :
    initialState c =
      (Real.cos (initialAngle c s) : ℂ) • nonSolutionState c s +
        (Real.sin (initialAngle c s) : ℂ) • Cslib.Quantum.ket s := by
  have hsq : c s ^ 2 < 1 := by nlinarith
  rw [initialState_eq_decomp c hsq, add_comm,
    sin_initialAngle (by linarith) h1.le, cos_initialAngle]

/-- Recovering `c_i` from `θ_i` via Eq. (7) (`\label{restoreci}`, `main.tex:148,167`):
`sin(θ_i / (2m + 1)) = c_i`. -/
theorem amplitude_eq_sin_finalAngle_div {N : ℕ} (m : ℕ) {c : Fin N → ℝ} {i : Fin N}
    (hlo : -1 ≤ c i) (hhi : c i ≤ 1) :
    Real.sin (finalAngle m c i / (2 * (m : ℝ) + 1)) = c i := by
  have hpos : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  rw [finalAngle_eq_mul_arcsin, mul_div_cancel_left₀ _ hpos, Real.sin_arcsin hlo hhi]

/-! ### Oracle, Reflection Conjugation (Footnote 1), and 2D Plane Rotation -/

/-- The oracle flips the sign of `|s⟩`. -/
@[simp]
theorem oracleOp_ket_self {N : ℕ} (s : Fin N) :
    oracleOp s (Cslib.Quantum.ket s) = -Cslib.Quantum.ket s := by
  rw [oracleOp_apply, inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket]
  simp [two_smul]

/-- The oracle fixes `|ns⟩`. -/
@[simp]
theorem oracleOp_nonSolutionState {N : ℕ} (c : Fin N → ℝ) (s : Fin N) :
    oracleOp s (nonSolutionState c s) = nonSolutionState c s := by
  rw [oracleOp_apply, inner_ket_nonSolutionState_self]
  simp

/-- In the 2D plane spanned by `|ns⟩` and `|s⟩`, `O` reflects with respect to `|ns⟩`
(`main.tex:137`). -/
theorem oracleOp_apply_plane {N : ℕ} (c : Fin N → ℝ) (s : Fin N) (α : ℝ) :
    oracleOp s
        ((Real.cos α : ℂ) • nonSolutionState c s + (Real.sin α : ℂ) • Cslib.Quantum.ket s) =
      (Real.cos α : ℂ) • nonSolutionState c s - (Real.sin α : ℂ) • Cslib.Quantum.ket s := by
  rw [map_add, map_smul, map_smul, oracleOp_nonSolutionState, oracleOp_ket_self, smul_neg,
    sub_eq_add_neg]

/-- Footnote 1 (`main.tex:135`): if a unitary operator `G` prepares `|ψ⟩ = G |v⟩` from a unit
reference state `|v⟩` (such as `|0⟩`), then `R_ψ = G (I - 2|v⟩⟨v|) G†`. -/
theorem reflectionOp_conj_of_prepare {N : ℕ}
    (G : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    {v ψ : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) (hG : G v = ψ) :
    reflectionOp ψ = G.symm.trans ((reflectionOp v).trans G) := by
  have hψ : ‖ψ‖ = 1 := by rw [← hG, G.norm_map, hv]
  refine LinearIsometryEquiv.ext fun ξ ↦ ?_
  change reflectionOp ψ ξ = G (reflectionOp v (G.symm ξ))
  rw [reflectionOp_apply hψ, reflectionOp_apply hv, map_sub, map_smul, hG,
    G.apply_symm_apply]
  have hinner : ⟪v, G.symm ξ⟫_ℂ = ⟪ψ, ξ⟫_ℂ := by
    rw [← G.inner_map_map v (G.symm ξ), hG, G.apply_symm_apply]
  rw [hinner]

/-- Pointwise form of Footnote 1 (`main.tex:135`):
`R_ψ |ξ⟩ = G (R_v (G† |ξ⟩))` whenever `G |v⟩ = |ψ⟩`. -/
theorem reflectionOp_apply_conj_of_prepare {N : ℕ}
    (G : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    {v ψ : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = 1) (hG : G v = ψ)
    (ξ : EuclideanSpace ℂ (Fin N)) :
    reflectionOp ψ ξ = G (reflectionOp v (G.symm ξ)) := by
  rw [reflectionOp_conj_of_prepare G hv hG]
  rfl

private lemma trig_cos_plane_step (α φ : ℝ) :
    Real.cos α - 2 * Real.cos (α + φ) * Real.cos φ = -Real.cos (α + 2 * φ) := by
  have hsub := Real.cos_sub (α + φ) φ
  rw [add_sub_cancel_right] at hsub
  have hadd := Real.cos_add (α + φ) φ
  rw [show α + φ + φ = α + 2 * φ by ring] at hadd
  linarith

private lemma trig_sin_plane_step (α φ : ℝ) :
    -Real.sin α - 2 * Real.cos (α + φ) * Real.sin φ = -Real.sin (α + 2 * φ) := by
  have hsub := Real.sin_sub (α + φ) φ
  rw [add_sub_cancel_right] at hsub
  have hadd := Real.sin_add (α + φ) φ
  rw [show α + φ + φ = α + 2 * φ by ring] at hadd
  linarith

/-- Action of a single Grover iterate `G = R_ψ O` on the 2D plane spanned by `|ns⟩` and `|s⟩`
(`main.tex:137-140`): it rotates the ray by `2 φ_s` with global phase `-1` (resulting from the
convention `R_ψ = I - 2|ψ⟩⟨ψ|`). -/
theorem groverIterate_apply_plane {N : ℕ} {c : Fin N → ℝ} (hc : ∑ i : Fin N, c i ^ 2 = 1)
    {s : Fin N} (h0 : 0 ≤ c s) (h1 : c s < 1) (α : ℝ) :
    groverIterate c s
        ((Real.cos α : ℂ) • nonSolutionState c s + (Real.sin α : ℂ) • Cslib.Quantum.ket s) =
      -((Real.cos (α + 2 * initialAngle c s) : ℂ) • nonSolutionState c s +
        (Real.sin (α + 2 * initialAngle c s) : ℂ) • Cslib.Quantum.ket s) := by
  set φ := initialAngle c s
  set ns := nonSolutionState c s
  set ks := Cslib.Quantum.ket s
  have hsq : c s ^ 2 < 1 := by nlinarith
  have hψnorm : ‖initialState c‖ = 1 := norm_initialState_eq_one hc
  have hnsnorm : ‖ns‖ = 1 := norm_nonSolutionState_eq_one hc hsq
  have hψ : initialState c = (Real.cos φ : ℂ) • ns + (Real.sin φ : ℂ) • ks :=
    initialState_eq_sin_cos h0 h1
  have hinner :
      ⟪initialState c, (Real.cos α : ℂ) • ns - (Real.sin α : ℂ) • ks⟫_ℂ =
        (Real.cos (α + φ) : ℂ) := by
    rw [hψ, inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_nonSolutionState_ket_self, inner_ket_nonSolutionState_self,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnsnorm, Cslib.Quantum.norm_ket]
    simp only [Complex.conj_ofReal, mul_zero, sub_zero, zero_sub, Real.cos_add]
    push_cast
    ring
  rw [groverIterate_apply, oracleOp_apply_plane, reflectionOp_apply hψnorm, hinner, hψ]
  have hcoeff_ns :
      (Real.cos α : ℂ) - 2 * (Real.cos (α + φ) : ℂ) * (Real.cos φ : ℂ) =
        -(Real.cos (α + 2 * φ) : ℂ) := by
    exact_mod_cast trig_cos_plane_step α φ
  have hcoeff_ks :
      -(Real.sin α : ℂ) - 2 * (Real.cos (α + φ) : ℂ) * (Real.sin φ : ℂ) =
        -(Real.sin (α + 2 * φ) : ℂ) := by
    exact_mod_cast trig_sin_plane_step α φ
  calc
    (Real.cos α : ℂ) • ns - (Real.sin α : ℂ) • ks -
        (2 * (Real.cos (α + φ) : ℂ)) • ((Real.cos φ : ℂ) • ns + (Real.sin φ : ℂ) • ks)
      = ((Real.cos α : ℂ) - 2 * (Real.cos (α + φ) : ℂ) * (Real.cos φ : ℂ)) • ns +
          (-(Real.sin α : ℂ) - 2 * (Real.cos (α + φ) : ℂ) * (Real.sin φ : ℂ)) • ks := by
        rw [smul_add, smul_smul, smul_smul, sub_smul, sub_smul, neg_smul]
        abel
    _ = -((Real.cos (α + 2 * φ) : ℂ) • ns + (Real.sin (α + 2 * φ) : ℂ) • ks) := by
        rw [hcoeff_ns, hcoeff_ks, neg_smul, neg_smul, neg_add]

/-- Exact state after `m` Grover iterations starting from `|ψ⟩` (`main.tex:141-144`):
`G^m |ψ⟩ = (-1)^m (cos((2m + 1) φ_s) |ns⟩ + sin((2m + 1) φ_s) |s⟩)`. -/
theorem groverIterate_pow_initialState {N : ℕ} {c : Fin N → ℝ} (hc : ∑ i : Fin N, c i ^ 2 = 1)
    {s : Fin N} (h0 : 0 ≤ c s) (h1 : c s < 1) (m : ℕ) :
    (groverIterate c s ^ m) (initialState c) =
      (-1 : ℂ) ^ m •
        ((Real.cos (finalAngle m c s) : ℂ) • nonSolutionState c s +
          (Real.sin (finalAngle m c s) : ℂ) • Cslib.Quantum.ket s) := by
  induction m with
  | zero =>
    rw [groverIterate_pow_zero_apply, pow_zero, one_smul, finalAngle_zero]
    exact initialState_eq_sin_cos h0 h1
  | succ m ih =>
    rw [groverIterate_pow_succ_apply, ih, map_smul, groverIterate_apply_plane hc h0 h1,
      smul_neg, ← neg_one_smul ℂ, smul_smul, ← pow_succ', ← finalAngle_succ]

private lemma sin_odd_mul_pi_div_two (m : ℕ) :
    Real.sin ((2 * (m : ℝ) + 1) * (Real.pi / 2)) = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp [Real.sin_pi_div_two]
  | succ m ih =>
    have harg :
        (2 * ((m + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2) =
          (2 * (m : ℝ) + 1) * (Real.pi / 2) + Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_add_pi, ih, pow_succ]
    ring

private lemma initialState_eq_ket_of_amplitude_eq_one {N : ℕ} {c : Fin N → ℝ}
    (hc : ∑ i : Fin N, c i ^ 2 = 1) {s : Fin N} (hs : c s = 1) :
    initialState c = Cslib.Quantum.ket s := by
  have hsum_erase : ∑ i ∈ Finset.univ.erase s, c i ^ 2 = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ c i ^ 2) (Finset.mem_univ s)
    rw [hs, one_pow] at hsplit
    linarith
  have hzero : ∀ i ∈ Finset.univ.erase s, c i = 0 := by
    intro i hi
    have hsq :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (c k)).mp hsum_erase i hi
    exact sq_eq_zero_iff.mp hsq
  ext i
  rw [initialState_ofLp, Cslib.Quantum.ket_apply]
  by_cases his : i = s
  · subst his
    simp [hs]
  · simp [his, hzero i (Finset.mem_erase.mpr ⟨his, Finset.mem_univ i⟩)]

/-- Exact solution amplitude `⟨i | G^m | ψ⟩ = (-1)^m sin θ_i` for all normalized nonnegative
real amplitudes `c` (including the boundary values `c i = 0` and `c i = 1`). -/
theorem inner_ket_groverIterate_pow_initialState {N : ℕ} {c : Fin N → ℝ}
    (hc_nonneg : ∀ k : Fin N, 0 ≤ c k) (hc_norm : ∑ k : Fin N, c k ^ 2 = 1)
    (i : Fin N) (m : ℕ) :
    ⟪Cslib.Quantum.ket i, (groverIterate c i ^ m) (initialState c)⟫_ℂ =
      (-1 : ℂ) ^ m * (Real.sin (finalAngle m c i) : ℂ) := by
  have hsq_le : c i ^ 2 ≤ 1 := by
    have hterm := Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k)) (Finset.mem_univ i)
    linarith
  have hci_le : c i ≤ 1 := by nlinarith [hc_nonneg i]
  rcases lt_or_eq_of_le hci_le with hlt | heq
  · rw [groverIterate_pow_initialState hc_norm (hc_nonneg i) hlt m, inner_smul_right,
      inner_add_right, inner_smul_right, inner_smul_right, inner_ket_nonSolutionState_self,
      inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket]
    simp
  · have hψ : initialState c = Cslib.Quantum.ket i :=
      initialState_eq_ket_of_amplitude_eq_one hc_norm heq
    have hfixed : ∀ k : ℕ, (groverIterate c i ^ k) (Cslib.Quantum.ket i) = Cslib.Quantum.ket i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [groverIterate_pow_succ_apply, ih, groverIterate_apply, oracleOp_ket_self, hψ,
          reflectionOp_apply (Cslib.Quantum.norm_ket i), inner_neg_right,
          inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket]
        simp [two_smul]
    rw [hψ, hfixed m, inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket,
      finalAngle_eq_mul_arcsin, heq, Real.arcsin_one, sin_odd_mul_pi_div_two]
    push_cast
    rw [← mul_pow]
    norm_num

/-- Eq. (8) (`\label{succprob}`, `main.tex:155-156`):
`P^{(j)}(succ | i) = |⟨i | (G^{(j)})^{m^{(j)}} | ψ^{(j)}⟩|² = sin² θ_i^{(j)}`. -/
theorem stepSuccessProb_eq_sin_sq {N : ℕ} (m : ℕ) {c : Fin N → ℝ}
    (hc_nonneg : ∀ k : Fin N, 0 ≤ c k) (hc_norm : ∑ k : Fin N, c k ^ 2 = 1) (i : Fin N) :
    stepSuccessProb m c i = Real.sin (finalAngle m c i) ^ 2 := by
  rw [stepSuccessProb_eq_norm_inner_sq,
    inner_ket_groverIterate_pow_initialState hc_nonneg hc_norm i m, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Eq. (9) (`main.tex:163-164`):
`P^{(j)}(fail | i) = 1 - P^{(j)}(succ | i) = cos² θ_i^{(j)}`. -/
theorem stepFailProb_eq_cos_sq {N : ℕ} (m : ℕ) {c : Fin N → ℝ}
    (hc_nonneg : ∀ k : Fin N, 0 ≤ c k) (hc_norm : ∑ k : Fin N, c k ^ 2 = 1) (i : Fin N) :
    stepFailProb m c i = Real.cos (finalAngle m c i) ^ 2 := by
  rw [stepFailProb_eq_one_sub, stepSuccessProb_eq_sin_sq m hc_nonneg hc_norm i]
  linarith [Real.sin_sq_add_cos_sq (finalAngle m c i)]

/-- Computational-basis PMF evaluation via `Cslib.Quantum.measure`: measuring `G^m |ψ⟩` yields
the marked index `i` with `ENNReal` probability `ofReal (sin² θ_i)`. -/
theorem measure_groverIterate_pow_apply {N : ℕ} (m : ℕ) {c : Fin N → ℝ}
    (hc_nonneg : ∀ k : Fin N, 0 ≤ c k) (hc_norm : ∑ k : Fin N, c k ^ 2 = 1) (i : Fin N) :
    Cslib.Quantum.measure ((groverIterate c i ^ m) (initialState c))
        (by rw [LinearIsometryEquiv.norm_map, norm_initialState_eq_one hc_norm]) i =
      ENNReal.ofReal (Real.sin (finalAngle m c i) ^ 2) := by
  rw [Cslib.Quantum.measure_apply, ← stepSuccessProb_eq_sin_sq m hc_nonneg hc_norm i,
    stepSuccessProb_eq_measureProb, Cslib.Quantum.measureProb, Finset.sum_singleton]

/-! ### Connection to Upstream Standard Grover (`Cslib.Quantum.Grover`) -/

/-- Uniform initial amplitudes `c_i = 1 / √N` of standard Grover's algorithm (`main.tex:96,196`). -/
def uniformAmplitudes (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ (Real.sqrt N)⁻¹

/-- Uniform amplitudes are nonnegative. -/
theorem uniformAmplitudes_nonneg (N : ℕ) (i : Fin N) :
    0 ≤ uniformAmplitudes N i := by
  simp [uniformAmplitudes]

/-- Uniform amplitudes satisfy `∑_i c_i² = 1` for `0 < N`. -/
theorem sum_sq_uniformAmplitudes {N : ℕ} (hN : 0 < N) :
    ∑ i : Fin N, uniformAmplitudes N i ^ 2 = 1 := by
  simp only [uniformAmplitudes, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- For uniform amplitudes, the initial angle `φ_i` coincides with `Cslib.Quantum.groverAngle N`. -/
theorem initialAngle_uniformAmplitudes (N : ℕ) (i : Fin N) :
    initialAngle (uniformAmplitudes N) i = Cslib.Quantum.groverAngle N := by
  rw [initialAngle_eq_arcsin, uniformAmplitudes, Cslib.Quantum.groverAngle]

/-- For uniform amplitudes on `N ≥ 2` elements, `stepSuccessProb` agrees identically with
`Cslib.Quantum.regProb` of upstream `Cslib.Quantum.grover`. -/
theorem stepSuccessProb_uniformAmplitudes_eq_regProb_grover {N : ℕ} (hN : 2 ≤ N)
    (i : Fin N) (m : ℕ) :
    stepSuccessProb m (uniformAmplitudes N) i =
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover N) (Cslib.Quantum.uniform N)
          (Cslib.Quantum.marked i) m) i := by
  rw [stepSuccessProb_eq_sin_sq m (uniformAmplitudes_nonneg N)
    (sum_sq_uniformAmplitudes (by omega)) i, Cslib.Quantum.regProb_run_grover hN i m,
    finalAngle_eq_mul_initialAngle, initialAngle_uniformAmplitudes]

/-- Exact Grover baseline from `Cslib.Quantum.grover_success` (`main.tex:100,196`): with
`T = ⌊π / (4 * groverAngle N)⌋ ≤ (π / 4) √N` iterations from uniform amplitudes, the marked
solution is found with probability at least `1 - 1 / N`. -/
theorem uniform_grover_success_baseline {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
        stepSuccessProb ⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ (uniformAmplitudes N) i ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ : ℝ) ≤ groverFinalIters N := by
  have h := Cslib.Quantum.grover_success hN i
  rw [← stepSuccessProb_uniformAmplitudes_eq_regProb_grover hN i] at h
  refine ⟨h.1, ?_⟩
  rw [groverFinalIters_eq]
  simpa [mul_div_assoc, div_mul_eq_mul_div] using h.2

end

end Papers.arxiv_2207_10770
