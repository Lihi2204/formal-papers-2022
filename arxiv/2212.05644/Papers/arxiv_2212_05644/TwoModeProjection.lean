module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05644.EnvelopeBlowUp
public import Papers.arxiv_2212_05644.NonlinearDisorder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact Two-Mode Projection, Homogeneous Positivity, and Disordered Blow-Up Witnesses

Formalization of the exact two-mode DST-I projection of the nonlinear-only disordered FPUT-`α`
system onto `Papers.arxiv_2212_05644.TwoModeCoeffs`, closed-form homogeneous (`v = 1`) coupling
identities proving strict positivity of `(Atilde, Btilde)`, and concrete `N = 3`, `τ = 20`
tolerance witnesses exhibiting coupling sign reversal `Atilde > 0 > Btilde` and finite-time
maximal envelope blow-up from Sections 3 and 4.1–4.2 of Zulkarnain, H. Susanto, and
C. G. Antonopoulos, *Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou
Lattices* (`arXiv:2212.05644v1`).

## Main declarations

* `Papers.arxiv_2212_05644.twoModeDetuning`,
  `Papers.arxiv_2212_05644.twoModeDetuning_neg`,
  `Papers.arxiv_2212_05644.twoModeDetuning_ne_zero`,
  `Papers.arxiv_2212_05644.twoModeCoeffsOfNonlinDisorder`,
  `Papers.arxiv_2212_05644.toNormalMode_nonlinDisorderNonlinearForce_twoMode`,
  `Papers.arxiv_2212_05644.isNonlinDisorderNormalSol_twoMode_iff`: 1:2 frequency detuning and
  exact two-mode Galerkin projection of the nonlinear-only disordered normal-mode system.
* `Papers.arxiv_2212_05644.twoModeCoeffsOfNonlinDisorder_one_A3_eq`,
  `Papers.arxiv_2212_05644.rawB1_one_eq`,
  `Papers.arxiv_2212_05644.envelopeCoeffsOfNonlinDisorder_one_pos`: closed-form homogeneous
  couplings (`A₃ = 2 B₁`) and strict positivity `0 < Atilde`, `0 < Btilde` for all `N ≥ 2` and
  `α > 0`.
* `Papers.arxiv_2212_05644.disorder_sign_reversal_witness`,
  `Papers.arxiv_2212_05644.disorder_blowup_regime_witness`,
  `Papers.arxiv_2212_05644.disorder_maximal_blowup_witness`: concrete `N = 3`, `τ = 20`
  tolerance profile (`v₀ = ![4 / 5, 6 / 5, 4 / 5]`) realizing `Atilde > 0 > Btilde`, lifespan
  upper bounds, and finite-time maximal norm blow-up of both envelope modes.

## Source correspondence

* `fput_csf_arXiv.tex`, Section 3 (Eq. (12),
  lines 250–255) and Sections 4.1–4.2 (Eqs. (13), (16), lines 321–405):
  * Eqs. (13a)–(13b) (`lines 321–329`): `twoModeDetuning`, `twoModeCoeffsOfNonlinDisorder`,
    `toNormalMode_nonlinDisorderNonlinearForce_twoMode`, `isNonlinDisorderNormalSol_twoMode_iff`.
  * Homogeneous vs. disordered sign regimes for `(Atilde, Btilde)` and finite-time blow-up:
    `twoModeCoeffsOfNonlinDisorder_one_A3_eq`, `rawB1_one_eq`,
    `envelopeCoeffsOfNonlinDisorder_one_pos`, `disorder_sign_reversal_witness`,
    `disorder_blowup_regime_witness`, `disorder_maximal_blowup_witness`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2212_05644

/-! ### 1. Exact Two-Mode Projection Bridge and Closed-Form Homogeneous Formulas -/

section TwoModeProjection

/-- Frequency detuning `ε = ω₂ - 2 ω₁` between the first two normal modes for `N ≥ 2`. -/
noncomputable def twoModeDetuning (N : ℕ) (hN : 2 ≤ N) : ℝ :=
  fputFreq N ⟨1, by omega⟩ - 2 * fputFreq N ⟨0, by omega⟩

/-- Definitional unfolding of `twoModeDetuning`. -/
theorem twoModeDetuning_def :
    twoModeDetuning = fun (N : ℕ) (hN : 2 ≤ N) ↦
      fputFreq N ⟨1, by omega⟩ - 2 * fputFreq N ⟨0, by omega⟩ := by
  rfl

/-- Evaluation formula for `twoModeDetuning`. -/
@[simp, grind =]
theorem twoModeDetuning_apply (N : ℕ) (hN : 2 ≤ N) :
    twoModeDetuning N hN = fputFreq N ⟨1, by omega⟩ - 2 * fputFreq N ⟨0, by omega⟩ := by
  rfl

/-- Strict negativity `ω₂ - 2 ω₁ < 0` of `twoModeDetuning` for every `N ≥ 2`. -/
theorem twoModeDetuning_neg {N : ℕ} (hN : 2 ≤ N) : twoModeDetuning N hN < 0 := by
  rw [twoModeDetuning_apply]
  exact sub_neg.mpr (fputFreq_one_lt_two_mul_fputFreq_zero hN)

/-- Non-vanishing of `twoModeDetuning` for every `N ≥ 2`. -/
theorem twoModeDetuning_ne_zero {N : ℕ} (hN : 2 ≤ N) : twoModeDetuning N hN ≠ 0 :=
  (twoModeDetuning_neg hN).ne

/-- Two normal-mode coupling coefficients induced by projecting the nonlinear-only disordered
FPUT system onto modes `0` and `1`, normalized by `ε = ω₂ - 2 ω₁`. -/
noncomputable def twoModeCoeffsOfNonlinDisorder (N : ℕ) (hN : 2 ≤ N) (α : ℝ)
    (v : Fin N → ℝ) : TwoModeCoeffs :=
  let u₀ := fromNormalMode (Pi.single (⟨0, by omega⟩ : Fin N) 1)
  let u₁ := fromNormalMode (Pi.single (⟨1, by omega⟩ : Fin N) 1)
  let ε := twoModeDetuning N hN
  { ω₁ := fputFreq N ⟨0, by omega⟩, ω₂ := fputFreq N ⟨1, by omega⟩
    A₁ := (-α * ∑ m : Fin (N + 1), bondStretch u₀ m * (symDisorderStretch v u₀ m) ^ 2) / ε
    A₂ := (-α * ∑ m : Fin (N + 1), bondStretch u₀ m * (symDisorderStretch v u₁ m) ^ 2) / ε
    A₃ := (-2 * α * ∑ m : Fin (N + 1),
      bondStretch u₀ m * symDisorderStretch v u₀ m * symDisorderStretch v u₁ m) / ε
    B₁ := (-α * ∑ m : Fin (N + 1), bondStretch u₁ m * (symDisorderStretch v u₀ m) ^ 2) / ε
    B₂ := (-α * ∑ m : Fin (N + 1), bondStretch u₁ m * (symDisorderStretch v u₁ m) ^ 2) / ε
    B₃ := (-2 * α * ∑ m : Fin (N + 1),
      bondStretch u₁ m * symDisorderStretch v u₀ m * symDisorderStretch v u₁ m) / ε }

/-- Definitional unfolding of `twoModeCoeffsOfNonlinDisorder`. -/
theorem twoModeCoeffsOfNonlinDisorder_def (N : ℕ) (hN : 2 ≤ N) (α : ℝ) :
    twoModeCoeffsOfNonlinDisorder N hN α = fun v ↦
      let u₀ := fromNormalMode (Pi.single (⟨0, by omega⟩ : Fin N) 1)
      let u₁ := fromNormalMode (Pi.single (⟨1, by omega⟩ : Fin N) 1)
      let ε := twoModeDetuning N hN
      { ω₁ := fputFreq N ⟨0, by omega⟩, ω₂ := fputFreq N ⟨1, by omega⟩
        A₁ := (-α * ∑ m : Fin (N + 1), bondStretch u₀ m * (symDisorderStretch v u₀ m) ^ 2) / ε
        A₂ := (-α * ∑ m : Fin (N + 1), bondStretch u₀ m * (symDisorderStretch v u₁ m) ^ 2) / ε
        A₃ := (-2 * α * ∑ m : Fin (N + 1),
          bondStretch u₀ m * symDisorderStretch v u₀ m * symDisorderStretch v u₁ m) / ε
        B₁ := (-α * ∑ m : Fin (N + 1), bondStretch u₁ m * (symDisorderStretch v u₀ m) ^ 2) / ε
        B₂ := (-α * ∑ m : Fin (N + 1), bondStretch u₁ m * (symDisorderStretch v u₁ m) ^ 2) / ε
        B₃ := (-2 * α * ∑ m : Fin (N + 1),
          bondStretch u₁ m * symDisorderStretch v u₀ m * symDisorderStretch v u₁ m) / ε } := by
  rfl

/-- Evaluation formula for `twoModeCoeffsOfNonlinDisorder`. -/
@[simp, grind =]
theorem twoModeCoeffsOfNonlinDisorder_apply (N : ℕ) (hN : 2 ≤ N) (α : ℝ) (v : Fin N → ℝ) :
    twoModeCoeffsOfNonlinDisorder N hN α v =
      let u₀ := fromNormalMode (Pi.single (⟨0, by omega⟩ : Fin N) 1)
      let u₁ := fromNormalMode (Pi.single (⟨1, by omega⟩ : Fin N) 1)
      let ε := twoModeDetuning N hN
      { ω₁ := fputFreq N ⟨0, by omega⟩, ω₂ := fputFreq N ⟨1, by omega⟩
        A₁ := (-α * ∑ m : Fin (N + 1), bondStretch u₀ m * (symDisorderStretch v u₀ m) ^ 2) / ε
        A₂ := (-α * ∑ m : Fin (N + 1), bondStretch u₀ m * (symDisorderStretch v u₁ m) ^ 2) / ε
        A₃ := (-2 * α * ∑ m : Fin (N + 1),
          bondStretch u₀ m * symDisorderStretch v u₀ m * symDisorderStretch v u₁ m) / ε
        B₁ := (-α * ∑ m : Fin (N + 1), bondStretch u₁ m * (symDisorderStretch v u₀ m) ^ 2) / ε
        B₂ := (-α * ∑ m : Fin (N + 1), bondStretch u₁ m * (symDisorderStretch v u₁ m) ^ 2) / ε
        B₃ := (-2 * α * ∑ m : Fin (N + 1),
          bondStretch u₁ m * symDisorderStretch v u₀ m * symDisorderStretch v u₁ m) / ε } := by
  rfl

private lemma toNormalMode_nonlinDisorderNonlinearForce_eq_sum {N : ℕ} (α : ℝ)
    (v x : Fin N → ℝ) (k : Fin N) :
    toNormalMode (nonlinDisorderNonlinearForce α v x) k =
      -α * ∑ m : Fin (N + 1),
        bondStretch (fromNormalMode (Pi.single k 1)) m * (symDisorderStretch v x m) ^ 2 := by
  let u : Fin N → ℝ := fromNormalMode (Pi.single k 1)
  have hu : ∀ j : Fin N, u j = Matrix.dstOneMatrix N k j := fun j ↦ by
    dsimp only [u]; rw [fromNormalMode_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, mul_one, ← (Matrix.isSymm_dstOneMatrix N).apply k j]
    · intro l _ hl; rw [Pi.single_eq_of_ne hl, mul_zero]
    · intro abs; exact (abs (Finset.mem_univ k)).elim
  have hdot : toNormalMode (nonlinDisorderNonlinearForce α v x) k =
      ∑ j : Fin N, nonlinDisorderNonlinearForce α v x j * u j := by
    rw [toNormalMode_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hu j, mul_comm]
  have hsbp := sum_mul_bondStretch (fun m ↦ α * (symDisorderStretch v x m) ^ 2) u
  have hnl : (∑ j : Fin N, nonlinDisorderNonlinearForce α v x j * u j) =
      ∑ j : Fin N, (α * (symDisorderStretch v x j.succ) ^ 2 -
        α * (symDisorderStretch v x j.castSucc) ^ 2) * u j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [nonlinDisorderNonlinearForce_apply]; ring
  rw [hdot, hnl, neg_eq_iff_eq_neg.mp hsbp.symm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma toNormalMode_nonlinDisorderNonlinearForce_twoMode_coord {N : ℕ} (hN : 2 ≤ N)
    (α : ℝ) (v : Fin N → ℝ) (Q₁ Q₂ : ℝ) (k : Fin N) :
    let u₀ : Fin N → ℝ := fromNormalMode (Pi.single ⟨0, by omega⟩ 1)
    let u₁ : Fin N → ℝ := fromNormalMode (Pi.single ⟨1, by omega⟩ 1)
    let u : Fin N → ℝ := fromNormalMode (Pi.single k 1)
    let Q : Fin N → ℝ := Q₁ • Pi.single ⟨0, by omega⟩ 1 + Q₂ • Pi.single ⟨1, by omega⟩ 1
    toNormalMode (nonlinDisorderNonlinearForce α v (fromNormalMode Q)) k =
      (-α * ∑ m : Fin (N + 1), bondStretch u m * (symDisorderStretch v u₀ m) ^ 2) * Q₁ ^ 2 +
      (-α * ∑ m : Fin (N + 1), bondStretch u m * (symDisorderStretch v u₁ m) ^ 2) * Q₂ ^ 2 +
      (-2 * α * ∑ m : Fin (N + 1),
        bondStretch u m * symDisorderStretch v u₀ m * symDisorderStretch v u₁ m) * Q₁ * Q₂ := by
  intro u₀ u₁ u Q
  have hx : fromNormalMode Q = Q₁ • u₀ + Q₂ • u₁ := by
    dsimp only [Q, u₀, u₁]
    rw [fromNormalMode_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      fromNormalMode_def, fromNormalMode_def]
  have hstretch : ∀ m : Fin (N + 1),
      bondStretch u m * (symDisorderStretch v (fromNormalMode Q) m) ^ 2 =
        Q₁ ^ 2 * (bondStretch u m * (symDisorderStretch v u₀ m) ^ 2) +
        Q₂ ^ 2 * (bondStretch u m * (symDisorderStretch v u₁ m) ^ 2) +
        (2 * Q₁ * Q₂) *
          (bondStretch u m * symDisorderStretch v u₀ m * symDisorderStretch v u₁ m) := fun m ↦ by
    rw [hx, symDisorderStretch_add, symDisorderStretch_smul, symDisorderStretch_smul]; ring
  rw [toNormalMode_nonlinDisorderNonlinearForce_eq_sum]
  dsimp only [u] at hstretch
  simp_rw [hstretch, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Exact two-mode nonlinear projection**: evaluating `nonlinDisorderNonlinearForce` on a
two-mode displacement `fromNormalMode (Q₁ e₀ + Q₂ e₁)` and projecting onto modes `0` and `1`
recovers the quadratic forms in `twoModeCoeffsOfNonlinDisorder` scaled by `twoModeDetuning`. -/
theorem toNormalMode_nonlinDisorderNonlinearForce_twoMode {N : ℕ} (hN : 2 ≤ N) (α : ℝ)
    (v : Fin N → ℝ) (Q₁ Q₂ : ℝ) :
    let k₀ : Fin N := ⟨0, by omega⟩
    let k₁ : Fin N := ⟨1, by omega⟩
    let Q : Fin N → ℝ := Q₁ • Pi.single k₀ 1 + Q₂ • Pi.single k₁ 1
    let c : TwoModeCoeffs := twoModeCoeffsOfNonlinDisorder N hN α v
    let ε : ℝ := twoModeDetuning N hN
    (toNormalMode (nonlinDisorderNonlinearForce α v (fromNormalMode Q))) k₀ =
        ε * (c.A₁ * Q₁ ^ 2 + c.A₂ * Q₂ ^ 2 + c.A₃ * Q₁ * Q₂) ∧
      (toNormalMode (nonlinDisorderNonlinearForce α v (fromNormalMode Q))) k₁ =
        ε * (c.B₁ * Q₁ ^ 2 + c.B₂ * Q₂ ^ 2 + c.B₃ * Q₁ * Q₂) := by
  intro k₀ k₁ Q c ε
  have hε : twoModeDetuning N hN ≠ 0 := twoModeDetuning_ne_zero hN
  constructor
  · rw [toNormalMode_nonlinDisorderNonlinearForce_twoMode_coord hN α v Q₁ Q₂ k₀]
    dsimp only [k₀, k₁, c, ε]; rw [twoModeCoeffsOfNonlinDisorder_apply]; dsimp only
    field_simp
  · rw [toNormalMode_nonlinDisorderNonlinearForce_twoMode_coord hN α v Q₁ Q₂ k₁]
    dsimp only [k₀, k₁, c, ε]; rw [twoModeCoeffsOfNonlinDisorder_apply]; dsimp only
    field_simp

/-- **Truncated two-mode normal ODE equivalence**: setting higher modes `Q_k = 0` for `k ≥ 2`
reduces the first two normal-mode equations of `IsNonlinDisorderNormalSol` literally to
`IsTwoModeSol` with `twoModeCoeffsOfNonlinDisorder` and `twoModeDetuning`. -/
theorem isNonlinDisorderNormalSol_twoMode_iff {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (v : Fin N → ℝ)
    {Q P : ℝ → Fin N → ℝ} (hQ : ∀ t (k : Fin N), 2 ≤ k.1 → Q t k = 0) :
    (∀ t (k : Fin N), k.1 < 2 →
      HasDerivAt (fun s ↦ Q s k) (P t k) t ∧
        HasDerivAt (fun s ↦ P s k)
          (-(fputFreq N k) ^ 2 * Q t k +
            ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
              nonlinDisorderNonlinearForce α v (fromNormalMode (Q t))) k) t) ↔
      IsTwoModeSol (twoModeCoeffsOfNonlinDisorder N hN α v) (twoModeDetuning N hN)
        (fun t ↦ Q t ⟨0, by omega⟩) (fun t ↦ Q t ⟨1, by omega⟩)
        (fun t ↦ P t ⟨0, by omega⟩) (fun t ↦ P t ⟨1, by omega⟩) := by
  let k₀ : Fin N := ⟨0, by omega⟩
  let k₁ : Fin N := ⟨1, by omega⟩
  have hne : k₀ ≠ k₁ := Fin.ne_of_val_ne (by dsimp [k₀, k₁]; omega)
  have hQ_eq : ∀ t : ℝ, Q t = Q t k₀ • Pi.single k₀ 1 + Q t k₁ • Pi.single k₁ 1 := fun t ↦ by
    ext k
    rcases Nat.lt_trichotomy k.1 1 with hk0 | hk1 | hkgt
    · rw [show k = k₀ from Fin.ext (by dsimp [k₀]; omega)]
      simp [Pi.single_eq_of_ne hne]
    · rw [show k = k₁ from Fin.ext (by dsimp [k₁]; omega)]
      simp [Pi.single_eq_of_ne hne.symm]
    · have hne0 : k ≠ k₀ := Fin.ne_of_val_ne (by dsimp [k₀]; omega)
      have hne1 : k ≠ k₁ := Fin.ne_of_val_ne (by dsimp [k₁]; omega)
      simp [hQ t k (by omega), Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]
  have hnl : ∀ t : ℝ,
      ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
          nonlinDisorderNonlinearForce α v (fromNormalMode (Q t))) k₀ =
        twoModeDetuning N hN *
          ((twoModeCoeffsOfNonlinDisorder N hN α v).A₁ * (Q t k₀) ^ 2 +
            (twoModeCoeffsOfNonlinDisorder N hN α v).A₂ * (Q t k₁) ^ 2 +
            (twoModeCoeffsOfNonlinDisorder N hN α v).A₃ * Q t k₀ * Q t k₁) ∧
      ((Matrix.dstOneMatrix N)⁻¹ *ᵥ
          nonlinDisorderNonlinearForce α v (fromNormalMode (Q t))) k₁ =
        twoModeDetuning N hN *
          ((twoModeCoeffsOfNonlinDisorder N hN α v).B₁ * (Q t k₀) ^ 2 +
            (twoModeCoeffsOfNonlinDisorder N hN α v).B₂ * (Q t k₁) ^ 2 +
            (twoModeCoeffsOfNonlinDisorder N hN α v).B₃ * Q t k₀ * Q t k₁) := fun t ↦ by
    have hproj := toNormalMode_nonlinDisorderNonlinearForce_twoMode hN α v (Q t k₀) (Q t k₁)
    dsimp only at hproj; rw [← hQ_eq t] at hproj
    rw [Matrix.dstOneMatrix_inv, ← toNormalMode_def]; simpa only [mul_assoc] using hproj
  rw [isTwoModeSol_iff]
  constructor
  · intro h t
    have h0 := h t k₀ (by dsimp [k₀]; omega)
    have h1 := h t k₁ (by dsimp [k₁]; omega)
    refine ⟨h0.1, h1.1, ?_, ?_⟩
    · convert h0.2 using 1; rw [(hnl t).1]; simp only [twoModeCoeffsOfNonlinDisorder_apply]; ring
    · convert h1.2 using 1; rw [(hnl t).2]; simp only [twoModeCoeffsOfNonlinDisorder_apply]; ring
  · intro h t k hk
    rcases (by omega : k.1 = 0 ∨ k.1 = 1) with hk0 | hk1
    · have heq : k = k₀ := Fin.ext hk0; subst heq
      refine ⟨(h t).1, ?_⟩
      convert (h t).2.2.1 using 1
      rw [(hnl t).1]; simp only [twoModeCoeffsOfNonlinDisorder_apply]; ring
    · have heq : k = k₁ := Fin.ext hk1; subst heq
      refine ⟨(h t).2.1, ?_⟩
      convert (h t).2.2.2 using 1
      rw [(hnl t).2]; simp only [twoModeCoeffsOfNonlinDisorder_apply]; ring

/-- Exact homogeneous symmetry `A₃ = 2 B₁` for `v = 1`. -/
theorem twoModeCoeffsOfNonlinDisorder_one_A3_eq {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    (twoModeCoeffsOfNonlinDisorder N hN α 1).A₃ =
      2 * (twoModeCoeffsOfNonlinDisorder N hN α 1).B₁ := by
  simp only [twoModeCoeffsOfNonlinDisorder_apply, symDisorderStretch_one]
  have hsum : (∑ m : Fin (N + 1),
      bondStretch (fromNormalMode (Pi.single ⟨0, by omega⟩ 1)) m *
        bondStretch (fromNormalMode (Pi.single ⟨0, by omega⟩ 1)) m *
        bondStretch (fromNormalMode (Pi.single ⟨1, by omega⟩ 1)) m) =
      ∑ m : Fin (N + 1),
        bondStretch (fromNormalMode (Pi.single ⟨1, by omega⟩ 1)) m *
          (bondStretch (fromNormalMode (Pi.single ⟨0, by omega⟩ 1)) m) ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum]; ring

private lemma padDisp_fromNormalMode_single {N : ℕ} (k : Fin N) {r : ℕ} (hr : r ≤ N + 1) :
    padDisp (fromNormalMode (Pi.single k 1)) r =
      Real.sqrt (2 / ((N : ℝ) + 1)) *
        Real.sin ((r : ℝ) * (((k.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1))) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · rw [padDisp_succ_self]
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [show (((N + 1 : ℕ) : ℝ) * (((k.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1))) =
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi by push_cast; field_simp,
      Real.sin_nat_mul_pi, mul_zero]
  · cases r with
    | zero => simp
    | succ r' =>
      let j : Fin N := ⟨r', by omega⟩
      rw [show r' + 1 = j.1 + 1 from rfl, padDisp_succ_fin, fromNormalMode_apply,
        Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
      · rw [Pi.single_eq_same, mul_one, Matrix.dstOneMatrix_apply, Matrix.discreteSineMode_apply]
        congr 2; push_cast; ring
      · intro l _ hl; rw [Pi.single_eq_of_ne hl, mul_zero]
      · intro abs; exact (abs (Finset.mem_univ k)).elim

private lemma bondStretch_fromNormalMode_single {N : ℕ} (k : Fin N) (m : Fin (N + 1)) :
    bondStretch (fromNormalMode (Pi.single k 1)) m =
      Real.sqrt (2 / ((N : ℝ) + 1)) * fputFreq N k *
        Real.cos (((m.1 : ℝ) + 1 / 2) * (((k.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1))) := by
  let θ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)
  rw [bondStretch_apply, padDisp_fromNormalMode_single k m.isLt,
    padDisp_fromNormalMode_single k m.isLt.le]
  push_cast
  have h1 : ((m.1 : ℝ) + 1) * θ = ((m.1 : ℝ) + 1 / 2) * θ + θ / 2 := by ring
  have h2 : (m.1 : ℝ) * θ = ((m.1 : ℝ) + 1 / 2) * θ - θ / 2 := by ring
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hhalf : θ / 2 = ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)) := by
    dsimp only [θ]; field_simp
  rw [show (((k.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) = θ from rfl, h1, h2,
    Real.sin_add, Real.sin_sub, fputFreq_apply, ← hhalf]
  ring

private lemma sum_cos_odd_mul_eq_zero {N a : ℕ} (ha0 : 1 ≤ a) (haN : a ≤ N) :
    (∑ m : Fin (N + 1),
      Real.cos ((2 * (m.1 : ℝ) + 1) * ((a : ℝ) * Real.pi / ((N : ℝ) + 1)))) = 0 := by
  let η : ℝ := (a : ℝ) * Real.pi / ((N : ℝ) + 1)
  have hη_pos : 0 < η := by
    dsimp only [η]
    have : (0 : ℝ) < a := by exact_mod_cast ha0
    positivity
  have hη_lt : η < Real.pi := by
    dsimp only [η]; rw [div_lt_iff₀ (by positivity)]
    have : (a : ℝ) < (N : ℝ) + 1 := by exact_mod_cast (by omega : a < N + 1)
    nlinarith [Real.pi_pos]
  have hsin_ne : 2 * Real.sin η ≠ 0 :=
    (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hη_pos hη_lt)).ne'
  let f : ℕ → ℝ := fun r ↦ Real.sin (2 * (r : ℝ) * η)
  have hstep : ∀ r : ℕ, 2 * Real.sin η * Real.cos ((2 * (r : ℝ) + 1) * η) = f (r + 1) - f r :=
    fun r ↦ by
      dsimp only [f]
      rw [show 2 * ((r + 1 : ℕ) : ℝ) * η = (2 * (r : ℝ) + 1) * η + η by push_cast; ring,
        show 2 * (r : ℝ) * η = (2 * (r : ℝ) + 1) * η - η by ring, Real.sin_add, Real.sin_sub]
      ring
  have hmul : (2 * Real.sin η) *
      (∑ m : Fin (N + 1), Real.cos ((2 * (m.1 : ℝ) + 1) * η)) = f (N + 1) - f 0 := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r ↦ 2 * Real.sin η *
      Real.cos ((2 * (r : ℝ) + 1) * η))]
    calc ∑ r ∈ Finset.range (N + 1), 2 * Real.sin η * Real.cos ((2 * (r : ℝ) + 1) * η)
        = ∑ r ∈ Finset.range (N + 1), (f (r + 1) - f r) :=
          Finset.sum_congr rfl fun r _ ↦ hstep r
      _ = f (N + 1) - f 0 := Finset.sum_range_sub f (N + 1)
  have htop : f (N + 1) = 0 := by
    dsimp only [f, η]; have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * ((N + 1 : ℕ) : ℝ) * ((a : ℝ) * Real.pi / ((N : ℝ) + 1)) =
        ((2 * a : ℕ) : ℝ) * Real.pi by push_cast; field_simp, Real.sin_nat_mul_pi]
  have hbot : f 0 = 0 := by dsimp only [f]; simp
  rw [htop, hbot, sub_zero] at hmul
  exact mul_left_cancel₀ hsin_ne (by simpa [mul_zero] using hmul)

/-- **Closed-form homogeneous mode `(0, 0, 1)` nonlinear coupling**: for every `N ≥ 2` and `α : ℝ`,
`-α ∑ m, bondStretch u₁ m * (bondStretch u₀ m)^2 = -α ω₀^2 ω₁ / √(2 (N + 1))`. -/
theorem rawB1_one_eq {N : ℕ} (hN : 2 ≤ N) (α : ℝ) :
    -α * ∑ m : Fin (N + 1),
        bondStretch (fromNormalMode (Pi.single ⟨1, by omega⟩ 1)) m *
          (bondStretch (fromNormalMode (Pi.single ⟨0, by omega⟩ 1)) m) ^ 2 =
      -α * (fputFreq N ⟨0, by omega⟩) ^ 2 * (fputFreq N ⟨1, by omega⟩) /
        Real.sqrt (2 * ((N : ℝ) + 1)) := by
  let k₀ : Fin N := ⟨0, by omega⟩
  let k₁ : Fin N := ⟨1, by omega⟩
  let c : ℝ := Real.sqrt (2 / ((N : ℝ) + 1))
  let θ : ℝ := Real.pi / ((N : ℝ) + 1)
  have hterm : ∀ m : Fin (N + 1),
      bondStretch (fromNormalMode (Pi.single k₁ 1)) m *
        (bondStretch (fromNormalMode (Pi.single k₀ 1)) m) ^ 2 =
      c ^ 3 * (fputFreq N k₀) ^ 2 * (fputFreq N k₁) *
        ((1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.cos ((2 * (m.1 : ℝ) + 1) * θ) +
          (1 / 4 : ℝ) * Real.cos ((2 * (m.1 : ℝ) + 1) * (2 * θ))) := fun m ↦ by
    have h0 := bondStretch_fromNormalMode_single k₀ m
    have h1 := bondStretch_fromNormalMode_single k₁ m
    rw [show (((k₀.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) = θ by dsimp [k₀, θ]; simp] at h0
    rw [show (((k₁.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)) = 2 * θ by
      dsimp [k₁, θ]; push_cast; ring] at h1
    let φ : ℝ := ((m.1 : ℝ) + 1 / 2) * θ
    have h2φ : 2 * φ = (2 * (m.1 : ℝ) + 1) * θ := by dsimp [φ]; ring
    have h4φ : 2 * (2 * φ) = (2 * (m.1 : ℝ) + 1) * (2 * θ) := by dsimp [φ]; ring
    have htrig : Real.cos (2 * φ) * (Real.cos φ) ^ 2 =
        (1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * φ) + (1 / 4 : ℝ) * Real.cos (2 * (2 * φ)) := by
      have hc1 := Real.cos_two_mul φ
      have hc2 := Real.cos_two_mul (2 * φ)
      linarith [show Real.cos (2 * φ) * (Real.cos φ) ^ 2 =
        Real.cos (2 * φ) * ((Real.cos (2 * φ) + 1) / 2) by rw [hc1]; ring]
    rw [← h2φ, ← h4φ]
    change bondStretch (fromNormalMode (Pi.single k₁ 1)) m *
        (bondStretch (fromNormalMode (Pi.single k₀ 1)) m) ^ 2 =
      c ^ 3 * (fputFreq N k₀) ^ 2 * (fputFreq N k₁) *
        ((1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * φ) + (1 / 4 : ℝ) * Real.cos (2 * (2 * φ)))
    rw [← htrig, h0, h1, show ((m.1 : ℝ) + 1 / 2) * (2 * θ) = 2 * φ by dsimp [φ]; ring]
    change (c * fputFreq N k₁ * Real.cos (2 * φ)) * (c * fputFreq N k₀ * Real.cos φ) ^ 2 =
      c ^ 3 * (fputFreq N k₀) ^ 2 * (fputFreq N k₁) * (Real.cos (2 * φ) * (Real.cos φ) ^ 2)
    ring
  have hs1 : (∑ m : Fin (N + 1), Real.cos ((2 * (m.1 : ℝ) + 1) * θ)) = 0 := by
    simpa [θ] using sum_cos_odd_mul_eq_zero (N := N) (a := 1) (by omega) (by omega)
  have hs2 : (∑ m : Fin (N + 1), Real.cos ((2 * (m.1 : ℝ) + 1) * (2 * θ))) = 0 := by
    simp_rw [show ∀ m : Fin (N + 1), (2 * (m.1 : ℝ) + 1) * (2 * θ) =
        (2 * (m.1 : ℝ) + 1) * ((2 : ℕ) * Real.pi / ((N : ℝ) + 1)) from fun m ↦ by
      dsimp [θ]; ring]
    exact sum_cos_odd_mul_eq_zero (N := N) (a := 2) (by omega) hN
  have hsum : (∑ m : Fin (N + 1),
      bondStretch (fromNormalMode (Pi.single k₁ 1)) m *
        (bondStretch (fromNormalMode (Pi.single k₀ 1)) m) ^ 2) =
      c ^ 3 * (fputFreq N k₀) ^ 2 * (fputFreq N k₁) * (((N : ℝ) + 1) / 4) := by
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero,
      add_zero]
    push_cast; ring
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 2 / ((N : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hhalf : c ^ 3 * (((N : ℝ) + 1) / 4) = 1 / Real.sqrt (2 * ((N : ℝ) + 1)) := by
    have hc2 : c ^ 3 * (((N : ℝ) + 1) / 4) = c / 2 := by
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      calc c ^ 3 * (((N : ℝ) + 1) / 4) = c * c ^ 2 * (((N : ℝ) + 1) / 4) := by ring
        _ = c * (2 / ((N : ℝ) + 1)) * (((N : ℝ) + 1) / 4) := by rw [hc_sq]
        _ = c / 2 := by field_simp; ring
    rw [hc2]
    have hsq_eq : (c / 2) ^ 2 = (1 / Real.sqrt (2 * ((N : ℝ) + 1))) ^ 2 := by
      rw [div_pow, hc_sq, div_pow, one_pow, Real.sq_sqrt (by positivity)]; field_simp
    have hrhs_pos : 0 < 1 / Real.sqrt (2 * ((N : ℝ) + 1)) := by positivity
    nlinarith
  rw [hsum]
  calc -α * (c ^ 3 * (fputFreq N k₀) ^ 2 * (fputFreq N k₁) * (((N : ℝ) + 1) / 4))
      = -α * (fputFreq N k₀) ^ 2 * (fputFreq N k₁) * (c ^ 3 * (((N : ℝ) + 1) / 4)) := by ring
    _ = -α * (fputFreq N k₀) ^ 2 * (fputFreq N k₁) / Real.sqrt (2 * ((N : ℝ) + 1)) := by
        rw [hhalf]; ring

/-- **Positivity of homogeneous envelope couplings**: for every `N ≥ 2` and `α > 0`, the
homogeneous (`v = 1`) envelope coefficients `Atilde` and `Btilde` are both strictly positive. -/
theorem envelopeCoeffsOfNonlinDisorder_one_pos {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α) :
    let e := envelopeCoeffsOfTwoMode (twoModeCoeffsOfNonlinDisorder N hN α 1)
    0 < e.Atilde ∧ 0 < e.Btilde := by
  intro e
  let c := twoModeCoeffsOfNonlinDisorder N hN α 1
  have hω₀ : 0 < fputFreq N ⟨0, by omega⟩ := fputFreq_pos N _
  have hω₁ : 0 < fputFreq N ⟨1, by omega⟩ := fputFreq_pos N _
  have hε : twoModeDetuning N hN < 0 := twoModeDetuning_neg hN
  have hraw : -α * ∑ m : Fin (N + 1),
      bondStretch (fromNormalMode (Pi.single ⟨1, by omega⟩ 1)) m *
        (symDisorderStretch 1 (fromNormalMode (Pi.single ⟨0, by omega⟩ 1)) m) ^ 2 < 0 := by
    simp_rw [symDisorderStretch_one]; rw [rawB1_one_eq hN α]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα)
      (sq_pos_of_pos hω₀)) hω₁) (Real.sqrt_pos.mpr (by positivity))
  have hB1 : 0 < c.B₁ := div_pos_of_neg_of_neg hraw hε
  have hA3 : 0 < c.A₃ := by
    dsimp only [c]; rw [twoModeCoeffsOfNonlinDisorder_one_A3_eq hN α]; exact mul_pos two_pos hB1
  dsimp only [e]; rw [envelopeCoeffsOfTwoMode_apply]
  exact ⟨div_pos hA3 (mul_pos two_pos hω₀), div_pos hB1 (mul_pos two_pos hω₁)⟩

end TwoModeProjection

/-! ### 2. Disordered Sign-Reversal and Finite-Time Blow-Up Witnesses (`N = 3`, `τ = 20`) -/

section Witnesses

private lemma fromNormalMode_fin3_k0 :
    fromNormalMode (Pi.single (⟨0, by omega⟩ : Fin 3) 1) =
      ![1 / 2, Real.sqrt (1 / 2), 1 / 2] := by
  let s : ℝ := Real.sqrt (1 / 2)
  have hs : Real.sqrt (2 / (((3 : ℕ) : ℝ) + 1)) = s := by dsimp [s]; norm_num
  have hprod : s * (Real.sqrt 2 / 2) = 1 / 2 := by
    have hsq : (s * (Real.sqrt 2 / 2)) ^ 2 = (1 / 2) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    have hpos : 0 < s * (Real.sqrt 2 / 2) :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
    nlinarith
  ext j
  rw [fromNormalMode_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [Pi.single_eq_same, mul_one, Matrix.dstOneMatrix_apply, Matrix.discreteSineMode_apply, hs]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [show ((((0 + 1) * (0 + 1) : ℕ) : ℝ) * Real.pi / (((3 : ℕ) : ℝ) + 1)) = Real.pi / 4 by
        norm_num, Real.sin_pi_div_four, hprod]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show ((((1 + 1) * (0 + 1) : ℕ) : ℝ) * Real.pi / (((3 : ℕ) : ℝ) + 1)) = Real.pi / 2 by
        push_cast; ring, Real.sin_pi_div_two, mul_one]
    · simp only [Fin.reduceFinMk]
      rw [show ((((2 + 1) * (0 + 1) : ℕ) : ℝ) * Real.pi / (((3 : ℕ) : ℝ) + 1)) =
        Real.pi - Real.pi / 4 by push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_four, hprod]
      simp
  · intro l _ hl; rw [Pi.single_eq_of_ne hl, mul_zero]
  · intro abs; exact (abs (Finset.mem_univ _)).elim

private lemma fromNormalMode_fin3_k1 :
    fromNormalMode (Pi.single (⟨1, by omega⟩ : Fin 3) 1) =
      ![Real.sqrt (1 / 2), 0, -Real.sqrt (1 / 2)] := by
  let s : ℝ := Real.sqrt (1 / 2)
  have hs : Real.sqrt (2 / (((3 : ℕ) : ℝ) + 1)) = s := by dsimp [s]; norm_num
  ext j
  rw [fromNormalMode_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨1, by omega⟩]
  · rw [Pi.single_eq_same, mul_one, Matrix.dstOneMatrix_apply, Matrix.discreteSineMode_apply, hs]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [show ((((0 + 1) * (1 + 1) : ℕ) : ℝ) * Real.pi / (((3 : ℕ) : ℝ) + 1)) = Real.pi / 2 by
        push_cast; ring, Real.sin_pi_div_two, mul_one]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show ((((1 + 1) * (1 + 1) : ℕ) : ℝ) * Real.pi / (((3 : ℕ) : ℝ) + 1)) = Real.pi by
        push_cast; ring, Real.sin_pi, mul_zero]
    · simp only [Fin.reduceFinMk]
      rw [show ((((2 + 1) * (1 + 1) : ℕ) : ℝ) * Real.pi / (((3 : ℕ) : ℝ) + 1)) =
        Real.pi / 2 + Real.pi by push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_two, mul_neg_one]
      simp [s]
  · intro l _ hl; rw [Pi.single_eq_of_ne hl, mul_zero]
  · intro abs; exact (abs (Finset.mem_univ _)).elim

/-- **Concrete `N = 3`, `τ = 20` sign-reversal witness**: for `v₀ = ![4 / 5, 6 / 5, 4 / 5]` and
any `α > 0`, `v₀` is a positive `20%`-tolerance profile whose induced two-mode envelope couplings
satisfy `Atilde > 0` and `Btilde < 0` (crossing below the sign-reversal threshold). -/
theorem disorder_sign_reversal_witness {α : ℝ} (hα : 0 < α) :
    let v₀ : Fin 3 → ℝ := ![4 / 5, 6 / 5, 4 / 5]
    let e := envelopeCoeffsOfTwoMode (twoModeCoeffsOfNonlinDisorder 3 (by decide) α v₀)
    IsToleranceProfile 20 v₀ ∧ (∀ j, 0 < v₀ j) ∧ 0 < e.Atilde ∧ e.Btilde < 0 := by
  intro v₀ e
  have htol : IsToleranceProfile 20 v₀ := (isToleranceProfile_iff 20 v₀).mpr fun j ↦ by
    fin_cases j <;> norm_num [v₀, Set.mem_Icc]
  have hpos : ∀ j, 0 < v₀ j := fun j ↦ by fin_cases j <;> norm_num [v₀]
  let s : ℝ := Real.sqrt (1 / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hs_cube : s ^ 3 = s / 2 := by rw [pow_succ, hs_sq]; ring
  let u₀ : Fin 3 → ℝ := fromNormalMode (Pi.single ⟨0, by omega⟩ 1)
  let u₁ : Fin 3 → ℝ := fromNormalMode (Pi.single ⟨1, by omega⟩ 1)
  have hu₀ : u₀ = ![1 / 2, s, 1 / 2] := fromNormalMode_fin3_k0
  have hu₁ : u₁ = ![s, 0, -s] := fromNormalMode_fin3_k1
  have hsumA : (∑ m : Fin 4, bondStretch u₀ m * symDisorderStretch v₀ u₀ m *
      symDisorderStretch v₀ u₁ m) = (20 - 24 * s) / 25 := by
    rw [Fin.sum_univ_four]
    simp only [hu₀, hu₁, symDisorderStretch_eq_padDisp_mul, bondStretch_apply, padDisp_apply, v₀]
    norm_num; ring_nf; rw [hs_cube, hs_sq]; ring
  have hsumB : (∑ m : Fin 4, bondStretch u₁ m * (symDisorderStretch v₀ u₀ m) ^ 2) =
      (24 - 36 * s) / 25 := by
    rw [Fin.sum_univ_four]
    simp only [hu₀, hu₁, symDisorderStretch_eq_padDisp_mul, bondStretch_apply, padDisp_apply, v₀]
    norm_num; ring_nf; rw [hs_cube, hs_sq]; ring
  have hsumA_pos : 0 < (20 - 24 * s) / 25 := by
    have hlt : 24 * s < 20 := by nlinarith
    linarith
  have hsumB_neg : (24 - 36 * s) / 25 < 0 := by
    have hlt : 24 < 36 * s := by nlinarith
    linarith
  have hω₀ : 0 < fputFreq 3 ⟨0, by omega⟩ := fputFreq_pos 3 _
  have hω₁ : 0 < fputFreq 3 ⟨1, by omega⟩ := fputFreq_pos 3 _
  have hε : twoModeDetuning 3 (by decide) < 0 := twoModeDetuning_neg (by decide)
  have hA3 : 0 < (twoModeCoeffsOfNonlinDisorder 3 (by decide) α v₀).A₃ := by
    rw [twoModeCoeffsOfNonlinDisorder_apply]; dsimp only
    change 0 < (-2 * α * ∑ m : Fin 4, bondStretch u₀ m * symDisorderStretch v₀ u₀ m *
      symDisorderStretch v₀ u₁ m) / twoModeDetuning 3 (by decide)
    rw [hsumA]
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) hsumA_pos) hε
  have hB1 : (twoModeCoeffsOfNonlinDisorder 3 (by decide) α v₀).B₁ < 0 := by
    rw [twoModeCoeffsOfNonlinDisorder_apply]; dsimp only
    change (-α * ∑ m : Fin 4, bondStretch u₁ m * (symDisorderStretch v₀ u₀ m) ^ 2) /
      twoModeDetuning 3 (by decide) < 0
    rw [hsumB]
    exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hα) hsumB_neg) hε
  refine ⟨htol, hpos, ?_, ?_⟩
  · dsimp only [e]; rw [envelopeCoeffsOfTwoMode_apply]
    exact div_pos hA3 (mul_pos two_pos hω₀)
  · dsimp only [e]; rw [envelopeCoeffsOfTwoMode_apply]
    exact div_neg_of_neg_of_pos hB1 (mul_pos two_pos hω₁)

/-- **Blow-up regime witness for the disordered two-mode envelope**: for `N = 3`, `τ = 20`,
`v₀ = ![4 / 5, 6 / 5, 4 / 5]`, and `α = 1 / 4`, the induced envelope coefficients enter the
supercritical negative-discriminant regime, admit a local solution, and satisfy the universal
lifespan bound of `lifespan_le_of_blowup` over all solutions with `q₂ 0 = 0`, `‖q₁ 0‖ = r₁`. -/
theorem disorder_blowup_regime_witness :
    let v₀ : Fin 3 → ℝ := ![4 / 5, 6 / 5, 4 / 5]
    let e := envelopeCoeffsOfTwoMode (twoModeCoeffsOfNonlinDisorder 3 (by decide) (1 / 4) v₀)
    ∃ r₁ : ℝ, 0 < r₁ ∧ 1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2 < 0 ∧
      (∃ q₁ q₂ : ℝ → ℂ, ∃ T : ℝ, 0 < T ∧
        IsEnvelopeSolOn e q₁ q₂ T ∧ q₂ 0 = 0 ∧ ‖q₁ 0‖ = r₁) ∧
      (∀ (q₁ q₂ : ℝ → ℂ) (T : ℝ),
        IsEnvelopeSolOn e q₁ q₂ T → q₂ 0 = 0 → ‖q₁ 0‖ = r₁ →
        T ≤ 2 / Real.sqrt (-(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) / (16 * e.Atilde ^ 2)) +
          2 / Real.sqrt (-(1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2) /
            (16 * e.Btilde ^ 2 * r₁ ^ 4))) := by
  intro v₀ e
  obtain ⟨_, _, hA, hB⟩ := disorder_sign_reversal_witness (α := (1 / 4 : ℝ)) (by norm_num)
  change 0 < e.Atilde at hA; change e.Btilde < 0 at hB
  let r₁ : ℝ := 1 + Real.sqrt (1 / (-16 * e.Atilde * e.Btilde))
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hdisc : 1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2 < 0 := by
    have hden : 0 < -16 * e.Atilde * e.Btilde := by nlinarith
    have hsq : 1 / (-16 * e.Atilde * e.Btilde) < r₁ ^ 2 := by
      have hsr : Real.sqrt (1 / (-16 * e.Atilde * e.Btilde)) < r₁ := by dsimp [r₁]; linarith
      have hsr_nonneg : 0 ≤ Real.sqrt (1 / (-16 * e.Atilde * e.Btilde)) := Real.sqrt_nonneg _
      have hsq1 : (Real.sqrt (1 / (-16 * e.Atilde * e.Btilde))) ^ 2 < r₁ ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (by positivity)] at hsq1
    linarith [(div_lt_iff₀ hden).mp hsq]
  obtain ⟨q₁, q₂, T, hT, hsol, hq₁0, hq₂0⟩ := exists_isEnvelopeSolOn_local e (r₁ : ℂ) 0
  have hnorm : ‖q₁ 0‖ = r₁ := by simp [hq₁0, Real.norm_of_nonneg hr₁_pos.le]
  exact ⟨r₁, hr₁_pos, hdisc, ⟨q₁, q₂, T, hT, hsol, hq₂0, hnorm⟩,
    fun q₁' q₂' T' hsol' hq₂' hq₁' ↦
      lifespan_le_of_blowup hsol' hA hB hq₂' hr₁_pos hq₁' hdisc⟩

/-- **Maximal finite-time blow-up witness for the disordered two-mode envelope**: for `N = 3`,
`τ = 20`, `v₀ = ![4 / 5, 6 / 5, 4 / 5]`, and `α = 1 / 4`, the induced envelope coefficients admit
an initial lowest-mode amplitude `r₁ > 0` and a finite maximal lifespan `T_max > 0` along which
both `‖q₁ t‖ → ∞` and `‖q₂ t‖ → ∞` as `t → T_max⁻`. -/
theorem disorder_maximal_blowup_witness :
    let v₀ : Fin 3 → ℝ := ![4 / 5, 6 / 5, 4 / 5]
    let e := envelopeCoeffsOfTwoMode (twoModeCoeffsOfNonlinDisorder 3 (by decide) (1 / 4) v₀)
    IsToleranceProfile 20 v₀ ∧
      ∃ r₁ : ℝ, 0 < r₁ ∧
        ∃ T_max : ℝ, 0 < T_max ∧ ∃ q₁ q₂ : ℝ → ℂ,
          IsEnvelopeSolOn e q₁ q₂ T_max ∧ q₂ 0 = 0 ∧ ‖q₁ 0‖ = r₁ ∧
          Tendsto (fun t ↦ ‖q₁ t‖) (𝓝[<] T_max) atTop ∧
          Tendsto (fun t ↦ ‖q₂ t‖) (𝓝[<] T_max) atTop := by
  intro v₀ e
  obtain ⟨htol, _, hA, hB⟩ := disorder_sign_reversal_witness (α := (1 / 4 : ℝ)) (by norm_num)
  change IsToleranceProfile 20 v₀ at htol
  change 0 < e.Atilde at hA; change e.Btilde < 0 at hB
  let r₁ : ℝ := 1 + Real.sqrt (1 / (-16 * e.Atilde * e.Btilde))
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hdisc : 1 + 16 * e.Atilde * e.Btilde * r₁ ^ 2 < 0 := by
    have hden : 0 < -16 * e.Atilde * e.Btilde := by nlinarith
    have hsq : 1 / (-16 * e.Atilde * e.Btilde) < r₁ ^ 2 := by
      have hsr : Real.sqrt (1 / (-16 * e.Atilde * e.Btilde)) < r₁ := by dsimp [r₁]; linarith
      have hsr_nonneg : 0 ≤ Real.sqrt (1 / (-16 * e.Atilde * e.Btilde)) := Real.sqrt_nonneg _
      have hsq1 : (Real.sqrt (1 / (-16 * e.Atilde * e.Btilde))) ^ 2 < r₁ ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (by positivity)] at hsq1
    linarith [(div_lt_iff₀ hden).mp hsq]
  have hnorm₀ : ‖(r₁ : ℂ)‖ = r₁ := by simp [Real.norm_of_nonneg hr₁_pos.le]
  obtain ⟨T_max, hT_pos, q₁, q₂, _, _, _, hsol, hq₁0, hq₂0, _, hq₂_top, hq₁_top⟩ :=
    exists_maximal_envelopeSol_blowup e hA hB hr₁_pos hnorm₀ hdisc
  exact ⟨htol, r₁, hr₁_pos, T_max, hT_pos, q₁, q₂, hsol, hq₂0, by rw [hq₁0, hnorm₀],
    hq₁_top, hq₂_top⟩

end Witnesses

end Papers.arxiv_2212_05644
