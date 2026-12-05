module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Duchemin, Jens Eggers, "MARS : a
   Method for the Adaptive Removal of Stiffness in PDEs", arXiv:2207.10646,
   https://arxiv.org/abs/2207.10646, DOI: https://doi.org/10.1016/j.jcp.2022.111624. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Adaptive Stabilization and Spectral Noise Detection

Formalization of Section 2 of Duchemin and Eggers, *MARS: a Method for
the Adaptive Removal of Stiffness in PDEs* (`arXiv:2207.10646`): per-mode adaptive update of the
damping spectrum `λ(k)`, `2n`-point symmetric Lagrange polynomial spatial smoothing of the
truncation error estimator, and the resulting spectral noise measure `ε(k)`.

## Main declarations

- `adaptiveLambdaStep`, `adaptiveLambdaUpdate`, `adaptiveLambdaUpdateNorm`: single-step update
  rule multiplying `λ(k)` by `6 / 5` (`1.2`) when `ε(k) > ε_u` and dividing by `51 / 50`
  (`1.02`) otherwise, together with positivity, iterated geometric growth/decay, and the
  asymmetric hysteresis bounds `(6 / 5) * (50 / 51)^10 < 1 < (6 / 5) * (50 / 51)^9`.
- `symmetricStencilOffsets`, `smooth1DLagrange`: `2n`-point symmetric stencil
  `{-n, ..., -1, 1, ..., n}` excluding `0` and degree-`(2n - 1)` Lagrange polynomial interpolation
  evaluated at the central grid point.
- `smooth1DLagrange_poly_exact`: exact reproduction of polynomials of degree at most `2n - 1`
  for `n ≥ 1` and nonzero grid spacing `dx`.
- `smooth1DLagrange_two_eq`, `sub_smooth1DLagrange_two_eq`: explicit 4-point stencil
  `(-E_{j-2} + 4 E_{j-1} + 4 E_{j+1} - E_{j+2}) / 6` and fourth-difference high-pass residual at
  `n = 2`.
- `smooth1DTwoComplex`, `noiseMeasure1D`, `noiseMeasure1D_eq_dft_sub`,
  `noiseMeasure1D_smooth1DTwo_fourier_mode`: spectral noise measure `ε(k) = Ê_k - Ē̂_k` and
  exact Fourier-mode symbol `((cos(2 k dα) - 4 cos(k dα) + 3) / 3) = (8 / 3) sin^4(k dα / 2)`
  showing `O((k dα)^4)` suppression of resolved low wavenumbers and `O(1)` sensitivity at grid
  scales.

## Source correspondence

- Adaptive damping update (`Stiff.tex`, lines 414–418): `adaptiveLambdaStep`,
  `adaptiveLambdaUpdate`, `adaptiveLambdaUpdateNorm`, `iterate_adaptiveLambdaStep_of_le`,
  `tendsto_iterate_adaptiveLambdaStep_of_le`, `iterate_adaptiveLambdaStep_of_gt`,
  `adaptiveLambda_decay_ten_lt_one`, `adaptiveLambda_decay_nine_gt_one`.
- Equation `interp` (`Stiff.tex`, lines 476–481): `symmetricStencilOffsets`, `smooth1DLagrange`,
  `smooth1DLagrange_poly_exact`, `smooth1DLagrange_two_eq`, `sub_smooth1DLagrange_two_eq`.
- Equation `epsilon` (`Stiff.tex`, lines 484–487, 510–521): `smooth1DTwoComplex`,
  `noiseMeasure1D`, `noiseMeasure1D_eq_dft_sub`, `noiseMeasure1D_smooth1DTwo_fourier_mode`,
  `smooth1DTwo_gain_eq_sin_pow_four`, `smooth1DTwo_gain_le_fourth_order`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_10646

open Filter Polynomial Topology

section AdaptiveSpectrumUpdate

/-- Single-step adaptive update of a Fourier damping parameter `lam` given threshold `epsU` and
measured mode noise `epsLam`: increases `lam` by `6 / 5` (`1.2`) when `epsU < epsLam` and divides
`lam` by `51 / 50` (`1.02`) otherwise (assigning the equality boundary `epsLam = epsU` to the
non-increasing branch). -/
noncomputable def adaptiveLambdaStep (epsU epsLam lam : ℝ) : ℝ :=
  if epsU < epsLam then (6 / 5 : ℝ) * lam else lam / (51 / 50 : ℝ)

theorem adaptiveLambdaStep_def :
    adaptiveLambdaStep = fun epsU epsLam lam ↦
      if epsU < epsLam then (6 / 5 : ℝ) * lam else lam / (51 / 50 : ℝ) :=
  rfl

@[simp]
theorem adaptiveLambdaStep_apply (epsU epsLam lam : ℝ) :
    adaptiveLambdaStep epsU epsLam lam =
      if epsU < epsLam then (6 / 5 : ℝ) * lam else lam / (51 / 50 : ℝ) :=
  rfl

/-- Per-mode adaptive update of a real damping spectrum `lam : ι → ℝ` from a real-valued spectral
noise measure `epsSpec : ι → ℝ` and threshold `epsU`. -/
noncomputable def adaptiveLambdaUpdate {ι : Type*} (epsU : ℝ) (epsSpec lam : ι → ℝ) (k : ι) : ℝ :=
  adaptiveLambdaStep epsU (epsSpec k) (lam k)

theorem adaptiveLambdaUpdate_def {ι : Type*} :
    @adaptiveLambdaUpdate ι = fun epsU epsSpec lam k ↦
      adaptiveLambdaStep epsU (epsSpec k) (lam k) :=
  rfl

@[simp]
theorem adaptiveLambdaUpdate_apply {ι : Type*} (epsU : ℝ) (epsSpec lam : ι → ℝ) (k : ι) :
    adaptiveLambdaUpdate epsU epsSpec lam k = adaptiveLambdaStep epsU (epsSpec k) (lam k) :=
  rfl

/-- Per-mode adaptive update of a real damping spectrum `lam : ι → ℝ` driven by the modulus
`‖epsHat k‖` of a complex-valued Fourier noise measure `epsHat : ι → ℂ`. -/
noncomputable def adaptiveLambdaUpdateNorm {ι : Type*} (epsU : ℝ) (epsHat : ι → ℂ) (lam : ι → ℝ)
    (k : ι) : ℝ :=
  adaptiveLambdaStep epsU ‖epsHat k‖ (lam k)

theorem adaptiveLambdaUpdateNorm_def {ι : Type*} :
    @adaptiveLambdaUpdateNorm ι = fun epsU epsHat lam k ↦
      adaptiveLambdaStep epsU ‖epsHat k‖ (lam k) :=
  rfl

@[simp]
theorem adaptiveLambdaUpdateNorm_apply {ι : Type*} (epsU : ℝ) (epsHat : ι → ℂ) (lam : ι → ℝ)
    (k : ι) :
    adaptiveLambdaUpdateNorm epsU epsHat lam k = adaptiveLambdaStep epsU ‖epsHat k‖ (lam k) :=
  rfl

/-- When `epsU < epsLam`, one adaptive step multiplies `lam` by `6 / 5`. -/
theorem adaptiveLambdaStep_of_gt {epsU epsLam lam : ℝ} (h : epsU < epsLam) :
    adaptiveLambdaStep epsU epsLam lam = (6 / 5 : ℝ) * lam := by
  simp [h]

/-- When `epsLam ≤ epsU`, one adaptive step divides `lam` by `51 / 50`. -/
theorem adaptiveLambdaStep_of_le {epsU epsLam lam : ℝ} (h : epsLam ≤ epsU) :
    adaptiveLambdaStep epsU epsLam lam = lam / (51 / 50 : ℝ) := by
  simp [not_lt.mpr h]

/-- When `epsLam < epsU`, one adaptive step divides `lam` by `51 / 50`. -/
theorem adaptiveLambdaStep_of_lt {epsU epsLam lam : ℝ} (h : epsLam < epsU) :
    adaptiveLambdaStep epsU epsLam lam = lam / (51 / 50 : ℝ) :=
  adaptiveLambdaStep_of_le h.le

/-- Non-negativity of `lam` is preserved by `adaptiveLambdaStep`. -/
theorem adaptiveLambdaStep_nonneg {epsU epsLam lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ adaptiveLambdaStep epsU epsLam lam := by
  rw [adaptiveLambdaStep_apply]
  split_ifs <;> linarith

/-- Strict positivity of `lam` is preserved by `adaptiveLambdaStep`. -/
theorem adaptiveLambdaStep_pos {epsU epsLam lam : ℝ} (hlam : 0 < lam) :
    0 < adaptiveLambdaStep epsU epsLam lam := by
  rw [adaptiveLambdaStep_apply]
  split_ifs <;> linarith

/-- When `lam > 0` and `epsU < epsLam`, `adaptiveLambdaStep` strictly increases `lam`. -/
theorem adaptiveLambdaStep_gt_of_gt {epsU epsLam lam : ℝ} (hlam : 0 < lam) (h : epsU < epsLam) :
    lam < adaptiveLambdaStep epsU epsLam lam := by
  rw [adaptiveLambdaStep_of_gt h]
  linarith

/-- When `lam > 0` and `epsLam ≤ epsU`, `adaptiveLambdaStep` strictly decreases `lam`. -/
theorem adaptiveLambdaStep_lt_of_le {epsU epsLam lam : ℝ} (hlam : 0 < lam) (h : epsLam ≤ epsU) :
    adaptiveLambdaStep epsU epsLam lam < lam := by
  rw [adaptiveLambdaStep_of_le h]
  linarith

/-- When `lam ≥ 0` and `epsLam ≤ epsU`, `adaptiveLambdaStep` does not increase `lam`. -/
theorem adaptiveLambdaStep_le_of_le {epsU epsLam lam : ℝ} (hlam : 0 ≤ lam) (h : epsLam ≤ epsU) :
    adaptiveLambdaStep epsU epsLam lam ≤ lam := by
  rw [adaptiveLambdaStep_of_le h]
  linarith

/-- When `lam ≥ 0` and `epsU < epsLam`, `adaptiveLambdaStep` does not decrease `lam`. -/
theorem adaptiveLambdaStep_ge_of_gt {epsU epsLam lam : ℝ} (hlam : 0 ≤ lam) (h : epsU < epsLam) :
    lam ≤ adaptiveLambdaStep epsU epsLam lam := by
  rw [adaptiveLambdaStep_of_gt h]
  linarith

/-- For `lam ≥ 0`, one step stays within `[(50 / 51) * lam, (6 / 5) * lam]`. -/
theorem adaptiveLambdaStep_bounds {epsU epsLam lam : ℝ} (hlam : 0 ≤ lam) :
    (50 / 51 : ℝ) * lam ≤ adaptiveLambdaStep epsU epsLam lam ∧
      adaptiveLambdaStep epsU epsLam lam ≤ (6 / 5 : ℝ) * lam := by
  rw [adaptiveLambdaStep_apply]
  split_ifs <;> constructor <;> linarith

/-- Pointwise non-negativity preservation for `adaptiveLambdaUpdate`. -/
theorem adaptiveLambdaUpdate_nonneg {ι : Type*} {epsU : ℝ} {epsSpec lam : ι → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (k : ι) :
    0 ≤ adaptiveLambdaUpdate epsU epsSpec lam k :=
  adaptiveLambdaStep_nonneg (hlam k)

/-- Pointwise strict positivity preservation for `adaptiveLambdaUpdate`. -/
theorem adaptiveLambdaUpdate_pos {ι : Type*} {epsU : ℝ} {epsSpec lam : ι → ℝ}
    (hlam : ∀ k, 0 < lam k) (k : ι) :
    0 < adaptiveLambdaUpdate epsU epsSpec lam k :=
  adaptiveLambdaStep_pos (hlam k)

/-- Pointwise non-negativity preservation for `adaptiveLambdaUpdateNorm`. -/
theorem adaptiveLambdaUpdateNorm_nonneg {ι : Type*} {epsU : ℝ} {epsHat : ι → ℂ} {lam : ι → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (k : ι) :
    0 ≤ adaptiveLambdaUpdateNorm epsU epsHat lam k :=
  adaptiveLambdaStep_nonneg (hlam k)

/-- Pointwise strict positivity preservation for `adaptiveLambdaUpdateNorm`. -/
theorem adaptiveLambdaUpdateNorm_pos {ι : Type*} {epsU : ℝ} {epsHat : ι → ℂ} {lam : ι → ℝ}
    (hlam : ∀ k, 0 < lam k) (k : ι) :
    0 < adaptiveLambdaUpdateNorm epsU epsHat lam k :=
  adaptiveLambdaStep_pos (hlam k)

/-- Under persistent sub-threshold noise `epsLam ≤ epsU`, `m` adaptive steps scale `lam` by
`(50 / 51) ^ m`. -/
theorem iterate_adaptiveLambdaStep_of_le {epsU epsLam lam : ℝ} (h : epsLam ≤ epsU) (m : ℕ) :
    Nat.iterate (adaptiveLambdaStep epsU epsLam) m lam = ((50 / 51 : ℝ) ^ m) * lam := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, adaptiveLambdaStep_of_le h, pow_succ']
    ring

/-- Under persistent sub-threshold noise `epsLam ≤ epsU`, the iterated damping parameter decays
geometrically to `0`. -/
theorem tendsto_iterate_adaptiveLambdaStep_of_le {epsU epsLam : ℝ} (h : epsLam ≤ epsU)
    (lam : ℝ) :
    Tendsto (fun m ↦ Nat.iterate (adaptiveLambdaStep epsU epsLam) m lam) atTop (nhds 0) := by
  simp_rw [iterate_adaptiveLambdaStep_of_le h]
  have hpow : Tendsto (fun m : ℕ ↦ (50 / 51 : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hpow.mul_const lam

/-- Under persistent super-threshold noise `epsU < epsLam`, `m` adaptive steps scale `lam` by
`(6 / 5) ^ m`. -/
theorem iterate_adaptiveLambdaStep_of_gt {epsU epsLam lam : ℝ} (h : epsU < epsLam) (m : ℕ) :
    Nat.iterate (adaptiveLambdaStep epsU epsLam) m lam = ((6 / 5 : ℝ) ^ m) * lam := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, adaptiveLambdaStep_of_gt h, pow_succ']
    ring

/-- Under persistent super-threshold noise `epsU < epsLam` with `0 < lam`, the iterated damping
parameter diverges to `+∞`. -/
theorem tendsto_iterate_adaptiveLambdaStep_of_gt {epsU epsLam lam : ℝ} (hlam : 0 < lam)
    (h : epsU < epsLam) :
    Tendsto (fun m ↦ Nat.iterate (adaptiveLambdaStep epsU epsLam) m lam) atTop atTop := by
  simp_rw [iterate_adaptiveLambdaStep_of_gt h]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hlam

/-- Asymmetric hysteresis: one growth step by `6 / 5` followed by `10` decay steps by `50 / 51`
gives a net reduction factor `< 1`. -/
theorem adaptiveLambda_decay_ten_lt_one : (6 / 5 : ℝ) * (50 / 51 : ℝ) ^ 10 < 1 := by
  norm_num

/-- Asymmetric hysteresis: `9` decay steps by `50 / 51` do not yet undo a single growth step by
`6 / 5`. -/
theorem adaptiveLambda_decay_nine_gt_one : 1 < (6 / 5 : ℝ) * (50 / 51 : ℝ) ^ 9 := by
  norm_num

end AdaptiveSpectrumUpdate

section LagrangeStencilSmoothing

/-- The `2n`-point symmetric integer offset stencil `{-n, ..., -1, 1, ..., n}` excluding `0`. -/
def symmetricStencilOffsets (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0

theorem symmetricStencilOffsets_def :
    symmetricStencilOffsets = fun n : ℕ ↦ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0 :=
  rfl

@[simp]
theorem symmetricStencilOffsets_apply (n : ℕ) :
    symmetricStencilOffsets n = (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0 :=
  rfl

/-- Membership characterization for `symmetricStencilOffsets n`. -/
theorem mem_symmetricStencilOffsets_iff (n : ℕ) (m : ℤ) :
    m ∈ symmetricStencilOffsets n ↔ -(n : ℤ) ≤ m ∧ m ≤ (n : ℤ) ∧ m ≠ 0 := by
  simp only [symmetricStencilOffsets_apply, Finset.mem_erase, ne_eq, Finset.mem_Icc]
  tauto

/-- The symmetric punctured stencil `symmetricStencilOffsets n` has cardinality `2 * n`. -/
theorem card_symmetricStencilOffsets (n : ℕ) : (symmetricStencilOffsets n).card = 2 * n := by
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    simp
  rw [symmetricStencilOffsets_apply, Finset.card_erase_of_mem hmem, Int.card_Icc]
  omega

/-- For nonzero grid spacing `dx ≠ 0`, the stencil coordinates `m ↦ (m : ℝ) * dx` are injective
on `symmetricStencilOffsets n`. -/
theorem injOn_stencilNodes {n : ℕ} {dx : ℝ} (hdx : dx ≠ 0) :
    Set.InjOn (fun m : ℤ ↦ (m : ℝ) * dx) (symmetricStencilOffsets n) := by
  intro m₁ _ m₂ _ h
  exact Int.cast_injective (mul_right_cancel₀ hdx h)

/-- `2n`-point symmetric Lagrange polynomial smoothing operator: interpolates `E` on the `2n`
neighboring grid points `j + m` (`m ∈ {-n, ..., -1, 1, ..., n}`) by a polynomial of degree at most
`2n - 1` and evaluates at the central offset `0`. -/
noncomputable def smooth1DLagrange {N : ℕ} (n : ℕ) (dx : ℝ) (E : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  Polynomial.eval 0
    (Lagrange.interpolate (symmetricStencilOffsets n) (fun m : ℤ ↦ (m : ℝ) * dx)
      (fun m : ℤ ↦ E (j + (m : ZMod N))))

theorem smooth1DLagrange_def {N : ℕ} :
    @smooth1DLagrange N = fun n dx E j ↦
      Polynomial.eval 0
        (Lagrange.interpolate (symmetricStencilOffsets n) (fun m : ℤ ↦ (m : ℝ) * dx)
          (fun m : ℤ ↦ E (j + (m : ZMod N)))) :=
  rfl

@[simp]
theorem smooth1DLagrange_apply {N : ℕ} (n : ℕ) (dx : ℝ) (E : ZMod N → ℝ) (j : ZMod N) :
    smooth1DLagrange n dx E j =
      Polynomial.eval 0
        (Lagrange.interpolate (symmetricStencilOffsets n) (fun m : ℤ ↦ (m : ℝ) * dx)
          (fun m : ℤ ↦ E (j + (m : ZMod N)))) :=
  rfl

/-- Exact polynomial reproduction: for `1 ≤ n` and `dx ≠ 0`, if `E` agrees on the `2n`-point
punctured neighborhood of `j` with a polynomial `P` of degree at most `2 * n - 1`, then
`smooth1DLagrange n dx E j = P.eval 0`. -/
theorem smooth1DLagrange_poly_exact {N : ℕ} {n : ℕ} (hn : 1 ≤ n) {dx : ℝ} (hdx : dx ≠ 0)
    (E : ZMod N → ℝ) (j : ZMod N) (P : ℝ[X]) (hdeg : P.natDegree ≤ 2 * n - 1)
    (hval : ∀ m ∈ symmetricStencilOffsets n, E (j + (m : ZMod N)) = P.eval ((m : ℝ) * dx)) :
    smooth1DLagrange n dx E j = P.eval 0 := by
  have hinterp :
      Lagrange.interpolate (symmetricStencilOffsets n) (fun m : ℤ ↦ (m : ℝ) * dx)
          (fun m : ℤ ↦ E (j + (m : ZMod N))) =
        Lagrange.interpolate (symmetricStencilOffsets n) (fun m : ℤ ↦ (m : ℝ) * dx)
          (fun m : ℤ ↦ P.eval ((m : ℝ) * dx)) :=
    Lagrange.interpolate_eq_of_values_eq_on _ _ hval
  have hdegLt : P.degree < ((symmetricStencilOffsets n).card : WithBot ℕ) := by
    rw [card_symmetricStencilOffsets]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
  have hpoly :
      P = Lagrange.interpolate (symmetricStencilOffsets n) (fun m : ℤ ↦ (m : ℝ) * dx)
        (fun m : ℤ ↦ P.eval ((m : ℝ) * dx)) :=
    Lagrange.eq_interpolate (injOn_stencilNodes hdx) hdegLt
  rw [smooth1DLagrange_apply, hinterp, ← hpoly]

/-- For `1 ≤ n` and `dx ≠ 0`, `smooth1DLagrange n dx` reproduces constant grid functions. -/
theorem smooth1DLagrange_const {N : ℕ} {n : ℕ} (hn : 1 ≤ n) {dx : ℝ} (hdx : dx ≠ 0) (c : ℝ)
    (j : ZMod N) :
    smooth1DLagrange n dx (fun _ ↦ c) j = c := by
  simpa using smooth1DLagrange_poly_exact hn hdx (fun _ ↦ c) j (Polynomial.C c)
    (by simp) (fun _ _ ↦ by simp)

/-- Closed-form 4-point symmetric Lagrange smoother at `n = 2` (`dx ≠ 0`):
`Ē_j = (-E_{j-2} + 4 E_{j-1} + 4 E_{j+1} - E_{j+2}) / 6`. -/
theorem smooth1DLagrange_two_eq {N : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (E : ZMod N → ℝ) (j : ZMod N) :
    smooth1DLagrange 2 dx E j =
      (-E (j - 2) + 4 * E (j - 1) + 4 * E (j + 1) - E (j + 2)) / 6 := by
  let c₀ : ℝ := (-E (j - 2) + 4 * E (j - 1) + 4 * E (j + 1) - E (j + 2)) / 6
  let c₁ : ℝ := (E (j - 2) - 8 * E (j - 1) + 8 * E (j + 1) - E (j + 2)) / (12 * dx)
  let c₂ : ℝ := (E (j - 2) - E (j - 1) - E (j + 1) + E (j + 2)) / (6 * dx ^ 2)
  let c₃ : ℝ := (-E (j - 2) + 2 * E (j - 1) - 2 * E (j + 1) + E (j + 2)) / (12 * dx ^ 3)
  let P : ℝ[X] := C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3
  have hP0 : P.eval 0 = c₀ := by
    simp [P]
  have hdeg : P.natDegree ≤ 2 * 2 - 1 := by
    dsimp [P]
    compute_degree!
  have hval : ∀ m ∈ symmetricStencilOffsets 2, E (j + (m : ZMod N)) = P.eval ((m : ℝ) * dx) := by
    intro m hm
    rw [mem_symmetricStencilOffsets_iff] at hm
    rcases hm with ⟨hlo, hhi, hne⟩
    have hcases : m = -2 ∨ m = -1 ∨ m = 1 ∨ m = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hj : j + ((-2 : ℤ) : ZMod N) = j - 2 := by
        rw [Int.cast_neg, Int.cast_ofNat, ← sub_eq_add_neg]
      rw [hj]
      simp only [P, c₀, c₁, c₂, c₃, eval_add, eval_mul, eval_C, eval_X, eval_pow, Int.cast_neg,
        Int.cast_ofNat]
      field_simp [hdx]
      ring
    · have hj : j + ((-1 : ℤ) : ZMod N) = j - 1 := by
        rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]
      rw [hj]
      simp only [P, c₀, c₁, c₂, c₃, eval_add, eval_mul, eval_C, eval_X, eval_pow, Int.cast_neg,
        Int.cast_one]
      field_simp [hdx]
      ring
    · have hj : j + ((1 : ℤ) : ZMod N) = j + 1 := by simp
      rw [hj]
      simp only [P, c₀, c₁, c₂, c₃, eval_add, eval_mul, eval_C, eval_X, eval_pow, Int.cast_one]
      field_simp [hdx]
      ring
    · have hj : j + ((2 : ℤ) : ZMod N) = j + 2 := by simp
      rw [hj]
      simp only [P, c₀, c₁, c₂, c₃, eval_add, eval_mul, eval_C, eval_X, eval_pow, Int.cast_ofNat]
      field_simp [hdx]
      ring
  rw [smooth1DLagrange_poly_exact (by decide) hdx E j P hdeg hval, hP0]

/-- High-pass fourth-difference residual at `n = 2` (`dx ≠ 0`):
`E_j - Ē_j = (E_{j-2} - 4 E_{j-1} + 6 E_j - 4 E_{j+1} + E_{j+2}) / 6`. -/
theorem sub_smooth1DLagrange_two_eq {N : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (E : ZMod N → ℝ)
    (j : ZMod N) :
    E j - smooth1DLagrange 2 dx E j =
      (E (j - 2) - 4 * E (j - 1) + 6 * E j - 4 * E (j + 1) + E (j + 2)) / 6 := by
  rw [smooth1DLagrange_two_eq hdx]
  ring

end LagrangeStencilSmoothing

section SpectralNoiseMeasure

/-- Complex-valued 4-point symmetric smoother (`n = 2`):
`Ē_j = (-E_{j-2} + 4 E_{j-1} + 4 E_{j+1} - E_{j+2}) / 6`. -/
noncomputable def smooth1DTwoComplex {N : ℕ} (E : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  (-E (j - 2) + 4 * E (j - 1) + 4 * E (j + 1) - E (j + 2)) / 6

theorem smooth1DTwoComplex_def {N : ℕ} :
    @smooth1DTwoComplex N = fun E j ↦
      (-E (j - 2) + 4 * E (j - 1) + 4 * E (j + 1) - E (j + 2)) / 6 :=
  rfl

@[simp]
theorem smooth1DTwoComplex_apply {N : ℕ} (E : ZMod N → ℂ) (j : ZMod N) :
    smooth1DTwoComplex E j =
      (-E (j - 2) + 4 * E (j - 1) + 4 * E (j + 1) - E (j + 2)) / 6 :=
  rfl

/-- High-pass fourth-difference residual for `smooth1DTwoComplex`:
`E_j - Ē_j = (E_{j-2} - 4 E_{j-1} + 6 E_j - 4 E_{j+1} + E_{j+2}) / 6`. -/
theorem sub_smooth1DTwoComplex_eq {N : ℕ} (E : ZMod N → ℂ) (j : ZMod N) :
    E j - smooth1DTwoComplex E j =
      (E (j - 2) - 4 * E (j - 1) + 6 * E j - 4 * E (j + 1) + E (j + 2)) / 6 := by
  rw [smooth1DTwoComplex_apply]
  ring

/-- Compatibility of `smooth1DTwoComplex` with real `smooth1DLagrange 2 dx` for `dx ≠ 0`. -/
theorem smooth1DTwoComplex_ofReal {N : ℕ} {dx : ℝ} (hdx : dx ≠ 0) (E : ZMod N → ℝ)
    (j : ZMod N) :
    smooth1DTwoComplex (fun i ↦ (E i : ℂ)) j = (smooth1DLagrange 2 dx E j : ℂ) := by
  rw [smooth1DTwoComplex_apply, smooth1DLagrange_two_eq hdx]
  push_cast
  ring

/-- Spectral noise measure `ε(k) = Ê_k - Ē̂_k` defined via `ZMod.dft`. -/
noncomputable def noiseMeasure1D {N : ℕ} [NeZero N] (E EBar : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ZMod.dft E k - ZMod.dft EBar k

theorem noiseMeasure1D_def {N : ℕ} [NeZero N] :
    @noiseMeasure1D N _ = fun E EBar k ↦ ZMod.dft E k - ZMod.dft EBar k :=
  rfl

@[simp]
theorem noiseMeasure1D_apply {N : ℕ} [NeZero N] (E EBar : ZMod N → ℂ) (k : ZMod N) :
    noiseMeasure1D E EBar k = ZMod.dft E k - ZMod.dft EBar k :=
  rfl

/-- Linearity of `ZMod.dft` identifies `noiseMeasure1D E EBar k` with `ZMod.dft (E - EBar) k`. -/
theorem noiseMeasure1D_eq_dft_sub {N : ℕ} [NeZero N] (E EBar : ZMod N → ℂ) (k : ZMod N) :
    noiseMeasure1D E EBar k = ZMod.dft (E - EBar) k := by
  rw [noiseMeasure1D_apply, map_sub, Pi.sub_apply]

private lemma fourier_mode_shift {N : ℕ} [NeZero N] (k m : ℤ) (j : ZMod N) :
    let dAlpha : ℝ := 2 * Real.pi / N
    Complex.exp (Complex.I * k * ((j + (m : ZMod N)).val : ℂ) * dAlpha) =
      Complex.exp (Complex.I * k * m * dAlpha) *
        Complex.exp (Complex.I * k * (j.val : ℂ) * dAlpha) := by
  intro dAlpha
  have hcast : (((j + (m : ZMod N)).val : ℤ) : ZMod N) = (((j.val : ℤ) + m : ℤ) : ZMod N) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ((j + (m : ZMod N)).val : ℤ) ((j.val : ℤ) + m) N).mp
      hcast
  have hvalInt : ((j + (m : ZMod N)).val : ℤ) = (j.val : ℤ) + m - (N : ℤ) * q := by
    omega
  have hval : (((j + (m : ZMod N)).val : ℕ) : ℂ) = (j.val : ℂ) + m - (q : ℂ) * N := by
    have hq' : (((j + (m : ZMod N)).val : ℤ) : ℂ) = (((j.val : ℤ) + m - N * q : ℤ) : ℂ) := by
      exact_mod_cast hvalInt
    simpa [mul_comm] using hq'
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hperiod :
      Complex.I * k * ((q : ℂ) * N) * (dAlpha : ℂ) = (q * k) * (2 * Real.pi * Complex.I) := by
    dsimp [dAlpha]
    push_cast
    field_simp [hN]
  have hexp :
      Complex.I * k * (((j + (m : ZMod N)).val : ℕ) : ℂ) * (dAlpha : ℂ) =
        Complex.I * k * m * (dAlpha : ℂ) +
          Complex.I * k * (j.val : ℂ) * (dAlpha : ℂ) +
          ((-q) * k : ℤ) * (2 * Real.pi * Complex.I) := by
    calc
      Complex.I * k * (((j + (m : ZMod N)).val : ℕ) : ℂ) * (dAlpha : ℂ)
        = Complex.I * k * ((j.val : ℂ) + m - (q : ℂ) * N) * (dAlpha : ℂ) := by rw [hval]
      _ = Complex.I * k * m * (dAlpha : ℂ) + Complex.I * k * (j.val : ℂ) * (dAlpha : ℂ) -
            Complex.I * k * ((q : ℂ) * N) * (dAlpha : ℂ) := by ring
      _ = Complex.I * k * m * (dAlpha : ℂ) + Complex.I * k * (j.val : ℂ) * (dAlpha : ℂ) +
            ((-q) * k : ℤ) * (2 * Real.pi * Complex.I) := by
          rw [hperiod]
          push_cast
          ring
  rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  ring

/-- Eigenfunction action of the 4-point residual `E - smooth1DTwoComplex E` on a discrete Fourier
mode `E i = exp(I * k * i.val * dAlpha)` with `dAlpha = 2 * π / N`:
`E j - smooth1DTwoComplex E j = ((cos(2 * k * dAlpha) - 4 * cos(k * dAlpha) + 3) / 3) * E j`. -/
theorem noiseMeasure1D_smooth1DTwo_fourier_mode {N : ℕ} [NeZero N] (k : ℤ) (j : ZMod N) :
    let dAlpha : ℝ := 2 * Real.pi / N
    let E : ZMod N → ℂ := fun i ↦ Complex.exp (Complex.I * k * i.val * dAlpha)
    E j - smooth1DTwoComplex E j =
      (((Real.cos (2 * k * dAlpha) - 4 * Real.cos (k * dAlpha) + 3) / 3 : ℝ) : ℂ) * E j := by
  intro dAlpha E
  let θ : ℂ := (k : ℂ) * (dAlpha : ℂ)
  have hmode (m : ℤ) : E (j + (m : ZMod N)) = Complex.exp ((m : ℂ) * Complex.I * θ) * E j := by
    have h := fourier_mode_shift k m j
    dsimp only at h
    dsimp [E]
    rw [h]
    congr 2
    dsimp [θ, dAlpha]
    push_cast
    ring
  have hm1 : E (j + 1) = Complex.exp (Complex.I * θ) * E j := by
    simpa using hmode 1
  have hsub1 : E (j - 1) = Complex.exp (-Complex.I * θ) * E j := by
    have hshift : j + ((-1 : ℤ) : ZMod N) = j - 1 := by
      rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]
    have h := hmode (-1)
    rw [hshift] at h
    simpa using h
  have hm2 : E (j + 2) = Complex.exp (2 * Complex.I * θ) * E j := by
    simpa using hmode 2
  have hsub2 : E (j - 2) = Complex.exp (-2 * Complex.I * θ) * E j := by
    have hshift : j + ((-2 : ℤ) : ZMod N) = j - 2 := by
      rw [Int.cast_neg, Int.cast_ofNat, ← sub_eq_add_neg]
    have h := hmode (-2)
    rw [hshift] at h
    simpa using h
  have hcos1 : Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) = 2 * Complex.cos θ := by
    rw [Complex.cos]
    have h1 : θ * Complex.I = Complex.I * θ := mul_comm _ _
    have h2 : -θ * Complex.I = -Complex.I * θ := by ring
    rw [h1, h2]
    ring
  have hcos2 :
      Complex.exp (2 * Complex.I * θ) + Complex.exp (-2 * Complex.I * θ) =
        2 * Complex.cos (2 * θ) := by
    rw [Complex.cos]
    have h1 : 2 * θ * Complex.I = 2 * Complex.I * θ := by ring
    have h2 : -(2 * θ) * Complex.I = -2 * Complex.I * θ := by ring
    rw [h1, h2]
    ring
  have hreal :
      (((Real.cos (2 * k * dAlpha) - 4 * Real.cos (k * dAlpha) + 3) / 3 : ℝ) : ℂ) =
        (Complex.cos (2 * θ) - 4 * Complex.cos θ + 3) / 3 := by
    dsimp [θ]
    push_cast
    rw [mul_assoc]
  rw [sub_smooth1DTwoComplex_eq, hsub2, hsub1, hm1, hm2, hreal]
  calc
    (Complex.exp (-2 * Complex.I * θ) * E j - 4 * (Complex.exp (-Complex.I * θ) * E j) +
        6 * E j - 4 * (Complex.exp (Complex.I * θ) * E j) +
        Complex.exp (2 * Complex.I * θ) * E j) / 6
      = (((Complex.exp (2 * Complex.I * θ) + Complex.exp (-2 * Complex.I * θ)) -
          4 * (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) + 6) / 6) * E j := by
        ring
    _ = ((2 * Complex.cos (2 * θ) - 4 * (2 * Complex.cos θ) + 6) / 6) * E j := by
        rw [hcos2, hcos1]
    _ = (Complex.cos (2 * θ) - 4 * Complex.cos θ + 3) / 3 * E j := by
        ring

/-- In Fourier space, `noiseMeasure1D E (smooth1DTwoComplex E) m` multiplies `ZMod.dft E m` by the
real spectral filter gain `(cos(2 * k * dAlpha) - 4 * cos(k * dAlpha) + 3) / 3`. -/
theorem noiseMeasure1D_dft_smooth1DTwo_fourier_mode {N : ℕ} [NeZero N] (k : ℤ) (m : ZMod N) :
    let dAlpha : ℝ := 2 * Real.pi / N
    let E : ZMod N → ℂ := fun i ↦ Complex.exp (Complex.I * k * i.val * dAlpha)
    noiseMeasure1D E (smooth1DTwoComplex E) m =
      (((Real.cos (2 * k * dAlpha) - 4 * Real.cos (k * dAlpha) + 3) / 3 : ℝ) : ℂ) *
        ZMod.dft E m := by
  intro dAlpha E
  let g : ℂ := (((Real.cos (2 * k * dAlpha) - 4 * Real.cos (k * dAlpha) + 3) / 3 : ℝ) : ℂ)
  have hfun : E - smooth1DTwoComplex E = g • E := by
    ext j
    exact noiseMeasure1D_smooth1DTwo_fourier_mode k j
  rw [noiseMeasure1D_eq_dft_sub, hfun, map_smul, Pi.smul_apply, smul_eq_mul]

/-- Exact trigonometric factorization of the 4-point noise-detection spectral gain:
`(cos(2 θ) - 4 cos(θ) + 3) / 3 = (8 / 3) * sin(θ / 2) ^ 4`. -/
theorem smooth1DTwo_gain_eq_sin_pow_four (θ : ℝ) :
    (Real.cos (2 * θ) - 4 * Real.cos θ + 3) / 3 = (8 / 3 : ℝ) * (Real.sin (θ / 2)) ^ 4 := by
  have h2 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
  have hhalf : (Real.sin (θ / 2)) ^ 2 = (1 - Real.cos θ) / 2 := by
    have h := Real.sin_sq_eq_half_sub (θ / 2)
    have harg : 2 * (θ / 2) = θ := by ring
    rw [harg] at h
    linarith
  have hpow4 : (Real.sin (θ / 2)) ^ 4 = ((Real.sin (θ / 2)) ^ 2) ^ 2 := by ring
  rw [h2, hpow4, hhalf]
  ring

/-- The 4-point noise-detection spectral gain is everywhere non-negative. -/
theorem smooth1DTwo_gain_nonneg (θ : ℝ) :
    0 ≤ (Real.cos (2 * θ) - 4 * Real.cos θ + 3) / 3 := by
  rw [smooth1DTwo_gain_eq_sin_pow_four]
  positivity

/-- The 4-point noise-detection spectral gain is bounded above by `8 / 3`. -/
theorem smooth1DTwo_gain_le_eight_thirds (θ : ℝ) :
    (Real.cos (2 * θ) - 4 * Real.cos θ + 3) / 3 ≤ 8 / 3 := by
  rw [smooth1DTwo_gain_eq_sin_pow_four]
  have hsq : (Real.sin (θ / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one (θ / 2)
  have hsq0 : 0 ≤ (Real.sin (θ / 2)) ^ 2 := sq_nonneg _
  nlinarith [show (Real.sin (θ / 2)) ^ 4 = ((Real.sin (θ / 2)) ^ 2) ^ 2 by ring]

/-- At the Nyquist grid-scale mode `θ = π`, the 4-point spectral gain attains its maximum
`8 / 3`. -/
theorem smooth1DTwo_gain_nyquist :
    (Real.cos (2 * Real.pi) - 4 * Real.cos Real.pi + 3) / 3 = 8 / 3 := by
  rw [Real.cos_two_pi, Real.cos_pi]
  norm_num

/-- Fourth-order suppression at resolved wavenumbers: the 4-point spectral gain is bounded above
by `θ ^ 4 / 6` for all `θ : ℝ`. -/
theorem smooth1DTwo_gain_le_fourth_order (θ : ℝ) :
    (Real.cos (2 * θ) - 4 * Real.cos θ + 3) / 3 ≤ θ ^ 4 / 6 := by
  rw [smooth1DTwo_gain_eq_sin_pow_four]
  have hsq : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := Real.sin_sq_le_sq
  have hsq0 : 0 ≤ (Real.sin (θ / 2)) ^ 2 := sq_nonneg _
  have hpow4 : (Real.sin (θ / 2)) ^ 4 ≤ ((θ / 2) ^ 2) ^ 2 := by
    nlinarith [show (Real.sin (θ / 2)) ^ 4 = ((Real.sin (θ / 2)) ^ 2) ^ 2 by ring]
  linarith [show (8 / 3 : ℝ) * ((θ / 2) ^ 2) ^ 2 = θ ^ 4 / 6 by ring]

end SpectralNoiseMeasure

end Papers.arxiv_2207_10646
