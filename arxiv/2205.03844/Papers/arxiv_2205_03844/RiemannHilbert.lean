module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   Alexander A. Stefanov, "Real Hamiltonian forms of affine Toda field theories: spectral
   aspects", arXiv:2205.03844 (v1), https://arxiv.org/abs/2205.03844, DOI:
   https://doi.org/10.1134/S0040577922080037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03844.CoxeterSpectral
public import PaperLib.Analysis.Complex.LineGluing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Riemann--Hilbert Problem, Sector Gluing, and Potential Reconstruction

This module formalizes the Riemann--Hilbert problem and sector gluing of Gerdjikov, Grahovski,
and Stefanov (`arXiv:2205.03844v1`, Sections 4.2--4.3, `\label{sec:ism-rhp}`):

1. **Sector and ray geometry (`isClosed_spectralSector`, `exists_mem_spectralSector`,
   `mem_interior_spectralSector_of_not_mem_rays`, `mem_spectralHalfRay_zh_even`,
   `mem_spectralHalfRay_zh_odd`)**: closedness and planar covering of `Ω_ν`, interior membership
   off all `2h` spectral lines, and `ℤ_h`-reduction of `l_{2k}`, `l_{2k+1}` to `l_0`, `l_1`.
2. **Regular RHP and potential reconstruction (`IsRegularRHPSolution`,
   `isUnit_jump_of_isRegularRHPSolution`, `reconstructedPotential`, `reconstructedPotential_def`,
   `reconstructedPotential_tendsto_adCommutator`)**: jump `\label{eq:*-nu}`, normalization
   `\label{eq:*-nu-norm}`, invertibility of `G_ν`, and limit `\label{eq:q-CBC}`.
3. **Matrix analyticity and Morera/Liouville gluing (`continuousOn_matrix_inv_of_isUnit`,
   `differentiableAt_matrix_inv_of_isUnit`, `rhp_ratio_eq_on_overlap`, `rhpRatioGlobal`,
   `rhpRatioGlobal_eq_on_sector`, `continuous_rhpRatioGlobal`, `differentiableOn_rhpRatioGlobal`,
   `tendsto_rhpRatioGlobal_one`)**: overlap jump cancellation and global gluing of `Ψ(λ)`.

## Source correspondence

In `main.tex` (Sections 4.2--4.3):
* `\label{eq:l-nu}`: `isClosed_spectralSector`, `exists_mem_spectralSector`,
  `mem_interior_spectralSector_of_not_mem_rays`.
* `\label{eq:Z_n-cons}`: `mem_spectralHalfRay_zh_even`, `mem_spectralHalfRay_zh_odd`.
* `\label{eq:*-nu}`, `\label{eq:*-nu-norm}`: `IsRegularRHPSolution`,
  `isUnit_jump_of_isRegularRHPSolution`, `rhp_ratio_eq_on_overlap`, `rhpRatioGlobal`,
  `rhpRatioGlobal_eq_on_sector`, `continuous_rhpRatioGlobal`, `differentiableOn_rhpRatioGlobal`,
  `tendsto_rhpRatioGlobal_one`.
* `\label{eq:q-CBC}`: `reconstructedPotential`, `reconstructedPotential_def`,
  `reconstructedPotential_tendsto_adCommutator`.

## Notes

As noted in `CoxeterSpectral.lean`, `\label{eq:l-nu}` omits `\pi` in its upper bound and
uses `1`-based indexing, while `\label{eq:*-nu}`, `\label{eq:58}`, and `\label{eq:del10}` use
`0`-based rays `ν = 0, …, 2h - 1`, wrapping `ν = 0` to `2h - 1` via `(ν + 2h - 1) mod 2h`).
-/

public section

namespace Papers.arxiv_2205_03844

open Matrix BigOperators Filter Topology

/-! ### Sector and Ray Geometry -/

/-- Every closed spectral sector `Ω_ν` is closed in `ℂ`. -/
theorem isClosed_spectralSector (h ν : ℕ) : IsClosed (spectralSector h ν) := by
  rw [← isSeqClosed_iff_isClosed]; intro u z hu hlim; rw [spectralSector_def] at hu ⊢
  choose r θ hr hlo hhi heq using hu
  obtain ⟨θ₀, hθ₀, φ, hφmono, hθlim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (spectralRayAngle h ν) (spectralRayAngle h (ν + 1))))
      |>.tendsto_subseq fun n ↦ ⟨hlo n, hhi n⟩
  have hrlim : Tendsto (fun n ↦ r (φ n)) atTop (𝓝 ‖z‖) := by
    simp_rw [show ∀ n, r n = ‖u n‖ from fun n ↦ by
      rw [heq n, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr n),
        Complex.norm_exp_ofReal_mul_I, mul_one]]
    exact (continuous_norm.tendsto z).comp (hlim.comp hφmono.tendsto_atTop)
  have hprod : Tendsto (fun n ↦ (r (φ n) : ℂ) * Complex.exp ((θ (φ n) : ℂ) * Complex.I))
      atTop (𝓝 ((‖z‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) :=
    (Complex.continuous_ofReal.tendsto ‖z‖ |>.comp hrlim).mul (Complex.continuous_exp.tendsto _
      |>.comp ((Complex.continuous_ofReal.tendsto θ₀ |>.comp hθlim).mul tendsto_const_nhds))
  exact ⟨‖z‖, θ₀, norm_nonneg z, hθ₀.1, hθ₀.2,
    tendsto_nhds_unique (hlim.comp hφmono.tendsto_atTop) (hprod.congr fun n ↦ (heq (φ n)).symm)⟩

/-- The `2h` closed sectors `Ω_0, …, Ω_{2h - 1}` cover the entire complex plane `ℂ`. -/
theorem exists_mem_spectralSector {h : ℕ} (hh : 0 < h) (z : ℂ) :
    ∃ ν < 2 * h, z ∈ spectralSector h ν := by
  by_cases hz : z = 0
  · refine ⟨0, by omega, ?_⟩; rw [spectralSector_def]
    refine ⟨0, 0, le_rfl, ?_, ?_, by simp [hz]⟩
    · rw [spectralRayAngle_def]; simp
    · rw [spectralRayAngle_def]; positivity
  · let θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
    have hθ : 0 ≤ θ ∧ θ < 2 * Real.pi := by
      dsimp only [θ]; split_ifs with harg
      · exact ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [not_le.mp harg]⟩
    have hθ0 : 0 ≤ θ := hθ.1
    have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((z.arg : ℂ) * Complex.I) := by
      dsimp only [θ]; split_ifs with harg
      · rfl
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hscale_nn : 0 ≤ θ * (h : ℝ) / Real.pi := by positivity
    have hscale_lt : θ * (h : ℝ) / Real.pi < (2 * h : ℕ) := by
      push_cast; rw [div_lt_iff₀ Real.pi_pos]; nlinarith [mul_lt_mul_of_pos_right hθ.2 hhpos]
    let ν : ℕ := Nat.floor (θ * (h : ℝ) / Real.pi)
    refine ⟨ν, (Nat.floor_lt hscale_nn).mpr hscale_lt, ?_⟩; rw [spectralSector_def]
    refine ⟨‖z‖, θ, norm_nonneg z, ?_, ?_, ?_⟩
    · rw [spectralRayAngle_def, div_le_iff₀ hhpos]
      have hfl := Nat.floor_le hscale_nn; rw [le_div_iff₀ Real.pi_pos] at hfl; linarith
    · rw [spectralRayAngle_def, le_div_iff₀ hhpos]
      have hlt1 := (Nat.lt_floor_add_one (θ * (h : ℝ) / Real.pi)).le
      rw [div_le_iff₀ Real.pi_pos] at hlt1; push_cast; linarith
    · rw [hexp_eq]; exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Any point off all `2h` full spectral lines lies in the interior of any sector `Ω_ν`
containing it. -/
theorem mem_interior_spectralSector_of_not_mem_rays {h : ℕ} (hh : 0 < h)
    {ν : ℕ} (hν : ν < 2 * h) {z : ℂ} (hz_sec : z ∈ spectralSector h ν)
    (hz_off : z ∉ ⋃ k : Fin (2 * h), spectralFullRay h k.val) :
    z ∈ interior (spectralSector h ν) := by
  rw [spectralSector_def] at hz_sec; simp_rw [spectralFullRay_def] at hz_off
  rcases hz_sec with ⟨r, θ, hr, hlo, hhi, rfl⟩
  have hrpos : 0 < r := hr.lt_of_ne' fun h0 ↦ hz_off <|
    Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ⟨0, by simp [h0]⟩⟩
  have hθlo : spectralRayAngle h ν < θ := hlo.lt_of_ne fun heq ↦ hz_off <|
    Set.mem_iUnion.mpr ⟨⟨ν, hν⟩, ⟨r, by rw [heq]⟩⟩
  have hθhi : θ < spectralRayAngle h (ν + 1) := hhi.lt_of_ne fun heq ↦ hz_off <| by
    by_cases hlast : ν + 1 = 2 * h
    · refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ⟨r, ?_⟩⟩
      rw [heq, hlast]; have hh0 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
      simp only [spectralRayAngle_def, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
        zero_mul, Complex.exp_zero, mul_one]
      rw [show ((Real.pi * ((2 * h : ℕ) : ℝ) / (h : ℝ) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I by push_cast; field_simp [hh0], Complex.exp_two_pi_mul_I, mul_one]
    · exact Set.mem_iUnion.mpr ⟨⟨ν + 1, by omega⟩, ⟨r, by rw [heq]⟩⟩
  let rot : ℂ → ℂ := fun w ↦ w * Complex.exp (-((θ : ℂ) * Complex.I))
  have hrot_self : rot ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = (r : ℂ) := by
    dsimp only [rot]; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  let δ : ℝ := min (θ - spectralRayAngle h ν) (spectralRayAngle h (ν + 1) - θ)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hθlo) (sub_pos.mpr hθhi)
  have hev_arg : ∀ᶠ u in 𝓝 (r : ℂ), |Complex.arg u| < δ := by
    have hmem : Set.Ioo (-δ) δ ∈ 𝓝 (Complex.arg (r : ℂ)) := by
      rw [Complex.arg_ofReal_of_nonneg hrpos.le]; exact Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
    filter_upwards [(Complex.continuousAt_arg
      (Complex.ofReal_mem_slitPlane.mpr hrpos)).preimage_mem_nhds hmem] with u hu
    exact abs_lt.mpr hu
  have hcomp : Tendsto rot (𝓝 ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (𝓝 (r : ℂ)) := by
    have hc : Tendsto rot (𝓝 ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (𝓝 (rot ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
      (continuous_id.mul continuous_const).continuousAt
    rwa [hrot_self] at hc
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [hev_arg.filter_mono hcomp] with w hw
  have hlt := abs_lt.mp (by simpa using hw : |Complex.arg (rot w)| < δ)
  rw [spectralSector_def]
  refine ⟨‖rot w‖, θ + Complex.arg (rot w), norm_nonneg _,
    by linarith [hlt.1, min_le_left (θ - spectralRayAngle h ν) (spectralRayAngle h (ν + 1) - θ)],
    by linarith [hlt.2, min_le_right (θ - spectralRayAngle h ν) (spectralRayAngle h (ν + 1) - θ)],
    ?_⟩
  calc w
    _ = rot w * Complex.exp ((θ : ℂ) * Complex.I) := by
        dsimp only [rot]; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
          mul_one]
    _ = ((‖rot w‖ : ℂ) * Complex.exp ((Complex.arg (rot w) : ℂ) * Complex.I)) *
          Complex.exp ((θ : ℂ) * Complex.I) := by rw [Complex.norm_mul_exp_arg_mul_I]
    _ = (‖rot w‖ : ℂ) * Complex.exp (((θ + Complex.arg (rot w) : ℝ) : ℂ) * Complex.I) := by
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma mem_spectralHalfRay_zh_shift {h : ℕ} (hh : 0 < h) (k ν : ℕ) {lam : ℂ}
    (hlam : lam ∈ spectralHalfRay h (2 * k + ν)) :
    lam * (coxeterPrimitiveRoot h)⁻¹ ^ k ∈ spectralHalfRay h ν := by
  rw [spectralHalfRay_def] at hlam ⊢; rcases hlam with ⟨r, hr, rfl⟩; refine ⟨r, hr, ?_⟩
  have hh0 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  rw [mul_assoc, coxeterPrimitiveRoot_def, ← Complex.exp_neg, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 2; rw [spectralRayAngle_def, spectralRayAngle_def]; push_cast; field_simp [hh0]; ring

/-- `ℤ_h`-reduction of even spectral rays (`\label{eq:Z_n-cons}`): multiplying `λ ∈ l_{2k}` by
`ω^{-k}` sends `λ` onto `l_0`. -/
theorem mem_spectralHalfRay_zh_even {h : ℕ} (hh : 0 < h) (k : ℕ) {lam : ℂ}
    (hlam : lam ∈ spectralHalfRay h (2 * k)) :
    lam * (coxeterPrimitiveRoot h)⁻¹ ^ k ∈ spectralHalfRay h 0 :=
  mem_spectralHalfRay_zh_shift hh k 0 hlam

/-- `ℤ_h`-reduction of odd spectral rays (`\label{eq:Z_n-cons}`): multiplying `λ ∈ l_{2k+1}` by
`ω^{-k}` sends `λ` onto `l_1`. -/
theorem mem_spectralHalfRay_zh_odd {h : ℕ} (hh : 0 < h) (k : ℕ) {lam : ℂ}
    (hlam : lam ∈ spectralHalfRay h (2 * k + 1)) :
    lam * (coxeterPrimitiveRoot h)⁻¹ ^ k ∈ spectralHalfRay h 1 :=
  mem_spectralHalfRay_zh_shift hh k 1 hlam

/-! ### Regular Riemann--Hilbert Problem and Potential Reconstruction -/

/-- A **regular solution** `ξ^ν(λ)` (`ν = 0, …, 2h - 1`) of the local Riemann--Hilbert problem
(`\label{eq:*-nu}`, `\label{eq:*-nu-norm}`) on the `2h` rays `l_ν` with sewing matrices `G_ν`. -/
structure IsRegularRHPSolution (h N : ℕ)
    (G ξ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  /-- Continuity on each closed sector `Ω_ν`. -/
  continuousOn_sector : ∀ ν < 2 * h, ContinuousOn (ξ ν) (spectralSector h ν)
  /-- Complex-differentiability on the interior of each sector `Ω_ν`. -/
  differentiableOn_interior : ∀ ν < 2 * h,
    DifferentiableOn ℂ (ξ ν) (interior (spectralSector h ν))
  /-- Jump relation across each ray `l_ν` (`\label{eq:*-nu}`). -/
  jump : ∀ ν < 2 * h, ∀ lam ∈ spectralHalfRay h ν,
    ξ ν lam = ξ ((ν + 2 * h - 1) % (2 * h)) lam * G ν lam
  /-- Canonical normalization `ξ^ν(λ) → 1` at infinity (`\label{eq:*-nu-norm}`). -/
  tendsto_one : ∀ ν < 2 * h,
    Tendsto (ξ ν) (cocompact ℂ ⊓ Filter.principal (spectralSector h ν)) (𝓝 1)
  /-- Regularity: `ξ^ν(λ)` is invertible throughout `Ω_ν` (no discrete eigenvalues). -/
  isUnit : ∀ ν < 2 * h, ∀ lam ∈ spectralSector h ν, IsUnit (ξ ν lam)

/-- Invertibility of the sewing matrix `G_ν(λ)` along `l_ν` (`\label{eq:*-nu}`), derived directly
from a regular RHP solution `ξ` via `ξ^ν(λ) = ξ^{ν - 1}(λ) G_ν(λ)` and sector regularity. -/
theorem isUnit_jump_of_isRegularRHPSolution {h N : ℕ} (hh : 0 < h)
    {G ξ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ} (hξ : IsRegularRHPSolution h N G ξ)
    {ν : ℕ} (hν : ν < 2 * h) {lam : ℂ} (hlam : lam ∈ spectralHalfRay h ν) :
    IsUnit (G ν lam) := by
  obtain ⟨uL, huL⟩ := hξ.isUnit ν hν lam (spectralHalfRay_subset_spectralSector_right h ν hlam)
  obtain ⟨uR, huR⟩ := hξ.isUnit ((ν + 2 * h - 1) % (2 * h)) (Nat.mod_lt _ (by omega)) lam
    (spectralHalfRay_subset_spectralSector_left hh ν hν hlam)
  have hmul : (uR : Matrix (Fin N) (Fin N) ℂ) * G ν lam = uL := by
    rw [huR, huL, ← hξ.jump ν hν lam hlam]
  have hGeq : G ν lam =
      ((uR⁻¹ * uL : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [← one_mul (G ν lam), ← Units.val_one, ← inv_mul_cancel uR, Units.val_mul, mul_assoc,
      hmul, Units.val_mul]
  exact hGeq ▸ Units.isUnit _

/-- The asymptotic Lax potential approximant (`\label{eq:q-CBC}`):
`Q_x^{(λ)} = λ (\tilde{J} - ξ(λ) \tilde{J} (ξ(λ))⁻¹)`. -/
noncomputable def reconstructedPotential {N : ℕ}
    (Jtilde : Matrix (Fin N) (Fin N) ℂ)
    (ξ : ℂ → Matrix (Fin N) (Fin N) ℂ) (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  lam • (Jtilde - ξ lam * Jtilde * (ξ lam)⁻¹)

theorem reconstructedPotential_def {N : ℕ}
    (Jtilde : Matrix (Fin N) (Fin N) ℂ)
    (ξ : ℂ → Matrix (Fin N) (Fin N) ℂ) (lam : ℂ) :
    reconstructedPotential Jtilde ξ lam = lam • (Jtilde - ξ lam * Jtilde * (ξ lam)⁻¹) := by rfl

private lemma continuousAt_matrix_inv_one {N : ℕ} :
    ContinuousAt (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A⁻¹) 1 := by
  have hfn : (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A⁻¹) =
      fun A ↦ (A.det)⁻¹ • A.adjugate := by ext A i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hfn, ← show ((1 : Matrix (Fin N) (Fin N) ℂ).det)⁻¹ •
      (1 : Matrix (Fin N) (Fin N) ℂ).adjugate = 1 by simp [Matrix.adjugate_one]]
  exact (continuous_id.matrix_det.continuousAt.inv₀ (by simp)).smul
    continuous_id.matrix_adjugate.continuousAt

/-- **Potential reconstruction limit (`\label{eq:q-CBC}`):** if `ξ(λ) = 1 + λ⁻¹ ξ₁` up to
`o(λ⁻¹)` as `λ → ∞` (`lam • (ξ lam - 1) → ξ₁` and `ξ lam → 1`), then
`reconstructedPotential Jtilde ξ lam → [Jtilde, ξ₁]` as `λ → ∞`. -/
theorem reconstructedPotential_tendsto_adCommutator {N : ℕ}
    (Jtilde ξ₁ : Matrix (Fin N) (Fin N) ℂ) (ξ : ℂ → Matrix (Fin N) (Fin N) ℂ)
    (hlim : Tendsto ξ (cocompact ℂ) (𝓝 1))
    (hasymp : Tendsto (fun lam : ℂ ↦ lam • (ξ lam - 1)) (cocompact ℂ) (𝓝 ξ₁)) :
    Tendsto (reconstructedPotential Jtilde ξ) (cocompact ℂ)
      (𝓝 (adCommutator Jtilde ξ₁)) := by
  have hdet_lim : Tendsto (fun lam : ℂ ↦ (ξ lam).det) (cocompact ℂ) (𝓝 1) := by
    have hc : ContinuousAt (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.det) 1 :=
      continuous_id.matrix_det.continuousAt
    exact (by simpa using hc.tendsto :
      Tendsto (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.det) (𝓝 1) (𝓝 1)).comp hlim
  have hev_det : ∀ᶠ lam : ℂ in cocompact ℂ, IsUnit (ξ lam).det := by
    filter_upwards [((isOpen_ne.preimage continuous_id).eventually_mem one_ne_zero).filter_mono
      hdet_lim] with lam hne using Ne.isUnit hne
  have hinv_lim : Tendsto (fun lam : ℂ ↦ (ξ lam)⁻¹) (cocompact ℂ) (𝓝 1) :=
    (by simpa using continuousAt_matrix_inv_one.tendsto :
      Tendsto (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A⁻¹) (𝓝 1) (𝓝 1)).comp hlim
  have hev_eq : (fun lam : ℂ ↦
      (Jtilde * (lam • (ξ lam - 1)) - (lam • (ξ lam - 1)) * Jtilde) * (ξ lam)⁻¹) =ᶠ[cocompact ℂ]
      reconstructedPotential Jtilde ξ := by
    filter_upwards [hev_det] with lam hlam
    rw [reconstructedPotential_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, sub_sub_sub_cancel_right, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.mul_assoc Jtilde, Matrix.mul_nonsing_inv _ hlam, Matrix.mul_one]
  have ht := (((tendsto_const_nhds (x := Jtilde)).mul hasymp).sub
    (hasymp.mul (tendsto_const_nhds (x := Jtilde)))).mul hinv_lim
  rw [mul_one, ← adCommutator_apply] at ht
  exact ht.congr' hev_eq

/-! ### Matrix Analyticity Helpers and Morera/Liouville Gluing -/

/-- Entrywise continuity of matrix inversion on a set `S ⊆ ℂ` where `A lam` is pointwise
invertible. -/
theorem continuousOn_matrix_inv_of_isUnit {N : ℕ} {A : ℂ → Matrix (Fin N) (Fin N) ℂ}
    {S : Set ℂ} (hA : ContinuousOn A S) (hAu : ∀ z ∈ S, IsUnit (A z)) :
    ContinuousOn (fun z ↦ (A z)⁻¹) S := by
  have hfn : (fun z : ℂ ↦ (A z)⁻¹) = fun z ↦ ((A z).det)⁻¹ • (A z).adjugate := by
    ext z i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hfn]
  have hdet : ContinuousOn (fun z ↦ (A z).det) S := by
    rw [continuousOn_iff_continuous_domRestrict] at hA ⊢; exact hA.matrix_det
  have hadj : ContinuousOn (fun z ↦ (A z).adjugate) S := by
    rw [continuousOn_iff_continuous_domRestrict] at hA ⊢; exact hA.matrix_adjugate
  exact (hdet.inv₀ fun z hz ↦ ((Matrix.isUnit_iff_isUnit_det _).mp (hAu z hz)).ne_zero).smul hadj

/-- Entrywise complex-differentiability of matrix inversion at `z₀` when `A` is differentiable at
`z₀` and `IsUnit (A z₀)`. -/
theorem differentiableAt_matrix_inv_of_isUnit {N : ℕ} {A : ℂ → Matrix (Fin N) (Fin N) ℂ}
    {z₀ : ℂ} (hA : DifferentiableAt ℂ A z₀) (hAu : IsUnit (A z₀)) :
    DifferentiableAt ℂ (fun z ↦ (A z)⁻¹) z₀ := by
  rw [show (fun z ↦ (A z)⁻¹) = fun z ↦ ((A z).det)⁻¹ • (A z).adjugate by
    ext z i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]]
  have hAij : ∀ i j : Fin N, DifferentiableAt ℂ (fun z ↦ A z i j) z₀ := fun i j ↦
    (differentiableAt_pi.mp ((differentiableAt_pi.mp hA) i)) j
  have hprod : ∀ {m : ℕ} (s : Finset (Fin m)) (f : Fin m → ℂ → ℂ),
      (∀ i ∈ s, DifferentiableAt ℂ (f i) z₀) →
      DifferentiableAt ℂ (fun z ↦ ∏ i ∈ s, f i z) z₀ := by
    intro m s f hf; induction s using Finset.induction_on with
    | empty => simp [differentiableAt_const]
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hdet_aux : ∀ B : ℂ → Matrix (Fin N) (Fin N) ℂ,
      (∀ i j, DifferentiableAt ℂ (fun z ↦ B z i j) z₀) →
      DifferentiableAt ℂ (fun z ↦ (B z).det) z₀ := fun B hB ↦ by
      simp only [Matrix.det_apply]
      exact DifferentiableAt.fun_sum fun σ _ ↦
        (hprod Finset.univ (fun i z ↦ B z (σ i) i) fun i _ ↦ hB (σ i) i).const_smul _
  have hdet_inv : DifferentiableAt ℂ (fun z ↦ ((A z).det)⁻¹) z₀ :=
    (hdet_aux A hAij).inv ((Matrix.isUnit_iff_isUnit_det _).mp hAu).ne_zero
  have hadj_ij : ∀ i j : Fin N, DifferentiableAt ℂ (fun z ↦ (A z).adjugate i j) z₀ := fun i j ↦ by
    rw [show (fun z ↦ (A z).adjugate i j) =
        fun z ↦ ((A z).updateRow j (Pi.single i (1 : ℂ))).det by
      ext z; exact Matrix.adjugate_apply (A z) i j]
    refine hdet_aux (fun z ↦ (A z).updateRow j (Pi.single i (1 : ℂ))) fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne ha]; exact hAij a b
  rw [show (fun z ↦ ((A z).det)⁻¹ • (A z).adjugate) =
    fun z i j ↦ ((A z).det)⁻¹ * (A z).adjugate i j by ext z i j; rfl]
  have hpi : DifferentiableAt ℂ
      (fun (z : ℂ) (i j : Fin N) ↦ ((A z).det)⁻¹ * (A z).adjugate i j) z₀ := by
    rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
    exact hdet_inv.mul (hadj_ij i j)
  rcases hpi with ⟨f', hf'⟩; exact ⟨f', hf'⟩

private lemma polar_angle_eq_cases {r₁ θ₁ r₂ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hθ₁lo : 0 ≤ θ₁) (hθ₁hi : θ₁ ≤ 2 * Real.pi) (hθ₂lo : 0 ≤ θ₂) (hθ₂hi : θ₂ ≤ 2 * Real.pi)
    (heq : (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) =
      (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) :
    θ₁ = θ₂ ∨ (θ₁ = 0 ∧ θ₂ = 2 * Real.pi) ∨ (θ₁ = 2 * Real.pi ∧ θ₂ = 0) := by
  have hnorm : r₁ = r₂ := by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le,
      Real.norm_of_nonneg hr₂.le, Complex.norm_exp_ofReal_mul_I] using congrArg norm heq
  subst hnorm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₁.ne') heq)
  have hdiff : θ₁ - θ₂ = (n : ℝ) * (2 * Real.pi) := by
    have hn' : (((θ₁ - θ₂ - (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I = 0 := by
      push_cast; linear_combination hn
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp hn').resolve_right Complex.I_ne_zero))
  have hpi2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnZ : -1 ≤ n ∧ n ≤ 1 := ⟨by exact_mod_cast (by nlinarith : (-1 : ℝ) ≤ n),
    by exact_mod_cast (by nlinarith : (n : ℝ) ≤ 1)⟩
  rcases show n = -1 ∨ n = 0 ∨ n = 1 by omega with rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨by linarith [show θ₁ - θ₂ = -(2 * Real.pi) by simpa using hdiff],
      by linarith [show θ₁ - θ₂ = -(2 * Real.pi) by simpa using hdiff]⟩)
  · exact Or.inl (by linarith [show θ₁ - θ₂ = 0 by simpa using hdiff])
  · exact Or.inr (Or.inr ⟨by linarith [show θ₁ - θ₂ = 2 * Real.pi by simpa using hdiff],
      by linarith [show θ₁ - θ₂ = 2 * Real.pi by simpa using hdiff]⟩)

private lemma spectralSector_overlap_cases {h : ℕ} (hh : 0 < h) {ν μ : ℕ}
    (hν : ν < 2 * h) (hμ : μ < 2 * h) {lam : ℂ} (hlam0 : lam ≠ 0)
    (hlamν : lam ∈ spectralSector h ν) (hlamμ : lam ∈ spectralSector h μ) :
    ν = μ ∨ (ν + 1 = μ ∧ lam ∈ spectralHalfRay h μ) ∨
      (μ + 1 = ν ∧ lam ∈ spectralHalfRay h ν) ∨
      (ν = 0 ∧ μ = 2 * h - 1 ∧ lam ∈ spectralHalfRay h 0) ∨
      (μ = 0 ∧ ν = 2 * h - 1 ∧ lam ∈ spectralHalfRay h 0) := by
  rw [spectralSector_def] at hlamν hlamμ
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hangle_bnd : ∀ {k : ℕ}, k < 2 * h → ∀ {θ : ℝ}, spectralRayAngle h k ≤ θ →
      θ ≤ spectralRayAngle h (k + 1) → 0 ≤ θ ∧ θ ≤ 2 * Real.pi := fun {k} hk {θ} hlo hhi ↦ by
    have h0 : (0 : ℝ) ≤ spectralRayAngle h k := by rw [spectralRayAngle_def]; positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * h)
    have h2pi : spectralRayAngle h (k + 1) ≤ 2 * Real.pi := by
      rw [spectralRayAngle_def, div_le_iff₀ hhpos]; nlinarith [Real.pi_pos]
    exact ⟨h0.trans hlo, hhi.trans h2pi⟩
  have hray_le : ∀ {a b : ℕ}, spectralRayAngle h a ≤ spectralRayAngle h b → a ≤ b := by
    intro a b hle; rw [spectralRayAngle_def, spectralRayAngle_def] at hle
    have h1 := (div_le_div_iff_of_pos_right hhpos).mp hle
    exact_mod_cast (by nlinarith [Real.pi_pos] : (a : ℝ) ≤ b)
  have hadj : ∀ {a b : ℕ} {ra θ : ℝ}, 0 < ra → a < b → spectralRayAngle h a ≤ θ →
      θ ≤ spectralRayAngle h (a + 1) → spectralRayAngle h b ≤ θ →
      lam = (ra : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) →
      a + 1 = b ∧ lam ∈ spectralHalfRay h b := by
    intro a b ra θ hra hab _ ha_hi hb_lo hlam_eq
    have hmono : spectralRayAngle h (a + 1) ≤ spectralRayAngle h b := by
      rw [spectralRayAngle_def, spectralRayAngle_def]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) Real.pi_pos.le) hhpos.le
    have hθ : θ = spectralRayAngle h b := le_antisymm (ha_hi.trans hmono) hb_lo
    refine ⟨by have := hray_le (hb_lo.trans ha_hi); omega, ?_⟩
    rw [spectralHalfRay_def]; exact ⟨_, hra.le, by rw [hlam_eq, hθ]⟩
  have hwrap : ∀ {a b : ℕ} {ra : ℝ}, 0 < ra → b < 2 * h → spectralRayAngle h a ≤ 0 →
      2 * Real.pi ≤ spectralRayAngle h (b + 1) →
      lam = (ra : ℂ) * Complex.exp ((0 : ℂ) * Complex.I) →
      a = 0 ∧ b = 2 * h - 1 ∧ lam ∈ spectralHalfRay h 0 := by
    intro a b ra hra hb ha0 hb2pi hlam_eq
    have ha : a = 0 := by
      by_contra hne; rw [spectralRayAngle_def] at ha0
      have : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      linarith [show 0 < Real.pi * (a : ℝ) / h by positivity]
    have hb_ge : 2 * h ≤ b + 1 := by
      rw [spectralRayAngle_def, le_div_iff₀ hhpos] at hb2pi
      exact_mod_cast (by nlinarith [Real.pi_pos] : 2 * (h : ℝ) ≤ (b + 1 : ℕ))
    refine ⟨ha, by omega, ?_⟩; rw [spectralHalfRay_def, hlam_eq]
    exact ⟨_, hra.le, by simp [spectralRayAngle_def]⟩
  obtain ⟨r₁, θ₁, hr₁nn, hlo₁, hhi₁, hlam₁⟩ := hlamν
  obtain ⟨r₂, θ₂, hr₂nn, hlo₂, hhi₂, hlam₂⟩ := hlamμ
  have hr₁ : 0 < r₁ := hr₁nn.lt_of_ne' fun h0 ↦ hlam0 (by simp [hlam₁, h0])
  have hr₂ : 0 < r₂ := hr₂nn.lt_of_ne' fun h0 ↦ hlam0 (by simp [hlam₂, h0])
  have hb₁ := hangle_bnd hν hlo₁ hhi₁; have hb₂ := hangle_bnd hμ hlo₂ hhi₂
  rcases polar_angle_eq_cases hr₁ hr₂ hb₁.1 hb₁.2 hb₂.1 hb₂.2 (hlam₁.symm.trans hlam₂) with
    rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases lt_trichotomy ν μ with hlt | rfl | hgt
    · exact Or.inr (Or.inl (hadj hr₁ hlt hlo₁ hhi₁ hlo₂ hlam₁))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (hadj hr₁ hgt hlo₂ hhi₂ hlo₁ hlam₁)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hwrap hr₁ hμ hlo₁ hhi₂ hlam₁))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hwrap hr₂ hν hlo₂ hhi₁ hlam₂))))

/-- **Jump cancellation for the RHP ratio `Ψ^ν(λ) = ξ₁^ν(λ) (ξ₂^ν(λ))⁻¹` (`\label{thm:1}` B):**
when `ξ₁` and `ξ₂` are regular solutions of the RHP with the same sewing matrices `G_ν(λ)`, the
ratio `ξ₁^ν (ξ₂^ν)⁻¹` agrees across every ray `l_ν` with `ξ₁^{ν - 1} (ξ₂^{ν - 1})⁻¹` and is
invariant across any two overlapping sectors `Ω_ν` and `Ω_μ` containing `λ`. -/
theorem rhp_ratio_eq_on_overlap {h N : ℕ} (hh : 0 < h)
    {G : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {ξ₁ ξ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hξ₁ : IsRegularRHPSolution h N G ξ₁)
    (hξ₂ : IsRegularRHPSolution h N G ξ₂)
    {ν μ : ℕ} (hν : ν < 2 * h) (hμ : μ < 2 * h) {lam : ℂ}
    (hlamν : lam ∈ spectralSector h ν) (hlamμ : lam ∈ spectralSector h μ) :
    ξ₁ ν lam * (ξ₂ ν lam)⁻¹ = ξ₁ μ lam * (ξ₂ μ lam)⁻¹ := by
  have hjump_step : ∀ k < 2 * h, ∀ z ∈ spectralHalfRay h k,
      ξ₁ k z * (ξ₂ k z)⁻¹ =
        ξ₁ ((k + 2 * h - 1) % (2 * h)) z * (ξ₂ ((k + 2 * h - 1) % (2 * h)) z)⁻¹ := by
    intro k hk z hz
    have hGud := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_jump_of_isRegularRHPSolution hh hξ₁ hk hz)
    rw [hξ₁.jump k hk z hz, hξ₂.jump k hk z hz, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_assoc (ξ₁ ((k + 2 * h - 1) % (2 * h)) z),
      Matrix.mul_nonsing_inv _ hGud, Matrix.mul_one]
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hchain : ∀ m, m < 2 * h → ξ₁ m 0 * (ξ₂ m 0)⁻¹ = ξ₁ 0 0 * (ξ₂ 0 0)⁻¹ := by
      intro m hm; induction m with
      | zero => rfl
      | succ k ih =>
        have hs := hjump_step (k + 1) hm 0 (by rw [spectralHalfRay_def]; exact ⟨0, le_rfl, by simp⟩)
        rw [show (k + 1 + 2 * h - 1) % (2 * h) = k by
          rw [show k + 1 + 2 * h - 1 = k + 2 * h by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]] at hs
        exact hs.trans (ih (by omega))
    exact (hchain ν hν).trans (hchain μ hμ).symm
  · have hwrap0 : ∀ z ∈ spectralHalfRay h 0,
        ξ₁ 0 z * (ξ₂ 0 z)⁻¹ = ξ₁ (2 * h - 1) z * (ξ₂ (2 * h - 1) z)⁻¹ := fun z hz ↦ by
      have he := hjump_step 0 (by omega) z hz; rwa [zero_add, Nat.mod_eq_of_lt (by omega)] at he
    rcases spectralSector_overlap_cases hh hν hμ hlam0 hlamν hlamμ with
      rfl | ⟨hsucc, hray⟩ | ⟨hsucc, hray⟩ | ⟨rfl, rfl, hray⟩ | ⟨rfl, rfl, hray⟩
    · rfl
    · have he := hjump_step μ hμ lam hray
      rw [show (μ + 2 * h - 1) % (2 * h) = ν by
        rw [show μ + 2 * h - 1 = ν + 2 * h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hν]] at he
      exact he.symm
    · have he := hjump_step ν hν lam hray
      rwa [show (ν + 2 * h - 1) % (2 * h) = μ by
        rw [show ν + 2 * h - 1 = μ + 2 * h by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hμ]] at he
    · exact hwrap0 lam hray
    · exact (hwrap0 lam hray).symm

/-- Global glued RHP ratio `Ψ(λ) = ξ₁^ν(λ) (ξ₂^ν(λ))⁻¹` on `ℂ`, defined by choosing a sector
`Ω_ν` (`ν < 2h`) containing `λ`. -/
noncomputable def rhpRatioGlobal {h N : ℕ} (hh : 0 < h)
    (ξ₁ ξ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ) (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let ν := Classical.choose (exists_mem_spectralSector hh lam)
  ξ₁ ν lam * (ξ₂ ν lam)⁻¹

/-- On every closed sector `Ω_ν` (`ν < 2h`), `rhpRatioGlobal hh ξ₁ ξ₂ lam` agrees with
`ξ₁ ν lam * (ξ₂ ν lam)⁻¹`. -/
theorem rhpRatioGlobal_eq_on_sector {h N : ℕ} (hh : 0 < h)
    {G : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {ξ₁ ξ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hξ₁ : IsRegularRHPSolution h N G ξ₁)
    (hξ₂ : IsRegularRHPSolution h N G ξ₂)
    {ν : ℕ} (hν : ν < 2 * h) {lam : ℂ} (hlam : lam ∈ spectralSector h ν) :
    rhpRatioGlobal hh ξ₁ ξ₂ lam = ξ₁ ν lam * (ξ₂ ν lam)⁻¹ := by
  have hspec := Classical.choose_spec (exists_mem_spectralSector hh lam)
  exact rhp_ratio_eq_on_overlap hh hξ₁ hξ₂ hspec.1 hν hspec.2 hlam

/-- The global RHP ratio `Ψ = rhpRatioGlobal hh ξ₁ ξ₂` is continuous on all of `ℂ`. -/
theorem continuous_rhpRatioGlobal {h N : ℕ} (hh : 0 < h)
    {G : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {ξ₁ ξ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hξ₁ : IsRegularRHPSolution h N G ξ₁)
    (hξ₂ : IsRegularRHPSolution h N G ξ₂) :
    Continuous (rhpRatioGlobal hh ξ₁ ξ₂) := by
  let sec : Fin (2 * h) → Set ℂ := fun k ↦ spectralSector h k.val
  have hcov : ⋃ k : Fin (2 * h), sec k = Set.univ := by
    ext lam; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨ν, hν, hmem⟩ := exists_mem_spectralSector hh lam; exact ⟨⟨ν, hν⟩, hmem⟩
  refine (locallyFinite_of_finite sec).continuous hcov (fun k ↦ isClosed_spectralSector h k.val)
    fun k ↦ ((hξ₁.continuousOn_sector k.val k.isLt).mul
      (continuousOn_matrix_inv_of_isUnit (hξ₂.continuousOn_sector k.val k.isLt)
        (hξ₂.isUnit k.val k.isLt))).congr
      fun _ hlam ↦ rhpRatioGlobal_eq_on_sector hh hξ₁ hξ₂ k.isLt hlam

/-- The global RHP ratio `Ψ = rhpRatioGlobal hh ξ₁ ξ₂` is complex-differentiable away from the
`2h` full spectral rays. -/
theorem differentiableOn_rhpRatioGlobal {h N : ℕ} (hh : 0 < h)
    {G : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {ξ₁ ξ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hξ₁ : IsRegularRHPSolution h N G ξ₁)
    (hξ₂ : IsRegularRHPSolution h N G ξ₂) :
    DifferentiableOn ℂ (rhpRatioGlobal hh ξ₁ ξ₂)
      (Set.univ \ ⋃ k : Fin (2 * h), spectralFullRay h k.val) := by
  intro lam hlam
  obtain ⟨ν, hν, hsec⟩ := exists_mem_spectralSector hh lam
  have hint := mem_interior_spectralSector_of_not_mem_rays hh hν hsec hlam.2
  have hdiff1 : DifferentiableAt ℂ (ξ₁ ν) lam :=
    (hξ₁.differentiableOn_interior ν hν).differentiableAt (isOpen_interior.mem_nhds hint)
  have hdiff_inv := differentiableAt_matrix_inv_of_isUnit
    ((hξ₂.differentiableOn_interior ν hν).differentiableAt (isOpen_interior.mem_nhds hint))
    (hξ₂.isUnit ν hν lam hsec)
  have hdiff_prod : DifferentiableAt ℂ (fun z ↦ ξ₁ ν z * (ξ₂ ν z)⁻¹) lam := by
    have hpi : DifferentiableAt ℂ
        (fun (z : ℂ) (i j : Fin N) ↦ ∑ k : Fin N, ξ₁ ν z i k * (ξ₂ ν z)⁻¹ k j) lam := by
      rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
      exact DifferentiableAt.fun_sum fun k _ ↦
        ((differentiableAt_pi.mp ((differentiableAt_pi.mp hdiff1) i)) k).mul
          ((differentiableAt_pi.mp ((differentiableAt_pi.mp hdiff_inv) k)) j)
    rcases hpi with ⟨f', hf'⟩; exact ⟨f', hf'⟩
  have heq : ∀ᶠ z in 𝓝 lam, rhpRatioGlobal hh ξ₁ ξ₂ z = ξ₁ ν z * (ξ₂ ν z)⁻¹ := by
    filter_upwards [isOpen_interior.mem_nhds hint] with z hz
    exact rhpRatioGlobal_eq_on_sector hh hξ₁ hξ₂ hν (interior_subset hz)
  exact (hdiff_prod.congr_of_eventuallyEq heq).differentiableWithinAt

/-- The global RHP ratio `Ψ = rhpRatioGlobal hh ξ₁ ξ₂` tends to `1` along `cocompact ℂ`. -/
theorem tendsto_rhpRatioGlobal_one {h N : ℕ} (hh : 0 < h)
    {G : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {ξ₁ ξ₂ : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hξ₁ : IsRegularRHPSolution h N G ξ₁)
    (hξ₂ : IsRegularRHPSolution h N G ξ₂) :
    Tendsto (rhpRatioGlobal hh ξ₁ ξ₂) (cocompact ℂ) (𝓝 1) := by
  have hsec_tend : ∀ k : Fin (2 * h), Tendsto (rhpRatioGlobal hh ξ₁ ξ₂)
      (cocompact ℂ ⊓ Filter.principal (spectralSector h k.val)) (𝓝 1) := fun k ↦ by
    have ht2 : Tendsto (fun lam ↦ (ξ₂ k.val lam)⁻¹)
        (cocompact ℂ ⊓ Filter.principal (spectralSector h k.val)) (𝓝 1) :=
      (by simpa using continuousAt_matrix_inv_one.tendsto :
        Tendsto (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A⁻¹) (𝓝 1) (𝓝 1)).comp
        (hξ₂.tendsto_one k.val k.isLt)
    refine (by simpa using (hξ₁.tendsto_one k.val k.isLt).mul ht2 :
      Tendsto (fun lam ↦ ξ₁ k.val lam * (ξ₂ k.val lam)⁻¹) _ (𝓝 1)).congr' ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with lam hlam
    exact (rhpRatioGlobal_eq_on_sector hh hξ₁ hξ₂ k.isLt hlam).symm
  rw [Filter.tendsto_iff_forall_eventually_mem]; intro s hs
  have hall : ∀ᶠ lam in cocompact ℂ,
      ∀ k : Fin (2 * h), lam ∈ spectralSector h k.val → rhpRatioGlobal hh ξ₁ ξ₂ lam ∈ s :=
    Filter.eventually_all.mpr fun k ↦
      Filter.eventually_inf_principal.mp ((hsec_tend k).eventually hs)
  filter_upwards [hall] with lam hlam
  obtain ⟨ν, hν, hsec⟩ := exists_mem_spectralSector hh lam
  exact hlam ⟨ν, hν⟩ hsec

end Papers.arxiv_2205_03844
