module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Bittencourt, Elliton O. S. Brandão,
   Érico Goulart, "Light propagation in (2+1)-dimensional electrodynamics: the case of nonlinear
   constitutive laws", arXiv:2211.00477 (v1), https://arxiv.org/abs/2211.00477, DOI:
   https://doi.org/10.1088/1751-8121/acd48a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2211_00477.DispersionAndPolarization
public import Papers.arxiv_2211_00477.MinkowskiFields
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special Nonlinear Media in (2+1)-Dimensional Electrodynamics

Formalizes Sections V.A ("Purely magnetic media") and V.B ("Anisotropic and non-magnetic
dielectric media") of Bittencourt, Brandão, and Goulart (`arXiv:2211.00477v1`), under standard
Lean axioms.

## Main declarations

- `pureMagPermittivity`, `pureMag_constitutiveTetrad`, `pureMag_chain_rule_at`: constitutive tetrad
  and local chain-rule identities for purely magnetic nonlinear media.
- `pureMag_dispersion_coeffs`, `pureMag_phaseSpeed_sq`, `pureMag_phaseSpeed_roots`,
  `pureMag_phaseSpeed_isotropic`: isotropic magnetic phase velocity
  $v_\varphi = \pm\sqrt{(\mathfrak{D} B)' / \varepsilon_0}$.
- `pureMag_taylor_expansion`, `pureMag_taylor_susceptibility_comparison`,
  `pureMag_quadratic_expansion`, `pureMag_susceptibility_comparison`, `pureMag_fig1_witness`,
  `pureMag_polarization_transverse`: finite-Taylor susceptibility monotonicity, second-order
  specialization, numerical witnesses, and transversality of polarization modes.
- `anisDielectricPermittivity`, `isSpatialTensor_anisDielectricPermittivity`,
  `anisDielectric_constitutiveTetrad`, `isSpatialTensor_anisDielectric_effectivePermittivity`,
  `anisDielectric_chain_rule_at`: effective permittivity tensor and chain-rule derivatives for
  anisotropic non-magnetic dielectrics.
- `anisDielectric_xAxis_tetrad`, `anisDielectric_phaseSpeed`, `anisDielectric_phaseSpeed_roots`,
  `anisDielectric_fig2_witness`: extraordinary phase velocity in the $x$-aligned rest frame.
- `pockelPoly`, `kerrPoly`, `anisDielectric_powerLaw_deriv`, `anisDielectric_powerLaw`,
  `anisPolarizationVec`, `anisDielectric_polarization_mode`: exact and second-order truncated
  Pockels/Kerr behavior and extraordinary polarization modes.

## Source correspondence

- `main.tex` (`arXiv:2211.00477v1`), Section V.A (lines 288–309):
  constitutive tetrad (line 290), `ph_vel_mag` (line 295), Taylor susceptibility monotonicity
  (line 297), quadratic magnetic expansion (line 299), Figure 1 (`pure_mag.eps`, line 304; note
  the plotted solid/dashed radii match $B = 1/4$, while the caption parameter $B = 1/2$ sits at
  the zero-speed boundary $1 + 2\bar{\chi}^{(2)}B = 0$ for $\bar{\chi}^{(2)} = -1$), and
  transverse polarization (line 308).
- `main.tex`, Section V.B (lines 310–358): permittivity tensor
  (line 314), effective tetrad (line 318), `eq_v_ph_anis` (line 324), Figure 2 (`anis-dielectric`,
  line 330), power-law expansions (lines 336–337), Pockels/Kerr profiles (`chi_pockel.eps` and
  `chi_kerr.eps`, lines 339–345), and polarization mode (line 356, where $(E \varepsilon_x)'$
  denotes $(\|E\| \varepsilon_x)'$ as in `eq_v_ph_anis`).
-/

public section

namespace Papers.arxiv_2211_00477

open Matrix

private lemma observer_norm_coords {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t) :
    -(t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = -1 := by
  have h := ((isTimelikeObserver_iff t).mp ht).1
  simp only [minkowskiBilin_apply] at h
  linarith

private lemma waveDir_norm_coords {t qhat : Fin 3 → ℝ} (hq : IsWaveDir t qhat) :
    -(qhat 0) ^ 2 + (qhat 1) ^ 2 + (qhat 2) ^ 2 = 1 := by
  have h := ((isWaveDir_iff t qhat).mp hq).2
  simp only [minkowskiBilin_apply] at h
  linarith

private lemma spatial_orth_coords {t v : Fin 3 → ℝ} (hv : IsSpatialVec t v) :
    -t 0 * v 0 + t 1 * v 1 + t 2 * v 2 = 0 := by
  simpa [isSpatialVec_iff] using hv

/-! ### Section V.A: Purely Magnetic Media -/

/-- Purely magnetic isotropic permittivity tensor $\mathfrak{A}^a{}_b = \varepsilon_0 h^a{}_b$. -/
def pureMagPermittivity (eps0 : ℝ) (t : Fin 3 → ℝ) :
    (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ _ ↦ eps0 • spatialProj t

theorem pureMagPermittivity_def (eps0 : ℝ) (t : Fin 3 → ℝ) :
    pureMagPermittivity eps0 t = fun _ _ ↦ eps0 • spatialProj t := by
  unfold pureMagPermittivity
  rfl

@[simp]
theorem pureMagPermittivity_apply (eps0 : ℝ) (t E : Fin 3 → ℝ) (B : ℝ) :
    pureMagPermittivity eps0 t E B = eps0 • spatialProj t := by
  unfold pureMagPermittivity
  rfl

theorem isSpatialTensor_pureMagPermittivity {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (eps0 : ℝ) :
    IsSpatialTensor t (eps0 • spatialProj t) := by
  rw [isSpatialTensor_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.vecMul_smul, observer_vecMul_spatialProj ht, smul_zero]
  · rw [Matrix.smul_mulVec, spatialProj_mulVec_observer ht, smul_zero]

/-- Effective constitutive tetrad for a purely magnetic medium with $\mathfrak{A}^a{}_b =
\varepsilon_0 h^a{}_b$, $\mathfrak{B}^a = 0$, $\mathfrak{C}_a = 0$, and
$\mathfrak{D} = \mathfrak{D}(B)$, relating $\tilde{\mathfrak{D}} = \mathfrak{D} +
\mathfrak{D}' B$ to the derivative $(\mathfrak{D} B)'$ (`ph_vel_mag`). -/
theorem pureMag_constitutiveTetrad {t : Fin 3 → ℝ} (eps0 : ℝ) {D_mag : ℝ → ℝ}
    {D_mag' B : ℝ} (hd : HasDerivAt D_mag D_mag' B) (E : Fin 3 → ℝ) :
    effectivePermittivity (pureMagPermittivity eps0 t) 0 E B = eps0 • spatialProj t ∧
      effectiveMagPermittivity (pureMagPermittivity eps0 t) 0 E B = 0 ∧
      effectiveElecPermeability 0 (fun _ B' ↦ D_mag B') E B = 0 ∧
      effectiveInvPermeability 0 (fun _ B' ↦ D_mag B') E B = D_mag B + D_mag' * B ∧
      HasDerivAt (fun b ↦ D_mag b * b) (D_mag B + D_mag' * B) B := by
  have hf_D : fderiv ℝ D_mag B 1 = D_mag' := by
    rw [hd.hasFDerivAt.fderiv]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a b
    simp [effectivePermittivity_apply]
  · ext a
    simp [effectiveMagPermittivity_apply]
  · ext a
    simp [effectiveElecPermeability_apply]
  · simp [effectiveInvPermeability_apply, hf_D]
  · have hid : HasDerivAt (fun b : ℝ ↦ b) 1 B := hasDerivAt_id B
    exact (hd.fun_mul hid).congr_deriv (by ring)

/-- Local chain-rule differentiation (`constitutive_chain_rule_at`) specialized to a purely
magnetic medium where $\mathfrak{D}$ is differentiable at $B(x)$. -/
theorem pureMag_chain_rule_at (eps0 : ℝ) (t : Fin 3 → ℝ) {D_mag : ℝ → ℝ}
    {E : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x)
    (hDmag : DifferentiableAt ℝ D_mag (B x)) (m : Fin 3) :
    (∀ a : Fin 3,
      fderiv ℝ (fun y ↦ constitutiveD (pureMagPermittivity eps0 t (E y) (B y))
        0 (E y) (B y) a) x (Pi.single m 1) =
        ∑ c : Fin 3, (eps0 • spatialProj t) a c *
          fderiv ℝ (fun y ↦ E y c) x (Pi.single m 1)) ∧
    (fderiv ℝ (fun y ↦ constitutiveH 0 (E y) (D_mag (B y)) (B y)) x (Pi.single m 1) =
      (D_mag (B x) + deriv D_mag (B x) * B x) * fderiv ℝ B x (Pi.single m 1)) := by
  have hcr := constitutive_chain_rule_at
    (A := pureMagPermittivity eps0 t) (Bvec := 0) (Ccov := 0)
    (Dscal := fun _ B' ↦ D_mag B')
    (fun a c ↦ by simp)
    (fun a ↦ differentiableAt_const _)
    (fun a ↦ differentiableAt_const _)
    (hDmag.comp (E x, B x) differentiableAt_snd) hE hB m
  have htet := pureMag_constitutiveTetrad eps0 (t := t) hDmag.hasDerivAt (E x)
  refine ⟨fun a ↦ ?_, ?_⟩
  · simpa [htet.1, htet.2.1] using hcr.1 a
  · simpa [htet.2.2.1, htet.2.2.2.1] using hcr.2

/-- Dispersion coefficients $\alpha, \beta, \gamma$ for a purely magnetic medium. -/
theorem pureMag_dispersion_coeffs {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) (eps0 Dtilde : ℝ) :
    dispAlpha (eps0 • spatialProj t) = eps0 ^ 2 ∧
      dispBeta (eps0 • spatialProj t) 0 0 (orthWaveDir t qhat) = 0 ∧
      dispGamma (eps0 • spatialProj t) 0 0 Dtilde qhat (orthWaveDir t qhat) = eps0 * Dtilde := by
  have htn := observer_norm_coords ht
  have hqn := waveDir_norm_coords hq
  have htq := spatial_orth_coords ((isWaveDir_iff t qhat).mp hq).1
  have htr_h : (spatialProj t).trace = 2 := by
    simp [Matrix.trace, spatialProj_apply, lowerIndex_apply, Fin.sum_univ_three]
    linarith
  have htr_h2 : (spatialProj t * spatialProj t).trace = 2 := by
    rw [spatialProj_mul_self ht, htr_h]
  refine ⟨?_, dispBeta_eq_zero_of_no_magnetoelectric _ _, ?_⟩
  · simp only [dispAlpha_def, fresnelSecondInvariant_def, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, htr_h, htr_h2]
    ring
  · have hAqq : (∑ a : Fin 3, ∑ b : Fin 3,
        lowerIndex qhat a * (eps0 • spatialProj t) a b * qhat b) = eps0 := by
      simp [Fin.sum_univ_three]
      linear_combination eps0 * hqn +
        (eps0 * (-t 0 * qhat 0 + t 1 * qhat 1 + t 2 * qhat 2)) * htq
    have hME0 : magnetoElectricMixed 0 0 (orthWaveDir t qhat) = 0 := by
      ext a b
      simp
    simp only [dispGamma_def, hAqq, hME0, fresnelSecondInvariant_def, Matrix.trace_zero,
      mul_zero, zero_pow, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    ring

/-- Squared phase speed $v_\varphi^2 = \tilde{\mathfrak{D}} / \varepsilon_0$ for a purely
magnetic medium with $\varepsilon_0 \neq 0$ (`ph_vel_mag`). -/
theorem pureMag_phaseSpeed_sq {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) {eps0 : ℝ} (heps0 : eps0 ≠ 0) (Dtilde v : ℝ) :
    let phat := orthWaveDir t qhat
    let Atilde := eps0 • spatialProj t
    dispAlpha Atilde * v ^ 2 - dispBeta Atilde 0 0 phat * v -
        dispGamma Atilde 0 0 Dtilde qhat phat = 0 ↔
      v ^ 2 = Dtilde / eps0 := by
  obtain ⟨ha, hb, hg⟩ := pureMag_dispersion_coeffs ht hq eps0 Dtilde
  dsimp only
  rw [ha, hb, hg, zero_mul, sub_zero]
  constructor
  · intro h
    have h2 : eps0 * v ^ 2 - Dtilde = 0 :=
      (mul_eq_zero.mp
        (show eps0 * (eps0 * v ^ 2 - Dtilde) = 0 by linear_combination h)).resolve_left heps0
    field_simp [heps0]
    linarith
  · intro h
    rw [h]
    field_simp [heps0]
    ring

/-- Isotropic phase speed roots $v_\varphi = \pm\sqrt{\tilde{\mathfrak{D}} / \varepsilon_0}$
for a purely magnetic medium when $\tilde{\mathfrak{D}} / \varepsilon_0 \ge 0$ (`ph_vel_mag`). -/
theorem pureMag_phaseSpeed_roots {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) {eps0 : ℝ} (heps0 : eps0 ≠ 0) {Dtilde : ℝ}
    (hnonneg : 0 ≤ Dtilde / eps0) (v : ℝ) :
    let phat := orthWaveDir t qhat
    let Atilde := eps0 • spatialProj t
    dispAlpha Atilde * v ^ 2 - dispBeta Atilde 0 0 phat * v -
        dispGamma Atilde 0 0 Dtilde qhat phat = 0 ↔
      v = Real.sqrt (Dtilde / eps0) ∨ v = -Real.sqrt (Dtilde / eps0) := by
  have hsq := pureMag_phaseSpeed_sq ht hq heps0 Dtilde v
  dsimp only at hsq ⊢
  rw [hsq]
  conv_lhs => rw [← Real.sq_sqrt hnonneg]
  exact @sq_eq_sq_iff_eq_or_eq_neg ℝ _ _ v _

/-- Direction independence (isotropy) of the purely magnetic dispersion relation. -/
theorem pureMag_phaseSpeed_isotropic {t qhat₁ qhat₂ : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq₁ : IsWaveDir t qhat₁) (hq₂ : IsWaveDir t qhat₂) (eps0 Dtilde v : ℝ) :
    let Atilde := eps0 • spatialProj t
    dispAlpha Atilde * v ^ 2 - dispBeta Atilde 0 0 (orthWaveDir t qhat₁) * v -
        dispGamma Atilde 0 0 Dtilde qhat₁ (orthWaveDir t qhat₁) =
      dispAlpha Atilde * v ^ 2 - dispBeta Atilde 0 0 (orthWaveDir t qhat₂) * v -
        dispGamma Atilde 0 0 Dtilde qhat₂ (orthWaveDir t qhat₂) := by
  obtain ⟨ha₁, hb₁, hg₁⟩ := pureMag_dispersion_coeffs ht hq₁ eps0 Dtilde
  obtain ⟨_, hb₂, hg₂⟩ := pureMag_dispersion_coeffs ht hq₂ eps0 Dtilde
  dsimp only
  rw [ha₁, hb₁, hg₁, hb₂, hg₂]

/-- Effective inverse permeability of a finite Taylor expansion
$\mathfrak{D}(B) = \sum_{k < N} c_k B^k$ yields $(\mathfrak{D} B)' = \sum_{k < N} (k+1) c_k B^k$. -/
theorem pureMag_taylor_expansion (N : ℕ) (c : ℕ → ℝ) (E : Fin 3 → ℝ) (B : ℝ) :
    let D_mag : ℝ → ℝ := fun b ↦ ∑ k ∈ Finset.range N, c k * b ^ k
    let Dtilde : ℝ := ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * c k * B ^ k
    HasDerivAt (fun b ↦ D_mag b * b) Dtilde B ∧
      effectiveInvPermeability 0 (fun _ b ↦ D_mag b) E B = Dtilde := by
  intro D_mag Dtilde
  have hterm : ∀ k ∈ Finset.range N,
      HasDerivAt (fun b : ℝ ↦ c k * b ^ (k + 1)) (((k : ℝ) + 1) * c k * B ^ k) B := by
    intro k _
    simpa [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using
      ((hasDerivAt_pow (k + 1) B).const_mul (c k))
  have hprod : (fun b : ℝ ↦ D_mag b * b) = fun b ↦ ∑ k ∈ Finset.range N, c k * b ^ (k + 1) := by
    ext b
    simp [D_mag, Finset.sum_mul, pow_succ, mul_assoc]
  have hderivProd : HasDerivAt (fun b ↦ D_mag b * b) Dtilde B := by
    rw [hprod]
    simpa [Dtilde] using HasDerivAt.fun_sum hterm
  have hD_deriv : HasDerivAt D_mag (∑ k ∈ Finset.range N, c k * ((k : ℝ) * B ^ (k - 1))) B := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (hasDerivAt_pow k B).const_mul (c k)
  have hfderiv : fderiv ℝ D_mag B 1 = ∑ k ∈ Finset.range N, c k * ((k : ℝ) * B ^ (k - 1)) := by
    rw [hD_deriv.hasFDerivAt.fderiv]
    simp
  have hsum_eq : D_mag B + (∑ k ∈ Finset.range N, c k * ((k : ℝ) * B ^ (k - 1))) * B = Dtilde := by
    simp only [D_mag, Dtilde, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring
  refine ⟨hderivProd, ?_⟩
  simp [effectiveInvPermeability_apply, hfderiv, hsum_eq]

/-- Order-by-order susceptibility monotonicity for finite Taylor expansions of $\mathfrak{D}(B)$:
raising the $m$-th Taylor coefficient (e.g. positive vs. negative $m$-th susceptibility at
$B > 0$, $\varepsilon_0 > 0$) strictly increases the squared and positive phase speeds. -/
theorem pureMag_taylor_susceptibility_comparison (N : ℕ) (c_neg c_pos : ℕ → ℝ) {m : ℕ}
    (hm : m < N) (hagree : ∀ k ∈ Finset.range N, k ≠ m → c_neg k ≤ c_pos k)
    (hstrict : c_neg m < c_pos m) {eps0 B : ℝ} (heps0 : 0 < eps0) (hB : 0 < B)
    (hnonneg : 0 ≤ ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * c_neg k * B ^ k) :
    let Dtilde_neg := ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * c_neg k * B ^ k
    let Dtilde_pos := ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * c_pos k * B ^ k
    Dtilde_neg / eps0 < Dtilde_pos / eps0 ∧
      Real.sqrt (Dtilde_neg / eps0) < Real.sqrt (Dtilde_pos / eps0) := by
  intro Dtilde_neg Dtilde_pos
  have hsum_lt : Dtilde_neg < Dtilde_pos := by
    refine Finset.sum_lt_sum ?_ ⟨m, Finset.mem_range.mpr hm, ?_⟩
    · intro k hk
      by_cases hkm : k = m
      · subst hkm
        have hpos : (0 : ℝ) < ((k : ℝ) + 1) * B ^ k := by positivity
        nlinarith
      · have hle : c_neg k ≤ c_pos k := hagree k hk hkm
        have hnonneg_k : (0 : ℝ) ≤ ((k : ℝ) + 1) * B ^ k := by positivity
        nlinarith
    · have hpos : (0 : ℝ) < ((m : ℝ) + 1) * B ^ m := by positivity
      nlinarith
  have hsq_lt : Dtilde_neg / eps0 < Dtilde_pos / eps0 := div_lt_div_of_pos_right hsum_lt heps0
  have hnonneg_div : 0 ≤ Dtilde_neg / eps0 := div_nonneg hnonneg heps0.le
  exact ⟨hsq_lt, Real.sqrt_lt_sqrt hnonneg_div hsq_lt⟩

/-- Second-order magnetic susceptibility expansion
$\mathfrak{D}(B) = \mu_0^{-1}(1 + \bar{\chi}^{(1)} + \bar{\chi}^{(2)} B)$. -/
theorem pureMag_quadratic_expansion (mu0 chiBar1 chiBar2 : ℝ) (E : Fin 3 → ℝ) (B : ℝ) :
    let D_mag : ℝ → ℝ := fun B' ↦ mu0⁻¹ * (1 + chiBar1 + chiBar2 * B')
    HasDerivAt D_mag (mu0⁻¹ * chiBar2) B ∧
      effectiveInvPermeability 0 (fun _ B' ↦ D_mag B') E B =
        mu0⁻¹ * (1 + chiBar1 + 2 * chiBar2 * B) := by
  intro D_mag
  have hd : HasDerivAt D_mag (mu0⁻¹ * chiBar2) B := by
    have h1 : HasDerivAt (fun B' : ℝ ↦ 1 + chiBar1 + chiBar2 * B') chiBar2 B := by
      simpa using
        (hasDerivAt_const B (1 + chiBar1)).fun_add ((hasDerivAt_id B).const_mul chiBar2)
    exact h1.const_mul mu0⁻¹
  have hf : fderiv ℝ D_mag B 1 = mu0⁻¹ * chiBar2 := by
    rw [hd.hasFDerivAt.fderiv]
    simp
  refine ⟨hd, ?_⟩
  simp [effectiveInvPermeability_apply, hf, D_mag]
  ring

/-- Second-order magnetic susceptibility comparison: for $B > 0$ and
$\bar{\chi}^{(2)}_- < 0 < \bar{\chi}^{(2)}_+$, the positive susceptibility yields a strictly
larger squared phase speed and positive root than the negative one (`pure_mag.eps`). -/
theorem pureMag_susceptibility_comparison
    {eps0 mu0 B chiBar1 chiBar2_neg chiBar2_pos : ℝ}
    (heps0 : 0 < eps0) (hmu0 : 0 < mu0) (hB : 0 < B)
    (hneg : chiBar2_neg < 0) (hpos : 0 < chiBar2_pos)
    (hnonneg : 0 ≤ 1 + chiBar1 + 2 * chiBar2_neg * B) :
    let Dtilde_neg := mu0⁻¹ * (1 + chiBar1 + 2 * chiBar2_neg * B)
    let Dtilde_pos := mu0⁻¹ * (1 + chiBar1 + 2 * chiBar2_pos * B)
    Dtilde_neg / eps0 < Dtilde_pos / eps0 ∧
      Real.sqrt (Dtilde_neg / eps0) < Real.sqrt (Dtilde_pos / eps0) := by
  let c_neg : ℕ → ℝ := fun k ↦ if k = 0 then mu0⁻¹ * (1 + chiBar1) else mu0⁻¹ * chiBar2_neg
  let c_pos : ℕ → ℝ := fun k ↦ if k = 0 then mu0⁻¹ * (1 + chiBar1) else mu0⁻¹ * chiBar2_pos
  have hagree : ∀ k ∈ Finset.range 2, k ≠ 1 → c_neg k ≤ c_pos k := by
    intro k hk hne
    have hk2 : k = 0 ∨ k = 1 := by
      have := Finset.mem_range.mp hk
      omega
    rcases hk2 with rfl | rfl
    · simp [c_neg, c_pos]
    · exact absurd rfl hne
  have hstrict : c_neg 1 < c_pos 1 := by
    simp only [c_neg, c_pos, one_ne_zero, ↓reduceIte]
    exact mul_lt_mul_of_pos_left (hneg.trans hpos) (inv_pos.mpr hmu0)
  have hnn : 0 ≤ ∑ k ∈ Finset.range 2, ((k : ℝ) + 1) * c_neg k * B ^ k := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, pow_zero, mul_one, Nat.cast_one, pow_one, c_neg, ↓reduceIte,
      one_ne_zero]
    have heq : 1 * (mu0⁻¹ * (1 + chiBar1)) + (1 + 1) * (mu0⁻¹ * chiBar2_neg) * B =
        mu0⁻¹ * (1 + chiBar1 + 2 * chiBar2_neg * B) := by ring
    rw [heq]
    exact mul_nonneg (inv_nonneg.mpr hmu0.le) hnonneg
  have hcmp := pureMag_taylor_susceptibility_comparison 2 c_neg c_pos (m := 1) (by omega)
    hagree hstrict heps0 hB hnn
  have hneg_eq : ∑ k ∈ Finset.range 2, ((k : ℝ) + 1) * c_neg k * B ^ k =
      mu0⁻¹ * (1 + chiBar1 + 2 * chiBar2_neg * B) := by
    simp [Finset.sum_range_succ, c_neg]
    ring
  have hpos_eq : ∑ k ∈ Finset.range 2, ((k : ℝ) + 1) * c_pos k * B ^ k =
      mu0⁻¹ * (1 + chiBar1 + 2 * chiBar2_pos * B) := by
    simp [Finset.sum_range_succ, c_pos]
    ring
  simpa [hneg_eq, hpos_eq] using hcmp

/-- Concrete Figure 1 witness ($\varepsilon_0 = 1$, $\mu_0 = 1$, $\bar{\chi}^{(1)} = 0$,
$\bar{\chi}^{(2)} = \pm 1$): at $B = 1/4$ (matching the plotted circle radii $\sqrt{1/2}$ and
$\sqrt{3/2}$) and at the caption value $B = 1/2$ (where $\bar{\chi}^{(2)} = -1$ hits the
zero-speed boundary $\tilde{\mathfrak{D}} = 0$ and $\bar{\chi}^{(2)} = +1$ gives
$\tilde{\mathfrak{D}} = 2$). -/
theorem pureMag_fig1_witness :
    (let Dtilde_neg := (1 : ℝ)⁻¹ * (1 + 0 + 2 * (-1) * (1 / 4))
     let Dtilde_pos := (1 : ℝ)⁻¹ * (1 + 0 + 2 * 1 * (1 / 4))
     Dtilde_neg = 1 / 2 ∧ Dtilde_pos = 3 / 2 ∧
       Real.sqrt (Dtilde_neg / 1) < Real.sqrt (Dtilde_pos / 1)) ∧
    (let Dtilde_neg := (1 : ℝ)⁻¹ * (1 + 0 + 2 * (-1) * (1 / 2))
     let Dtilde_pos := (1 : ℝ)⁻¹ * (1 + 0 + 2 * 1 * (1 / 2))
     Dtilde_neg = 0 ∧ Dtilde_pos = 2 ∧
       Real.sqrt (Dtilde_neg / 1) < Real.sqrt (Dtilde_pos / 1)) := by
  have h14 := pureMag_susceptibility_comparison (eps0 := 1) (mu0 := 1) (B := 1 / 4)
    (chiBar1 := 0) (chiBar2_neg := -1) (chiBar2_pos := 1)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := pureMag_susceptibility_comparison (eps0 := 1) (mu0 := 1) (B := 1 / 2)
    (chiBar1 := 0) (chiBar2_neg := -1) (chiBar2_pos := 1)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num, h14.2⟩, ⟨by norm_num, by norm_num, h12.2⟩⟩

/-- Propagating waves ($v_\varphi \neq 0$, $\varepsilon_0 \neq 0$) in a purely magnetic medium
are transversal (`pol_lin_iso_diel`). -/
theorem pureMag_polarization_transverse {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) {eps0 v_ph a1 a2 : ℝ} (heps0 : eps0 ≠ 0) (hv : v_ph ≠ 0)
    (hgauss : (∑ a : Fin 3, ∑ b : Fin 3,
      (v_ph * (eps0 • spatialProj t) a b +
        magnetoElectricMixed 0 0 (orthWaveDir t qhat) a b) *
        lowerIndex qhat a * polarizationVec a1 a2 qhat (orthWaveDir t qhat) b) = 0) :
    IsTransverseWave qhat (polarizationVec a1 a2 qhat (orthWaveDir t qhat)) ∧ a1 = 0 := by
  have htr := pol_lin_iso_diel ht hq heps0 hv 0 hgauss
  exact ⟨htr, (isTransverseWave_iff_a1_eq_zero hq a1 a2).mp htr⟩

/-! ### Section V.B: Anisotropic and Non-Magnetic Dielectric Media -/

/-- Anisotropic electric-norm-dependent permittivity tensor
$\mathfrak{A}^a{}_b = \mathrm{diag}[0, \varepsilon_x(\|E\|), \varepsilon_y(\|E\|)]$. -/
noncomputable def anisDielectricPermittivity (epsX epsY : ℝ → ℝ) (E : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![0, epsX (Real.sqrt (electricNormSq E)), epsY (Real.sqrt (electricNormSq E))]

theorem anisDielectricPermittivity_def (epsX epsY : ℝ → ℝ) (E : Fin 3 → ℝ) :
    anisDielectricPermittivity epsX epsY E =
      Matrix.diagonal
        ![0, epsX (Real.sqrt (electricNormSq E)), epsY (Real.sqrt (electricNormSq E))] := by
  unfold anisDielectricPermittivity
  rfl

@[simp]
theorem anisDielectricPermittivity_apply (epsX epsY : ℝ → ℝ) (E : Fin 3 → ℝ)
    (a b : Fin 3) :
    anisDielectricPermittivity epsX epsY E a b =
      if a = b then
        (![0, epsX (Real.sqrt (electricNormSq E)),
          epsY (Real.sqrt (electricNormSq E))] : Fin 3 → ℝ) a
      else 0 := by
  simp [anisDielectricPermittivity, Matrix.diagonal_apply]

theorem isSpatialTensor_anisDielectricPermittivity (epsX epsY : ℝ → ℝ) (E : Fin 3 → ℝ) :
    IsSpatialTensor stdObserver (anisDielectricPermittivity epsX epsY E) := by
  rw [isSpatialTensor_iff]
  refine ⟨?_, ?_⟩
  · ext b
    fin_cases b <;> simp [Matrix.vecMul, dotProduct]
  · ext a
    fin_cases a <;> simp [Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_electricNormSq (E : Fin 3 → ℝ) :
    HasFDerivAt electricNormSq
      ((-2 * E 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        (2 * E 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        (2 * E 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) E := by
  have hsq : ∀ i : Fin 3,
      HasFDerivAt (fun E' : Fin 3 → ℝ ↦ (E' i) ^ 2)
        ((2 * E i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) E := by
    intro i
    let p : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    have hp := (p.hasFDerivAt (x := E)).pow 2
    have hpow : (fun E' : Fin 3 → ℝ ↦ (E' i) ^ 2) = (fun x ↦ p x ^ 2) := rfl
    have hsm : (2 * E i) • p = (2 • p E ^ (2 - 1)) • p := by
      simp [p, nsmul_eq_mul]
    rw [hpow, hsm]
    exact hp
  have h0 : HasFDerivAt (fun E' : Fin 3 → ℝ ↦ -(E' 0) ^ 2)
      ((-2 * E 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) E := by
    have hn := (hsq 0).neg
    have hfn : (fun E' : Fin 3 → ℝ ↦ -(E' 0) ^ 2) = -(fun E' : Fin 3 → ℝ ↦ (E' 0) ^ 2) := rfl
    have hsm : (-2 * E 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 =
        -((2 * E 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) := by
      ext v; simp
    rw [hfn, hsm]
    exact hn
  have hsum : electricNormSq = fun E' : Fin 3 → ℝ ↦ -(E' 0) ^ 2 + (E' 1) ^ 2 + (E' 2) ^ 2 := by
    ext E'
    simp [electricNormSq_apply]
  rw [hsum]
  exact (h0.add (hsq 1)).add (hsq 2)

private lemma hasFDerivAt_comp_electricNorm {f : ℝ → ℝ} {f' : ℝ} {E : Fin 3 → ℝ}
    (hEpos : 0 < electricNormSq E) (hf : HasDerivAt f f' (Real.sqrt (electricNormSq E))) :
    HasFDerivAt (fun E' ↦ f (Real.sqrt (electricNormSq E')))
      (f' • ((1 / (2 * Real.sqrt (electricNormSq E))) •
        ((-2 * E 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
          (2 * E 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
          (2 * E 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2))) E :=
  hf.comp_hasFDerivAt E ((hasFDerivAt_electricNormSq E).sqrt hEpos.ne')

private lemma fderiv_comp_electricNorm {f : ℝ → ℝ} {f' : ℝ} {E : Fin 3 → ℝ}
    (hEpos : 0 < electricNormSq E) (hf : HasDerivAt f f' (Real.sqrt (electricNormSq E)))
    (b : Fin 3) :
    fderiv ℝ (fun E' ↦ f (Real.sqrt (electricNormSq E'))) E (Pi.single b 1) =
      f' * lowerIndex E b / Real.sqrt (electricNormSq E) := by
  have hsqrt_pos : Real.sqrt (electricNormSq E) ≠ 0 := (Real.sqrt_pos.mpr hEpos).ne'
  rw [(hasFDerivAt_comp_electricNorm hEpos hf).fderiv]
  fin_cases b <;> simp <;> field_simp [hsqrt_pos]

/-- Effective constitutive tetrad for an anisotropic non-magnetic dielectric with
$\mathfrak{A}^a{}_b = \mathrm{diag}[0, \varepsilon_x(\|E\|), \varepsilon_y(\|E\|)]$,
$\mathfrak{B}^a = 0$, $\mathfrak{C}_a = 0$, and $\mathfrak{D} = \mu_0^{-1}$. -/
theorem anisDielectric_constitutiveTetrad {epsX epsY : ℝ → ℝ} {epsX' epsY' mu0 : ℝ}
    {E : Fin 3 → ℝ} (hEpos : 0 < electricNormSq E)
    (hx : HasDerivAt epsX epsX' (Real.sqrt (electricNormSq E)))
    (hy : HasDerivAt epsY epsY' (Real.sqrt (electricNormSq E))) (B : ℝ) :
    let A : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun E' _ ↦ anisDielectricPermittivity epsX epsY E'
    (∀ b : Fin 3, effectivePermittivity A 0 E B 0 b = 0) ∧
      (∀ b : Fin 3, effectivePermittivity A 0 E B 1 b =
        anisDielectricPermittivity epsX epsY E 1 b +
          epsX' * (E 1 * lowerIndex E b) / Real.sqrt (electricNormSq E)) ∧
      (∀ b : Fin 3, effectivePermittivity A 0 E B 2 b =
        anisDielectricPermittivity epsX epsY E 2 b +
          epsY' * (E 2 * lowerIndex E b) / Real.sqrt (electricNormSq E)) ∧
      effectiveMagPermittivity A 0 E B = 0 ∧
      effectiveElecPermeability 0 (fun _ _ ↦ mu0⁻¹) E B = 0 ∧
      effectiveInvPermeability 0 (fun _ _ ↦ mu0⁻¹) E B = mu0⁻¹ := by
  have hfx := fderiv_comp_electricNorm hEpos hx
  have hfy := fderiv_comp_electricNorm hEpos hy
  refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_, ?_, ?_, ?_⟩
  · simp [effectivePermittivity_apply]
  · simp only [effectivePermittivity_apply, Pi.zero_apply, Fin.sum_univ_three]
    have h10 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 1 0) = fun _ ↦ 0 := by
      ext E'; simp
    have h11 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 1 1) =
        fun E' ↦ epsX (Real.sqrt (electricNormSq E')) := by
      ext E'; simp
    have h12 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 1 2) = fun _ ↦ 0 := by
      ext E'; simp
    rw [h10, h11, h12]
    simp only [fderiv_const_apply, zero_apply, zero_mul, add_zero, hfx b]
    ring
  · simp only [effectivePermittivity_apply, Pi.zero_apply, Fin.sum_univ_three]
    have h20 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 2 0) = fun _ ↦ 0 := by
      ext E'; simp
    have h21 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 2 1) = fun _ ↦ 0 := by
      ext E'; simp
    have h22 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 2 2) =
        fun E' ↦ epsY (Real.sqrt (electricNormSq E')) := by
      ext E'; simp
    rw [h20, h21, h22]
    simp only [fderiv_const_apply, zero_apply, zero_mul, add_zero, hfy b]
    ring
  · ext a
    simp [effectiveMagPermittivity_apply]
  · ext a
    simp [effectiveElecPermeability_apply]
  · simp [effectiveInvPermeability_apply]

theorem isSpatialTensor_anisDielectric_effectivePermittivity {epsX epsY : ℝ → ℝ}
    {epsX' epsY' : ℝ} {E : Fin 3 → ℝ} (hE : IsSpatialVec stdObserver E)
    (hEpos : 0 < electricNormSq E)
    (hx : HasDerivAt epsX epsX' (Real.sqrt (electricNormSq E)))
    (hy : HasDerivAt epsY epsY' (Real.sqrt (electricNormSq E))) (B : ℝ) :
    IsSpatialTensor stdObserver
      (effectivePermittivity (fun E' _ ↦ anisDielectricPermittivity epsX epsY E') 0 E B) := by
  have hE0 : E 0 = 0 := by
    have h := hE
    rw [isSpatialVec_iff] at h
    simp only [minkowskiBilin_apply, stdObserver_apply] at h
    norm_num at h
    exact h
  obtain ⟨hr0, hr1, hr2, _⟩ := anisDielectric_constitutiveTetrad (mu0 := 1) hEpos hx hy B
  rw [isSpatialTensor_iff]
  refine ⟨?_, ?_⟩
  · ext b
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, lowerIndex_apply,
      stdObserver_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, hr0 b, mul_zero, zero_mul, add_zero, Pi.zero_apply]
  · have hm0 : (effectivePermittivity (fun E' _ ↦ anisDielectricPermittivity epsX epsY E')
        0 E B *ᵥ stdObserver) 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, stdObserver_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
        mul_zero, add_zero, mul_one]
      exact hr0 0
    have hm1 : (effectivePermittivity (fun E' _ ↦ anisDielectricPermittivity epsX epsY E')
        0 E B *ᵥ stdObserver) 1 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, stdObserver_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
        mul_zero, add_zero, mul_one]
      rw [hr1 0]
      simp [hE0]
    have hm2 : (effectivePermittivity (fun E' _ ↦ anisDielectricPermittivity epsX epsY E')
        0 E B *ᵥ stdObserver) 2 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, stdObserver_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
        mul_zero, add_zero, mul_one]
      rw [hr2 0]
      simp [hE0]
    ext a
    fin_cases a
    · exact hm0
    · exact hm1
    · exact hm2

/-- Local chain-rule differentiation (`constitutive_chain_rule_at`) for an anisotropic
non-magnetic dielectric at a point where $0 < \|E(x)\|^2$. -/
theorem anisDielectric_chain_rule_at {epsX epsY : ℝ → ℝ} {epsX' epsY' mu0 : ℝ}
    {E : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {B : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x)
    (hEpos : 0 < electricNormSq (E x))
    (hx : HasDerivAt epsX epsX' (Real.sqrt (electricNormSq (E x))))
    (hy : HasDerivAt epsY epsY' (Real.sqrt (electricNormSq (E x)))) (m : Fin 3) :
    let A : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun E' _ ↦ anisDielectricPermittivity epsX epsY E'
    (∀ a : Fin 3,
      fderiv ℝ (fun y ↦ constitutiveD (A (E y) (B y)) 0 (E y) (B y) a) x (Pi.single m 1) =
        ∑ c : Fin 3, effectivePermittivity A 0 (E x) (B x) a c *
          fderiv ℝ (fun y ↦ E y c) x (Pi.single m 1)) ∧
    (fderiv ℝ (fun y ↦ constitutiveH 0 (E y) mu0⁻¹ (B y)) x (Pi.single m 1) =
      mu0⁻¹ * fderiv ℝ B x (Pi.single m 1)) := by
  intro A
  have hdx : DifferentiableAt ℝ (fun E' ↦ epsX (Real.sqrt (electricNormSq E'))) (E x) :=
    (hasFDerivAt_comp_electricNorm hEpos hx).differentiableAt
  have hdy : DifferentiableAt ℝ (fun E' ↦ epsY (Real.sqrt (electricNormSq E'))) (E x) :=
    (hasFDerivAt_comp_electricNorm hEpos hy).differentiableAt
  have hA : ∀ a c : Fin 3,
      DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ A p.1 p.2 a c) (E x, B x) := by
    intro a c
    by_cases h11 : a = 1 ∧ c = 1
    · rcases h11 with ⟨rfl, rfl⟩
      have hfn : (fun p : (Fin 3 → ℝ) × ℝ ↦ A p.1 p.2 1 1) =
          ((fun E' ↦ epsX (Real.sqrt (electricNormSq E'))) ∘ Prod.fst) := by
        ext p; simp [A]
      rw [hfn]
      exact hdx.comp (E x, B x) differentiableAt_fst
    · by_cases h22 : a = 2 ∧ c = 2
      · rcases h22 with ⟨rfl, rfl⟩
        have hfn : (fun p : (Fin 3 → ℝ) × ℝ ↦ A p.1 p.2 2 2) =
            ((fun E' ↦ epsY (Real.sqrt (electricNormSq E'))) ∘ Prod.fst) := by
          ext p; simp [A]
        rw [hfn]
        exact hdy.comp (E x, B x) differentiableAt_fst
      · have hfn : (fun p : (Fin 3 → ℝ) × ℝ ↦ A p.1 p.2 a c) = fun _ ↦ 0 := by
          ext p
          fin_cases a <;> fin_cases c <;> simp_all [A]
        rw [hfn]
        exact differentiableAt_const _
  have hcr := constitutive_chain_rule_at
    (A := A) (Bvec := 0) (Ccov := 0) (Dscal := fun _ _ ↦ mu0⁻¹)
    hA (fun _ ↦ differentiableAt_const _) (fun _ ↦ differentiableAt_const _)
    (differentiableAt_const _) hE hB m
  have htet := anisDielectric_constitutiveTetrad (mu0 := mu0) hEpos hx hy (B x)
  refine ⟨fun a ↦ ?_, ?_⟩
  · have h1 := hcr.1 a
    rw [htet.2.2.2.1] at h1
    simpa using h1
  · have h2 := hcr.2
    rw [htet.2.2.2.2.1, htet.2.2.2.2.2] at h2
    simpa using h2

/-- Effective permittivity for an $x$-aligned electric field $E^a = (0, E_x, 0)$ ($E_x > 0$):
$\tilde{\mathfrak{A}}^a{}_b = \mathrm{diag}[0, (E_x \varepsilon_x)', \varepsilon_y(E_x)]$. -/
theorem anisDielectric_xAxis_tetrad {epsX epsY : ℝ → ℝ} {epsX' Ex : ℝ} (hEx : 0 < Ex)
    (hx : HasDerivAt epsX epsX' Ex) (B : ℝ) :
    let E : Fin 3 → ℝ := ![0, Ex, 0]
    let epsXeff := epsX Ex + epsX' * Ex
    let epsYval := epsY Ex
    HasDerivAt (fun u ↦ u * epsX u) epsXeff Ex ∧
      effectivePermittivity (fun E' _ ↦ anisDielectricPermittivity epsX epsY E') 0 E B =
        Matrix.diagonal ![0, epsXeff, epsYval] ∧
      IsSpatialTensor stdObserver (Matrix.diagonal ![0, epsXeff, epsYval]) := by
  intro E epsXeff epsYval
  have hnorm : electricNormSq E = Ex ^ 2 := by
    simp [E, electricNormSq_apply]
  have hEpos : 0 < electricNormSq E := by
    rw [hnorm]
    positivity
  have hsqrt : Real.sqrt (electricNormSq E) = Ex := by
    rw [hnorm, Real.sqrt_sq hEx.le]
  have hx' : HasDerivAt epsX epsX' (Real.sqrt (electricNormSq E)) := by
    rwa [hsqrt]
  have hfx := fderiv_comp_electricNorm hEpos hx'
  have hrow1 : ∀ b : Fin 3,
      effectivePermittivity (fun E' _ ↦ anisDielectricPermittivity epsX epsY E') 0 E B 1 b =
        Matrix.diagonal ![0, epsXeff, epsYval] 1 b := by
    intro b
    have h10 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 1 0) = fun _ ↦ 0 := by
      ext E'; simp
    have h11 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 1 1) =
        fun E' ↦ epsX (Real.sqrt (electricNormSq E')) := by
      ext E'; simp
    have h12 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 1 2) = fun _ ↦ 0 := by
      ext E'; simp
    simp only [effectivePermittivity_apply, Pi.zero_apply, Fin.sum_univ_three,
      Matrix.diagonal_apply, Fin.isValue]
    rw [h10, h11, h12]
    simp only [fderiv_const_apply, zero_apply, zero_mul, add_zero, hfx b]
    fin_cases b
    · simp [E]
    · simp [E, epsXeff, Real.sqrt_sq hEx.le, hEx.ne']
    · simp [E]
  have hrow2 : ∀ b : Fin 3,
      effectivePermittivity (fun E' _ ↦ anisDielectricPermittivity epsX epsY E') 0 E B 2 b =
        Matrix.diagonal ![0, epsXeff, epsYval] 2 b := by
    intro b
    have h20 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 2 0) = fun _ ↦ 0 := by
      ext E'; simp
    have h21 : (fun E' ↦ anisDielectricPermittivity epsX epsY E' 2 1) = fun _ ↦ 0 := by
      ext E'; simp
    simp only [effectivePermittivity_apply, Pi.zero_apply, Fin.sum_univ_three,
      Matrix.diagonal_apply, Fin.isValue]
    rw [h20, h21]
    fin_cases b
    · simp [fderiv_const_apply, E]
    · simp [fderiv_const_apply, E]
    · simp [fderiv_const_apply, E, epsYval, Real.sqrt_sq hEx.le]
  have heff : effectivePermittivity (fun E' _ ↦ anisDielectricPermittivity epsX epsY E')
      0 E B = Matrix.diagonal ![0, epsXeff, epsYval] := by
    ext a b
    fin_cases a
    · fin_cases b <;> simp [effectivePermittivity_apply]
    · simpa using hrow1 b
    · simpa using hrow2 b
  have hspat : IsSpatialTensor stdObserver (Matrix.diagonal ![0, epsXeff, epsYval]) := by
    rw [isSpatialTensor_iff]
    refine ⟨?_, ?_⟩
    · ext b; fin_cases b <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, heff, hspat⟩
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 Ex := hasDerivAt_id Ex
  exact (hid.fun_mul hx).congr_deriv (by ring)

/-- Extraordinary anisotropic phase speed relation
$v_\varphi^2 = \frac{\cos^2\phi}{\mu_0 \varepsilon_y} +
\frac{\sin^2\phi}{\mu_0 (\|E\|\varepsilon_x)'}$ (`eq_v_ph_anis`). -/
theorem anisDielectric_phaseSpeed (epsXeff epsYval mu0 phi : ℝ) :
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    let phat := orthWaveDir stdObserver qhat
    let Atilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, epsXeff, epsYval]
    dispAlpha Atilde = epsXeff * epsYval ∧
      dispBeta Atilde 0 0 phat = 0 ∧
      dispGamma Atilde 0 0 (mu0⁻¹) qhat phat =
        mu0⁻¹ * (epsXeff * Real.cos phi ^ 2 + epsYval * Real.sin phi ^ 2) ∧
      (mu0 ≠ 0 → epsXeff ≠ 0 → epsYval ≠ 0 → ∀ v : ℝ,
        dispAlpha Atilde * v ^ 2 - dispBeta Atilde 0 0 phat * v -
          dispGamma Atilde 0 0 (mu0⁻¹) qhat phat = 0 ↔
        v ^ 2 = Real.cos phi ^ 2 / (mu0 * epsYval) + Real.sin phi ^ 2 / (mu0 * epsXeff)) := by
  intro qhat phat Atilde
  have ha : dispAlpha Atilde = epsXeff * epsYval := by
    simp [Atilde, dispAlpha_def, fresnelSecondInvariant_apply]
  have hb : dispBeta Atilde 0 0 phat = 0 := dispBeta_eq_zero_of_no_magnetoelectric Atilde phat
  have hg : dispGamma Atilde 0 0 (mu0⁻¹) qhat phat =
      mu0⁻¹ * (epsXeff * Real.cos phi ^ 2 + epsYval * Real.sin phi ^ 2) := by
    have hME0 : magnetoElectricMixed 0 0 phat = 0 := by
      ext a b; simp
    simp only [dispGamma_def, hME0, fresnelSecondInvariant_def, Matrix.trace_zero, mul_zero,
      zero_pow, zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    congr 1
    simp [Atilde, qhat, Fin.sum_univ_three]
    ring
  refine ⟨ha, hb, hg, fun hmu0 hxeff hy v ↦ ?_⟩
  rw [ha, hb, hg, zero_mul, sub_zero]
  constructor
  · intro hv
    have h2 : epsXeff * epsYval * v ^ 2 =
        mu0⁻¹ * (epsXeff * Real.cos phi ^ 2 + epsYval * Real.sin phi ^ 2) := by linarith
    field_simp [hmu0, hxeff, hy] at h2 ⊢
    linarith
  · intro hv
    rw [hv]
    field_simp [hmu0, hxeff, hy]
    ring

/-- Root characterization $v_\varphi = \pm\sqrt{\frac{\cos^2\phi}{\mu_0 \varepsilon_y} +
\frac{\sin^2\phi}{\mu_0 (\|E\|\varepsilon_x)'}}$ for `eq_v_ph_anis`. -/
theorem anisDielectric_phaseSpeed_roots {epsXeff epsYval mu0 phi : ℝ}
    (hmu0 : mu0 ≠ 0) (hxeff : epsXeff ≠ 0) (hy : epsYval ≠ 0)
    (hnonneg : 0 ≤ Real.cos phi ^ 2 / (mu0 * epsYval) + Real.sin phi ^ 2 / (mu0 * epsXeff))
    (v : ℝ) :
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    let phat := orthWaveDir stdObserver qhat
    let Atilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, epsXeff, epsYval]
    dispAlpha Atilde * v ^ 2 - dispBeta Atilde 0 0 phat * v -
        dispGamma Atilde 0 0 (mu0⁻¹) qhat phat = 0 ↔
      v = Real.sqrt (Real.cos phi ^ 2 / (mu0 * epsYval) +
          Real.sin phi ^ 2 / (mu0 * epsXeff)) ∨
        v = -Real.sqrt (Real.cos phi ^ 2 / (mu0 * epsYval) +
          Real.sin phi ^ 2 / (mu0 * epsXeff)) := by
  have hsp := (anisDielectric_phaseSpeed epsXeff epsYval mu0 phi).2.2.2 hmu0 hxeff hy v
  dsimp only at hsp ⊢
  rw [hsp]
  conv_lhs => rw [← Real.sq_sqrt hnonneg]
  exact @sq_eq_sq_iff_eq_or_eq_neg ℝ _ _ v _

/-- Figure 2 witness ($\varepsilon_y = \varepsilon_0$, $\varepsilon_x = \varepsilon_0 \|E\|$,
$\|E\| = 1$): $v_\varphi^2 = (\mu_0 \varepsilon_0)^{-1}(\cos^2\phi + \frac{1}{2}\sin^2\phi)$,
decreasing from its maximum $(\mu_0 \varepsilon_0)^{-1}$ along the $x$-axis ($\phi = 0$) to its
minimum $(2 \mu_0 \varepsilon_0)^{-1}$ along the $y$-axis ($\phi = \pi/2$). -/
theorem anisDielectric_fig2_witness {eps0 mu0 : ℝ} (heps0 : 0 < eps0) (hmu0 : 0 < mu0) :
    let epsX : ℝ → ℝ := fun u ↦ eps0 * u
    let epsY : ℝ → ℝ := fun _ ↦ eps0
    let epsXeff := epsX 1 + eps0 * 1
    let epsYval := epsY 1
    (effectivePermittivity (fun E' _ ↦ anisDielectricPermittivity epsX epsY E')
        0 ![0, 1, 0] 0 = Matrix.diagonal ![0, 2 * eps0, eps0]) ∧
      (∀ phi v : ℝ,
        (dispAlpha (Matrix.diagonal ![0, epsXeff, epsYval]) * v ^ 2 -
          dispGamma (Matrix.diagonal ![0, epsXeff, epsYval]) 0 0 (mu0⁻¹)
            ![0, Real.cos phi, Real.sin phi]
            (orthWaveDir stdObserver ![0, Real.cos phi, Real.sin phi]) = 0 ↔
          v ^ 2 = (1 / (mu0 * eps0)) * (Real.cos phi ^ 2 + (1 / 2) * Real.sin phi ^ 2))) ∧
      (∀ phi : ℝ,
        (2 * mu0 * eps0)⁻¹ ≤
          Real.cos phi ^ 2 / (mu0 * epsYval) + Real.sin phi ^ 2 / (mu0 * epsXeff) ∧
          Real.cos phi ^ 2 / (mu0 * epsYval) + Real.sin phi ^ 2 / (mu0 * epsXeff) ≤
            (mu0 * eps0)⁻¹) ∧
      (Real.cos 0 ^ 2 / (mu0 * epsYval) + Real.sin 0 ^ 2 / (mu0 * epsXeff) = (mu0 * eps0)⁻¹ ∧
        Real.cos (Real.pi / 2) ^ 2 / (mu0 * epsYval) +
          Real.sin (Real.pi / 2) ^ 2 / (mu0 * epsXeff) = (2 * mu0 * eps0)⁻¹) := by
  intro epsX epsY epsXeff epsYval
  have hx : HasDerivAt epsX eps0 1 := by
    simpa [epsX] using (hasDerivAt_id (1 : ℝ)).const_mul eps0
  have hxt := anisDielectric_xAxis_tetrad (epsY := epsY) one_pos hx 0
  have heff : effectivePermittivity (fun E' _ ↦ anisDielectricPermittivity epsX epsY E')
      0 ![0, 1, 0] 0 = Matrix.diagonal ![0, 2 * eps0, eps0] := by
    have h2 : epsX 1 + eps0 = 2 * eps0 := by simp [epsX]; ring
    simpa [epsY, h2] using hxt.2.1
  have hxeff_eq : epsXeff = 2 * eps0 := by simp [epsXeff, epsX]; ring
  have hy_eq : epsYval = eps0 := rfl
  refine ⟨heff, ?_, ?_, ?_⟩
  · intro phi v
    have hsp := anisDielectric_phaseSpeed epsXeff epsYval mu0 phi
    have hiff := hsp.2.2.2 hmu0.ne' (by rw [hxeff_eq]; positivity)
      (by rw [hy_eq]; exact heps0.ne') v
    rw [hsp.2.1, zero_mul, sub_zero] at hiff
    rw [hiff, hxeff_eq, hy_eq]
    have halg : Real.cos phi ^ 2 / (mu0 * eps0) + Real.sin phi ^ 2 / (mu0 * (2 * eps0)) =
        1 / (mu0 * eps0) * (Real.cos phi ^ 2 + 1 / 2 * Real.sin phi ^ 2) := by
      field_simp [hmu0.ne', heps0.ne']
    rw [halg]
  · intro phi
    have hid : Real.cos phi ^ 2 / (mu0 * epsYval) + Real.sin phi ^ 2 / (mu0 * epsXeff) =
        (Real.cos phi ^ 2 + (1 / 2) * Real.sin phi ^ 2) / (mu0 * eps0) := by
      rw [hxeff_eq, hy_eq]
      field_simp [hmu0.ne', heps0.ne']
    have hcs := Real.cos_sq_add_sin_sq phi
    have hcos0 : 0 ≤ Real.cos phi ^ 2 := sq_nonneg _
    have hsin0 : 0 ≤ Real.sin phi ^ 2 := sq_nonneg _
    have hden : 0 < mu0 * eps0 := mul_pos hmu0 heps0
    rw [hid]
    constructor
    · rw [show (2 * mu0 * eps0)⁻¹ = (1 / 2 : ℝ) / (mu0 * eps0) by
        field_simp [hden.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    · rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
  · simp [hxeff_eq, hy_eq]
    ring

/-- Normalized second-order Pockels Taylor polynomial
$P_{\mathrm{Pockels}}(t) = 1 - \frac{1}{2} t + \frac{3}{8} t^2$ (`chi_pockel.eps`). -/
noncomputable def pockelPoly (t : ℝ) : ℝ := 1 - (1 / 2 : ℝ) * t + (3 / 8 : ℝ) * t ^ 2

theorem pockelPoly_def (t : ℝ) :
    pockelPoly t = 1 - (1 / 2 : ℝ) * t + (3 / 8 : ℝ) * t ^ 2 := by
  unfold pockelPoly; rfl

@[simp]
theorem pockelPoly_apply (t : ℝ) :
    pockelPoly t = 1 - (1 / 2 : ℝ) * t + (3 / 8 : ℝ) * t ^ 2 := by
  unfold pockelPoly; rfl

/-- Normalized second-order Kerr Taylor polynomial
$P_{\mathrm{Kerr}}(t) = 1 - \frac{1}{2} t^2$ (`chi_kerr.eps`). -/
noncomputable def kerrPoly (t : ℝ) : ℝ := 1 - (1 / 2 : ℝ) * t ^ 2

theorem kerrPoly_def (t : ℝ) :
    kerrPoly t = 1 - (1 / 2 : ℝ) * t ^ 2 := by
  unfold kerrPoly; rfl

@[simp]
theorem kerrPoly_apply (t : ℝ) :
    kerrPoly t = 1 - (1 / 2 : ℝ) * t ^ 2 := by
  unfold kerrPoly; rfl

/-- Derivative $(u \varepsilon_x(u))'$ of the power-law permittivity expansion
$\varepsilon_x(u) = \varepsilon_0(1 + \chi_x^{(1)} + \chi_x^{(2)} u + \chi_x^{(3)} u^2)$. -/
theorem anisDielectric_powerLaw_deriv (eps0 chiX1 chiX2 chiX3 u : ℝ) :
    let epsX : ℝ → ℝ := fun u' ↦ eps0 * (1 + chiX1 + chiX2 * u' + chiX3 * u' ^ 2)
    HasDerivAt (fun u' ↦ u' * epsX u')
      (eps0 * (1 + chiX1 + 2 * chiX2 * u + 3 * chiX3 * u ^ 2)) u := by
  intro epsX
  have hid : HasDerivAt (fun u' : ℝ ↦ u') 1 u := hasDerivAt_id u
  have h1 : HasDerivAt (fun u' : ℝ ↦ 1 + chiX1 + chiX2 * u' + chiX3 * u' ^ 2)
      (chiX2 + 2 * chiX3 * u) u := by
    have ha := (hasDerivAt_const u (1 + chiX1)).fun_add (hid.const_mul chiX2)
    have hb := (hasDerivAt_pow 2 u).const_mul chiX3
    exact (ha.fun_add hb).congr_deriv (by simp; ring)
  exact (hid.fun_mul (h1.const_mul eps0)).congr_deriv (by simp; ring)

/-- Pockels and Kerr behavior for power-law permittivities (Eqs. 336–337, Fig. 3):
1. Second-order truncated Pockels profile `pockelPoly t`: attains its global minimum $5/6$ at
   $t = 2/3$, strictly decreases on $[0, 2/3]$, strictly increases on $[2/3, \infty)$ (quadratic
   growth for large $t$), and `pockelPoly (-s)` strictly increases for $s \ge 0$ ($\chi^{(2)} < 0$).
2. Second-order truncated Kerr profile `kerrPoly`: strictly decreases for $t > 0$ ($\chi^{(3)} > 0$)
   while $1 + \frac{1}{2} t^2$ strictly increases for $t > 0$ ($\chi^{(3)} < 0$).
3. Exact (untruncated) Pockels/Kerr monotonicity of $(1 + \chi_1 + \chi_2 u)^{-1}$ and
   $(1 + \chi_1 + \chi_3 u^2)^{-1}$. -/
theorem anisDielectric_powerLaw :
    (∀ t : ℝ, 5 / 6 ≤ pockelPoly t ∧ pockelPoly (2 / 3) = 5 / 6) ∧
      (∀ t₁ t₂ : ℝ, t₁ < t₂ → t₂ ≤ 2 / 3 → pockelPoly t₂ < pockelPoly t₁) ∧
      (∀ t₁ t₂ : ℝ, 2 / 3 ≤ t₁ → t₁ < t₂ → pockelPoly t₁ < pockelPoly t₂) ∧
      (∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ → pockelPoly (-s₁) < pockelPoly (-s₂)) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → kerrPoly t₂ < kerrPoly t₁) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → 1 + (1 / 2 : ℝ) * t₁ ^ 2 < 1 + (1 / 2 : ℝ) * t₂ ^ 2) ∧
      (∀ chi1 chi2 u₁ u₂ : ℝ, u₁ < u₂ →
        0 < 1 + chi1 + chi2 * u₁ → 0 < 1 + chi1 + chi2 * u₂ →
        (0 < chi2 → (1 + chi1 + chi2 * u₂)⁻¹ < (1 + chi1 + chi2 * u₁)⁻¹) ∧
        (chi2 < 0 → (1 + chi1 + chi2 * u₁)⁻¹ < (1 + chi1 + chi2 * u₂)⁻¹)) ∧
      (∀ chi1 chi3 u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ < u₂ →
        0 < 1 + chi1 + chi3 * u₁ ^ 2 → 0 < 1 + chi1 + chi3 * u₂ ^ 2 →
        (0 < chi3 → (1 + chi1 + chi3 * u₂ ^ 2)⁻¹ < (1 + chi1 + chi3 * u₁ ^ 2)⁻¹) ∧
        (chi3 < 0 → (1 + chi1 + chi3 * u₁ ^ 2)⁻¹ < (1 + chi1 + chi3 * u₂ ^ 2)⁻¹)) := by
  have hcomp : ∀ t : ℝ, pockelPoly t = (3 / 8 : ℝ) * (t - 2 / 3) ^ 2 + 5 / 6 := fun t ↦ by
    simp only [pockelPoly_apply]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hcomp]
    refine ⟨?_, by norm_num⟩
    have hsq : 0 ≤ (t - 2 / 3) ^ 2 := sq_nonneg _
    linarith
  · intro t₁ t₂ h12 h2
    rw [hcomp, hcomp]
    have hd : (t₂ - 2 / 3) ^ 2 < (t₁ - 2 / 3) ^ 2 := by nlinarith
    linarith
  · intro t₁ t₂ h1 h12
    rw [hcomp, hcomp]
    have hd : (t₁ - 2 / 3) ^ 2 < (t₂ - 2 / 3) ^ 2 := by nlinarith
    linarith
  · intro s₁ s₂ hs₁ hs
    simp only [pockelPoly_apply]
    nlinarith
  · intro t₁ t₂ ht₁ ht
    simp only [kerrPoly_apply]
    nlinarith
  · intro t₁ t₂ ht₁ ht
    nlinarith
  · intro chi1 chi2 u₁ u₂ hu hp1 hp2
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · exact inv_strictAnti₀ hp1 (by nlinarith)
    · exact inv_strictAnti₀ hp2 (by nlinarith)
  · intro chi1 chi3 u₁ u₂ hu₁ hu hp1 hp2
    have hsq : u₁ ^ 2 < u₂ ^ 2 := by nlinarith
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · exact inv_strictAnti₀ hp1 (by nlinarith)
    · exact inv_strictAnti₀ hp2 (by nlinarith)

/-- Wave-polarization vector for an anisotropic non-magnetic dielectric with $E^a$ along the
$x$-axis: $e^a = (0, \sin\phi / (\|E\|\varepsilon_x)', -\cos\phi / \varepsilon_y)$ (Eq. 356). -/
noncomputable def anisPolarizationVec (epsXeff epsYval phi : ℝ) : Fin 3 → ℝ :=
  ![0, Real.sin phi / epsXeff, -(Real.cos phi / epsYval)]

theorem anisPolarizationVec_def (epsXeff epsYval phi : ℝ) :
    anisPolarizationVec epsXeff epsYval phi =
      ![0, Real.sin phi / epsXeff, -(Real.cos phi / epsYval)] := by
  unfold anisPolarizationVec; rfl

@[simp]
theorem anisPolarizationVec_apply (epsXeff epsYval phi : ℝ) (a : Fin 3) :
    anisPolarizationVec epsXeff epsYval phi a =
      (![0, Real.sin phi / epsXeff, -(Real.cos phi / epsYval)] : Fin 3 → ℝ) a := by
  unfold anisPolarizationVec; rfl

/-- Extraordinary polarization mode verification (`polar_coef_relat`, Eq. 356):
`e := anisPolarizationVec epsXeff epsYval phi` is a nonzero spatial vector, expands explicitly in
$\{\hat{q}^a, \hat{p}^a\}$, satisfies Gauss's law (`polar_coef_relat`), and lies in the kernel of
the generalized Fresnel matrix $Z^a{}_b$ whenever $v_\varphi$ solves `eq_v_ph_anis`. -/
theorem anisDielectric_polarization_mode {epsXeff epsYval mu0 : ℝ}
    (hxeff : epsXeff ≠ 0) (hy : epsYval ≠ 0) (phi : ℝ) :
    let qhat : Fin 3 → ℝ := ![0, Real.cos phi, Real.sin phi]
    let phat := orthWaveDir stdObserver qhat
    let Atilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, epsXeff, epsYval]
    let e := anisPolarizationVec epsXeff epsYval phi
    let a1 := Real.cos phi * Real.sin phi * (epsXeff⁻¹ - epsYval⁻¹)
    let a2 := Real.sin phi ^ 2 / epsXeff + Real.cos phi ^ 2 / epsYval
    IsSpatialVec stdObserver e ∧
      e ≠ 0 ∧
      e = polarizationVec a1 a2 qhat phat ∧
      (∀ v : ℝ, (∑ a : Fin 3, ∑ b : Fin 3,
        (v * Atilde a b + magnetoElectricMixed 0 0 phat a b) *
          lowerIndex qhat a * e b) = 0) ∧
      (∀ v : ℝ, mu0 ≠ 0 →
        v ^ 2 = Real.cos phi ^ 2 / (mu0 * epsYval) + Real.sin phi ^ 2 / (mu0 * epsXeff) →
        fresnelMatrix Atilde 0 0 (mu0⁻¹) phat v *ᵥ e = 0) := by
  intro qhat phat Atilde e a1 a2
  have hphat : phat = ![0, Real.sin phi, -Real.cos phi] := orthWaveDir_restFrame phi
  have hcs := Real.cos_sq_add_sin_sq phi
  have he_sp : IsSpatialVec stdObserver e := by
    simp [isSpatialVec_iff, e]
  have he_ne : e ≠ 0 := by
    intro h0
    have h1 : Real.sin phi / epsXeff = 0 := by
      simpa [e] using congrFun h0 1
    have h2 : -(Real.cos phi / epsYval) = 0 := by
      simpa [e] using congrFun h0 2
    have hs0 : Real.sin phi = 0 := (div_eq_zero_iff.mp h1).resolve_right hxeff
    have hc0 : Real.cos phi = 0 := (div_eq_zero_iff.mp (neg_eq_zero.mp h2)).resolve_right hy
    nlinarith [sq_nonneg (Real.sin phi), sq_nonneg (Real.cos phi)]
  have he_exp : e = polarizationVec a1 a2 qhat phat := by
    ext a
    fin_cases a <;>
      simp [e, anisPolarizationVec_apply, polarizationVec_apply, qhat, hphat, a1, a2]
    · field_simp [hxeff, hy]
      rw [show Real.cos phi ^ 2 = 1 - Real.sin phi ^ 2 by linarith [hcs]]
      ring
    · field_simp [hxeff, hy]
      rw [show Real.sin phi ^ 2 = 1 - Real.cos phi ^ 2 by linarith [hcs]]
      ring
  refine ⟨he_sp, he_ne, he_exp, ?_, ?_⟩
  · intro v
    suffices v * epsXeff * Real.cos phi * (Real.sin phi / epsXeff) +
        -(v * epsYval * Real.sin phi * (Real.cos phi / epsYval)) = 0 by
      simpa [Fin.sum_univ_three, Atilde, qhat, e]
    field_simp [hxeff, hy]
    ring
  · intro v hmu0 hv2
    ext a
    simp only [Matrix.mulVec, dotProduct, hphat, Nat.succ_eq_add_one, Nat.reduceAdd,
      fresnelMatrix_apply, Pi.zero_apply, lowerIndex_apply, zero_mul, mul_zero, sub_self,
      add_zero, anisPolarizationVec_apply, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, sub_zero, Matrix.cons_val_one, one_mul, zero_add, Matrix.cons_val,
      mul_neg, sub_neg_eq_add, Atilde, e]
    fin_cases a
    · simp
    · suffices (v ^ 2 * epsXeff - mu0⁻¹ * (Real.sin phi * Real.sin phi)) *
          (Real.sin phi / epsXeff) +
          -(mu0⁻¹ * (Real.sin phi * Real.cos phi) * (Real.cos phi / epsYval)) = 0 by
        simpa
      rw [hv2]
      field_simp [hmu0, hxeff, hy]
      ring
    · suffices -(mu0⁻¹ * (-Real.cos phi * Real.sin phi)) * (Real.sin phi / epsXeff) +
          -((v ^ 2 * epsYval + mu0⁻¹ * (-Real.cos phi * Real.cos phi)) *
            (Real.cos phi / epsYval)) = 0 by
        simpa
      rw [hv2]
      field_simp [hmu0, hxeff, hy]
      ring

end Papers.arxiv_2211_00477
