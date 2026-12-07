module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, Linjie Song, "Comment on the
   Uniqueness of the Ground State Solutions of a Fractional NLS with a Harmonic Potential",
   arXiv:2209.05389v1, https://arxiv.org/abs/2209.05389v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05389.MassAsymptotics
public import PaperLib.Analysis.FractionalSobolev.HarmonicTrappingPillars

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Ground-State Branch, Uniqueness, $C^1$ Regularity, and Orbital Stability

This module formalizes Section 1 ($\lambda_{1,s} = \inf \sigma((-\Delta)^s + |x|^2) > 0$, ground
state uniqueness up to global sign, $C^1$ branch regularity, and Vakhitov–Kolokolov /
Grillakis–Shatah–Strauss stability criteria) of Hajaiej and Song (`arXiv:2209.05389v1`):
1. Variational characterization and strict positivity of
   $\lambda_{1,s} = \inf \sigma((-\Delta)^s + |x|^2) > 0$ on
   $W = \{u \in H^s(\mathbb{R}^N) : \int_{\mathbb{R}^N} |x|^2 u^2 \, dx < +\infty\}$.
2. Complex weighted fractional Sobolev Hilbert space $W_{\mathbb{C}}$, forward weak energy
   solutions (`IsFracNLSSolutionOn`) of the focusing fractional NLS
   $i \partial_t \psi = (-\Delta)^s \psi + |x|^2 \psi - |\psi|^{q-2}\psi$, global standing-wave
   solutions (`standingWave_isFracNLSSolutionOn`), exclusion of discontinuous jump maps
   (`not_isFracNLSSolutionOn_jump_to_zero`), energy-space local Cauchy well-posedness
   (`HasFracNLSLocalWellPosed`, proved unconditionally at $s = 1$ via
   `hasFracNLSLocalWellPosed_one`), and orbital stability / instability (`IsOrbitallyStable`,
   `IsOrbitallyUnstable`).
3. Construction of the canonical positive ground-state branch `groundStateBranch` for
   $\lambda < \lambda_{1,s}$ ($0 < s \le 1$, $2 < q < 2_s^*$), unconditional spectral bifurcation
   $\|u_\lambda\|_W \to 0$ as $\lambda \to \lambda_{1,s}^-$, unconditional local ($s = 1$) and
   explicit fractional-continuation ($0 < s \le 1$) uniqueness of positive ground states
   (`existsUnique_positiveGroundState_one`, `existsUnique_positiveGroundState`), full ground-state
   sign classification $w = u_\lambda \vee w = -u_\lambda$, strict Fréchet differentiability of
   $\lambda \mapsto u_\lambda$ in $W$, and the Vakhitov–Kolokolov / Grillakis–Shatah–Strauss slope
   criteria.

## Main declarations

* `rayleighQuotientSet`, `firstEigenvalue`, `firstEigenvalue_eq_harmonic`, `firstEigenvalue_pos`.
* `ComplexWeightedHs`, `toComplexWeightedHs`, `IsFracNLSSolutionOn`, `HasFracNLSLocalWellPosed`,
  `hasFracNLSLocalWellPosed_one`, `IsOrbitallyStable`, `IsOrbitallyUnstable`,
  `standingWave_isFracNLSSolutionOn`, `not_isFracNLSSolutionOn_jump_to_zero`.
* `HasMorseIndexOne`, `IsNondegenerate`, `IsMorseOneNondegenerate`, `isMorseOneNondegenerate_one`,
  `HasMorseOneLpBounded`, `hasMorseOneLpBounded_one`, `groundStateBranch`,
  `isPositiveGroundState_groundStateBranch`, `existsUnique_positiveGroundState_one`,
  `existsUnique_positiveGroundState`, `eq_or_eq_neg_groundStateBranch_of_isGroundState_one`,
  `eq_or_eq_neg_groundStateBranch_of_isGroundState`, `hasStrictFDerivAt_groundStateBranch_one`,
  `hasStrictFDerivAt_groundStateBranch`, `tendsto_groundStateBranch_norm_nhdsLT`,
  `isOrbitallyStable_groundStateBranch_of_deriv_mass_neg_one`,
  `isOrbitallyUnstable_groundStateBranch_of_deriv_mass_pos_one`,
  `isOrbitallyStable_groundStateBranch_of_deriv_mass_neg`,
  `isOrbitallyUnstable_groundStateBranch_of_deriv_mass_pos`.

See `README.md` (`## Formalization Notes`) for citation and
preprint-dependency notes on Section 1 and Section 2 (`main.tex:45, 63, 100, 128, 135`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TemperedDistribution TopologicalSpace Topology
open scoped ComplexInnerProductSpace ENNReal InnerProductSpace Real SchwartzMap Topology

namespace Papers.arxiv_2209_05389

/-! ### First Eigenvalue $\lambda_{1,s} = \inf \sigma((-\Delta)^s + |x|^2)$ -/

section SpectrumBottom

variable {N : ℕ}

/-- Rayleigh quotient set for the fractional harmonic oscillator `(-Δ)^s + |x|^2` on `W \ {0}`. -/
def rayleighQuotientSet (N : ℕ) (s : ℝ) : Set ℝ :=
  { r : ℝ | ∃ u : WeightedHs N s, u ≠ 0 ∧
    r = (u.kineticEnergy + u.potentialEnergy) / u.mass }

theorem rayleighQuotientSet_def (N : ℕ) (s : ℝ) :
    rayleighQuotientSet N s =
      { r : ℝ | ∃ u : WeightedHs N s, u ≠ 0 ∧
        r = (u.kineticEnergy + u.potentialEnergy) / u.mass } := by
  rfl

/-- First eigenvalue `λ_{1,s} = inf σ((-Δ)^s + |x|^2)` characterized variationally as the
infimum of the Rayleigh quotient `(∫ |(-Δ)^{s/2} u|^2 + ∫ |x|^2 u^2) / ∫ u^2` over `u ∈ W \ {0}`. -/
noncomputable def firstEigenvalue (N : ℕ) (s : ℝ) : ℝ :=
  sInf (rayleighQuotientSet N s)

theorem firstEigenvalue_def (N : ℕ) (s : ℝ) :
    firstEigenvalue N s = sInf (rayleighQuotientSet N s) := by
  rfl

theorem rayleighQuotientSet_nonempty (N : ℕ) (s : ℝ) :
    (rayleighQuotientSet N s).Nonempty :=
  ⟨((WeightedHs.gaussian N s).kineticEnergy + (WeightedHs.gaussian N s).potentialEnergy) /
      (WeightedHs.gaussian N s).mass,
    WeightedHs.gaussian N s, WeightedHs.gaussian_ne_zero N s, rfl⟩

theorem rayleighQuotientSet_bddBelow (N : ℕ) (s : ℝ) :
    BddBelow (rayleighQuotientSet N s) := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, _, rfl⟩
  exact div_nonneg (add_nonneg u.kineticEnergy_nonneg u.potentialEnergy_nonneg) u.mass_nonneg

/-- Non-negativity of the bottom of the spectrum `λ_{1,s} ≥ 0`. -/
theorem firstEigenvalue_nonneg (N : ℕ) (s : ℝ) : 0 ≤ firstEigenvalue N s :=
  Real.sInf_nonneg fun _ ⟨u, _, hr⟩ ↦
    hr ▸ div_nonneg (add_nonneg u.kineticEnergy_nonneg u.potentialEnergy_nonneg) u.mass_nonneg

/-- Variational upper bound `λ_{1,s} ≤ (∫ |(-Δ)^{s/2} u|^2 + ∫ |x|^2 u^2) / ∫ u^2` for any
non-zero `u ∈ W`. -/
theorem firstEigenvalue_le_rayleigh {s : ℝ} {u : WeightedHs N s} (hu : u ≠ 0) :
    firstEigenvalue N s ≤ (u.kineticEnergy + u.potentialEnergy) / u.mass :=
  csInf_le (rayleighQuotientSet_bddBelow N s) ⟨u, hu, rfl⟩

/-- Poincaré-type spectral inequality `λ_{1,s} ∫ u^2 dx ≤ ∫ |(-Δ)^{s/2} u|^2 dx + ∫ |x|^2 u^2 dx`
for all `u ∈ W`. -/
theorem firstEigenvalue_mul_mass_le {s : ℝ} (u : WeightedHs N s) :
    firstEigenvalue N s * u.mass ≤ u.kineticEnergy + u.potentialEnergy := by
  by_cases hu : u = 0
  · subst hu
    have h0 : (0 : WeightedHs N s).mass = 0 := by
      rw [(0 : WeightedHs N s).mass_eq_norm_sq, WeightedHs.val_zero, norm_zero, sq, mul_zero]
    rw [h0, mul_zero]
    exact add_nonneg (0 : WeightedHs N s).kineticEnergy_nonneg
      (0 : WeightedHs N s).potentialEnergy_nonneg
  · exact (le_div_iff₀ (mass_pos_of_ne_zero hu)).mp (firstEigenvalue_le_rayleigh hu)

/-- Identification of `firstEigenvalue N s` with
`PaperLib.RealFracSobolev.harmonicFirstEigenvalue (EuclideanSpace ℝ (Fin N)) hs` for `0 < s`. -/
theorem firstEigenvalue_eq_harmonic {s : ℝ} (hs : 0 < s) :
    firstEigenvalue N s =
      PaperLib.RealFracSobolev.harmonicFirstEigenvalue (EuclideanSpace ℝ (Fin N)) hs := by
  rw [firstEigenvalue_def, rayleighQuotientSet_def,
    PaperLib.RealFracSobolev.harmonicFirstEigenvalue_def]
  congr 1
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.toHarmonic hs,
      fun h0 ↦ hu (by rw [← WeightedHs.ofHarmonic_toHarmonic hs u, h0, WeightedHs.ofHarmonic_zero]),
      ?_⟩
    rw [PaperLib.RealFracSobolev.harmonicSchrodingerEnergy_def,
      WeightedHs.harmonicKineticEnergy_toHarmonic, WeightedHs.harmonicPotentialEnergy_toHarmonic,
      WeightedHs.harmonicMass_toHarmonic]
  · rintro ⟨w, hw, rfl⟩
    let u : WeightedHs N s := WeightedHs.ofHarmonic w
    have huw : u.toHarmonic hs = w := WeightedHs.toHarmonic_ofHarmonic w
    refine ⟨u, fun h0 ↦ hw (by rw [← huw, h0, WeightedHs.toHarmonic_zero]), ?_⟩
    rw [← huw, PaperLib.RealFracSobolev.harmonicSchrodingerEnergy_def,
      WeightedHs.harmonicKineticEnergy_toHarmonic, WeightedHs.harmonicPotentialEnergy_toHarmonic,
      WeightedHs.harmonicMass_toHarmonic]

/-- Strict positivity of the principal eigenvalue `λ_{1,s} > 0` for `N ≥ 1` and `0 < s`. -/
theorem firstEigenvalue_pos (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    0 < firstEigenvalue N s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [firstEigenvalue_eq_harmonic hs]
  exact PaperLib.RealFracSobolev.harmonicFirstEigenvalue_pos hs

end SpectrumBottom

/-! ### Complex Energy Space $W_{\mathbb{C}}$, Fractional NLS Flow, and Orbital Stability -/

section OrbitalStability

variable {N : ℕ}

/-- Complex weighted fractional Sobolev Hilbert space
`W_ℂ = {ψ = u + i v ∈ H^s(ℝ^N; ℂ) : ∫_{ℝ^N} ‖x‖² ‖ψ(x)‖² dx < +∞}`
for time-dependent solutions of the focusing fractional NLS with harmonic potential. -/
@[ext]
structure ComplexWeightedHs (N : ℕ) (s : ℝ) where
  /-- Real part in `WeightedHs N s`. -/
  re : WeightedHs N s
  /-- Imaginary part in `WeightedHs N s`. -/
  im : WeightedHs N s

namespace ComplexWeightedHs

variable {s : ℝ}

instance : Zero (ComplexWeightedHs N s) := ⟨⟨0, 0⟩⟩
instance : Add (ComplexWeightedHs N s) := ⟨fun ψ φ ↦ ⟨ψ.re + φ.re, ψ.im + φ.im⟩⟩
instance : Neg (ComplexWeightedHs N s) := ⟨fun ψ ↦ ⟨-ψ.re, -ψ.im⟩⟩
instance : Sub (ComplexWeightedHs N s) := ⟨fun ψ φ ↦ ⟨ψ.re - φ.re, ψ.im - φ.im⟩⟩
instance : SMul ℝ (ComplexWeightedHs N s) := ⟨fun c ψ ↦ ⟨c • ψ.re, c • ψ.im⟩⟩

@[simp] theorem re_zero : (0 : ComplexWeightedHs N s).re = 0 := rfl
@[simp] theorem im_zero : (0 : ComplexWeightedHs N s).im = 0 := rfl
@[simp] theorem re_add (ψ φ : ComplexWeightedHs N s) : (ψ + φ).re = ψ.re + φ.re := rfl
@[simp] theorem im_add (ψ φ : ComplexWeightedHs N s) : (ψ + φ).im = ψ.im + φ.im := rfl
@[simp] theorem re_neg (ψ : ComplexWeightedHs N s) : (-ψ).re = -ψ.re := rfl
@[simp] theorem im_neg (ψ : ComplexWeightedHs N s) : (-ψ).im = -ψ.im := rfl
@[simp] theorem re_sub (ψ φ : ComplexWeightedHs N s) : (ψ - φ).re = ψ.re - φ.re := rfl
@[simp] theorem im_sub (ψ φ : ComplexWeightedHs N s) : (ψ - φ).im = ψ.im - φ.im := rfl
@[simp] theorem re_smul (c : ℝ) (ψ : ComplexWeightedHs N s) : (c • ψ).re = c • ψ.re := rfl
@[simp] theorem im_smul (c : ℝ) (ψ : ComplexWeightedHs N s) : (c • ψ).im = c • ψ.im := rfl

instance : AddCommGroup (ComplexWeightedHs N s) where
  add_assoc a b c := by ext1 <;> simp [add_assoc]
  zero_add a := by ext1 <;> simp
  add_zero a := by ext1 <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext1 <;> simp
  add_comm a b := by ext1 <;> simp [add_comm]
  sub_eq_add_neg a b := by ext1 <;> simp [sub_eq_add_neg]

instance : Module ℝ (ComplexWeightedHs N s) where
  one_smul a := by ext1 <;> simp
  mul_smul c d a := by ext1 <;> simp [mul_smul]
  smul_zero c := by ext1 <;> simp
  smul_add c a b := by ext1 <;> simp [smul_add]
  add_smul c d a := by ext1 <;> simp [add_smul]
  zero_smul a := by ext1 <;> simp

/-- Real inner product space core on `ComplexWeightedHs N s`. -/
abbrev innerCore [Fact (0 ≤ s)] :
    InnerProductSpace.Core ℝ (ComplexWeightedHs N s) where
  inner ψ φ := ⟪ψ.re, φ.re⟫_ℝ + ⟪ψ.im, φ.im⟫_ℝ
  conj_inner_symm ψ φ := by simp [real_inner_comm]
  re_inner_nonneg ψ := add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  definite ψ h0 := by
    change ⟪ψ.re, ψ.re⟫_ℝ + ⟪ψ.im, ψ.im⟫_ℝ = 0 at h0
    have h1 : 0 ≤ ⟪ψ.re, ψ.re⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪ψ.im, ψ.im⟫_ℝ := real_inner_self_nonneg
    ext1
    · exact inner_self_eq_zero.mp (le_antisymm (by linarith) h1)
    · exact inner_self_eq_zero.mp (le_antisymm (by linarith) h2)
  add_left _ _ _ := by simp [inner_add_left]; ring
  smul_left _ _ _ := by simp [inner_smul_left]; ring

instance instNormedAddCommGroup [Fact (0 ≤ s)] :
    NormedAddCommGroup (ComplexWeightedHs N s) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace [Fact (0 ≤ s)] :
    InnerProductSpace ℝ (ComplexWeightedHs N s) :=
  InnerProductSpace.ofCore innerCore.toCore

theorem inner_def [Fact (0 ≤ s)] (ψ φ : ComplexWeightedHs N s) :
    ⟪ψ, φ⟫_ℝ = ⟪ψ.re, φ.re⟫_ℝ + ⟪ψ.im, φ.im⟫_ℝ := rfl

theorem norm_sq_eq [Fact (0 ≤ s)] (ψ : ComplexWeightedHs N s) :
    ‖ψ‖ ^ 2 = ‖ψ.re‖ ^ 2 + ‖ψ.im‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Underlying complex-valued `L²(ℝ^N; ℂ)` representative `ψ.re + i ψ.im`. -/
noncomputable def val (ψ : ComplexWeightedHs N s) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  toComplexL2 ψ.re.val + Complex.I • toComplexL2 ψ.im.val

theorem coeFn_val_ae (ψ : ComplexWeightedHs N s) :
    (ψ.val : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
      fun x ↦ (ψ.re.val x : ℂ) + Complex.I * (ψ.im.val x : ℂ) := by
  unfold val
  filter_upwards [Lp.coeFn_add (toComplexL2 ψ.re.val) (Complex.I • toComplexL2 ψ.im.val),
    coeFn_toComplexL2_ae ψ.re.val,
    Lp.coeFn_smul Complex.I (toComplexL2 ψ.im.val),
    coeFn_toComplexL2_ae ψ.im.val] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul]

/-- Complex fractional Sobolev membership `ψ.val ∈ H^s(ℝ^N; ℂ)`. -/
theorem mem_sobolev (ψ : ComplexWeightedHs N s) :
    MemSobolev s 2 ((ψ.val : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) := by
  rw [val, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul]
  exact ((memHs_iff s ψ.re.val).mp ψ.re.mem_sobolev).add
    (((memHs_iff s ψ.im.val).mp ψ.im.mem_sobolev).smul Complex.I)

/-- Harmonic-potential second moment integrability `∫ ‖x‖² ‖ψ(x)‖² dx < +∞`. -/
theorem integrable_weight_sq (ψ : ComplexWeightedHs N s) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 * ‖ψ.val x‖ ^ 2) volume := by
  refine (ψ.re.integrable_weight_sq.add ψ.im.integrable_weight_sq).congr ?_
  filter_upwards [coeFn_val_ae ψ] with x hx
  rw [Pi.add_apply, hx, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  ring

/-- Complex fractional kinetic energy `K(ψ.re) + K(ψ.im)`. -/
noncomputable def kineticEnergy (ψ : ComplexWeightedHs N s) : ℝ :=
  ψ.re.kineticEnergy + ψ.im.kineticEnergy

/-- Complex harmonic potential energy `P(ψ.re) + P(ψ.im)`. -/
noncomputable def potentialEnergy (ψ : ComplexWeightedHs N s) : ℝ :=
  ψ.re.potentialEnergy + ψ.im.potentialEnergy

/-- Complex `L²` mass `M(ψ.re) + M(ψ.im) = ∫ ‖ψ(x)‖² dx`. -/
noncomputable def mass (ψ : ComplexWeightedHs N s) : ℝ :=
  ψ.re.mass + ψ.im.mass

theorem mass_eq_integral (ψ : ComplexWeightedHs N s) :
    ψ.mass = ∫ x : EuclideanSpace ℝ (Fin N), ‖ψ.val x‖ ^ 2 := by
  rw [mass, WeightedHs.mass_def, WeightedHs.mass_def,
    ← integral_add (Lp.memLp ψ.re.val).integrable_sq (Lp.memLp ψ.im.val).integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_val_ae ψ] with x hx
  rw [hx, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  ring

/-- Fractional NLS Hamiltonian energy `E(ψ) = (1/2)(K(ψ) + P(ψ)) - (1/q) ∫ ‖ψ(x)‖^q dx`. -/
noncomputable def hamiltonianEnergy (q : ℝ) (ψ : ComplexWeightedHs N s) : ℝ :=
  (1 / 2) * (ψ.kineticEnergy + ψ.potentialEnergy) -
    (1 / q) * ∫ x : EuclideanSpace ℝ (Fin N), ‖ψ.val x‖ ^ q

/-- Real symmetric Schrödinger bilinear form on `WeightedHs N s`. -/
noncomputable def schrodingerBilin (u v : WeightedHs N s) : ℝ :=
  fracDirichletForm s u.val v.val +
    ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x * v.val x)

/-- Sesquilinear Schrödinger form `⟨(-Δ)^{s/2} Φ, (-Δ)^{s/2} Ψ⟩ + ∫ ‖x‖² conj(Φ) Ψ`. -/
noncomputable def schrodingerSesqForm (Φ Ψ : ComplexWeightedHs N s) : ℂ :=
  ((schrodingerBilin Φ.re Ψ.re + schrodingerBilin Φ.im Ψ.im : ℝ) : ℂ) +
    Complex.I * ((schrodingerBilin Φ.re Ψ.im - schrodingerBilin Φ.im Ψ.re : ℝ) : ℂ)

/-- `U(1)` phase rotation `e^{iθ} ψ` on `ComplexWeightedHs N s`. -/
noncomputable def phaseRotate (θ : ℝ) (ψ : ComplexWeightedHs N s) : ComplexWeightedHs N s where
  re := Real.cos θ • ψ.re - Real.sin θ • ψ.im
  im := Real.sin θ • ψ.re + Real.cos θ • ψ.im

/-- Canonical map into
`PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs` (`0 < s`). -/
noncomputable def toHarmonic {s : ℝ} (hs : 0 < s) (ψ : ComplexWeightedHs N s) :
    PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs :=
  ⟨ψ.re.toHarmonic hs, ψ.im.toHarmonic hs⟩

/-- Inverse map from
`PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs`. -/
noncomputable def ofHarmonic {s : ℝ} {hs : 0 < s}
    (w : PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs) :
    ComplexWeightedHs N s :=
  ⟨WeightedHs.ofHarmonic w.re, WeightedHs.ofHarmonic w.im⟩

@[simp]
theorem ofHarmonic_toHarmonic {s : ℝ} (hs : 0 < s) (ψ : ComplexWeightedHs N s) :
    ofHarmonic (ψ.toHarmonic hs) = ψ := by
  ext1 <;> simp [ofHarmonic, toHarmonic]

@[simp]
theorem toHarmonic_ofHarmonic {s : ℝ} {hs : 0 < s}
    (w : PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs) :
    (ofHarmonic w).toHarmonic hs = w := by
  ext1 <;> simp [ofHarmonic, toHarmonic]

@[simp]
theorem val_ofHarmonic {s : ℝ} {hs : 0 < s}
    (w : PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs) :
    (ofHarmonic w).val = w.toLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_val_ae (ofHarmonic w),
    PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.coeFn_toLp_ae w] with x h1 h2
  rw [h1, h2]
  dsimp only [ofHarmonic]
  rw [WeightedHs.val_ofHarmonic, WeightedHs.val_ofHarmonic]

@[simp]
theorem toLp_toHarmonic {s : ℝ} (hs : 0 < s) (ψ : ComplexWeightedHs N s) :
    (ψ.toHarmonic hs).toLp = ψ.val := by
  refine Lp.ext ?_
  filter_upwards
    [PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.coeFn_toLp_ae (ψ.toHarmonic hs),
      coeFn_val_ae ψ] with x h1 h2
  rw [h1, h2]
  dsimp only [toHarmonic]
  rw [WeightedHs.toLp_toHarmonic, WeightedHs.toLp_toHarmonic]

@[simp]
theorem mass_toHarmonic {s : ℝ} (hs : 0 < s) (ψ : ComplexWeightedHs N s) :
    (ψ.toHarmonic hs).mass = ψ.mass := by
  rw [PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.mass_def, mass]
  simp [toHarmonic]

@[simp]
theorem potentialEnergy_toHarmonic {s : ℝ} (hs : 0 < s) (ψ : ComplexWeightedHs N s) :
    (ψ.toHarmonic hs).potentialEnergy = ψ.potentialEnergy := by
  rw [PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.potentialEnergy_def, potentialEnergy]
  simp [toHarmonic]

@[simp]
theorem kineticEnergy_toHarmonic {s : ℝ} (hs : 0 < s) (ψ : ComplexWeightedHs N s) :
    (ψ.toHarmonic hs).kineticEnergy = ψ.kineticEnergy := by
  rw [PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.kineticEnergy_def, kineticEnergy]
  simp [toHarmonic]

@[simp]
theorem hamiltonianEnergy_toHarmonic {s : ℝ} (hs : 0 < s) (q : ℝ) (ψ : ComplexWeightedHs N s) :
    (ψ.toHarmonic hs).hamiltonianEnergy q = ψ.hamiltonianEnergy q := by
  rw [PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.hamiltonianEnergy_def, hamiltonianEnergy,
    kineticEnergy_toHarmonic, potentialEnergy_toHarmonic, toLp_toHarmonic]

@[simp]
theorem schrodingerSesqForm_toHarmonic {s : ℝ} (hs : 0 < s) (Φ Ψ : ComplexWeightedHs N s) :
    PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.schrodingerSesqForm
        (Φ.toHarmonic hs) (Ψ.toHarmonic hs) =
      schrodingerSesqForm Φ Ψ := by
  rw [PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.schrodingerSesqForm_def,
    schrodingerSesqForm]
  dsimp only [toHarmonic, schrodingerBilin]
  simp only [WeightedHs.harmonicSchrodingerForm_toHarmonic]

@[simp]
theorem toHarmonic_phaseRotate {s : ℝ} (hs : 0 < s) (θ : ℝ) (ψ : ComplexWeightedHs N s) :
    (phaseRotate θ ψ).toHarmonic hs =
      PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.phaseRotate θ (ψ.toHarmonic hs) := by
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  ext1
  · exact (WeightedHs.equivHarmonicFracSobolev hs).map_sub
      (Real.cos θ • ψ.re) (Real.sin θ • ψ.im)
  · rfl

/-- Isometric Hilbert equivalence between `ComplexWeightedHs N s` and
`PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs` (`0 < s`). -/
noncomputable def equivComplexHarmonic {s : ℝ} (hs : 0 < s) [Fact (0 ≤ s)] :
    ComplexWeightedHs N s ≃ₗᵢ[ℝ]
      PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs where
  toFun := toHarmonic hs
  invFun := ofHarmonic
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    have hsq : ‖toHarmonic hs ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.norm_sq_eq, norm_sq_eq]
      change ‖WeightedHs.equivHarmonicFracSobolev hs ψ.re‖ ^ 2 +
        ‖WeightedHs.equivHarmonicFracSobolev hs ψ.im‖ ^ 2 = _
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg ψ))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))

@[simp]
theorem equivComplexHarmonic_apply {s : ℝ} (hs : 0 < s) [Fact (0 ≤ s)]
    (ψ : ComplexWeightedHs N s) :
    equivComplexHarmonic hs ψ = ψ.toHarmonic hs := by
  rfl

@[simp]
theorem equivComplexHarmonic_symm_apply {s : ℝ} (hs : 0 < s) [Fact (0 ≤ s)]
    (w : PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs) :
    (equivComplexHarmonic hs).symm w = ofHarmonic w := by
  rfl

end ComplexWeightedHs

/-- Canonical embedding of a real profile `u ∈ W` into the complex energy space `W_ℂ`. -/
@[expose]
noncomputable def toComplexWeightedHs {s : ℝ} (u : WeightedHs N s) : ComplexWeightedHs N s :=
  ⟨u, 0⟩

@[simp]
theorem toHarmonic_toComplexWeightedHs {s : ℝ} (hs : 0 < s) (u : WeightedHs N s) :
    (toComplexWeightedHs u).toHarmonic hs =
      PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.ofReal (u.toHarmonic hs) := by
  ext1
  · rfl
  · exact WeightedHs.toHarmonic_zero hs

/-- Forward-time weak energy solution of the focusing fractional NLS with harmonic potential
`i ∂_t ψ = (-Δ)^s ψ + |x|^2 ψ - |ψ|^{q-2} ψ` on `[0, T)` (`0 < T ≤ ∞`, `0 < s`). -/
def IsFracNLSSolutionOn {s : ℝ} (hs : 0 < s) (q : ℝ) (T : ℝ≥0∞)
    (ψ : ℝ → ComplexWeightedHs N s) : Prop :=
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  0 < T ∧
    ContinuousOn (fun t ↦ (ψ t).val) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
    ContinuousOn (fun t ↦ toWeakSpace ℝ (ComplexWeightedHs N s) (ψ t))
      {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
    (∀ Φ : ComplexWeightedHs N s,
      ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
        HasDerivWithinAt (fun τ ↦ ⟪Φ.val, (ψ τ).val⟫_ℂ)
          (-Complex.I * (ComplexWeightedHs.schrodingerSesqForm Φ (ψ t) -
            ∫ x : EuclideanSpace ℝ (Fin N),
              (‖(ψ t).val x‖ ^ (q - 2) : ℝ) * ⟪Φ.val x, (ψ t).val x⟫_ℂ))
          {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T} t) ∧
    (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, (ψ t).mass = (ψ 0).mass) ∧
    (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
      (ψ t).hamiltonianEnergy q ≤ (ψ 0).hamiltonianEnergy q)

/-- Equivalence between `IsFracNLSSolutionOn` on `ComplexWeightedHs N s` and
`PaperLib.RealFracSobolev.IsHarmonicFracNLSSolutionOn` (`0 < s`). -/
theorem isFracNLSSolutionOn_iff_harmonic {s : ℝ} (hs : 0 < s) (q : ℝ) (T : ℝ≥0∞)
    (ψ : ℝ → ComplexWeightedHs N s) :
    IsFracNLSSolutionOn hs q T ψ ↔
      PaperLib.RealFracSobolev.IsHarmonicFracNLSSolutionOn hs q T
        (fun t ↦ (ψ t).toHarmonic hs) := by
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  let E := EuclideanSpace ℝ (Fin N)
  let I := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}
  let e := (ComplexWeightedHs.equivComplexHarmonic (N := N) hs).toContinuousLinearEquiv
  have hweak_iff : ContinuousOn (fun t ↦ toWeakSpace ℝ (ComplexWeightedHs N s) (ψ t)) I ↔
      ContinuousOn
        (fun t ↦ toWeakSpace ℝ
          (PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev E hs) ((ψ t).toHarmonic hs)) I := by
    constructor
    · intro hc t ht
      rw [ContinuousWithinAt, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      have ht0 := hc t ht
      rw [ContinuousWithinAt, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at ht0
      exact ht0 (f.comp e.toContinuousLinearMap)
    · intro hc t ht
      rw [ContinuousWithinAt, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      have ht0 := hc t ht
      rw [ContinuousWithinAt, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at ht0
      exact ht0 (f.comp e.symm.toContinuousLinearMap)
  rw [IsFracNLSSolutionOn, PaperLib.RealFracSobolev.IsHarmonicFracNLSSolutionOn_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr hweak_iff ?_
  refine and_congr ?_ (by simp)
  constructor
  · intro hd Φ t ht
    have h1 := hd (ComplexWeightedHs.ofHarmonic Φ) t ht
    rw [← ComplexWeightedHs.schrodingerSesqForm_toHarmonic hs (ComplexWeightedHs.ofHarmonic Φ)
        (ψ t),
      ComplexWeightedHs.toHarmonic_ofHarmonic, ComplexWeightedHs.val_ofHarmonic] at h1
    simpa only [ComplexWeightedHs.toLp_toHarmonic] using h1
  · intro hd Φ t ht
    have h1 := hd (Φ.toHarmonic hs) t ht
    simpa only [ComplexWeightedHs.toLp_toHarmonic,
      ComplexWeightedHs.schrodingerSesqForm_toHarmonic] using h1

/-- **Standing-wave global solution theorem**: every stationary weak solution `u ∈ W` of (2.1)
generates a global (`T = ⊤`) forward fractional NLS solution `t ↦ e^{-i λ t} u`. -/
theorem standingWave_isFracNLSSolutionOn (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hq : IsSobolevSubcritical N s q) {u : WeightedHs N s} (hu : IsWeakSolution q lam u) :
    IsFracNLSSolutionOn hs q ⊤
      (fun t ↦ ComplexWeightedHs.phaseRotate (-lam * t) (toComplexWeightedHs u)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [isFracNLSSolutionOn_iff_harmonic]
  simp only [ComplexWeightedHs.toHarmonic_phaseRotate, toHarmonic_toComplexWeightedHs]
  exact PaperLib.RealFracSobolev.standingWave_isHarmonicFracNLSSolutionOn
    ((isSobolevSubcritical_iff_harmonic hN).mp hq)
    ((isWeakSolution_iff_harmonic hN hs hq u).mp hu)

/-- **Exclusion of discontinuous jump trajectories**: a discontinuous step jump from `ψ₀ ≠ 0` at
`t = 0` to `0` for `t > 0` cannot satisfy `IsFracNLSSolutionOn`. -/
theorem not_isFracNLSSolutionOn_jump_to_zero {s q : ℝ} (hs : 0 < s) {T : ℝ≥0∞}
    {ψ₀ : ComplexWeightedHs N s} (hψ₀ : ψ₀ ≠ 0) :
    ¬ IsFracNLSSolutionOn hs q T (fun t ↦ if t = 0 then ψ₀ else 0) := by
  rw [isFracNLSSolutionOn_iff_harmonic]
  have hne : ψ₀.toHarmonic hs ≠ 0 := fun h0 ↦ hψ₀ (by
    rw [← ComplexWeightedHs.ofHarmonic_toHarmonic hs ψ₀, h0]; rfl)
  intro hsol
  refine PaperLib.RealFracSobolev.not_isHarmonicFracNLSSolutionOn_jump_to_zero hs (q := q)
    (T := T) hne ?_
  have hfun : (fun t : ℝ ↦ ((if t = 0 then ψ₀ else 0).toHarmonic hs)) =
      fun t : ℝ ↦ if t = 0 then ψ₀.toHarmonic hs else 0 := by
    ext1 t; split_ifs <;> rfl
  rwa [← hfun]

/-- Energy-space local Cauchy well-posedness with Hamiltonian energy conservation and maximal
lifespan blow-up alternative for the focusing fractional NLS with harmonic potential on
`ComplexWeightedHs N s`. -/
def HasFracNLSLocalWellPosed (N : ℕ) {s : ℝ} (hs : 0 < s) (q : ℝ) : Prop :=
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  ∀ ψ₀ : ComplexWeightedHs N s,
    ∃ (T : ℝ≥0∞) (ψ : ℝ → ComplexWeightedHs N s),
      ψ 0 = ψ₀ ∧
      IsFracNLSSolutionOn hs q T ψ ∧
      ContinuousOn ψ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
      (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
        (ψ t).hamiltonianEnergy q = (ψ 0).hamiltonianEnergy q) ∧
      (T < ⊤ → ¬ ∃ M : ℝ, ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, ‖ψ t‖ ≤ M)

theorem hasFracNLSLocalWellPosed_iff_harmonic {s : ℝ} (hs : 0 < s) (q : ℝ) :
    HasFracNLSLocalWellPosed N hs q ↔
      PaperLib.RealFracSobolev.HasHarmonicFracNLSLocalWellPosed
        (E := EuclideanSpace ℝ (Fin N)) hs q := by
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  let e := ComplexWeightedHs.equivComplexHarmonic (N := N) hs
  rw [HasFracNLSLocalWellPosed, PaperLib.RealFracSobolev.HasHarmonicFracNLSLocalWellPosed_def]
  constructor
  · intro hlwp w₀
    obtain ⟨T, ψ, hψ0, hsol, hcont, henergy, hblow⟩ := hlwp (ComplexWeightedHs.ofHarmonic w₀)
    refine ⟨T, fun t ↦ (ψ t).toHarmonic hs, ?_, (isFracNLSSolutionOn_iff_harmonic hs q T ψ).mp hsol,
      e.continuous.comp_continuousOn hcont, fun t ht ↦ ?_, fun hT ⟨M, hM⟩ ↦ hblow hT ⟨M, ?_⟩⟩
    · dsimp only; rw [hψ0, ComplexWeightedHs.toHarmonic_ofHarmonic]
    · simp only [ComplexWeightedHs.hamiltonianEnergy_toHarmonic, henergy t ht]
    · intro t ht
      have hnorm : ‖e (ψ t)‖ = ‖ψ t‖ := e.norm_map (ψ t)
      exact hnorm.symm.trans_le (hM t ht)
  · intro hlwp ψ₀
    obtain ⟨T, φ, hφ0, hsol, hcont, henergy, hblow⟩ := hlwp (ψ₀.toHarmonic hs)
    let ψ : ℝ → ComplexWeightedHs N s := fun t ↦ ComplexWeightedHs.ofHarmonic (φ t)
    refine ⟨T, ψ, ?_, (isFracNLSSolutionOn_iff_harmonic hs q T ψ).mpr ?_,
      e.symm.continuous.comp_continuousOn hcont, fun t ht ↦ ?_, fun hT ⟨M, hM⟩ ↦ hblow hT ⟨M, ?_⟩⟩
    · dsimp only [ψ]; rw [hφ0, ComplexWeightedHs.ofHarmonic_toHarmonic]
    · simpa only [ψ, ComplexWeightedHs.toHarmonic_ofHarmonic] using hsol
    · rw [← ComplexWeightedHs.hamiltonianEnergy_toHarmonic hs,
        ← ComplexWeightedHs.hamiltonianEnergy_toHarmonic hs]
      simpa only [ψ, ComplexWeightedHs.toHarmonic_ofHarmonic] using henergy t ht
    · intro t ht
      have hnorm : ‖e.symm (φ t)‖ = ‖φ t‖ := e.symm.norm_map (φ t)
      exact hnorm.symm.trans_le (hM t ht)

/-- At the local Schrödinger order `s = 1` (`N ≥ 1`, `2 < q < 2_1^*`), energy-space local Cauchy
well-posedness `HasFracNLSLocalWellPosed` holds unconditionally. -/
theorem hasFracNLSLocalWellPosed_one (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s) (hs₁ : s = 1)
    (hq : IsSobolevSubcritical N s q) :
    HasFracNLSLocalWellPosed N hs q := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [hasFracNLSLocalWellPosed_iff_harmonic]
  exact PaperLib.RealFracSobolev.cazenaveOh_harmonicNLS_localWellPosed_one hs₁
    ((isSobolevSubcritical_iff_harmonic hN).mp hq)

/-- **Orbital stability** of a standing wave `e^{-i λ t} u` (`u ∈ W`) under forward weak energy
solutions of `i ∂_t ψ = (-Δ)^s ψ + |x|^2 ψ - |ψ|^{q-2} ψ`: for every `ε > 0`, there exists `δ > 0`
such that every forward solution `(T, ψ)` starting within `W_ℂ`-norm `δ` of `u` remains within `ε`
of the phase orbit `{e^{iθ} u : θ ∈ ℝ}` for all `t ∈ [0, T)`. -/
def IsOrbitallyStable {s : ℝ} (hs : 0 < s) (q : ℝ) (u : WeightedHs N s) : Prop :=
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (T : ℝ≥0∞) (ψ : ℝ → ComplexWeightedHs N s),
      IsFracNLSSolutionOn hs q T ψ →
      ‖ψ 0 - toComplexWeightedHs u‖ < δ →
      ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, ∃ θ : ℝ,
        ‖ψ t - ComplexWeightedHs.phaseRotate θ (toComplexWeightedHs u)‖ < ε

/-- **Orbital instability** of a standing wave `e^{-i λ t} u` (`u ∈ W`): negation of
`IsOrbitallyStable`. -/
def IsOrbitallyUnstable {s : ℝ} (hs : 0 < s) (q : ℝ) (u : WeightedHs N s) : Prop :=
  ¬ IsOrbitallyStable hs q u

/-- Equivalence between `IsOrbitallyStable` on `WeightedHs N s` and
`PaperLib.RealFracSobolev.IsHarmonicOrbitallyStable` (`0 < s`). -/
theorem isOrbitallyStable_iff_harmonic {s : ℝ} (hs : 0 < s) (q : ℝ) (u : WeightedHs N s) :
    IsOrbitallyStable hs q u ↔
      PaperLib.RealFracSobolev.IsHarmonicOrbitallyStable hs q (u.toHarmonic hs) := by
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  let e := ComplexWeightedHs.equivComplexHarmonic (N := N) hs
  rw [IsOrbitallyStable, PaperLib.RealFracSobolev.IsHarmonicOrbitallyStable_def]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hstab⟩ := h ε hε
    refine ⟨δ, hδ, fun T φ hφ h0 t ht ↦ ?_⟩
    let ψ : ℝ → ComplexWeightedHs N s := fun τ ↦ ComplexWeightedHs.ofHarmonic (φ τ)
    have hψ_sol : IsFracNLSSolutionOn hs q T ψ :=
      (isFracNLSSolutionOn_iff_harmonic hs q T ψ).mpr hφ
    have hψ0 : ‖ψ 0 - toComplexWeightedHs u‖ < δ := by
      rw [← e.norm_map, map_sub]
      simpa only [ψ, e, ComplexWeightedHs.equivComplexHarmonic_apply,
        ComplexWeightedHs.toHarmonic_ofHarmonic, toHarmonic_toComplexWeightedHs] using h0
    obtain ⟨θ, hθ⟩ := hstab T ψ hψ_sol hψ0 t ht
    refine ⟨θ, ?_⟩
    rw [← e.norm_map, map_sub] at hθ
    simpa only [ψ, e, ComplexWeightedHs.equivComplexHarmonic_apply,
      ComplexWeightedHs.toHarmonic_ofHarmonic, ComplexWeightedHs.toHarmonic_phaseRotate,
      toHarmonic_toComplexWeightedHs] using hθ
  · intro h ε hε
    obtain ⟨δ, hδ, hstab⟩ := h ε hε
    refine ⟨δ, hδ, fun T ψ hψ h0 t ht ↦ ?_⟩
    have hφ_sol := (isFracNLSSolutionOn_iff_harmonic hs q T ψ).mp hψ
    have hφ0 : ‖(ψ 0).toHarmonic hs -
        PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev.ofReal (u.toHarmonic hs)‖ < δ := by
      have hnorm := (e.norm_map (ψ 0 - toComplexWeightedHs u)).trans_lt h0
      rw [map_sub] at hnorm
      simpa only [e, ComplexWeightedHs.equivComplexHarmonic_apply,
        toHarmonic_toComplexWeightedHs] using hnorm
    obtain ⟨θ, hθ⟩ := hstab T (fun τ ↦ (ψ τ).toHarmonic hs) hφ_sol hφ0 t ht
    refine ⟨θ, ?_⟩
    rw [← e.norm_map, map_sub]
    simpa only [e, ComplexWeightedHs.equivComplexHarmonic_apply,
      ComplexWeightedHs.toHarmonic_phaseRotate, toHarmonic_toComplexWeightedHs] using hθ

theorem isOrbitallyUnstable_iff_harmonic {s : ℝ} (hs : 0 < s) (q : ℝ) (u : WeightedHs N s) :
    IsOrbitallyUnstable hs q u ↔
      PaperLib.RealFracSobolev.IsHarmonicOrbitallyUnstable hs q (u.toHarmonic hs) := by
  rw [IsOrbitallyUnstable, PaperLib.RealFracSobolev.IsHarmonicOrbitallyUnstable_def,
    isOrbitallyStable_iff_harmonic]

end OrbitalStability

/-! ### Constructive Ground-State Branch, Uniqueness, $C^1$ Regularity, and Vakhitov–Kolokolov -/

section GroundStateBranchAndStability

variable {N : ℕ}

/-- Canonical positive ground-state branch `λ ↦ u_λ ∈ WeightedHs N s` of (2.1) (equal to `0`
outside `1 ≤ N ∧ 0 < s ≤ 1 ∧ 2 < q < 2_s^* ∧ λ < λ_{1,s}`). -/
noncomputable def groundStateBranch (N : ℕ) (s q lam : ℝ) : WeightedHs N s := by
  classical
  exact if h : 1 ≤ N ∧ 0 < s then
    have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le h.1
    WeightedHs.ofHarmonic
      (PaperLib.RealFracSobolev.harmonicGroundStateBranch
        (E := EuclideanSpace ℝ (Fin N)) h.2 q lam)
  else 0

theorem groundStateBranch_eq_ofHarmonic [Nontrivial (EuclideanSpace ℝ (Fin N))] (hN : 1 ≤ N)
    {s : ℝ} (hs : 0 < s) (q lam : ℝ) :
    groundStateBranch N s q lam =
      WeightedHs.ofHarmonic
        (PaperLib.RealFracSobolev.harmonicGroundStateBranch
          (E := EuclideanSpace ℝ (Fin N)) hs q lam) := by
  have hcond : 1 ≤ N ∧ 0 < s := ⟨hN, hs⟩
  unfold groundStateBranch
  simp only [hcond]
  rfl

@[simp]
theorem toHarmonic_groundStateBranch [Nontrivial (EuclideanSpace ℝ (Fin N))] (hN : 1 ≤ N)
    {s : ℝ} (hs : 0 < s) (q lam : ℝ) :
    (groundStateBranch N s q lam).toHarmonic hs =
      PaperLib.RealFracSobolev.harmonicGroundStateBranch
        (E := EuclideanSpace ℝ (Fin N)) hs q lam := by
  rw [groundStateBranch_eq_ofHarmonic hN hs q lam, WeightedHs.toHarmonic_ofHarmonic]

/-- **Positive ground-state branch property**: for `N ≥ 1`, `0 < s ≤ 1`, `2 < q < 2_s^*`, and
`λ < firstEigenvalue N s`, `groundStateBranch N s q lam` is a positive ground state of (2.1). -/
theorem isPositiveGroundState_groundStateBranch (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hs₁ : s ≤ 1) (hq : IsSobolevSubcritical N s q) (hlam : lam < firstEigenvalue N s) :
    IsPositiveGroundState q lam (groundStateBranch N s q lam) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [isPositiveGroundState_iff_harmonic hN hs hq, toHarmonic_groundStateBranch hN hs]
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  exact PaperLib.RealFracSobolev.isPositiveHarmonicGroundState_branch hs₁
    ((isSobolevSubcritical_iff_harmonic hN).mp hq) hlam

/-- Linearized bilinear form `L_{+,λ}(u)(v, φ)` on `WeightedHs N s`. -/
noncomputable def linearizedBilin {s : ℝ} (q lam : ℝ) (u v φ : WeightedHs N s) : ℝ :=
  ComplexWeightedHs.schrodingerBilin v φ -
    lam * (∫ x : EuclideanSpace ℝ (Fin N), v.val x * φ.val x) -
    (q - 1) * ∫ x : EuclideanSpace ℝ (Fin N), |u.val x| ^ (q - 2) * v.val x * φ.val x

/-- Diagonal linearized quadratic form `L_{+,λ}(u)(v, v)` on `WeightedHs N s`. -/
noncomputable def linearizedQuadForm {s : ℝ} (q lam : ℝ) (u v : WeightedHs N s) : ℝ :=
  v.kineticEnergy + v.potentialEnergy - lam * v.mass -
    (q - 1) * ∫ x : EuclideanSpace ℝ (Fin N), |u.val x| ^ (q - 2) * (v.val x) ^ 2

/-- Variational Morse-index-`1` property on `WeightedHs N s`. -/
def HasMorseIndexOne {s : ℝ} (hs : 0 < s) (q lam : ℝ) (u : WeightedHs N s) : Prop :=
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  linearizedQuadForm q lam u u < 0 ∧
    ∃ ℓ : StrongDual ℝ (WeightedHs N s), ℓ ≠ 0 ∧
      ∀ v : WeightedHs N s, ℓ v = 0 → 0 ≤ linearizedQuadForm q lam u v

/-- Spectral nondegeneracy (`ker L_{+,λ}(u) = {0}`) on `WeightedHs N s`. -/
def IsNondegenerate {s : ℝ} (q lam : ℝ) (u : WeightedHs N s) : Prop :=
  ∀ v : WeightedHs N s, (∀ φ : WeightedHs N s, linearizedBilin q lam u v φ = 0) → v = 0

/-- Morse-index-`1` nondegeneracy property at fractional order `s` on `WeightedHs N s`. -/
def IsMorseOneNondegenerate (N : ℕ) (s : ℝ) : Prop :=
  ∀ {q lam : ℝ} (hs : 0 < s),
    IsSobolevSubcritical N s q → lam < firstEigenvalue N s →
      ∀ u : WeightedHs N s,
        u ≠ 0 → (∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u.val x) →
        IsWeakSolution q lam u → HasMorseIndexOne hs q lam u →
        IsNondegenerate q lam u

/-- Compact-box `L^q` *a priori* boundedness property above fractional order `s₀` on
`WeightedHs N s`. -/
def HasMorseOneLpBounded (N : ℕ) (s₀ q : ℝ) : Prop :=
  ∀ {s_lo s_hi a b : ℝ}, s₀ ≤ s_lo → s_lo ≤ s_hi → s_hi ≤ 1 → a ≤ b →
    (∀ s ∈ Icc s_lo s_hi, 0 < s ∧ b < firstEigenvalue N s) →
    ∃ C : ℝ, ∀ s ∈ Icc s_lo s_hi, ∀ (hs : 0 < s),
      ∀ lam ∈ Icc a b, ∀ u : WeightedHs N s,
        u ≠ 0 → (∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, 0 ≤ u.val x) →
        IsWeakSolution q lam u → HasMorseIndexOne hs q lam u →
        u.powerEnergy q ≤ C

private lemma linearizedBilin_eq_harmonic {s : ℝ} (hs : 0 < s) (q lam : ℝ)
    (u v φ : WeightedHs N s) :
    linearizedBilin q lam u v φ =
      PaperLib.RealFracSobolev.harmonicLinearizedForm q lam
        (u.toHarmonic hs) (v.toHarmonic hs) (φ.toHarmonic hs) := by
  rw [linearizedBilin, PaperLib.RealFracSobolev.harmonicLinearizedForm_def,
    ComplexWeightedHs.schrodingerBilin, WeightedHs.harmonicSchrodingerForm_toHarmonic,
    PaperLib.RealFracSobolev.inner_toLp_eq_integral, WeightedHs.toLp_toHarmonic,
    WeightedHs.toLp_toHarmonic, WeightedHs.toLp_toHarmonic]

private lemma linearizedQuadForm_eq_harmonic {s : ℝ} (hs : 0 < s) (q lam : ℝ)
    (u v : WeightedHs N s) :
    linearizedQuadForm q lam u v =
      PaperLib.RealFracSobolev.harmonicLinearizedQuadForm q lam
        (u.toHarmonic hs) (v.toHarmonic hs) := by
  rw [linearizedQuadForm, PaperLib.RealFracSobolev.harmonicLinearizedQuadForm_def,
    PaperLib.RealFracSobolev.harmonicSchrodingerEnergy_def,
    WeightedHs.harmonicKineticEnergy_toHarmonic, WeightedHs.harmonicPotentialEnergy_toHarmonic,
    WeightedHs.harmonicMass_toHarmonic, WeightedHs.toLp_toHarmonic, WeightedHs.toLp_toHarmonic]

theorem hasMorseIndexOne_iff_harmonic {s : ℝ} (hs : 0 < s) (q lam : ℝ)
    (u : WeightedHs N s) :
    HasMorseIndexOne hs q lam u ↔
      PaperLib.RealFracSobolev.HasHarmonicMorseIndexOne q lam (u.toHarmonic hs) := by
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  let e := (WeightedHs.equivHarmonicFracSobolev (N := N) hs).toContinuousLinearEquiv
  rw [HasMorseIndexOne, linearizedQuadForm_eq_harmonic hs]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ℓ, hℓ_ne, hℓ_nn⟩
    refine ⟨ℓ.comp e.symm.toContinuousLinearMap, fun h0 ↦ hℓ_ne ?_, fun w hw ↦ ?_⟩
    · ext v
      have hv := congrArg (· (e v)) h0
      simpa only [ContinuousLinearMap.comp_apply, zero_apply,
        ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using hv
    · have h0 : ℓ (WeightedHs.ofHarmonic w) = 0 := hw
      have hnn := hℓ_nn (WeightedHs.ofHarmonic w) h0
      rwa [linearizedQuadForm_eq_harmonic hs, WeightedHs.toHarmonic_ofHarmonic] at hnn
  · rintro ⟨ℓ', hℓ'_ne, hℓ'_nn⟩
    refine ⟨ℓ'.comp e.toContinuousLinearMap, fun h0 ↦ hℓ'_ne ?_, fun v hv ↦ ?_⟩
    · ext w
      have hw := congrArg (· (e.symm w)) h0
      simpa only [ContinuousLinearMap.comp_apply, zero_apply,
        ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] using hw
    · rw [linearizedQuadForm_eq_harmonic hs]
      exact hℓ'_nn (v.toHarmonic hs) hv

theorem isNondegenerate_iff_harmonic {s : ℝ} (hs : 0 < s) (q lam : ℝ) (u : WeightedHs N s) :
    IsNondegenerate q lam u ↔
      PaperLib.RealFracSobolev.IsHarmonicNondegenerate q lam (u.toHarmonic hs) := by
  rw [IsNondegenerate]
  constructor
  · intro h w hw
    have hv0 := h (WeightedHs.ofHarmonic w) fun φ ↦ by
      rw [linearizedBilin_eq_harmonic hs, WeightedHs.toHarmonic_ofHarmonic]
      exact hw (φ.toHarmonic hs)
    rw [← WeightedHs.toHarmonic_ofHarmonic (hs := hs) w, hv0, WeightedHs.toHarmonic_zero]
  · intro h v hv
    have hw0 := h (v.toHarmonic hs) fun w ↦ by
      have hφ := hv (WeightedHs.ofHarmonic w)
      rwa [linearizedBilin_eq_harmonic hs, WeightedHs.toHarmonic_ofHarmonic] at hφ
    rw [← WeightedHs.ofHarmonic_toHarmonic hs v, hw0, WeightedHs.ofHarmonic_zero]

theorem isMorseOneNondegenerate_iff_harmonic (hN : 1 ≤ N) (s : ℝ) :
    IsMorseOneNondegenerate N s ↔
      PaperLib.RealFracSobolev.IsHarmonicMorseOneNondegenerate (EuclideanSpace ℝ (Fin N)) s := by
  rw [IsMorseOneNondegenerate, PaperLib.RealFracSobolev.IsHarmonicMorseOneNondegenerate_def]
  constructor
  · intro h q lam hs hq hlam w hw_ne hnn hweak hmorse
    have hq' := (isSobolevSubcritical_iff_harmonic hN).mpr hq
    have hlam' : lam < firstEigenvalue N s := by rwa [firstEigenvalue_eq_harmonic hs]
    let u : WeightedHs N s := WeightedHs.ofHarmonic w
    have hu_ne : u ≠ 0 := fun h0 ↦ hw_ne (by
      dsimp only [u] at h0
      rw [← WeightedHs.toHarmonic_ofHarmonic (hs := hs) w, h0, WeightedHs.toHarmonic_zero])
    have hu_weak := (isWeakSolution_iff_harmonic hN hs hq' u).mpr
      (by simpa only [u, WeightedHs.toHarmonic_ofHarmonic] using hweak)
    have hu_morse := (hasMorseIndexOne_iff_harmonic hs q lam u).mpr
      (by simpa only [u, WeightedHs.toHarmonic_ofHarmonic] using hmorse)
    have hnd := h hs hq' hlam' u hu_ne hnn hu_weak hu_morse
    exact (isNondegenerate_iff_harmonic hs q lam u).mp hnd
  · intro h q lam hs hq hlam u hu_ne hnn hweak hmorse
    have hq' := (isSobolevSubcritical_iff_harmonic hN).mp hq
    rw [firstEigenvalue_eq_harmonic hs] at hlam
    have hw_ne : u.toHarmonic hs ≠ 0 := fun h0 ↦ hu_ne (by
      rw [← WeightedHs.ofHarmonic_toHarmonic hs u, h0, WeightedHs.ofHarmonic_zero])
    have hw_weak := (isWeakSolution_iff_harmonic hN hs hq u).mp hweak
    have hw_morse := (hasMorseIndexOne_iff_harmonic hs q lam u).mp hmorse
    exact (isNondegenerate_iff_harmonic hs q lam u).mpr (h hs hq' hlam _ hw_ne hnn hw_weak hw_morse)

theorem hasMorseOneLpBounded_iff_harmonic [Nontrivial (EuclideanSpace ℝ (Fin N))] (hN : 1 ≤ N)
    {s₀ q : ℝ} (hq₀ : IsSobolevSubcritical N s₀ q)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    HasMorseOneLpBounded N s₀ q ↔
      PaperLib.RealFracSobolev.HasHarmonicMorseOneLpBounded
        (EuclideanSpace ℝ (Fin N)) s₀ q := by
  have hqh₀ := (isSobolevSubcritical_iff_harmonic hN).mp hq₀
  have hq_pos : 0 < q := by linarith [hqh₀.1]
  rw [HasMorseOneLpBounded, PaperLib.RealFracSobolev.HasHarmonicMorseOneLpBounded_def]
  constructor
  · intro h s_lo s_hi a b hlo hord hhi hab hlam
    obtain ⟨C, hC⟩ := h hlo hord hhi hab fun s hs_mem ↦ by
      obtain ⟨hs, hb⟩ := hlam s hs_mem
      exact ⟨hs, by rwa [firstEigenvalue_eq_harmonic hs]⟩
    refine ⟨(max C 0) ^ (1 / q), fun s hs_mem lam hlam_ab w hw ↦ ?_⟩
    obtain ⟨hs, hq_s, u_h, hu_ne, hnn, hweak, hmorse, rfl⟩ := hw
    let u : WeightedHs N s := WeightedHs.ofHarmonic u_h
    have hu_ne' : u ≠ 0 := fun h0 ↦ hu_ne (by
      dsimp only [u] at h0
      rw [← WeightedHs.toHarmonic_ofHarmonic (hs := hs) u_h, h0, WeightedHs.toHarmonic_zero])
    have hq_sub : IsSobolevSubcritical N s q := (isSobolevSubcritical_iff_harmonic hN).mpr hq_s
    have hu_weak := (isWeakSolution_iff_harmonic hN hs hq_sub u).mpr
      (by simpa only [u, WeightedHs.toHarmonic_ofHarmonic] using hweak)
    have hu_morse := (hasMorseIndexOne_iff_harmonic hs q lam u).mpr
      (by simpa only [u, WeightedHs.toHarmonic_ofHarmonic] using hmorse)
    have hpow_le : u.powerEnergy q ≤ max C 0 :=
      (hC s hs_mem hs lam hlam_ab u hu_ne' hnn hu_weak hu_morse).trans (le_max_left _ _)
    have hnorm_q : ‖PaperLib.RealFracSobolev.harmonicToLpQCLM hs hq_s.1.le hq_s.2 u_h‖ ^ q ≤
        max C 0 := by
      have hu_eq : u.toHarmonic hs = u_h := WeightedHs.toHarmonic_ofHarmonic u_h
      rw [PaperLib.RealFracSobolev.norm_harmonicToLpQCLM_rpow_eq_integral]
      rw [powerEnergy_eq_harmonic hs u, hu_eq] at hpow_le
      exact hpow_le
    have hr := Real.rpow_le_rpow (by positivity) hnorm_q (one_div_nonneg.mpr hq_pos.le)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hr
  · intro h s_lo s_hi a b hlo hord hhi hab hlam
    obtain ⟨C₁, hC₁⟩ := h hlo hord hhi hab fun s hs_mem ↦
      let ⟨hs, hb⟩ := hlam s hs_mem
      ⟨hs, by rwa [← firstEigenvalue_eq_harmonic hs]⟩
    refine ⟨(max C₁ 0) ^ q, fun s hs_mem hs lam hlam_ab u hu_ne hnn hweak hmorse ↦ ?_⟩
    have hq_s :=
      TauCeti.RealFracSobolev.IsHarmonicSobolevSubcritical.mono_s (hlo.trans hs_mem.1) hqh₀
    have hq_sub : IsSobolevSubcritical N s q := (isSobolevSubcritical_iff_harmonic hN).mpr hq_s
    have hw_ne : u.toHarmonic hs ≠ 0 := fun h0 ↦ hu_ne (by
      rw [← WeightedHs.ofHarmonic_toHarmonic hs u, h0, WeightedHs.ofHarmonic_zero])
    have hw_weak := (isWeakSolution_iff_harmonic hN hs hq_sub u).mp hweak
    have hw_morse := (hasMorseIndexOne_iff_harmonic hs q lam u).mp hmorse
    let w := PaperLib.RealFracSobolev.harmonicToLpQCLM hs hq_s.1.le hq_s.2 (u.toHarmonic hs)
    have hw_le : ‖w‖ ≤ max C₁ 0 :=
      (hC₁ s hs_mem lam hlam_ab w ⟨hs, hq_s, u.toHarmonic hs, hw_ne, hnn, hw_weak, hw_morse,
        rfl⟩).trans (le_max_left _ _)
    rw [powerEnergy_eq_harmonic hs,
      ← PaperLib.RealFracSobolev.norm_harmonicToLpQCLM_rpow_eq_integral hs hq_s.1.le hq_s.2]
    exact Real.rpow_le_rpow (norm_nonneg w) hw_le hq_pos.le

/-- Unconditional Morse-index-`1` nondegeneracy at the local Schrödinger order `s = 1`. -/
theorem isMorseOneNondegenerate_one (hN : 1 ≤ N) :
    IsMorseOneNondegenerate N 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [isMorseOneNondegenerate_iff_harmonic hN]
  exact PaperLib.RealFracSobolev.isHarmonicMorseOneNondegenerate_one

/-- Unconditional compact-box `L^q` *a priori* boundedness at the local Schrödinger order
`s = 1`. -/
theorem hasMorseOneLpBounded_one (hN : 1 ≤ N) {q : ℝ} (hq : IsSobolevSubcritical N 1 q) :
    HasMorseOneLpBounded N 1 q := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  have hqh := (isSobolevSubcritical_iff_harmonic hN).mp hq
  have : Fact (1 ≤ ENNReal.ofReal q) := TauCeti.RealFracSobolev.fact_one_le_ofReal_q hqh.1
  rw [hasMorseOneLpBounded_iff_harmonic hN hq]
  exact PaperLib.RealFracSobolev.hasHarmonicMorseOneLpBounded_one hqh

theorem groundStateBranch_mass_fun_eq [Nontrivial (EuclideanSpace ℝ (Fin N))] (hN : 1 ≤ N)
    {s : ℝ} (hs : 0 < s) (q : ℝ) :
    (fun μ : ℝ ↦ (groundStateBranch N s q μ).mass) =
      fun μ : ℝ ↦ PaperLib.RealFracSobolev.harmonicMass
        (PaperLib.RealFracSobolev.harmonicGroundStateBranch
          (E := EuclideanSpace ℝ (Fin N)) hs q μ) := by
  ext1 μ
  rw [← WeightedHs.harmonicMass_toHarmonic hs, toHarmonic_groundStateBranch hN hs]

/-- **Unconditional local (`s = 1`) existence and uniqueness of positive ground states**. -/
theorem existsUnique_positiveGroundState_one (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hs₁ : s = 1) (hq : IsSobolevSubcritical N s q) (hlam : lam < firstEigenvalue N s) :
    ∃! u : WeightedHs N s, IsPositiveGroundState q lam u := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  refine ⟨groundStateBranch N s q lam,
    isPositiveGroundState_groundStateBranch hN hs hs₁.le hq hlam, fun v hv ↦ ?_⟩
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  have hvh := (isPositiveGroundState_iff_harmonic hN hs hq v).mp hv
  have heq := PaperLib.RealFracSobolev.eq_harmonicGroundStateBranch_of_nonneg_groundState_one
    hs₁ ((isSobolevSubcritical_iff_harmonic hN).mp hq) hlam hvh.1 (hvh.2.mono fun _ hx ↦ hx.le)
  rw [← WeightedHs.ofHarmonic_toHarmonic hs v, heq, groundStateBranch_eq_ofHarmonic hN hs]

/-- **Unconditional local (`s = 1`) ground-state uniqueness up to global sign** (`v = ± u_λ`). -/
theorem eq_or_eq_neg_groundStateBranch_of_isGroundState_one (hN : 1 ≤ N) {s q lam : ℝ}
    (hs : 0 < s) (hs₁ : s = 1) (hq : IsSobolevSubcritical N s q)
    (hlam : lam < firstEigenvalue N s) {v : WeightedHs N s} (hv : IsGroundState q lam v) :
    v = groundStateBranch N s q lam ∨ v = -groundStateBranch N s q lam := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  have hvh := (isGroundState_iff_harmonic hN hs hq v).mp hv
  rcases
    PaperLib.RealFracSobolev.eq_or_eq_neg_harmonicGroundStateBranch_of_isHarmonicGroundState_one
      hs₁ ((isSobolevSubcritical_iff_harmonic hN).mp hq) hlam hvh with hpos | hneg
  · left
    rw [← WeightedHs.ofHarmonic_toHarmonic hs v, hpos, groundStateBranch_eq_ofHarmonic hN hs]
  · right
    rw [← WeightedHs.ofHarmonic_toHarmonic hs v, hneg, WeightedHs.ofHarmonic_neg,
      groundStateBranch_eq_ofHarmonic hN hs]

theorem mass_eq_groundStateBranch_of_isGroundState_one (hN : 1 ≤ N) {s q lam : ℝ}
    (hs : 0 < s) (hs₁ : s = 1) (hq : IsSobolevSubcritical N s q)
    (hlam : lam < firstEigenvalue N s) {v : WeightedHs N s} (hv : IsGroundState q lam v) :
    v.mass = (groundStateBranch N s q lam).mass := by
  rcases eq_or_eq_neg_groundStateBranch_of_isGroundState_one hN hs hs₁ hq hlam hv with rfl | rfl
  · rfl
  · rw [WeightedHs.mass_eq_norm_sq, WeightedHs.mass_eq_norm_sq, WeightedHs.val_neg, norm_neg]

/-- **Unconditional local (`s = 1`) strict Fréchet differentiability of `λ ↦ u_λ` in `W`**. -/
theorem hasStrictFDerivAt_groundStateBranch_one (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hs₁ : s = 1) [Fact (0 ≤ s)] (hq : IsSobolevSubcritical N s q)
    (hlam : lam < firstEigenvalue N s) :
    ∃ u' : ℝ →L[ℝ] WeightedHs N s,
      HasStrictFDerivAt (groundStateBranch N s q) u' lam := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  obtain ⟨w', hw'⟩ := PaperLib.RealFracSobolev.hasStrictFDerivAt_harmonicGroundStateBranch_one
    (E := EuclideanSpace ℝ (Fin N)) hs₁ ((isSobolevSubcritical_iff_harmonic hN).mp hq) hlam
  let e := (WeightedHs.equivHarmonicFracSobolev (N := N) hs).symm.toContinuousLinearEquiv
  refine ⟨e.toContinuousLinearMap.comp w', ?_⟩
  have hcomp := e.hasStrictFDerivAt.comp lam hw'
  refine hcomp.congr_of_eventuallyEq (.of_forall fun μ ↦ ?_)
  exact (groundStateBranch_eq_ofHarmonic hN hs q μ).symm

theorem differentiableAt_groundStateBranch_mass_one (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hs₁ : s = 1) (hq : IsSobolevSubcritical N s q) (hlam : lam < firstEigenvalue N s) :
    DifferentiableAt ℝ (fun μ : ℝ ↦ (groundStateBranch N s q μ).mass) lam := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  rw [groundStateBranch_mass_fun_eq hN hs q]
  exact PaperLib.RealFracSobolev.differentiableAt_harmonicGroundStateBranch_mass_one
    (E := EuclideanSpace ℝ (Fin N)) hs₁ ((isSobolevSubcritical_iff_harmonic hN).mp hq) hlam

theorem isOrbitallyStable_groundStateBranch_of_deriv_mass_neg_one (hN : 1 ≤ N) {s q lam : ℝ}
    (hs : 0 < s) (hs₁ : s = 1) (hq : IsSobolevSubcritical N s q)
    (hlam : lam < firstEigenvalue N s)
    (hslope : deriv (fun μ : ℝ ↦ (groundStateBranch N s q μ).mass) lam < 0) :
    IsOrbitallyStable hs q (groundStateBranch N s q lam) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [isOrbitallyStable_iff_harmonic, toHarmonic_groundStateBranch hN hs]
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  rw [groundStateBranch_mass_fun_eq hN hs q] at hslope
  exact PaperLib.RealFracSobolev.isHarmonicOrbitallyStable_branch_of_deriv_mass_neg_one
    hs₁ ((isSobolevSubcritical_iff_harmonic hN).mp hq) hlam hslope

theorem isOrbitallyUnstable_groundStateBranch_of_deriv_mass_pos_one (hN : 1 ≤ N) {s q lam : ℝ}
    (hs : 0 < s) (hs₁ : s = 1) (hq : IsSobolevSubcritical N s q)
    (hlam : lam < firstEigenvalue N s)
    (hslope : 0 < deriv (fun μ : ℝ ↦ (groundStateBranch N s q μ).mass) lam) :
    IsOrbitallyUnstable hs q (groundStateBranch N s q lam) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [isOrbitallyUnstable_iff_harmonic, toHarmonic_groundStateBranch hN hs]
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  rw [groundStateBranch_mass_fun_eq hN hs q] at hslope
  exact PaperLib.RealFracSobolev.isHarmonicOrbitallyUnstable_branch_of_deriv_mass_pos_one
    hs₁ ((isSobolevSubcritical_iff_harmonic hN).mp hq) hlam hslope

private lemma lift_hnd (hN : 1 ≤ N)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ) :
    ∀ τ : ℝ, 0 < τ → τ < 1 →
      PaperLib.RealFracSobolev.IsHarmonicMorseOneNondegenerate (EuclideanSpace ℝ (Fin N)) τ :=
  fun τ h0 h1 ↦ (isMorseOneNondegenerate_iff_harmonic hN τ).mp (hnd τ h0 h1)

private lemma lift_hap [Nontrivial (EuclideanSpace ℝ (Fin N))] (hN : 1 ≤ N) {s q : ℝ}
    (hq : IsSobolevSubcritical N s q) [Fact (1 ≤ ENNReal.ofReal q)]
    (hap : HasMorseOneLpBounded N s q) :
    PaperLib.RealFracSobolev.HasHarmonicMorseOneLpBounded (EuclideanSpace ℝ (Fin N)) s q :=
  (hasMorseOneLpBounded_iff_harmonic hN hq).mp hap

/-- **Uniqueness of positive ground states**: every positive ground state `v ∈ W` of (2.1) at
`λ < firstEigenvalue N s` (`0 < s ≤ 1`, `2 < q < 2_s^*`) equals `groundStateBranch N s q lam`
under fractional continuation hypotheses. -/
theorem eq_groundStateBranch_of_isPositiveGroundState (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hs₁ : s ≤ 1) (hq : IsSobolevSubcritical N s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ)
    (hapriori : HasMorseOneLpBounded N s q)
    (hlam : lam < firstEigenvalue N s)
    {v : WeightedHs N s} (hv : IsPositiveGroundState q lam v) :
    v = groundStateBranch N s q lam := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  have hqh := (isSobolevSubcritical_iff_harmonic hN).mp hq
  have : Fact (1 ≤ ENNReal.ofReal q) := TauCeti.RealFracSobolev.fact_one_le_ofReal_q hqh.1
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  have hvh := (isPositiveGroundState_iff_harmonic hN hs hq v).mp hv
  have heq :=
    PaperLib.RealFracSobolev.eq_harmonicGroundStateBranch_of_isPositiveHarmonicGroundState
      hs₁ hqh (lift_hnd hN hnd) (lift_hap hN hq hapriori) hlam hvh
  rw [← WeightedHs.ofHarmonic_toHarmonic hs v, heq, groundStateBranch_eq_ofHarmonic hN hs]

/-- **Existence and uniqueness of positive ground states** (`arXiv:2209.05389v1`, Section 1 & 2):
for `N ≥ 1`, `0 < s ≤ 1`, `2 < q < 2_s^*`, and `λ < firstEigenvalue N s`, (2.1) admits a unique
positive ground state in `WeightedHs N s`. -/
theorem existsUnique_positiveGroundState (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hq : IsSobolevSubcritical N s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ)
    (hapriori : HasMorseOneLpBounded N s q)
    (hlam : lam < firstEigenvalue N s) :
    ∃! u : WeightedHs N s, IsPositiveGroundState q lam u :=
  ⟨groundStateBranch N s q lam, isPositiveGroundState_groundStateBranch hN hs hs₁ hq hlam,
    fun _ hv ↦ eq_groundStateBranch_of_isPositiveGroundState hN hs hs₁ hq hnd hapriori hlam hv⟩

/-- **Full ground-state uniqueness up to global sign** (`arXiv:2209.05389v1`, Section 1, lines
63–65): every ground state `v ∈ W` of (2.1) (`N ≥ 1`, `0 < s ≤ 1`, `2 < q < 2_s^*`,
`λ < firstEigenvalue N s`) satisfies `v = u_λ` or `v = -u_λ`. -/
theorem eq_or_eq_neg_groundStateBranch_of_isGroundState (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hs₁ : s ≤ 1) (hq : IsSobolevSubcritical N s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ)
    (hapriori : HasMorseOneLpBounded N s q)
    (hlam : lam < firstEigenvalue N s)
    {v : WeightedHs N s} (hv : IsGroundState q lam v) :
    v = groundStateBranch N s q lam ∨ v = -groundStateBranch N s q lam := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  have hqh := (isSobolevSubcritical_iff_harmonic hN).mp hq
  have : Fact (1 ≤ ENNReal.ofReal q) := TauCeti.RealFracSobolev.fact_one_le_ofReal_q hqh.1
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  have hvh := (isGroundState_iff_harmonic hN hs hq v).mp hv
  rcases PaperLib.RealFracSobolev.eq_or_eq_neg_harmonicGroundStateBranch_of_isHarmonicGroundState
      hs₁ hqh (lift_hnd hN hnd) (lift_hap hN hq hapriori) hlam hvh with hpos | hneg
  · left
    rw [← WeightedHs.ofHarmonic_toHarmonic hs v, hpos, groundStateBranch_eq_ofHarmonic hN hs]
  · right
    rw [← WeightedHs.ofHarmonic_toHarmonic hs v, hneg, WeightedHs.ofHarmonic_neg,
      groundStateBranch_eq_ofHarmonic hN hs]

/-- Every ground state `v ∈ W` at frequency `λ < firstEigenvalue N s` has the same `L²` mass as
`groundStateBranch N s q lam`. -/
theorem mass_eq_groundStateBranch_of_isGroundState (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hs₁ : s ≤ 1) (hq : IsSobolevSubcritical N s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ)
    (hapriori : HasMorseOneLpBounded N s q)
    (hlam : lam < firstEigenvalue N s)
    {v : WeightedHs N s} (hv : IsGroundState q lam v) :
    v.mass = (groundStateBranch N s q lam).mass := by
  rcases eq_or_eq_neg_groundStateBranch_of_isGroundState hN hs hs₁ hq hnd hapriori hlam hv with
    rfl | rfl
  · rfl
  · rw [WeightedHs.mass_eq_norm_sq, WeightedHs.mass_eq_norm_sq, WeightedHs.val_neg, norm_neg]

/-- **Strict Fréchet differentiability of `λ ↦ groundStateBranch N s q λ` in `W`** on
`(-∞, firstEigenvalue N s)`. -/
theorem hasStrictFDerivAt_groundStateBranch (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hs₁ : s ≤ 1) [Fact (0 ≤ s)] (hq : IsSobolevSubcritical N s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ)
    (hapriori : HasMorseOneLpBounded N s q)
    (hlam : lam < firstEigenvalue N s) :
    ∃ u' : ℝ →L[ℝ] WeightedHs N s,
      HasStrictFDerivAt (groundStateBranch N s q) u' lam := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  have hqh := (isSobolevSubcritical_iff_harmonic hN).mp hq
  have : Fact (1 ≤ ENNReal.ofReal q) := TauCeti.RealFracSobolev.fact_one_le_ofReal_q hqh.1
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  obtain ⟨w', hw'⟩ := PaperLib.RealFracSobolev.hasStrictFDerivAt_harmonicGroundStateBranch
    (E := EuclideanSpace ℝ (Fin N)) hs₁ hqh (lift_hnd hN hnd) (lift_hap hN hq hapriori) hlam
  let e := (WeightedHs.equivHarmonicFracSobolev (N := N) hs).symm.toContinuousLinearEquiv
  refine ⟨e.toContinuousLinearMap.comp w', ?_⟩
  have hcomp := e.hasStrictFDerivAt.comp lam hw'
  refine hcomp.congr_of_eventuallyEq (.of_forall fun μ ↦ ?_)
  exact (groundStateBranch_eq_ofHarmonic hN hs q μ).symm

theorem differentiableAt_groundStateBranch (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    [Fact (0 ≤ s)] (hq : IsSobolevSubcritical N s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ)
    (hapriori : HasMorseOneLpBounded N s q)
    (hlam : lam < firstEigenvalue N s) :
    DifferentiableAt ℝ (groundStateBranch N s q) lam :=
  (hasStrictFDerivAt_groundStateBranch hN hs hs₁ hq hnd hapriori hlam).choose_spec.differentiableAt

/-- **Differentiability of the ground-state mass curve `λ ↦ ∫ (u_λ)² dx`** for every
`λ < firstEigenvalue N s`. -/
theorem differentiableAt_groundStateBranch_mass (hN : 1 ≤ N) {s q lam : ℝ} (hs : 0 < s)
    (hs₁ : s ≤ 1) (hq : IsSobolevSubcritical N s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ)
    (hapriori : HasMorseOneLpBounded N s q)
    (hlam : lam < firstEigenvalue N s) :
    DifferentiableAt ℝ (fun μ : ℝ ↦ (groundStateBranch N s q μ).mass) lam := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  have hqh := (isSobolevSubcritical_iff_harmonic hN).mp hq
  have : Fact (1 ≤ ENNReal.ofReal q) := TauCeti.RealFracSobolev.fact_one_le_ofReal_q hqh.1
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  rw [groundStateBranch_mass_fun_eq hN hs q]
  exact PaperLib.RealFracSobolev.differentiableAt_harmonicGroundStateBranch_mass
    (E := EuclideanSpace ℝ (Fin N)) hs₁ hqh (lift_hnd hN hnd) (lift_hap hN hq hapriori) hlam

/-- **Spectral bifurcation in `W`-norm** (`arXiv:2209.05389v1`, line 135): `‖u_λ‖_W → 0` as
`λ → (firstEigenvalue N s)⁻`. -/
theorem tendsto_groundStateBranch_norm_nhdsLT (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    [Fact (0 ≤ s)] (hq : IsSobolevSubcritical N s q) :
    Tendsto (fun lam : ℝ ↦ ‖groundStateBranch N s q lam‖)
      (nhdsWithin (firstEigenvalue N s) (Iio (firstEigenvalue N s))) (nhds 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [firstEigenvalue_eq_harmonic hs]
  have ht := PaperLib.RealFracSobolev.tendsto_harmonicGroundStateBranch_norm_nhdsLT
    (E := EuclideanSpace ℝ (Fin N)) (hs := hs) hs₁ ((isSobolevSubcritical_iff_harmonic hN).mp hq)
  refine ht.congr fun lam ↦ ?_
  rw [← (WeightedHs.equivHarmonicFracSobolev (N := N) hs).norm_map]
  change ‖PaperLib.RealFracSobolev.harmonicGroundStateBranch hs q lam‖ =
    ‖(groundStateBranch N s q lam).toHarmonic hs‖
  rw [toHarmonic_groundStateBranch hN hs]

/-- **Spectral bifurcation of ground-state mass**: `∫ (u_λ)² dx → 0` as
`λ → (firstEigenvalue N s)⁻`. -/
theorem tendsto_groundStateBranch_mass_nhdsLT (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hq : IsSobolevSubcritical N s q) :
    Tendsto (fun lam : ℝ ↦ (groundStateBranch N s q lam).mass)
      (nhdsWithin (firstEigenvalue N s) (Iio (firstEigenvalue N s))) (nhds 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  rw [firstEigenvalue_eq_harmonic hs]
  have ht := PaperLib.RealFracSobolev.tendsto_harmonicGroundStateBranch_mass_nhdsLT
    (E := EuclideanSpace ℝ (Fin N)) (hs := hs) hs₁ ((isSobolevSubcritical_iff_harmonic hN).mp hq)
  refine ht.congr fun lam ↦ ?_
  rw [← WeightedHs.harmonicMass_toHarmonic hs, toHarmonic_groundStateBranch hN hs]

/-- **Zero-mass asymptotics of `groundStateBranch` as `λ → -∞`** (Lemma 2.2 specialized to the
canonical branch). -/
theorem tendsto_groundStateBranch_mass_atBot (hN : 1 ≤ N) {s q : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hq : IsL2SupercriticalSubcritical N s q) :
    Tendsto (fun lam : ℝ ↦ (groundStateBranch N s q lam).mass) atBot (nhds 0) := by
  refine tendsto_mass_atBot hN hs hq ?_
  filter_upwards [eventually_lt_atBot (firstEigenvalue N s)] with lam hlam
  exact (isPositiveGroundState_groundStateBranch hN hs hs₁ (hq.isSobolevSubcritical hN hs) hlam).1

/-- **Vakhitov–Kolokolov / Grillakis–Shatah–Strauss orbital stability criterion**: if
`(d/dλ) ∫ (u_λ)² dx < 0` at `λ < firstEigenvalue N s`, then `u_λ` is orbitally stable. -/
theorem isOrbitallyStable_groundStateBranch_of_deriv_mass_neg (hN : 1 ≤ N) {s q lam : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hq : IsSobolevSubcritical N s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ)
    (hapriori : HasMorseOneLpBounded N s q)
    (hlam : lam < firstEigenvalue N s)
    (hslope : deriv (fun μ : ℝ ↦ (groundStateBranch N s q μ).mass) lam < 0) :
    IsOrbitallyStable hs q (groundStateBranch N s q lam) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  have hqh := (isSobolevSubcritical_iff_harmonic hN).mp hq
  have : Fact (1 ≤ ENNReal.ofReal q) := TauCeti.RealFracSobolev.fact_one_le_ofReal_q hqh.1
  rw [isOrbitallyStable_iff_harmonic, toHarmonic_groundStateBranch hN hs]
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  rw [groundStateBranch_mass_fun_eq hN hs q] at hslope
  exact PaperLib.RealFracSobolev.isHarmonicOrbitallyStable_branch_of_deriv_mass_neg hs₁ hqh
    (lift_hnd hN hnd) (lift_hap hN hq hapriori) hlam hslope

/-- **Vakhitov–Kolokolov / Grillakis–Shatah–Strauss orbital instability criterion**: under
energy-space local Cauchy well-posedness (`HasFracNLSLocalWellPosed N hs q`), if
`(d/dλ) ∫ (u_λ)² dx > 0` at `λ < firstEigenvalue N s`, then `u_λ` is orbitally unstable. -/
theorem isOrbitallyUnstable_groundStateBranch_of_deriv_mass_pos (hN : 1 ≤ N) {s q lam : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hq : IsSobolevSubcritical N s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsMorseOneNondegenerate N τ)
    (hapriori : HasMorseOneLpBounded N s q)
    (hlwp : HasFracNLSLocalWellPosed N hs q)
    (hlam : lam < firstEigenvalue N s)
    (hslope : 0 < deriv (fun μ : ℝ ↦ (groundStateBranch N s q μ).mass) lam) :
    IsOrbitallyUnstable hs q (groundStateBranch N s q lam) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_one_le hN
  have hqh := (isSobolevSubcritical_iff_harmonic hN).mp hq
  have : Fact (1 ≤ ENNReal.ofReal q) := TauCeti.RealFracSobolev.fact_one_le_ofReal_q hqh.1
  rw [isOrbitallyUnstable_iff_harmonic, toHarmonic_groundStateBranch hN hs]
  rw [firstEigenvalue_eq_harmonic hs] at hlam
  rw [groundStateBranch_mass_fun_eq hN hs q] at hslope
  have hlwp_h := (hasFracNLSLocalWellPosed_iff_harmonic hs q).mp hlwp
  exact PaperLib.RealFracSobolev.isHarmonicOrbitallyUnstable_branch_of_deriv_mass_pos hs₁ hqh
    (lift_hnd hN hnd) (lift_hap hN hq hapriori) hlwp_h hlam hslope

end GroundStateBranchAndStability

end Papers.arxiv_2209_05389
