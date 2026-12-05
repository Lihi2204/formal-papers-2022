module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PaperLib.Analysis.SpecialFunctions.ArctanResolvent
import Papers.arxiv_2202_08643.VolovikModeCounting

/-!
# One-Mode Spectral Asymmetry and Honeycomb Resonator Lattice (Haldane Model)

Formalization of the one-mode phase-counting example and Haldane honeycomb lattice dispersion
model from Section VI (, lines 607–728) of S. A. R. Horsley,
*Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean
axioms.

## Main declarations

* Counting one mode: `simpleGreen1D`, `simpleGreenPhase`, `simpleGreenPhase_eq_arg_of_pos`,
  `simpleGreen1D_re_eq_deriv_phase`, `simpleGreen1D_spectralAsymmetry`, `simpleGreen1D_mode_count`,
  `simpleGreen1D_unnegated_phase_sum_counterexample`.
* Haldane lattice model: `haldaneHamiltonian_eq_matrix`, `haldaneHamiltonian_isHermitian`,
  `haldaneHamiltonian_trace`, `haldaneHamiltonian_charpoly`,
  `haldaneHamiltonian_eigenvalues_sqrt_note`, `haldaneBlochReduction`,
  `haldaneBlochReduction_same_h_counterexample`, `haldaneSphereVector`,
  `haldaneSphereVector_normSq`, `haldaneSphereVector_two_neg_of_pos`, `haldaneCouplingG_eq_cos_exp`,
  `haldaneCouplingG_conj_neg`, `haldaneCouplingG_vanishes_corners`, `haldaneCouplingF_eq_exp_sum`,
  `haldaneCouplingF_neg`, `haldaneCouplingF_dirac_mass_pos`, `haldaneCouplingF_dirac_mass_neg`,
  `haldaneCouplingF_nnn_sign_erratum`.

## Source correspondence

`topology-book.tex` Section VI (lines 607–728):
,  (`simpleGreen1D*`);
, , ,
,  (`haldane*`).

## Formalization Notes

1. Line 634: subtracting $\nu(-K)$ negates the $-K$ phase increment; at $\alpha = K = 1$ adding
   gives $0 \neq 1$ (`simpleGreen1D_unnegated_phase_sum_counterexample`).
2. Lines 680–693: traceless `haldaneHamiltonian f g` requires
   $h = -f$ (`haldaneBlochReduction`); literal $h = f$ gives $M_{\mathrm{same}}$ with trace
   $-2f \neq 0$ (`haldaneBlochReduction_same_h_counterexample`).
3. Line 701: prints $\lambda = \pm[f^2 + g_1^2 + g_2^2]$ omitting $^{1/2}$; at $f = 2, g = 0$ value
   $4$ gives $12 \neq 0$ (`haldaneHamiltonian_eigenvalues_sqrt_note`).
4. Line 720: distance is $d$ (not $a$), and $\beta_{-1,1} = +i\beta$ so
   $-\beta_{-1,1} = -i\beta$ (`haldaneCouplingF_nnn_sign_erratum`).
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix MeasureTheory Filter
open scoped Matrix Topology

private lemma normSq_sub_I_mul_oneMode (a lam : ℝ) :
    normSq ((a : ℂ) - Complex.I * (lam : ℂ)) = a ^ 2 + lam ^ 2 := by
  rw [normSq_apply]; simp [sq]

private lemma cexp_I_add_neg (x : ℝ) : Complex.exp (Complex.I * (x : ℂ)) +
    Complex.exp (-Complex.I * (x : ℂ)) = 2 * (Real.cos x : ℂ) := by
  rw [mul_comm Complex.I _, exp_mul_I, show -Complex.I * (x : ℂ) = (-(x : ℂ)) * Complex.I by ring,
    exp_mul_I, cos_neg, sin_neg, ofReal_cos]; ring

private lemma cexp_I_sub_neg (x : ℝ) : Complex.exp (Complex.I * (x : ℂ)) -
    Complex.exp (-Complex.I * (x : ℂ)) = 2 * Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm Complex.I _, exp_mul_I, show -Complex.I * (x : ℂ) = (-(x : ℂ)) * Complex.I by ring,
    exp_mul_I, cos_neg, sin_neg, ofReal_sin]; ring

/-! ### Section 1: Counting One Mode -/

/-- Scalar one-dimensional Green function $G(k, z) = (\alpha^{-1} k - z)^{-1}$. -/
noncomputable def simpleGreen1D (α k : ℝ) (z : ℂ) : ℂ := (((α⁻¹ * k : ℝ) : ℂ) - z)⁻¹

lemma simpleGreen1D_def (α k : ℝ) (z : ℂ) :
    simpleGreen1D α k z = (((α⁻¹ * k : ℝ) : ℂ) - z)⁻¹ := by rfl

@[simp, grind =] lemma simpleGreen1D_apply (α k : ℝ) (z : ℂ) :
    simpleGreen1D α k z = (((α⁻¹ * k : ℝ) : ℂ) - z)⁻¹ := by rfl

/-- Smooth unwrapped phase $\theta(\alpha, k, \lambda) = \arctan(\lambda / (\alpha^{-1} k))$. -/
noncomputable def simpleGreenPhase (α k lam : ℝ) : ℝ := Real.arctan (lam / (α⁻¹ * k))

lemma simpleGreenPhase_def (α k lam : ℝ) :
    simpleGreenPhase α k lam = Real.arctan (lam / (α⁻¹ * k)) := by rfl

@[simp, grind =] lemma simpleGreenPhase_apply (α k lam : ℝ) :
    simpleGreenPhase α k lam = Real.arctan (lam / (α⁻¹ * k)) := by rfl

/-- Principal-argument agreement $\theta(\alpha, k, \lambda) = \mathrm{arg}\,G(k, i\lambda)$. -/
theorem simpleGreenPhase_eq_arg_of_pos {α k : ℝ} (hpos : 0 < α⁻¹ * k) (lam : ℝ) :
    simpleGreenPhase α k lam = Complex.arg (simpleGreen1D α k (Complex.I * (lam : ℂ))) := by
  rw [simpleGreenPhase_def, simpleGreen1D_def]; set a := α⁻¹ * k
  set w : ℂ := ((a : ℂ) - Complex.I * (lam : ℂ))⁻¹
  have hre_eq : ((a : ℂ) - Complex.I * (lam : ℂ)).re = a := by simp
  have him_eq : ((a : ℂ) - Complex.I * (lam : ℂ)).im = -lam := by simp
  have hre : 0 < w.re := by
    rw [inv_re, normSq_sub_I_mul_oneMode, hre_eq]
    exact div_pos hpos (by positivity)
  have hlt : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan : Real.tan w.arg = lam / a := by
    rw [tan_arg, inv_im, inv_re, normSq_sub_I_mul_oneMode, him_eq, hre_eq]
    field_simp [(by positivity : 0 < a ^ 2 + lam ^ 2).ne', hpos.ne']
  rw [← htan, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]

/-- Phase-derivative identity $\mathrm{Re}[G(k, i\lambda)] = \frac{d}{d\lambda}\theta$. -/
theorem simpleGreen1D_re_eq_deriv_phase {α k : ℝ} (hα : α ≠ 0) (hk : k ≠ 0) (lam : ℝ) :
    (simpleGreen1D α k (Complex.I * (lam : ℂ))).re = deriv (simpleGreenPhase α k) lam := by
  have hd : HasDerivAt (simpleGreenPhase α k) _ lam :=
    (Real.hasDerivAt_arctan_div (mul_ne_zero (inv_ne_zero hα) hk) lam).congr_of_eventuallyEq
      (Eventually.of_forall (simpleGreenPhase_def α k))
  rw [hd.deriv, simpleGreen1D_def, inv_re, normSq_sub_I_mul_oneMode]; simp [add_comm]

/-- Spectral asymmetry evaluation of $\int \frac{d\lambda}{2\pi}\mathrm{Re}[G(k, i\lambda)]$. -/
theorem simpleGreen1D_spectralAsymmetry {α k : ℝ} (hα : α ≠ 0) (hk : k ≠ 0) :
    (∫ lam : ℝ, (2 * Real.pi)⁻¹ * (simpleGreen1D α k (Complex.I * (lam : ℂ))).re) =
      (1 / 2 : ℝ) * realSign (α⁻¹ * k) := by
  have hpt : ∀ lam : ℝ, (simpleGreen1D α k (Complex.I * (lam : ℂ))).re =
      (α⁻¹ * k) / ((α⁻¹ * k) ^ 2 + lam ^ 2) := fun lam ↦ by
    rw [simpleGreen1D_def, inv_re, normSq_sub_I_mul_oneMode]; simp
  simp_rw [hpt]; exact integral_spectralAsymmetry_scalar (mul_ne_zero (inv_ne_zero hα) hk)

/-- Net chiral mode count $\nu(+K) - \nu(-K) = 1$ for $\alpha > 0$ and $K > 0$. -/
theorem simpleGreen1D_mode_count {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    (∫ lam : ℝ, (2 * Real.pi)⁻¹ * (simpleGreen1D α K (Complex.I * (lam : ℂ))).re) -
      (∫ lam : ℝ, (2 * Real.pi)⁻¹ * (simpleGreen1D α (-K) (Complex.I * (lam : ℂ))).re) = 1 := by
  rw [simpleGreen1D_spectralAsymmetry hα.ne' hK.ne', simpleGreen1D_spectralAsymmetry hα.ne'
    (neg_ne_zero.mpr hK.ne'), realSign_of_pos (mul_pos (inv_pos.mpr hα) hK),
    realSign_of_neg (by linarith [mul_pos (inv_pos.mpr hα) hK])]; norm_num

/-- Counterexample to the un-negated $+K / -K$ phase-increment sum at $\alpha = 1, K = 1$. -/
theorem simpleGreen1D_unnegated_phase_sum_counterexample :
    Tendsto (simpleGreenPhase 1 1) atTop (𝓝 (Real.pi / 2)) ∧
      Tendsto (simpleGreenPhase 1 1) atBot (𝓝 (-(Real.pi / 2))) ∧
      Tendsto (simpleGreenPhase 1 (-1)) atTop (𝓝 (-(Real.pi / 2))) ∧
      Tendsto (simpleGreenPhase 1 (-1)) atBot (𝓝 (Real.pi / 2)) ∧
      (2 * Real.pi)⁻¹ * ((Real.pi / 2 - -(Real.pi / 2)) + (-(Real.pi / 2) - Real.pi / 2)) = 0 ∧
      (2 * Real.pi)⁻¹ * ((Real.pi / 2 - -(Real.pi / 2)) - (-(Real.pi / 2) - Real.pi / 2)) = 1 := by
  have hp : simpleGreenPhase 1 1 = Real.arctan := by ext x; simp [simpleGreenPhase_apply]
  have hm : simpleGreenPhase 1 (-1) = fun x : ℝ ↦ -Real.arctan x := by
    ext x; simp [simpleGreenPhase_apply, div_neg, Real.arctan_neg]
  exact ⟨hp ▸ Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds,
    hp ▸ Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds,
    by rw [hm]; exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).neg,
    by rw [hm]; simpa using (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).neg,
    by ring, by field_simp [Real.pi_ne_zero]; ring⟩

/-! ### Section 2: Honeycomb Lattice of Resonators (Haldane Model) -/

/-- Explicit matrix form of `haldaneHamiltonian f g`. -/
theorem haldaneHamiltonian_eq_matrix (f : ℝ) (g : ℂ) :
    haldaneHamiltonian f g = Matrix.of ![![-(f : ℂ), -g], ![-starRingEnd ℂ g, (f : ℂ)]] := by
  rw [haldaneHamiltonian_apply, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [of_apply, cons_val_zero, cons_val_one, Fin.zero_eta, Fin.mk_one, ofReal_neg] <;>
    apply Complex.ext <;> simp

/-- Hermiticity of the two-band Haldane resonator Bloch operator. -/
theorem haldaneHamiltonian_isHermitian (f : ℝ) (g : ℂ) : (haldaneHamiltonian f g).IsHermitian := by
  rw [haldaneHamiltonian_apply]; exact TauCeti.isHermitian_pauli _

/-- Vanishing trace of the two-band Haldane resonator Bloch operator. -/
theorem haldaneHamiltonian_trace (f : ℝ) (g : ℂ) : (haldaneHamiltonian f g).trace = 0 := by
  rw [haldaneHamiltonian_apply]; exact TauCeti.trace_pauli _

/-- Characteristic polynomial $\det(\lambda I - \hat{L}(f, g)) = \lambda^2 - (f^2 + |g|^2)$. -/
theorem haldaneHamiltonian_charpoly (f : ℝ) (g : ℂ) (lam : ℂ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - haldaneHamiltonian f g).det =
      lam ^ 2 - ((f ^ 2 + g.re ^ 2 + g.im ^ 2 : ℝ) : ℂ) := by
  rw [haldaneHamiltonian_eq_matrix, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ↓reduceIte, mul_one,
    Fin.isValue, zero_ne_one, one_ne_zero, mul_zero, zero_sub]
  have hmul : g * starRingEnd ℂ g = ((g.re ^ 2 + g.im ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj, normSq_apply]; push_cast; ring
  calc (lam - -(f : ℂ)) * (lam - (f : ℂ)) - -(-g) * -(-starRingEnd ℂ g)
      = lam ^ 2 - (f : ℂ) ^ 2 - g * starRingEnd ℂ g := by ring
    _ = lam ^ 2 - ((f ^ 2 + g.re ^ 2 + g.im ^ 2 : ℝ) : ℂ) := by rw [hmul]; push_cast; ring

/-- Line-701 check: roots are $\pm\sqrt{f^2+|g|^2}$, while $f^2+|g|^2$ fails ($12\neq 0$). -/
theorem haldaneHamiltonian_eigenvalues_sqrt_note (f : ℝ) (g : ℂ) (lam : ℂ) :
    ((lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - haldaneHamiltonian f g).det = 0 ↔
        lam = ((Real.sqrt (f ^ 2 + g.re ^ 2 + g.im ^ 2) : ℝ) : ℂ) ∨
          lam = -((Real.sqrt (f ^ 2 + g.re ^ 2 + g.im ^ 2) : ℝ) : ℂ)) ∧
      let r20 : ℝ := (2 : ℝ) ^ 2 + (0 : ℂ).re ^ 2 + (0 : ℂ).im ^ 2
      (((r20 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - haldaneHamiltonian 2 0).det = 12 ∧
      (((r20 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - haldaneHamiltonian 2 0).det ≠ 0 := by
  have hsq : ((Real.sqrt (f ^ 2 + g.re ^ 2 + g.im ^ 2) : ℝ) : ℂ) ^ 2 =
      ((f ^ 2 + g.re ^ 2 + g.im ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt (by positivity)
  exact ⟨by rw [haldaneHamiltonian_charpoly, ← hsq, sq_sub_sq, mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg, or_comm], by dsimp only; rw [haldaneHamiltonian_charpoly]; norm_num⟩

/-- Bloch-Floquet reduction ( to line 691) using $h = -f$. -/
theorem haldaneBlochReduction {ω ωa f : ℝ} {g a b : ℂ}
    (h1 : (((ωa ^ 2 - f : ℝ) : ℂ)) * a - g * b = ((ω ^ 2 : ℝ) : ℂ) * a)
    (h2 : (((ωa ^ 2 + f : ℝ) : ℂ)) * b - starRingEnd ℂ g * a = ((ω ^ 2 : ℝ) : ℂ) * b) :
    haldaneHamiltonian f g *ᵥ ![a, b] = (((ω ^ 2 - ωa ^ 2 : ℝ) : ℂ)) • ![a, b] := by
  rw [haldaneHamiltonian_eq_matrix]; ext i; fin_cases i <;> simp only [mulVec, dotProduct,
    Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one, Pi.smul_apply, smul_eq_mul] <;>
    [push_cast at h1 ⊢; push_cast at h2 ⊢] <;> [linear_combination h1; linear_combination h2]

/-- Lines 689–691 counterexample: $h = f$ gives $M_{\mathrm{same}}$ with trace $-2f \neq 0$. -/
theorem haldaneBlochReduction_same_h_counterexample {ω ωa f : ℝ} (g a b : ℂ) :
    let M_same : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![-(f : ℂ), -g], ![-starRingEnd ℂ g, -(f : ℂ)]]
    (((((ωa ^ 2 - f : ℝ) : ℂ) * a - g * b = ((ω ^ 2 : ℝ) : ℂ) * a ∧
        ((ωa ^ 2 - f : ℝ) : ℂ) * b - starRingEnd ℂ g * a = ((ω ^ 2 : ℝ) : ℂ) * b) ↔
        M_same *ᵥ ![a, b] = (((ω ^ 2 - ωa ^ 2 : ℝ) : ℂ)) • ![a, b]) ∧
      Matrix.trace M_same = -2 * (f : ℂ) ∧
      (f ≠ 0 → Matrix.trace M_same ≠ 0 ∧ M_same ≠ haldaneHamiltonian f g)) := by
  intro M_same
  have htr : Matrix.trace M_same = -2 * (f : ℂ) := by simp [M_same, Matrix.trace]; ring
  refine ⟨?_, htr, fun hf ↦ ?_⟩
  · simp only [M_same, funext_iff, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two,
      of_apply, cons_val_zero, cons_val_one, Pi.smul_apply, smul_eq_mul]
    constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨by push_cast at h1 ⊢; linear_combination h1,
        by push_cast at h2 ⊢; linear_combination h2⟩
  have hne : Matrix.trace M_same ≠ 0 := htr ▸ mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hf)
  exact ⟨hne, fun heq ↦ hne (by rw [heq, haldaneHamiltonian_trace])⟩

/-- Normalized Bloch-sphere vector $n(f, g) = (-g_1, g_2, -f) / \sqrt{f^2 + g_1^2 + g_2^2}$. -/
noncomputable def haldaneSphereVector (f : ℝ) (g : ℂ) : Electromagnetism.Vec3R :=
  (Real.sqrt (f ^ 2 + g.re ^ 2 + g.im ^ 2))⁻¹ • ![-g.re, g.im, -f]

lemma haldaneSphereVector_def (f : ℝ) (g : ℂ) : haldaneSphereVector f g =
    (Real.sqrt (f ^ 2 + g.re ^ 2 + g.im ^ 2))⁻¹ • ![-g.re, g.im, -f] := by rfl

/-- Unit-sphere normalization $\|n(f, g)\|^2 = 1$ whenever $f^2 + |g|^2 > 0$. -/
theorem haldaneSphereVector_normSq {f : ℝ} {g : ℂ} (hne : f ^ 2 + g.re ^ 2 + g.im ^ 2 ≠ 0) :
    Electromagnetism.normSqR (haldaneSphereVector f g) = 1 := by
  rw [Electromagnetism.normSqR_eq_sum_sq, haldaneSphereVector_def]
  have hpos : 0 < f ^ 2 + g.re ^ 2 + g.im ^ 2 := lt_of_le_of_ne (by positivity) hne.symm
  simp only [Pi.smul_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons,
    smul_eq_mul]; field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]; ring

/-- Lower-hemisphere confinement: if $f > 0$, then $n_z < 0$ and $n$ misses the North pole. -/
theorem haldaneSphereVector_two_neg_of_pos {f : ℝ} (hf : 0 < f) (g : ℂ) :
    haldaneSphereVector f g 2 < 0 ∧ haldaneSphereVector f g ≠ ![0, 0, 1] := by
  have hpos : 0 < f ^ 2 + g.re ^ 2 + g.im ^ 2 := by positivity
  have hlt : haldaneSphereVector f g 2 < 0 := by
    rw [haldaneSphereVector_def]; simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr hpos)) (neg_lt_zero.mpr hf)
  exact ⟨hlt, fun h ↦ by have h2 := congrFun h 2; simp at h2; linarith⟩

/-- Cosine-exponential simplification of the nearest-neighbor honeycomb coupling $g(K)$. -/
theorem haldaneCouplingG_eq_cos_exp (α d : ℝ) (K : Vec2R) :
    haldaneCouplingG α d K =
      (α : ℂ) * Complex.exp (-Complex.I * ((K 1 * d / Real.sqrt 3 : ℝ) : ℂ)) *
        (1 + 2 * (Real.cos (K 0 * d / 2) : ℂ) *
          Complex.exp (Complex.I * ((Real.sqrt 3 * d * K 1 / 2 : ℝ) : ℂ))) := by
  rw [haldaneCouplingG_apply]; congr 1
  have h1 : ((K ⬝ᵥ honeycombVecA1 d : ℝ) : ℂ) = ((K 0 * d / 2 : ℝ) : ℂ) +
      ((Real.sqrt 3 * d * K 1 / 2 : ℝ) : ℂ) := by simp [dotProduct, Fin.sum_univ_two]; ring
  have h2 : ((K ⬝ᵥ honeycombVecA2 d : ℝ) : ℂ) = -((K 0 * d / 2 : ℝ) : ℂ) +
      ((Real.sqrt 3 * d * K 1 / 2 : ℝ) : ℂ) := by simp [dotProduct, Fin.sum_univ_two]; ring
  rw [h1, h2, mul_add, Complex.exp_add, mul_add, mul_neg, Complex.exp_add,
    show -(Complex.I * ((K 0 * d / 2 : ℝ) : ℂ)) = -Complex.I * ((K 0 * d / 2 : ℝ) : ℂ) by ring]
  linear_combination cexp_I_add_neg (K 0 * d / 2) *
    Complex.exp (Complex.I * ((Real.sqrt 3 * d * K 1 / 2 : ℝ) : ℂ))

/-- Time-reversal conjugation symmetry $g(-K) = \overline{g(K)}$. -/
theorem haldaneCouplingG_conj_neg (α d : ℝ) (K : Vec2R) :
    haldaneCouplingG α d (-K) = starRingEnd ℂ (haldaneCouplingG α d K) := by
  rw [haldaneCouplingG_apply, haldaneCouplingG_apply]; simp only [map_mul, map_add, map_one,
    conj_ofReal, ← exp_conj, map_neg, conj_I, Pi.neg_apply, neg_dotProduct]
  rw [show -Complex.I * ((-(K 1) * d / Real.sqrt 3 : ℝ) : ℂ) =
      Complex.I * ((K 1 * d / Real.sqrt 3 : ℝ) : ℂ) by push_cast; ring,
    show Complex.I * ((-(K ⬝ᵥ honeycombVecA1 d) : ℝ) : ℂ) =
      -Complex.I * ((K ⬝ᵥ honeycombVecA1 d : ℝ) : ℂ) by push_cast; ring,
    show Complex.I * ((-(K ⬝ᵥ honeycombVecA2 d) : ℝ) : ℂ) =
      -Complex.I * ((K ⬝ᵥ honeycombVecA2 d : ℝ) : ℂ) by push_cast; ring]; simp [neg_mul]

/-- Vanishing of $g(K)$ at all six corners of the honeycomb first Brillouin zone for $d \neq 0$. -/
theorem haldaneCouplingG_vanishes_corners (α : ℝ) {d : ℝ} (hd : d ≠ 0) :
    haldaneCouplingG α d ![4 * Real.pi / (3 * d), 0] = 0 ∧
      haldaneCouplingG α d ![-(4 * Real.pi / (3 * d)), 0] = 0 ∧
      haldaneCouplingG α d ![2 * Real.pi / (3 * d), 2 * Real.pi / (Real.sqrt 3 * d)] = 0 ∧
      haldaneCouplingG α d ![2 * Real.pi / (3 * d), -(2 * Real.pi / (Real.sqrt 3 * d))] = 0 ∧
      haldaneCouplingG α d ![-(2 * Real.pi / (3 * d)), 2 * Real.pi / (Real.sqrt 3 * d)] = 0 ∧
      haldaneCouplingG α d ![-(2 * Real.pi / (3 * d)), -(2 * Real.pi / (Real.sqrt 3 * d))] = 0 := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hep : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by rw [mul_comm]; exact exp_pi_mul_I
  have hA : ∀ x : ℝ, (x * d / 2 = 2 * Real.pi / 3 ∨ x * d / 2 = -(2 * Real.pi / 3)) →
      haldaneCouplingG α d ![x, 0] = 0 := fun x hx ↦ by
    rw [haldaneCouplingG_eq_cos_exp]; simp only [cons_val_zero, cons_val_one]
    rcases hx with h | h <;> rw [h] <;> [rw [hc2]; rw [Real.cos_neg, hc2]] <;> norm_num
  have hB : ∀ x y : ℝ, (x * d / 2 = Real.pi / 3 ∨ x * d / 2 = -(Real.pi / 3)) →
      (Real.sqrt 3 * d * y / 2 = Real.pi ∨ Real.sqrt 3 * d * y / 2 = -Real.pi) →
      haldaneCouplingG α d ![x, y] = 0 := fun x y hx hy ↦ by
    rw [haldaneCouplingG_eq_cos_exp]; simp only [cons_val_zero, cons_val_one]
    have hc : Real.cos (x * d / 2) = 1 / 2 := by rcases hx with h | h <;> rw [h] <;>
      [exact Real.cos_pi_div_three; exact (Real.cos_neg _).trans Real.cos_pi_div_three]
    have he : Complex.exp (Complex.I * ((Real.sqrt 3 * d * y / 2 : ℝ) : ℂ)) = -1 := by
      rcases hy with h | h <;> rw [h]
      · exact hep
      · rw [ofReal_neg, mul_neg, Complex.exp_neg, hep]; norm_num
    rw [hc, he]; norm_num
  exact ⟨hA _ (Or.inl (by field_simp [hd]; ring)), hA _ (Or.inr (by field_simp [hd]; ring)),
    hB _ _ (Or.inl (by field_simp [hd])) (Or.inl (by field_simp [hd, hs3])),
    hB _ _ (Or.inl (by field_simp [hd])) (Or.inr (by field_simp [hd, hs3])),
    hB _ _ (Or.inr (by field_simp [hd])) (Or.inl (by field_simp [hd, hs3])),
    hB _ _ (Or.inr (by field_simp [hd])) (Or.inr (by field_simp [hd, hs3]))⟩

/-- Equivalence between the complex exponential sum and the real sine sum for $f(K)$. -/
theorem haldaneCouplingF_eq_exp_sum (β d : ℝ) (K : Vec2R) :
    ((haldaneCouplingF β d K : ℝ) : ℂ) =
      -Complex.I * (β : ℂ) *
        (-Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA1 d : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((K ⬝ᵥ honeycombVecA1 d : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA2 d : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((K ⬝ᵥ honeycombVecA2 d : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((K ⬝ᵥ (honeycombVecA1 d - honeycombVecA2 d) : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((K ⬝ᵥ (honeycombVecA1 d - honeycombVecA2 d) : ℝ) : ℂ))) := by
  set a := (K 0 + Real.sqrt 3 * K 1) * d / 2; set b := (K 0 - Real.sqrt 3 * K 1) * d / 2
  rw [haldaneCouplingF_apply, show K ⬝ᵥ honeycombVecA1 d = a by
      simp [a, dotProduct, Fin.sum_univ_two]; ring,
    show K ⬝ᵥ honeycombVecA2 d = -b by simp [b, dotProduct, Fin.sum_univ_two]; ring,
    show K ⬝ᵥ (honeycombVecA1 d - honeycombVecA2 d) = K 0 * d by
      simp [dotProduct, Fin.sum_univ_two]]
  have ha := cexp_I_sub_neg a; have hb := cexp_I_sub_neg b; have hc := cexp_I_sub_neg (K 0 * d)
  rw [show ((-b : ℝ) : ℂ) = -(b : ℂ) by push_cast; ring,
    show Complex.I * -(b : ℂ) = -Complex.I * (b : ℂ) by ring,
    show -Complex.I * -(b : ℂ) = Complex.I * (b : ℂ) by ring]
  calc ((2 * β * (Real.sin (K 0 * d) - Real.sin a - Real.sin b) : ℝ) : ℂ)
      = (β : ℂ) * (2 * (Real.sin (K 0 * d) : ℂ) - 2 * (Real.sin a : ℂ) -
          2 * (Real.sin b : ℂ)) := by push_cast; ring
    _ = -Complex.I * (β : ℂ) * (2 * Complex.I * (Real.sin (K 0 * d) : ℂ) -
          2 * Complex.I * (Real.sin a : ℂ) - 2 * Complex.I * (Real.sin b : ℂ)) := by
        linear_combination (β : ℂ) * (2 * (Real.sin (K 0 * d) : ℂ) - 2 * (Real.sin a : ℂ) -
          2 * (Real.sin b : ℂ)) * I_sq
    _ = _ := by rw [← ha, ← hb, ← hc]; ring

/-- Oddness $f(-K) = -f(K)$ of the Haldane time-reversal-breaking coupling. -/
theorem haldaneCouplingF_neg (β d : ℝ) (K : Vec2R) :
    haldaneCouplingF β d (-K) = -haldaneCouplingF β d K := by
  rw [haldaneCouplingF_apply, haldaneCouplingF_apply]; simp only [Pi.neg_apply,
    show (-K 0) * d = -(K 0 * d) by ring, show (-K 0 + Real.sqrt 3 * (-K 1)) * d / 2 =
      -((K 0 + Real.sqrt 3 * K 1) * d / 2) by ring, show (-K 0 - Real.sqrt 3 * (-K 1)) * d / 2 =
      -((K 0 - Real.sqrt 3 * K 1) * d / 2) by ring, Real.sin_neg]; ring

/-- Exact nonzero Dirac mass $f(4\pi/(3d), 0) = -3\sqrt{3}\beta$ at $K_+$. -/
theorem haldaneCouplingF_dirac_mass_pos (β : ℝ) {d : ℝ} (hd : d ≠ 0) :
    haldaneCouplingF β d ![4 * Real.pi / (3 * d), 0] = -3 * Real.sqrt 3 * β := by
  rw [haldaneCouplingF_apply]; simp only [cons_val_zero, cons_val_one]
  rw [show (4 * Real.pi / (3 * d)) * d = 4 * Real.pi / 3 by field_simp [hd],
    show (4 * Real.pi / (3 * d) + Real.sqrt 3 * 0) * d / 2 = 2 * Real.pi / 3 by
      field_simp [hd]; ring, show (4 * Real.pi / (3 * d) - Real.sqrt 3 * 0) * d / 2 =
      2 * Real.pi / 3 by field_simp [hd]; ring, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by
      ring, Real.sin_pi_sub, show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]; ring

/-- Opposite Dirac mass $f(-4\pi/(3d), 0) = 3\sqrt{3}\beta$ at $K_-$. -/
theorem haldaneCouplingF_dirac_mass_neg (β : ℝ) {d : ℝ} (hd : d ≠ 0) :
    haldaneCouplingF β d ![-(4 * Real.pi / (3 * d)), 0] = 3 * Real.sqrt 3 * β := by
  rw [show (![-(4 * Real.pi / (3 * d)), 0] : Vec2R) = -![4 * Real.pi / (3 * d), 0] from
    funext fun i ↦ by fin_cases i <;> simp, haldaneCouplingF_neg,
    haldaneCouplingF_dirac_mass_pos β hd]; ring

/-- Erratum for line 720: NNN distance is $d$ and literal signs break oddness. -/
theorem haldaneCouplingF_nnn_sign_erratum {β d : ℝ} (hβ : β ≠ 0) (K : Vec2R) :
    let a1 := honeycombVecA1 d; let a2 := honeycombVecA2 d
    let fLit : Vec2R → ℂ := fun q ↦
      (Complex.I * (β : ℂ)) * Complex.exp (Complex.I * ((q ⬝ᵥ a1 : ℝ) : ℂ)) +
      (-Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * ((q ⬝ᵥ a1 : ℝ) : ℂ)) +
      (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * ((q ⬝ᵥ a2 : ℝ) : ℂ)) +
      (Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * ((q ⬝ᵥ a2 : ℝ) : ℂ)) +
      (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * ((q ⬝ᵥ (a1 - a2) : ℝ) : ℂ)) +
      (-Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * ((q ⬝ᵥ (a1 - a2) : ℝ) : ℂ))
    a1 ⬝ᵥ a1 = d ^ 2 ∧ a2 ⬝ᵥ a2 = d ^ 2 ∧ (a1 - a2) ⬝ᵥ (a1 - a2) = d ^ 2 ∧
      (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * ((K ⬝ᵥ (a1 - a2) : ℝ) : ℂ)) +
        (-Complex.I * (β : ℂ)) * Complex.exp (-Complex.I * ((K ⬝ᵥ (a1 - a2) : ℝ) : ℂ)) =
        -2 * Complex.I * (β : ℂ) * (Real.cos (K 0 * d) : ℂ) ∧
      fLit K = ((haldaneCouplingF β d K : ℝ) : ℂ) -
        2 * Complex.I * (β : ℂ) * Complex.exp (-Complex.I * ((K 0 * d : ℝ) : ℂ)) ∧
      fLit K ≠ ((haldaneCouplingF β d K : ℝ) : ℂ) ∧
      (fLit 0).im = -2 * β ∧ (fLit 0).im ≠ 0 ∧ ¬ ∀ q : Vec2R, fLit (-q) = -fLit q := by
  intro a1 a2 fLit; have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd12 : K ⬝ᵥ (a1 - a2) = K 0 * d := by simp [a1, a2, dotProduct, Fin.sum_univ_two]
  have hflit : fLit K = ((haldaneCouplingF β d K : ℝ) : ℂ) -
      2 * Complex.I * (β : ℂ) * Complex.exp (-Complex.I * ((K 0 * d : ℝ) : ℂ)) := by
    rw [haldaneCouplingF_eq_exp_sum]; dsimp only [fLit, a1, a2]; rw [hd12]; ring
  have him0 : (fLit 0).im = -2 * β := by
    rw [show fLit 0 = Complex.I * ((-2 * β : ℝ) : ℂ) by dsimp only [fLit, a1, a2]; simp only
      [zero_dotProduct, ofReal_zero, mul_zero, Complex.exp_zero]; push_cast; ring]; simp
  have him0_ne : (fLit 0).im ≠ 0 := him0 ▸ mul_ne_zero (by norm_num) hβ
  refine ⟨by simp [a1, dotProduct, Fin.sum_univ_two]; nlinarith [hsq3],
    by simp [a2, dotProduct, Fin.sum_univ_two]; nlinarith [hsq3],
    by simp [a1, a2, dotProduct, Fin.sum_univ_two]; ring,
    by rw [hd12]; linear_combination (-Complex.I * (β : ℂ)) * cexp_I_add_neg (K 0 * d), hflit,
    fun h ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
      (ofReal_ne_zero.mpr hβ)) (Complex.exp_ne_zero _) (sub_eq_self.mp (hflit ▸ h)), him0,
    him0_ne, fun h ↦ him0_ne (by
      have h0 := congrArg Complex.im (h 0); rw [neg_zero] at h0; simp at h0; linarith)⟩

end Papers.arxiv_2202_08643
