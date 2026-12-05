module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime
   associated degeneracies", arXiv:2208.00171 (v1), https://arxiv.org/abs/2208.00171, DOI:
   https://doi.org/10.1088/1402-4896/aca72b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HarmonicOscillator
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2208_00171.Metrics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Klein–Gordon Oscillators in Topologically Trivial Gödel-Type Spacetime

Section 2 (`KG-oscillator I` and `KG-oscillator II`) of Omar Mustafa, *"Klein-Gordon particles in
Gödel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime associated
degeneracies"* (`arXiv:2208.00171v1`, `Phys. Scr. 98 (2023) 015302`): 4D KG operators
(`det g = -1`), plane-wave reductions, `L²` Hermite & Kummer `₁F₁` solutions, truncation
spectra, `α < 0` counterexample, sharp `|α|` repair, and `η = 0` collapse under standard Lean
axioms.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ContDiff
namespace Papers.arxiv_2208_00171

/-! ### 0. Metric Entries, Partial Derivatives, and 4D Klein–Gordon Operators -/

private lemma trivialGodelCovMatrix_eq (α x : ℝ) : trivialGodelCovMatrix α x =
    ![![-1, 0, -(α * x), 0], ![0, 1, 0, 0], ![-(α * x), 0, 1 - α ^ 2 * x ^ 2, 0],
      ![0, 0, 0, 1]] := by
  have hs := trivialGodelCovMatrix_isSymm α x; have hq := trivialGodelCovMatrix_quadForm α x
  simp only [Matrix.toBilin'_apply] at hq; ext i j
  have := hq (Pi.single i 1 + Pi.single j 1); have := hq (Pi.single i 1)
  have := hq (Pi.single j 1); have := hs.apply i j
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four] <;> linarith
private lemma trivialGodelContraMatrix_eq (α x : ℝ) : trivialGodelContraMatrix α x =
    ![![α ^ 2 * x ^ 2 - 1, 0, -(α * x), 0], ![0, 1, 0, 0], ![-(α * x), 0, 1, 0],
      ![0, 0, 0, 1]] := by
  let B : Matrix (Fin 4) (Fin 4) ℝ := ![![α ^ 2 * x ^ 2 - 1, 0, -(α * x), 0], ![0, 1, 0, 0],
    ![-(α * x), 0, 1, 0], ![0, 0, 0, 1]]
  have hc : trivialGodelCovMatrix α x * B = 1 := by
    ext i j; rw [Matrix.mul_apply, trivialGodelCovMatrix_eq, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [B] <;> ring
  rw [← Matrix.mul_one (trivialGodelContraMatrix α x), ← hc, ← Matrix.mul_assoc,
    trivialGodelContraMatrix_mul_cov, Matrix.one_mul]

/-- Partial derivative `∂_μ Ψ(p)` in Cartesian coordinates `(0:t, 1:x, 2:y, 3:z)`. -/
def coordPartialDeriv (μ : Fin 4) (Ψ : (Fin 4 → ℝ) → ℂ) (p : Fin 4 → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ Ψ (Function.update p μ s)) (p μ)
theorem coordPartialDeriv_def (μ : Fin 4) (Ψ : (Fin 4 → ℝ) → ℂ) (p : Fin 4 → ℝ) :
    coordPartialDeriv μ Ψ p = deriv (fun s : ℝ ↦ Ψ (Function.update p μ s)) (p μ) :=
  coordPartialDeriv.eq_1 μ Ψ p

private lemma hasDerivAt_ofReal {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun y ↦ (f y : ℂ)) (f' : ℂ) t := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
private lemma hasDerivAt_update (p : Fin 4 → ℝ) (μ : Fin 4) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update p μ s) (Pi.single μ (1 : ℝ)) x := by
  rw [hasDerivAt_pi]; intro i; by_cases hi : i = μ
  · subst hi; simpa [Function.update_self] using (hasDerivAt_id x).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ Function.update_self i s p)
  · simpa [Function.update_of_ne hi, Pi.single_eq_of_ne hi] using (hasDerivAt_const x
      (p i)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ Function.update_of_ne hi s p)
private lemma diffAt_upd {f : (Fin 4 → ℝ) → ℂ} {p : Fin 4 → ℝ} (hf : DifferentiableAt ℝ f p)
    (μ : Fin 4) : DifferentiableAt ℝ (fun s ↦ f (Function.update p μ s)) (p μ) :=
  (Function.update_eq_self μ p ▸ hf).comp (p μ) (hasDerivAt_update p μ (p μ)).differentiableAt
private lemma coordPartialDeriv_linear {f g : (Fin 4 → ℝ) → ℂ} {p : Fin 4 → ℝ} (μ : Fin 4)
    (c₁ c₂ : ℂ) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    coordPartialDeriv μ (fun q ↦ c₁ * f q + c₂ * g q) p =
      c₁ * coordPartialDeriv μ f p + c₂ * coordPartialDeriv μ g p :=
  (((diffAt_upd hf _).hasDerivAt.const_mul c₁).add
    ((diffAt_upd hg _).hasDerivAt.const_mul c₂)).deriv
private lemma coordPartialDeriv_ev_fderiv {Ψ : (Fin 4 → ℝ) → ℂ} {p : Fin 4 → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ p) (ν : Fin 4) :
    coordPartialDeriv ν Ψ =ᶠ[𝓝 p] fun q ↦ fderiv ℝ Ψ q (Pi.single ν (1 : ℝ)) :=
  ((hΨ.eventually (by norm_num)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)).mono
    fun q hq ↦ by
      have hF := Function.update_eq_self ν q ▸ hq.hasFDerivAt
      simpa [coordPartialDeriv_def, Function.comp_def] using
        (hF.comp_hasDerivAt (q ν) (hasDerivAt_update q ν (q ν))).deriv
private lemma coordPartialDeriv_comm_of_contDiffAt {Ψ : (Fin 4 → ℝ) → ℂ} {p : Fin 4 → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ p) (μ ν : Fin 4) :
    coordPartialDeriv μ (coordPartialDeriv ν Ψ) p =
      coordPartialDeriv ν (coordPartialDeriv μ Ψ) p := by
  have haux (a b : Fin 4) : coordPartialDeriv a (coordPartialDeriv b Ψ) p =
      fderiv ℝ (fderiv ℝ Ψ) p (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := by
    have ht := (hasDerivAt_update p a (p a)).continuousAt.tendsto
    rw [Function.update_eq_self] at ht
    have hev : (fun s ↦ coordPartialDeriv b Ψ (Function.update p a s)) =ᶠ[𝓝 (p a)]
        fun s ↦ fderiv ℝ Ψ (Function.update p a s) (Pi.single b (1 : ℝ)) :=
      ht.eventually (coordPartialDeriv_ev_fderiv hΨ b)
    have hfd := Function.update_eq_self a p ▸ (((hΨ.fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single b (1 : ℝ)) p))
    rw [coordPartialDeriv_def, hev.deriv_eq]; simpa [Function.comp_def] using
      (hfd.comp_hasDerivAt (p a) (hasDerivAt_update p a (p a))).deriv
  rw [haux μ ν, haux ν μ]; exact (hΨ.isSymmSndFDerivAt (by norm_num)).eq _ _
private lemma coordPartialDeriv_congr_update {f g : (Fin 4 → ℝ) → ℂ} {p : Fin 4 → ℝ} {μ : Fin 4}
    (h : ∀ s : ℝ, f (Function.update p μ s) = g (Function.update p μ s)) :
    coordPartialDeriv μ f p = coordPartialDeriv μ g p := by simp [coordPartialDeriv_def, funext h]
private lemma sqrt_neg_trivialGodel_det (α x : ℝ) :
    (Real.sqrt (-(trivialGodelCovMatrix α x).det) : ℂ) = 1 := by
  rw [trivialGodelCovMatrix_det]; norm_num

/-- Auxiliary 4-vector `χ_μ = (0, x, 0, 0)` (Eq. `(HO-momentum)`). -/
def trivialGodelOscIIChi (p : Fin 4 → ℝ) (μ : Fin 4) : ℝ := if μ = 1 then p 1 else 0
theorem trivialGodelOscIIChi_def (p : Fin 4 → ℝ) (μ : Fin 4) :
    trivialGodelOscIIChi p μ = if μ = 1 then p 1 else 0 := trivialGodelOscIIChi.eq_1 p μ
/-- 4D Klein–Gordon operator `(1 / √(-g)) ∂_μ (√(-g) g^{μν} ∂_ν Ψ)` (Eq. `(KG-eq)`). -/
def trivialGodelKGOp (α : ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (p : Fin 4 → ℝ) : ℂ :=
  (Real.sqrt (-(trivialGodelCovMatrix α (p 1)).det) : ℂ)⁻¹ * ∑ μ : Fin 4, coordPartialDeriv μ
    (fun q ↦ (Real.sqrt (-(trivialGodelCovMatrix α (q 1)).det) : ℂ) * ∑ ν : Fin 4,
      (trivialGodelContraMatrix α (q 1) μ ν : ℂ) * coordPartialDeriv ν Ψ q) p
theorem trivialGodelKGOp_def (α : ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (p : Fin 4 → ℝ) :
    trivialGodelKGOp α Ψ p = (Real.sqrt (-(trivialGodelCovMatrix α (p 1)).det) : ℂ)⁻¹ *
      ∑ μ : Fin 4, coordPartialDeriv μ (fun q ↦ (Real.sqrt (-(trivialGodelCovMatrix α
        (q 1)).det) : ℂ) * ∑ ν : Fin 4, (trivialGodelContraMatrix α (q 1) μ ν : ℂ) *
          coordPartialDeriv ν Ψ q) p := trivialGodelKGOp.eq_1 α Ψ p
/-- Deformed 4D Klein–Gordon operator
`(1 / √(-g)) (∂_μ + η χ_μ) (√(-g) g^{μν} (∂_ν - η χ_ν) Ψ)` (Eq. `(KG-oscillator2)`). -/
def trivialGodelKGOscIIOp (α η : ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (p : Fin 4 → ℝ) : ℂ :=
  (Real.sqrt (-(trivialGodelCovMatrix α (p 1)).det) : ℂ)⁻¹ * ∑ μ : Fin 4, (coordPartialDeriv μ
    (fun q ↦ (Real.sqrt (-(trivialGodelCovMatrix α (q 1)).det) : ℂ) * ∑ ν : Fin 4,
      (trivialGodelContraMatrix α (q 1) μ ν : ℂ) * (coordPartialDeriv ν Ψ q -
        (η * trivialGodelOscIIChi q ν : ℂ) * Ψ q)) p + (η * trivialGodelOscIIChi p μ : ℂ) *
    ((Real.sqrt (-(trivialGodelCovMatrix α (p 1)).det) : ℂ) * ∑ ν : Fin 4,
      (trivialGodelContraMatrix α (p 1) μ ν : ℂ) * (coordPartialDeriv ν Ψ p -
        (η * trivialGodelOscIIChi p ν : ℂ) * Ψ p)))
theorem trivialGodelKGOscIIOp_def (α η : ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (p : Fin 4 → ℝ) :
    trivialGodelKGOscIIOp α η Ψ p = (Real.sqrt (-(trivialGodelCovMatrix α (p 1)).det) : ℂ)⁻¹ *
      ∑ μ : Fin 4, (coordPartialDeriv μ (fun q ↦ (Real.sqrt (-(trivialGodelCovMatrix α
        (q 1)).det) : ℂ) * ∑ ν : Fin 4, (trivialGodelContraMatrix α (q 1) μ ν : ℂ) *
          (coordPartialDeriv ν Ψ q - (η * trivialGodelOscIIChi q ν : ℂ) * Ψ q)) p +
        (η * trivialGodelOscIIChi p μ : ℂ) * ((Real.sqrt (-(trivialGodelCovMatrix α
          (p 1)).det) : ℂ) * ∑ ν : Fin 4, (trivialGodelContraMatrix α (p 1) μ ν : ℂ) *
            (coordPartialDeriv ν Ψ p - (η * trivialGodelOscIIChi p ν : ℂ) * Ψ p))) :=
  trivialGodelKGOscIIOp.eq_1 α η Ψ p
theorem trivialGodelKGOscIIOp_eta_zero (α : ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (p : Fin 4 → ℝ) :
    trivialGodelKGOscIIOp α 0 Ψ p = trivialGodelKGOp α Ψ p := by
  simp [trivialGodelKGOscIIOp_def, trivialGodelKGOp_def]

private def oscIIFlux (α η : ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (q : Fin 4 → ℝ) (μ : Fin 4) : ℂ :=
  ∑ ν : Fin 4, (trivialGodelContraMatrix α (q 1) μ ν : ℂ) *
    (coordPartialDeriv ν Ψ q - (η * trivialGodelOscIIChi q ν : ℂ) * Ψ q)
private lemma kgOscIIOp_eq_sum (α η : ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (p : Fin 4 → ℝ) :
    trivialGodelKGOscIIOp α η Ψ p = ∑ μ : Fin 4, (coordPartialDeriv μ
      (fun q ↦ oscIIFlux α η Ψ q μ) p + (η * trivialGodelOscIIChi p μ : ℂ) *
        oscIIFlux α η Ψ p μ) := by
  simp only [trivialGodelKGOscIIOp_def, oscIIFlux, sqrt_neg_trivialGodel_det, inv_one, one_mul]
private lemma oscIIFlux_apply (α η : ℝ) (Ψ : (Fin 4 → ℝ) → ℂ) (q : Fin 4 → ℝ) :
    oscIIFlux α η Ψ q 0 = ((α ^ 2 * (q 1) ^ 2 - 1 : ℝ) : ℂ) * coordPartialDeriv 0 Ψ q -
        ((α * q 1 : ℝ) : ℂ) * coordPartialDeriv 2 Ψ q ∧
      oscIIFlux α η Ψ q 1 = coordPartialDeriv 1 Ψ q - (η * q 1 : ℂ) * Ψ q ∧
      oscIIFlux α η Ψ q 2 = -((α * q 1 : ℝ) : ℂ) * coordPartialDeriv 0 Ψ q +
        coordPartialDeriv 2 Ψ q ∧ oscIIFlux α η Ψ q 3 = coordPartialDeriv 3 Ψ q := by
  simp [oscIIFlux, Fin.sum_univ_four, trivialGodelContraMatrix_eq, trivialGodelOscIIChi_def]; ring

/-- Expansion of the deformed 4D Klein–Gordon operator for any `C²` wave function `Ψ`. -/
theorem trivialGodelKGOscIIOp_eq_of_contDiffAt (α η : ℝ) {Ψ : (Fin 4 → ℝ) → ℂ} {p : Fin 4 → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ p) :
    trivialGodelKGOscIIOp α η Ψ p =
      ((α ^ 2 * (p 1) ^ 2 - 1 : ℝ) : ℂ) * coordPartialDeriv 0 (coordPartialDeriv 0 Ψ) p -
        (2 * α * p 1 : ℂ) * coordPartialDeriv 0 (coordPartialDeriv 2 Ψ) p +
        (coordPartialDeriv 1 (coordPartialDeriv 1 Ψ) p - ((η ^ 2 * (p 1) ^ 2 + η : ℝ) : ℂ) *
          Ψ p) + coordPartialDeriv 2 (coordPartialDeriv 2 Ψ) p +
        coordPartialDeriv 3 (coordPartialDeriv 3 Ψ) p := by
  have hd (ν : Fin 4) : DifferentiableAt ℝ (coordPartialDeriv ν Ψ) p :=
    (((hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)).congr_of_eventuallyEq (coordPartialDeriv_ev_fderiv hΨ ν)
  have h1 : coordPartialDeriv 1 (fun q ↦ oscIIFlux α η Ψ q 1) p +
      (η * trivialGodelOscIIChi p 1 : ℂ) * oscIIFlux α η Ψ p 1 = coordPartialDeriv 1
        (coordPartialDeriv 1 Ψ) p - ((η ^ 2 * (p 1) ^ 2 + η : ℝ) : ℂ) * Ψ p := by
    have hd1 := ((diffAt_upd (hd 1) 1).hasDerivAt.sub
      ((hasDerivAt_ofReal ((hasDerivAt_id (p 1)).const_mul η)).mul
        (diffAt_upd (hΨ.differentiableAt (by norm_num)) 1).hasDerivAt)).deriv
    simp only [id_eq] at hd1; rw [coordPartialDeriv_def]
    simp_rw [(oscIIFlux_apply α η Ψ _).2.1, Function.update_self]
    rw [show (fun s : ℝ ↦ coordPartialDeriv 1 Ψ (Function.update p 1 s) - (η * s : ℂ) *
        Ψ (Function.update p 1 s)) = (fun s ↦ coordPartialDeriv 1 Ψ (Function.update p 1 s)) -
        (fun s ↦ ((η * s : ℝ) : ℂ)) * (fun s ↦ Ψ (Function.update p 1 s)) from
      funext fun s ↦ by simp, hd1]
    simp [Function.update_eq_self, coordPartialDeriv_def, trivialGodelOscIIChi_def]; ring
  have hl (μ : Fin 4) (c₀ c₂ : ℂ) (h : ∀ s, oscIIFlux α η Ψ (Function.update p μ s) μ =
      c₀ * coordPartialDeriv 0 Ψ (Function.update p μ s) +
        c₂ * coordPartialDeriv 2 Ψ (Function.update p μ s)) :
      coordPartialDeriv μ (fun q ↦ oscIIFlux α η Ψ q μ) p =
        c₀ * coordPartialDeriv μ (coordPartialDeriv 0 Ψ) p +
          c₂ * coordPartialDeriv μ (coordPartialDeriv 2 Ψ) p := by
    rw [coordPartialDeriv_congr_update (g := fun q ↦ c₀ * coordPartialDeriv 0 Ψ q +
      c₂ * coordPartialDeriv 2 Ψ q) h, coordPartialDeriv_linear μ c₀ c₂ (hd 0) (hd 2)]
  rw [kgOscIIOp_eq_sum, Fin.sum_univ_four, h1, hl 0 ((α ^ 2 * (p 1) ^ 2 - 1 : ℝ) : ℂ)
      (-((α * p 1 : ℝ) : ℂ)) (fun s ↦ by
        rw [(oscIIFlux_apply α η Ψ _).1, Function.update_of_ne (by decide)]; ring),
    hl 2 (-((α * p 1 : ℝ) : ℂ)) 1 (fun s ↦ by
      rw [(oscIIFlux_apply α η Ψ _).2.2.1, Function.update_of_ne (by decide), one_mul]),
    coordPartialDeriv_congr_update (μ := 3) fun s ↦
      (oscIIFlux_apply α η Ψ (Function.update p 3 s)).2.2.2]
  simp [trivialGodelOscIIChi_def, coordPartialDeriv_comm_of_contDiffAt hΨ 2 0]; ring

/-- Expansion of the 4D Klein–Gordon operator for any `C²` wave function `Ψ` (Eq. `(KG-eq)`). -/
theorem trivialGodelKGOp_eq_of_contDiffAt (α : ℝ) {Ψ : (Fin 4 → ℝ) → ℂ} {p : Fin 4 → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ p) : trivialGodelKGOp α Ψ p =
      ((α ^ 2 * (p 1) ^ 2 - 1 : ℝ) : ℂ) * coordPartialDeriv 0 (coordPartialDeriv 0 Ψ) p -
        (2 * α * p 1 : ℂ) * coordPartialDeriv 0 (coordPartialDeriv 2 Ψ) p +
        coordPartialDeriv 1 (coordPartialDeriv 1 Ψ) p + coordPartialDeriv 2
          (coordPartialDeriv 2 Ψ) p + coordPartialDeriv 3 (coordPartialDeriv 3 Ψ) p := by
  simpa [trivialGodelKGOscIIOp_eta_zero] using trivialGodelKGOscIIOp_eq_of_contDiffAt α 0 hΨ

/-! ### 1. KG-oscillator I: Plane-Wave Separation and Shifted Oscillator (Section 2.1) -/

/-- Plane-wave ansatz `Ψ(t, x, y, z) = exp(i (k_y y + k_z z - E t)) φ(x)` (Eq. `(psi(x))`). -/
def trivialGodelPlaneWave (k_y k_z E : ℝ) (φ : ℝ → ℝ) (p : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k_y * p 2 + k_z * p 3 - E * p 0 : ℝ) : ℂ)) * (φ (p 1) : ℂ)
@[simp, grind =]
theorem trivialGodelPlaneWave_apply (k_y k_z E : ℝ) (φ : ℝ → ℝ) (p : Fin 4 → ℝ) :
    trivialGodelPlaneWave k_y k_z E φ p = Complex.exp (Complex.I *
      ((k_y : ℂ) * (p 2 : ℂ) + (k_z : ℂ) * (p 3 : ℂ) - (E : ℂ) * (p 0 : ℂ))) * (φ (p 1) : ℂ) := by
  rw [trivialGodelPlaneWave.eq_1]; push_cast; rfl
private lemma deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun s : ℝ ↦ (f s : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x; · exact (hasDerivAt_ofReal hf.hasDerivAt).deriv
  have hnc : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (f s : ℂ)) x := fun hc ↦
    hf (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc.hasDerivAt).differentiableAt
  simp [deriv_zero_of_not_differentiableAt, hf, hnc]
private lemma planeWave_deriv_ne_one {μ : Fin 4} (hμ : μ ≠ 1) (k_y k_z E : ℝ) (φ : ℝ → ℝ)
    (p : Fin 4 → ℝ) : coordPartialDeriv μ (trivialGodelPlaneWave k_y k_z E φ) p =
      (Complex.I * ((![-E, 0, k_y, k_z] μ : ℝ) : ℂ)) * trivialGodelPlaneWave k_y k_z E φ p := by
  let c : ℂ := Complex.I * ((![-E, 0, k_y, k_z] μ : ℝ) : ℂ)
  have harg (s : ℝ) : trivialGodelPlaneWave k_y k_z E φ (Function.update p μ s) =
      trivialGodelPlaneWave k_y k_z E φ p * Complex.exp (c * ((s - p μ : ℝ) : ℂ)) := by
    rw [trivialGodelPlaneWave.eq_1, trivialGodelPlaneWave.eq_1, mul_assoc,
      mul_comm (φ (p 1) : ℂ), ← mul_assoc, ← Complex.exp_add, Function.update_of_ne hμ.symm]
    congr 2; fin_cases μ <;> simp_all [Function.update_self, Function.update_of_ne, c] <;> ring
  have hd : deriv (fun s : ℝ ↦ trivialGodelPlaneWave k_y k_z E φ p *
      Complex.exp (c * ((s - p μ : ℝ) : ℂ))) (p μ) = trivialGodelPlaneWave k_y k_z E φ p * c := by
    simpa [sub_self, Complex.exp_zero] using (((hasDerivAt_ofReal ((hasDerivAt_id (p μ)).sub_const
      (p μ))).const_mul c).cexp.const_mul (trivialGodelPlaneWave k_y k_z E φ p)).deriv
  rw [coordPartialDeriv_def, funext harg, hd]; ring
private lemma planeWave_deriv1 (k_y k_z E : ℝ) (φ : ℝ → ℝ) (p : Fin 4 → ℝ) :
    coordPartialDeriv 1 (trivialGodelPlaneWave k_y k_z E φ) p =
      trivialGodelPlaneWave k_y k_z E (deriv φ) p := by
  rw [coordPartialDeriv_def, show (fun s ↦ trivialGodelPlaneWave k_y k_z E φ
      (Function.update p 1 s)) = fun s ↦ Complex.exp (Complex.I * ((k_y * p 2 + k_z * p 3 -
        E * p 0 : ℝ) : ℂ)) * (φ s : ℂ) from funext fun s ↦ by
    rw [trivialGodelPlaneWave.eq_1]; simp [Function.update_self, Function.update_of_ne]]
  simp only [deriv_const_mul_field', deriv_ofReal_comp, trivialGodelPlaneWave.eq_1]
/-- Factorization identity `(∂_x + η x)(∂_x - η x) φ = φ'' - (η² x² + η) φ`. -/
theorem oscII_x_factor_eq (η : ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hφ' : Differentiable ℝ (deriv φ)) (x : ℝ) :
    deriv (fun y : ℝ ↦ deriv φ y - η * y * φ y) x + η * x * (deriv φ x - η * x * φ x) =
      deriv (deriv φ) x - (η ^ 2 * x ^ 2 + η) * φ x := by
  have hd := ((hφ' x).hasDerivAt.sub
    (((hasDerivAt_id x).const_mul η).mul (hφ x).hasDerivAt)).deriv
  simp only [id_eq] at hd
  rw [show (fun y : ℝ ↦ deriv φ y - η * y * φ y) = deriv φ - (fun y ↦ η * y) * φ from
    funext fun y ↦ by simp, hd]
  simp; ring
private lemma kgOscII_planeWave_formula (α η k_y k_z E : ℝ) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hη : η = 0 ∨ Differentiable ℝ (deriv φ)) (p : Fin 4 → ℝ) :
    trivialGodelKGOscIIOp α η (trivialGodelPlaneWave k_y k_z E φ) p =
      Complex.exp (Complex.I * ((k_y * p 2 + k_z * p 3 - E * p 0 : ℝ) : ℂ)) *
        ((deriv (deriv φ) (p 1) - (((α * E) ^ 2 + η ^ 2) * (p 1) ^ 2 +
          2 * (α * E) * k_y * (p 1) - (E ^ 2 - k_y ^ 2 - k_z ^ 2 - η)) * φ (p 1) : ℝ) : ℂ) := by
  let Ψ := trivialGodelPlaneWave k_y k_z E φ
  let ph := Complex.exp (Complex.I * ((k_y * p 2 + k_z * p 3 - E * p 0 : ℝ) : ℂ))
  have hd {μ : Fin 4} (hμ : μ ≠ 1) (q) := planeWave_deriv_ne_one hμ k_y k_z E φ q
  have hc (μ : Fin 4) (c : ℂ) (h : ∀ s, oscIIFlux α η Ψ (Function.update p μ s) μ =
      c * Ψ (Function.update p μ s)) :
      coordPartialDeriv μ (fun q ↦ oscIIFlux α η Ψ q μ) p = c * coordPartialDeriv μ Ψ p := by
    rw [coordPartialDeriv_congr_update (g := fun q ↦ c * Ψ q) h]
    simp only [coordPartialDeriv_def, deriv_const_mul_field']
  have h1 : coordPartialDeriv 1 (fun q ↦ oscIIFlux α η Ψ q 1) p +
      (η * trivialGodelOscIIChi p 1 : ℂ) * oscIIFlux α η Ψ p 1 =
      ph * ((deriv (deriv φ) (p 1) - (η ^ 2 * (p 1) ^ 2 + η) * φ (p 1) : ℝ) : ℂ) := by
    rw [coordPartialDeriv_congr_update (g := fun q ↦ ph * ((deriv φ (q 1) - η * q 1 *
        φ (q 1) : ℝ) : ℂ)) fun s ↦ by
      rw [(oscIIFlux_apply α η Ψ _).2.1, planeWave_deriv1]; simp [Ψ, ph, Function.update_of_ne]
      ring, coordPartialDeriv_def]; simp only [Function.update_self, deriv_const_mul_field']
    rw [deriv_ofReal_comp, (oscIIFlux_apply α η Ψ p).2.1, planeWave_deriv1]
    simp only [Ψ, trivialGodelPlaneWave.eq_1, trivialGodelOscIIChi_def, ↓reduceIte, ph]
    rw [← hη.elim (fun h ↦ by simp [h]) (fun h' ↦ oscII_x_factor_eq η hφ h' (p 1))]
    push_cast; ring
  rw [kgOscIIOp_eq_sum, Fin.sum_univ_four, h1,
    hc 0 (((α ^ 2 * (p 1) ^ 2 - 1 : ℝ) : ℂ) * (Complex.I * (-E : ℂ)) -
      ((α * p 1 : ℝ) : ℂ) * (Complex.I * (k_y : ℂ))) (fun s ↦ by
        rw [(oscIIFlux_apply α η Ψ _).1, Function.update_of_ne (by decide), hd (by decide),
          hd (by decide)]; simp [Ψ]; ring),
    hc 2 (-((α * p 1 : ℝ) : ℂ) * (Complex.I * (-E : ℂ)) + Complex.I * (k_y : ℂ)) (fun s ↦ by
      rw [(oscIIFlux_apply α η Ψ _).2.2.1, Function.update_of_ne (by decide), hd (by decide),
        hd (by decide)]; simp [Ψ]; ring),
    hc 3 (Complex.I * (k_z : ℂ)) (fun s ↦ by
      rw [(oscIIFlux_apply α η Ψ _).2.2.2, hd (by decide)]; simp [Ψ]),
    hd (by decide : (0 : Fin 4) ≠ 1), hd (by decide : (2 : Fin 4) ≠ 1),
    hd (by decide : (3 : Fin 4) ≠ 1)]
  simp [trivialGodelOscIIChi_def, ph]; ring_nf; simp [Complex.I_sq]; ring
private lemma planeWave_ode_iff_4d (m k_y k_z E : ℝ) (φ : ℝ → ℝ) (F : (Fin 4 → ℝ) → ℂ)
    (G : ℝ → ℝ) (hF : ∀ p : Fin 4 → ℝ, F p = Complex.exp (Complex.I * ((k_y * p 2 + k_z * p 3 -
      E * p 0 : ℝ) : ℂ)) * ((deriv (deriv φ) (p 1) - (G (p 1) -
        (E ^ 2 - k_y ^ 2 - k_z ^ 2)) * φ (p 1) : ℝ) : ℂ)) :
    (∀ p : Fin 4 → ℝ, F p = (m ^ 2 : ℂ) * trivialGodelPlaneWave k_y k_z E φ p) ↔
      (∀ x : ℝ, deriv (deriv φ) x - G x * φ x = (m ^ 2 + k_y ^ 2 + k_z ^ 2 - E ^ 2) * φ x) := by
  refine ⟨fun hp x ↦ ?_, fun hx p ↦ ?_⟩
  · have hpx := hp ![0, x, 0, 0]; rw [hF, trivialGodelPlaneWave.eq_1] at hpx
    simp at hpx; norm_cast at hpx; linarith
  · rw [hF p, trivialGodelPlaneWave.eq_1, show deriv (deriv φ) (p 1) - (G (p 1) -
      (E ^ 2 - k_y ^ 2 - k_z ^ 2)) * φ (p 1) = m ^ 2 * φ (p 1) by linear_combination hx (p 1)]
    push_cast; ring
/-- **Plane-wave separation theorem (Eq. `(KG-eq)` ↔ Eq. `(1D-KG-oscillator)`)**. -/
theorem trivialGodelKGOp_planeWave_eq_iff (α m k_y k_z E : ℝ) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) :
    (∀ p : Fin 4 → ℝ, trivialGodelKGOp α (trivialGodelPlaneWave k_y k_z E φ) p =
        (m ^ 2 : ℂ) * trivialGodelPlaneWave k_y k_z E φ p) ↔
      (∀ x : ℝ, deriv (deriv φ) x - ((α * E) ^ 2 * x ^ 2 + 2 * (α * E) * k_y * x) * φ x =
        (m ^ 2 + k_y ^ 2 + k_z ^ 2 - E ^ 2) * φ x) :=
  planeWave_ode_iff_4d m k_y k_z E φ _ _ fun p ↦ (trivialGodelKGOscIIOp_eta_zero α _ p).symm.trans
    (by simpa using kgOscII_planeWave_formula α 0 k_y k_z E hφ (Or.inl rfl) p)
/-- Equivalence between Eqs. `(1D-KG-oscillator)` and `(KG-shifted oscillator)`. -/
theorem trivialGodelOscI_shifted_ode_iff (γ k_y m k_z E : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    deriv (deriv φ) x - (γ ^ 2 * x ^ 2 + 2 * γ * k_y * x) * φ x =
        (m ^ 2 + k_y ^ 2 + k_z ^ 2 - E ^ 2) * φ x ↔
      deriv (deriv φ) x - (γ * x + k_y) ^ 2 * φ x = (m ^ 2 + k_z ^ 2 - E ^ 2) * φ x :=
  ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma deriv_comp_affine_left (c b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ ↦ f (c * y + b)) x = c * deriv f (c * x + b) := by
  rw [deriv_comp_mul_left c (fun u ↦ f (u + b)) x, deriv_comp_add_const, smul_eq_mul]
/-- Affine coordinate change `u = γ x + k_y` (`γ ≠ 0`) relating Eq. `(KG-shifted oscillator)`
and Eq. `(KG-oscillator u)`. -/
theorem trivialGodelOscI_coord_change_iff {γ : ℝ} (hγ : γ ≠ 0) (k_y βtilde : ℝ) (ψ : ℝ → ℝ) :
    (∀ x : ℝ, deriv (deriv fun y : ℝ ↦ ψ (γ * y + k_y)) x -
        (γ * x + k_y) ^ 2 * ψ (γ * x + k_y) = βtilde * ψ (γ * x + k_y)) ↔
      (∀ u : ℝ, deriv (deriv ψ) u - (1 / γ ^ 2) * u ^ 2 * ψ u + (-βtilde / γ ^ 2) * ψ u = 0) := by
  have hd2 x : deriv (deriv fun y : ℝ ↦ ψ (γ * y + k_y)) x =
      γ ^ 2 * deriv (deriv ψ) (γ * x + k_y) := by
    rw [show (deriv fun y : ℝ ↦ ψ (γ * y + k_y)) = fun y ↦ γ * deriv ψ (γ * y + k_y) from
      funext (deriv_comp_affine_left γ k_y ψ), deriv_const_mul_field']
    dsimp only; rw [deriv_comp_affine_left γ k_y (deriv ψ) x]; ring
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  refine ⟨fun hx u ↦ ?_, fun hu x ↦ ?_⟩
  · have h := hx ((u - k_y) / γ)
    rw [hd2, show γ * ((u - k_y) / γ) + k_y = u by field_simp [hγ]; ring] at h
    apply mul_left_cancel₀ hγ2; field_simp [hγ2]; linarith
  · have hm := congrArg (γ ^ 2 * ·) (hu (γ * x + k_y))
    simp only [mul_zero] at hm; field_simp [hγ2] at hm; rw [hd2 x]; linarith

/-! ### 2. KG-oscillator I: Exact Eigenfunctions and Energy Quantization -/

/-- Exact `n`-th spatial eigenfunction `φ_n(x) = ψ_n(γ x + k_y)` for KG-oscillator I. -/
def trivialGodelOscIEigenfun (γ k_y : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.harmonicOscillatorEigenfun (1 / γ ^ 2) n (γ * x + k_y)
@[simp, grind =]
theorem trivialGodelOscIEigenfun_apply (γ k_y : ℝ) (n : ℕ) (x : ℝ) :
    trivialGodelOscIEigenfun γ k_y n x =
      Real.harmonicOscillatorEigenfun (γ ^ 2)⁻¹ n (γ * x + k_y) := by
  rw [trivialGodelOscIEigenfun.eq_1, one_div]
theorem contDiff_trivialGodelOscIEigenfun (γ k_y : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (trivialGodelOscIEigenfun γ k_y n) :=
  (funext (trivialGodelOscIEigenfun.eq_1 γ k_y n) : trivialGodelOscIEigenfun γ k_y n = _) ▸
    (Real.contDiff_harmonicOscillatorEigenfun (1 / γ ^ 2) n).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)
theorem trivialGodelOscI_u_contDiff (γ : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (Real.harmonicOscillatorEigenfun (1 / γ ^ 2) n) :=
  Real.contDiff_harmonicOscillatorEigenfun (1 / γ ^ 2) n
theorem trivialGodelOscI_u_parity (γ : ℝ) (n : ℕ) (u : ℝ) :
    Real.harmonicOscillatorEigenfun (1 / γ ^ 2) n (-u) =
      (-1) ^ n * Real.harmonicOscillatorEigenfun (1 / γ ^ 2) n u :=
  Real.harmonicOscillatorEigenfun_neg (1 / γ ^ 2) n u
theorem trivialGodelOscI_u_integral_mul {γ : ℝ} (hγ : γ ≠ 0) (j k : ℕ) :
    ∫ u : ℝ, Real.harmonicOscillatorEigenfun (1 / γ ^ 2) j u *
        Real.harmonicOscillatorEigenfun (1 / γ ^ 2) k u = if j = k then 1 else 0 :=
  Real.integral_harmonicOscillatorEigenfun_mul (by positivity : 0 < 1 / γ ^ 2) j k
section
open PaperLib
/-- Explicit Hermite polynomial representation matching Eq. `(HO-solution)`. -/
theorem trivialGodelOscI_u_eq_physicistsHermite {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ) (u : ℝ) :
    Real.harmonicOscillatorEigenfun (1 / γ ^ 2) n u =
      (2 ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi) ^ (-1 / 2 : ℝ) *
        (1 / γ ^ 2) ^ (1 / 8 : ℝ) * Real.exp (-(1 / |γ| * u ^ 2 / 2)) *
        Polynomial.aeval ((1 / γ ^ 2) ^ (1 / 4 : ℝ) * u) (Polynomial.physicistsHermite n) := by
  have heq := Real.harmonicOscillatorEigenfun_eq_physicistsHermite
    (by positivity : 0 < 1 / γ ^ 2) n u
  rwa [show (1 / γ ^ 2) ^ (1 / 2 : ℝ) = 1 / |γ| from by
    rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, Real.sqrt_sq_eq_abs, one_div]] at heq
end
/-- The `u`-eigenfunction `ψ_n` solves Eq. `(KG-oscillator u)` with `λ_n = (1 / |γ|) (2n + 1)`. -/
theorem trivialGodelOscI_u_ode {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ) (u : ℝ) :
    deriv (deriv (Real.harmonicOscillatorEigenfun (1 / γ ^ 2) n)) u -
        (1 / γ ^ 2) * u ^ 2 * Real.harmonicOscillatorEigenfun (1 / γ ^ 2) n u +
      (1 / |γ| * (2 * (n : ℝ) + 1)) * Real.harmonicOscillatorEigenfun (1 / γ ^ 2) n u = 0 := by
  have hode := Real.harmonicOscillatorEigenfun_ode (by positivity : 0 < 1 / γ ^ 2) n u
  rw [Real.harmonicOscillatorEigenvalue_def, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv,
    Real.sqrt_sq_eq_abs] at hode; simp only [one_div] at hode ⊢; linarith
/-- Back-substituted `φ_n(x) = ψ_n(γ x + k_y)` solves Eq. `(1D-KG-oscillator)`. -/
theorem trivialGodelOscIEigenfun_ode {γ : ℝ} (hγ : γ ≠ 0) (k_y : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (trivialGodelOscIEigenfun γ k_y n)) x -
        (γ ^ 2 * x ^ 2 + 2 * γ * k_y * x) * trivialGodelOscIEigenfun γ k_y n x =
      (k_y ^ 2 - |γ| * (2 * (n : ℝ) + 1)) * trivialGodelOscIEigenfun γ k_y n x := by
  have hc : |γ| * (2 * (n : ℝ) + 1) / γ ^ 2 = 1 / |γ| * (2 * (n : ℝ) + 1) := by
    rw [← sq_abs γ]; field_simp [abs_ne_zero.mpr hγ]
  have h1 := (trivialGodelOscI_coord_change_iff hγ k_y (-(|γ| * (2 * (n : ℝ) + 1)))
    (Real.harmonicOscillatorEigenfun (1 / γ ^ 2) n)).mpr
      (fun u ↦ by simpa [hc] using trivialGodelOscI_u_ode hγ n u) x
  rw [funext (trivialGodelOscIEigenfun.eq_1 γ k_y n)]; linarith
theorem integrable_trivialGodelOscIEigenfun_mul {γ : ℝ} (hγ : γ ≠ 0) (k_y : ℝ) (j k : ℕ) :
    Integrable (fun x : ℝ ↦
      trivialGodelOscIEigenfun γ k_y j x * trivialGodelOscIEigenfun γ k_y k x) := by
  simpa [trivialGodelOscIEigenfun_apply] using ((Real.integrable_harmonicOscillatorEigenfun_mul
    (by positivity : 0 < 1 / γ ^ 2) j k).comp_add_right k_y).comp_mul_left' hγ
/-- `L²(ℝ)`-orthogonality and norm `1 / |γ|` of `trivialGodelOscIEigenfun γ k_y n`. -/
theorem integral_trivialGodelOscIEigenfun_mul {γ : ℝ} (hγ : γ ≠ 0) (k_y : ℝ) (j k : ℕ) :
    ∫ x : ℝ, trivialGodelOscIEigenfun γ k_y j x * trivialGodelOscIEigenfun γ k_y k x =
      if j = k then 1 / |γ| else 0 := by
  simp only [trivialGodelOscIEigenfun.eq_1]
  rw [Measure.integral_comp_mul_left (fun y : ℝ ↦ Real.harmonicOscillatorEigenfun (1 / γ ^ 2) j
      (y + k_y) * Real.harmonicOscillatorEigenfun (1 / γ ^ 2) k (y + k_y)) γ,
    MeasureTheory.integral_add_right_eq_self (fun y : ℝ ↦
      Real.harmonicOscillatorEigenfun (1 / γ ^ 2) j y *
        Real.harmonicOscillatorEigenfun (1 / γ ^ 2) k y) k_y,
    Real.integral_harmonicOscillatorEigenfun_mul (by positivity : 0 < 1 / γ ^ 2) j k, smul_eq_mul]
  split_ifs <;> simp [abs_inv, one_div]
theorem integral_trivialGodelOscIEigenfun_sq {γ : ℝ} (hγ : γ ≠ 0) (k_y : ℝ) (n : ℕ) :
    ∫ x : ℝ, (trivialGodelOscIEigenfun γ k_y n x) ^ 2 = 1 / |γ| := by
  simpa only [pow_two, ite_true] using integral_trivialGodelOscIEigenfun_mul hγ k_y n n

/-- Positive energy branch `E_+` of Eq. `(Sec2a1)`. -/
def trivialGodelOscIEnergyPos (α m k_z : ℝ) (n : ℕ) : ℝ :=
  α * ((n : ℝ) + 1 / 2) + Real.sqrt (α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2)
theorem trivialGodelOscIEnergyPos_def (α m k_z : ℝ) (n : ℕ) : trivialGodelOscIEnergyPos α m k_z n =
    α * ((n : ℝ) + 1 / 2) + Real.sqrt (α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2) :=
  trivialGodelOscIEnergyPos.eq_1 α m k_z n
/-- Negative energy branch `E_-` of Eq. `(Sec2a2)`. -/
def trivialGodelOscIEnergyNeg (α m k_z : ℝ) (n : ℕ) : ℝ :=
  -α * ((n : ℝ) + 1 / 2) - Real.sqrt (α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2)
theorem trivialGodelOscIEnergyNeg_def (α m k_z : ℝ) (n : ℕ) : trivialGodelOscIEnergyNeg α m k_z n =
    -α * ((n : ℝ) + 1 / 2) - Real.sqrt (α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2) :=
  trivialGodelOscIEnergyNeg.eq_1 α m k_z n
/-- Sharp energy branch valid for all `α ≠ 0` (`s = 1` gives `E > 0`, `s = -1` gives `E < 0`). -/
def trivialGodelOscIEnergySharp (α m k_z s : ℝ) (n : ℕ) : ℝ :=
  s * (|α| * ((n : ℝ) + 1 / 2) + Real.sqrt (α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2))
theorem trivialGodelOscIEnergySharp_def (α m k_z s : ℝ) (n : ℕ) :
    trivialGodelOscIEnergySharp α m k_z s n = s * (|α| * ((n : ℝ) + 1 / 2) +
      Real.sqrt (α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2)) :=
  trivialGodelOscIEnergySharp.eq_1 α m k_z s n
theorem trivialGodelOscIEnergySharp_pos_eq {α m k_z : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    trivialGodelOscIEnergySharp α m k_z 1 n = trivialGodelOscIEnergyPos α m k_z n := by
  rw [trivialGodelOscIEnergySharp_def, trivialGodelOscIEnergyPos_def, abs_of_nonneg hα, one_mul]
theorem trivialGodelOscIEnergySharp_neg_eq {α m k_z : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    trivialGodelOscIEnergySharp α m k_z (-1) n = trivialGodelOscIEnergyNeg α m k_z n := by
  rw [trivialGodelOscIEnergySharp_def, trivialGodelOscIEnergyNeg_def, abs_of_nonneg hα]; ring
theorem trivialGodelOscIEnergyPos_pos {α : ℝ} (hα : 0 < α) (m k_z : ℝ) (n : ℕ) :
    0 < trivialGodelOscIEnergyPos α m k_z n := by rw [trivialGodelOscIEnergyPos_def]; positivity
theorem trivialGodelOscIEnergyNeg_neg {α : ℝ} (hα : 0 < α) (m k_z : ℝ) (n : ℕ) :
    trivialGodelOscIEnergyNeg α m k_z n < 0 := by
  rw [trivialGodelOscIEnergyNeg_def]; linarith [show 0 < α * ((n : ℝ) + 1 / 2) by positivity,
    Real.sqrt_nonneg (α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2)]
theorem trivialGodelOscIEnergyPos_sq_eq (α m k_z : ℝ) (n : ℕ) :
    trivialGodelOscIEnergyPos α m k_z n ^ 2 -
      α * trivialGodelOscIEnergyPos α m k_z n * (2 * (n : ℝ) + 1) - (m ^ 2 + k_z ^ 2) = 0 := by
  rw [trivialGodelOscIEnergyPos_def]
  linear_combination Real.sq_sqrt
    (by positivity : 0 ≤ α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2)
theorem trivialGodelOscIEnergyNeg_sq_eq (α m k_z : ℝ) (n : ℕ) :
    trivialGodelOscIEnergyNeg α m k_z n ^ 2 +
      α * trivialGodelOscIEnergyNeg α m k_z n * (2 * (n : ℝ) + 1) - (m ^ 2 + k_z ^ 2) = 0 := by
  rw [trivialGodelOscIEnergyNeg_def]
  linear_combination Real.sq_sqrt
    (by positivity : 0 ≤ α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2)
private lemma oscI_quant_iff_quad {α E : ℝ} (hα : α ≠ 0) (hE : E ≠ 0) (m k_z : ℝ) (n : ℕ) :
    (m ^ 2 + k_z ^ 2 - E ^ 2) / (α ^ 2 * E ^ 2) = -(1 / |α * E|) * (2 * (n : ℝ) + 1) ↔
      E ^ 2 - |α| * |E| * (2 * (n : ℝ) + 1) - (m ^ 2 + k_z ^ 2) = 0 := by
  have hm : -(1 / |α * E|) * (2 * (n : ℝ) + 1) * (α ^ 2 * E ^ 2) =
      -|α| * |E| * (2 * (n : ℝ) + 1) := by
    rw [abs_mul α E, show α ^ 2 * E ^ 2 = (|α| * |E|) ^ 2 by rw [mul_pow, sq_abs, sq_abs]]
    field_simp [abs_ne_zero.mpr hα, abs_ne_zero.mpr hE]
  rw [div_eq_iff (by positivity : α ^ 2 * E ^ 2 ≠ 0), hm]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Sharp energy quantization equivalence valid for **all** `α ≠ 0` (`s = ±1`). -/
theorem trivialGodelOscIEnergySharp_quantization_iff {α : ℝ} (hα : α ≠ 0) (m k_z : ℝ) (n : ℕ)
    {E : ℝ} (hE : E ≠ 0) :
    (m ^ 2 + k_z ^ 2 - E ^ 2) / (α ^ 2 * E ^ 2) = -(1 / |α * E|) * (2 * (n : ℝ) + 1) ↔
      E = trivialGodelOscIEnergySharp α m k_z 1 n ∨
        E = trivialGodelOscIEnergySharp α m k_z (-1) n := by
  rw [oscI_quant_iff_quad hα hE, trivialGodelOscIEnergySharp_def,
    trivialGodelOscIEnergySharp_def]
  set R := Real.sqrt (α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2)
  have hR : R ^ 2 = |α| ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2 := by
    rw [sq_abs]; exact Real.sq_sqrt (by positivity)
  have hpos : 0 < |α| * ((n : ℝ) + 1 / 2) + R := by positivity
  refine ⟨fun hq ↦ ?_, ?_⟩
  · rw [← sq_abs E] at hq
    have hEa : |E| = |α| * ((n : ℝ) + 1 / 2) + R := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (|E| - |α| * ((n : ℝ) + 1 / 2)) ^ 2 = R ^ 2 by
        rw [hR]; linear_combination hq) with h | h; · linarith
      have : |α| * ((n : ℝ) + 1 / 2) ≤ R := Real.le_sqrt_of_sq_le
        (show (|α| * ((n : ℝ) + 1 / 2)) ^ 2 ≤ α ^ 2 * ((n : ℝ) + 1 / 2) ^ 2 + m ^ 2 + k_z ^ 2 by
          rw [mul_pow, sq_abs]; nlinarith [sq_nonneg m, sq_nonneg k_z])
      exact absurd (by linarith : |E| ≤ 0) (not_le.mpr (abs_pos.mpr hE))
    exact ((abs_eq hpos.le).mp hEa).imp (fun h ↦ by linarith) (fun h ↦ by linarith)
  · rintro (rfl | rfl) <;> [rw [one_mul, abs_of_pos hpos];
      rw [abs_of_neg (by linarith : (-1 : ℝ) * _ < 0)]] <;> linear_combination hR
/-- Exact energy quantization equivalence of Section 2.1 (`α > 0`, Eqs. `(Sec2a1)`–`(Sec2a2)`). -/
theorem trivialGodelOscIEnergy_quantization_iff {α : ℝ} (hα : 0 < α) (m k_z : ℝ) (n : ℕ)
    {E : ℝ} (hE : E ≠ 0) :
    (m ^ 2 + k_z ^ 2 - E ^ 2) / (α ^ 2 * E ^ 2) = -(1 / |α * E|) * (2 * (n : ℝ) + 1) ↔
      E = trivialGodelOscIEnergyPos α m k_z n ∨ E = trivialGodelOscIEnergyNeg α m k_z n := by
  rw [trivialGodelOscIEnergySharp_quantization_iff hα.ne' m k_z n hE,
    trivialGodelOscIEnergySharp_pos_eq hα.le, trivialGodelOscIEnergySharp_neg_eq hα.le]
/-- Complete 4D Klein–Gordon eigenstates `Ψ_n` for KG-oscillator I (`α > 0`, `n : ℕ`). -/
theorem trivialGodelOscI_kg_eigenstate {α : ℝ} (hα : 0 < α) (m k_y k_z : ℝ) (n : ℕ)
    (bPos : Bool) :
    let E := if bPos then trivialGodelOscIEnergyPos α m k_z n
      else trivialGodelOscIEnergyNeg α m k_z n
    let φ := trivialGodelOscIEigenfun (α * E) k_y n
    ∀ p : Fin 4 → ℝ, trivialGodelKGOp α (trivialGodelPlaneWave k_y k_z E φ) p =
      (m ^ 2 : ℂ) * trivialGodelPlaneWave k_y k_z E φ p := by
  intro E φ
  have hE : E ≠ 0 := by
    dsimp only [E]; split_ifs
    exacts [(trivialGodelOscIEnergyPos_pos hα m k_z n).ne',
      (trivialGodelOscIEnergyNeg_neg hα m k_z n).ne]
  have hq := (trivialGodelOscIEnergy_quantization_iff hα m k_z n hE).mpr
    (by dsimp only [E]; split_ifs <;> simp)
  rw [oscI_quant_iff_quad hα.ne' hE] at hq
  rw [trivialGodelKGOp_planeWave_eq_iff α m k_y k_z E
    ((contDiff_trivialGodelOscIEigenfun (α * E) k_y n).differentiable (by simp))]
  intro x; rw [show m ^ 2 + k_y ^ 2 + k_z ^ 2 - E ^ 2 = k_y ^ 2 - |α * E| * (2 * (n : ℝ) + 1) by
    rw [abs_mul]; linarith]; exact trivialGodelOscIEigenfun_ode (mul_ne_zero hα.ne' hE) k_y n x
/-- **Sign-of-`α` counterexample (`α < 0`)**: literal `Sec2a1` and `Sec2a2` formulas fail the
eigenvalue quantization condition when `α < 0` (`α = -1, m = 1, k_z = 0, n = 0`). -/
theorem trivialGodelOscIEnergy_alpha_neg_counterexample :
    let α : ℝ := -1; let m : ℝ := 1; let k_z : ℝ := 0; let n : ℕ := 0
    let Ep := trivialGodelOscIEnergyPos α m k_z n; let En := trivialGodelOscIEnergyNeg α m k_z n
    α < 0 ∧ Ep ≠ 0 ∧ En ≠ 0 ∧
      (m ^ 2 + k_z ^ 2 - Ep ^ 2) / (α ^ 2 * Ep ^ 2) ≠ -(1 / |α * Ep|) * (2 * (n : ℝ) + 1) ∧
      (m ^ 2 + k_z ^ 2 - En ^ 2) / (α ^ 2 * En ^ 2) ≠ -(1 / |α * En|) * (2 * (n : ℝ) + 1) := by
  intro α m k_z n Ep En
  have hsqrt : (1 / 2 : ℝ) < Real.sqrt ((-1 : ℝ) ^ 2 * ((0 : ℕ) + 1 / 2) ^ 2 + 1 ^ 2 + 0 ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hEp : 0 < Ep := by dsimp [Ep, α, m, k_z, n]; rw [trivialGodelOscIEnergyPos_def]; linarith
  have hEn : En < 0 := by dsimp [En, α, m, k_z, n]; rw [trivialGodelOscIEnergyNeg_def]; linarith
  refine ⟨by norm_num, hEp.ne', hEn.ne, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq := trivialGodelOscIEnergyPos_sq_eq α m k_z n
    rw [oscI_quant_iff_quad (by norm_num) hEp.ne', abs_neg, abs_one, one_mul, abs_of_pos hEp] at h
    dsimp [α, m, k_z, n] at hsq h; norm_num at hsq h; linarith
  · have hsq := trivialGodelOscIEnergyNeg_sq_eq α m k_z n
    rw [oscI_quant_iff_quad (by norm_num) hEn.ne, abs_neg, abs_one, one_mul, abs_of_neg hEn] at h
    dsimp [α, m, k_z, n] at hsq h; norm_num at hsq h; linarith

/-! ### 3. KG-oscillator II: Deformed Plane-Wave Reduction and Eigenfunctions (Section 2.2) -/

/-- **Plane-wave separation theorem for KG-oscillator II
(Eq. `(KG-oscillator2)` ↔ Eq. `(KG-oscillator3)`)**. -/
theorem trivialGodelKGOscIIOp_planeWave_eq_iff (α η m k_y k_z E : ℝ) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ)) :
    (∀ p : Fin 4 → ℝ, trivialGodelKGOscIIOp α η (trivialGodelPlaneWave k_y k_z E φ) p =
        (m ^ 2 : ℂ) * trivialGodelPlaneWave k_y k_z E φ p) ↔
      (∀ x : ℝ, deriv (deriv φ) x - (((α * E) ^ 2 + η ^ 2) * x ^ 2 + 2 * (α * E) * k_y * x) *
          φ x = (m ^ 2 + k_y ^ 2 + k_z ^ 2 - E ^ 2 + η) * φ x) :=
  (planeWave_ode_iff_4d m k_y k_z E φ _ (fun x ↦ ((α * E) ^ 2 + η ^ 2) * x ^ 2 +
    2 * (α * E) * k_y * x + η) (fun p ↦ by
      rw [kgOscII_planeWave_formula α η k_y k_z E hφ (Or.inr hφ') p]; congr 3; ring)).trans
    ⟨fun h x ↦ by linear_combination h x, fun h x ↦ by linear_combination h x⟩
/-- Exact `n`-th `L²(ℝ)`-orthonormal eigenfunction of Eq. `(KG-oscillator3)`. -/
def trivialGodelOscIIEigenfun (γ η k_y : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.harmonicOscillatorEigenfun (γ ^ 2 + η ^ 2) n (x + (γ * k_y) / (γ ^ 2 + η ^ 2))
@[simp, grind =]
theorem trivialGodelOscIIEigenfun_apply (γ η k_y : ℝ) (n : ℕ) (x : ℝ) :
    trivialGodelOscIIEigenfun γ η k_y n x =
      Real.harmonicOscillatorEigenfun (γ ^ 2 + η ^ 2) n (x + γ * k_y / (γ ^ 2 + η ^ 2)) :=
  trivialGodelOscIIEigenfun.eq_1 γ η k_y n x
theorem contDiff_trivialGodelOscIIEigenfun (γ η k_y : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (trivialGodelOscIIEigenfun γ η k_y n) :=
  (funext (trivialGodelOscIIEigenfun.eq_1 γ η k_y n) : trivialGodelOscIIEigenfun γ η k_y n = _) ▸
    (Real.contDiff_harmonicOscillatorEigenfun (γ ^ 2 + η ^ 2) n).comp
      (contDiff_id.add contDiff_const)
theorem trivialGodelOscIIEigenfun_ode {γ η : ℝ} (hω : γ ≠ 0 ∨ η ≠ 0) (k_y : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (trivialGodelOscIIEigenfun γ η k_y n)) x -
        ((γ ^ 2 + η ^ 2) * x ^ 2 + 2 * γ * k_y * x) * trivialGodelOscIIEigenfun γ η k_y n x =
      (-(Real.sqrt (γ ^ 2 + η ^ 2) * (2 * (n : ℝ) + 1)) +
          (γ * k_y) ^ 2 / (γ ^ 2 + η ^ 2)) * trivialGodelOscIIEigenfun γ η k_y n x := by
  have hω2 : 0 < γ ^ 2 + η ^ 2 := by rcases hω with h | h <;> positivity
  let shift := (γ * k_y) / (γ ^ 2 + η ^ 2)
  let ψ := Real.harmonicOscillatorEigenfun (γ ^ 2 + η ^ 2) n
  have hode := Real.harmonicOscillatorEigenfun_ode hω2 n (x + shift)
  rw [Real.harmonicOscillatorEigenvalue_def, ← Real.sqrt_eq_rpow] at hode
  have hsq : (γ ^ 2 + η ^ 2) * (x + shift) ^ 2 =
      (γ ^ 2 + η ^ 2) * x ^ 2 + 2 * γ * k_y * x + (γ * k_y) ^ 2 / (γ ^ 2 + η ^ 2) := by
    dsimp only [shift]; field_simp [hω2.ne']; ring
  rw [funext (trivialGodelOscIIEigenfun.eq_1 γ η k_y n), show (deriv fun y ↦ ψ (y + shift)) =
    fun y ↦ deriv ψ (y + shift) from funext (deriv_comp_add_const ψ shift),
    deriv_comp_add_const (deriv ψ) shift x]; linear_combination -hode + ψ (x + shift) * hsq
theorem integral_trivialGodelOscIIEigenfun_mul {γ η : ℝ} (hω : γ ≠ 0 ∨ η ≠ 0) (k_y : ℝ)
    (j k : ℕ) :
    ∫ x : ℝ, trivialGodelOscIIEigenfun γ η k_y j x * trivialGodelOscIIEigenfun γ η k_y k x =
      if j = k then 1 else 0 := by
  have hω2 : 0 < γ ^ 2 + η ^ 2 := by rcases hω with h | h <;> positivity
  simp only [trivialGodelOscIIEigenfun.eq_1]
  rw [MeasureTheory.integral_add_right_eq_self (fun y : ℝ ↦
      Real.harmonicOscillatorEigenfun (γ ^ 2 + η ^ 2) j y *
        Real.harmonicOscillatorEigenfun (γ ^ 2 + η ^ 2) k y) ((γ * k_y) / (γ ^ 2 + η ^ 2)),
    Real.integral_harmonicOscillatorEigenfun_mul hω2 j k]
theorem integral_trivialGodelOscIIEigenfun_sq {γ η : ℝ} (hω : γ ≠ 0 ∨ η ≠ 0) (k_y : ℝ)
    (n : ℕ) : ∫ x : ℝ, (trivialGodelOscIIEigenfun γ η k_y n x) ^ 2 = 1 := by
  simpa only [pow_two, ite_true] using integral_trivialGodelOscIIEigenfun_mul hω k_y n n

/-! ### 4. KG-oscillator II: Kummer `₁F₁` Solutions (Eq. `(KG psi 3)`) -/

/-- Kummer parameter `ã = 1/4 - δ² / (4 ω̃³) + ζ / (4 ω̃)` (Eq. `(at)` at `ω̃ = |ω̃| > 0`). -/
def trivialGodelOscIIKummerA (ωtilde δ ζ : ℝ) : ℝ :=
  1 / 4 - δ ^ 2 / (4 * ωtilde ^ 3) + ζ / (4 * ωtilde)
theorem trivialGodelOscIIKummerA_def (ωtilde δ ζ : ℝ) : trivialGodelOscIIKummerA ωtilde δ ζ =
    1 / 4 - δ ^ 2 / (4 * ωtilde ^ 3) + ζ / (4 * ωtilde) :=
  trivialGodelOscIIKummerA.eq_1 ωtilde δ ζ
/-- Kummer parameter `b̃ = 3/4 - δ² / (4 ω̃³) + ζ / (4 ω̃) = ã + 1/2` (Eq. `(KG psi 3)`). -/
def trivialGodelOscIIKummerB (ωtilde δ ζ : ℝ) : ℝ :=
  3 / 4 - δ ^ 2 / (4 * ωtilde ^ 3) + ζ / (4 * ωtilde)
theorem trivialGodelOscIIKummerB_def (ωtilde δ ζ : ℝ) : trivialGodelOscIIKummerB ωtilde δ ζ =
    3 / 4 - δ ^ 2 / (4 * ωtilde ^ 3) + ζ / (4 * ωtilde) :=
  trivialGodelOscIIKummerB.eq_1 ωtilde δ ζ
theorem trivialGodelOscIIKummerB_eq (ωtilde δ ζ : ℝ) :
    trivialGodelOscIIKummerB ωtilde δ ζ = trivialGodelOscIIKummerA ωtilde δ ζ + 1 / 2 := by
  rw [trivialGodelOscIIKummerB_def, trivialGodelOscIIKummerA_def]; ring
/-- Even-branch Kummer `₁F₁` solution in Eq. `(KG psi 3)`. -/
def trivialGodelOscIIKummerEven (ωtilde δ ζ x : ℝ) : ℝ :=
  Real.exp (-ωtilde * x ^ 2 / 2 - δ * x / ωtilde) *
    (Complex.kummerM (trivialGodelOscIIKummerA ωtilde δ ζ : ℂ) (1 / 2 : ℂ)
      (((ωtilde ^ 2 * x + δ) ^ 2 / ωtilde ^ 3 : ℝ) : ℂ)).re
theorem trivialGodelOscIIKummerEven_def (ωtilde δ ζ x : ℝ) :
    trivialGodelOscIIKummerEven ωtilde δ ζ x = Real.exp (-ωtilde * x ^ 2 / 2 - δ * x / ωtilde) *
      (Complex.kummerM (trivialGodelOscIIKummerA ωtilde δ ζ : ℂ) (1 / 2 : ℂ)
        (((ωtilde ^ 2 * x + δ) ^ 2 / ωtilde ^ 3 : ℝ) : ℂ)).re :=
  trivialGodelOscIIKummerEven.eq_1 ωtilde δ ζ x
/-- Odd-branch Kummer `₁F₁` solution in Eq. `(KG psi 3)`. -/
def trivialGodelOscIIKummerOdd (ωtilde δ ζ x : ℝ) : ℝ :=
  Real.exp (-ωtilde * x ^ 2 / 2 - δ * x / ωtilde) * (ωtilde ^ 2 * x + δ) *
    (Complex.kummerM (trivialGodelOscIIKummerB ωtilde δ ζ : ℂ) (3 / 2 : ℂ)
      (((ωtilde ^ 2 * x + δ) ^ 2 / ωtilde ^ 3 : ℝ) : ℂ)).re
theorem trivialGodelOscIIKummerOdd_def (ωtilde δ ζ x : ℝ) :
    trivialGodelOscIIKummerOdd ωtilde δ ζ x = Real.exp (-ωtilde * x ^ 2 / 2 - δ * x / ωtilde) *
      (ωtilde ^ 2 * x + δ) * (Complex.kummerM (trivialGodelOscIIKummerB ωtilde δ ζ : ℂ)
        (3 / 2 : ℂ) (((ωtilde ^ 2 * x + δ) ^ 2 / ωtilde ^ 3 : ℝ) : ℂ)).re :=
  trivialGodelOscIIKummerOdd.eq_1 ωtilde δ ζ x

private lemma pos_add_nat_ne_zero {r : ℝ} (hr : 0 < r) (n : ℕ) : (r : ℂ) + n ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
private lemma kummer_ansatz_ode {ωtilde : ℝ} (hω : 0 < ωtilde) (δ ζ a b u₁ u₀ : ℝ)
    (hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0)
    (hcases : (u₁ = 0 ∧ u₀ = 1 ∧ b = 1 / 2 ∧ 4 * ωtilde * a = ωtilde - δ ^ 2 / ωtilde ^ 2 + ζ)
      ∨ (u₁ = ωtilde ^ 2 ∧ u₀ = δ ∧ b = 3 / 2 ∧
        4 * ωtilde * a = 3 * ωtilde - δ ^ 2 / ωtilde ^ 2 + ζ)) (x : ℝ) :
    let φ : ℝ → ℝ := fun t ↦ Real.exp (-ωtilde * t ^ 2 / 2 - δ * t / ωtilde) * (u₁ * t + u₀) *
      (Complex.kummerM (a : ℂ) (b : ℂ) (((ωtilde ^ 2 * t + δ) ^ 2 / ωtilde ^ 3 : ℝ) : ℂ)).re
    deriv (deriv φ) x - (ωtilde ^ 2 * x ^ 2 + 2 * δ * x) * φ x = ζ * φ x := by
  let u t := ωtilde ^ 2 * t + δ; let s t := u t ^ 2 / ωtilde ^ 3
  let s' t := 2 * u t / ωtilde; let p' t := -u t / ωtilde
  let M := Complex.kummerM (a : ℂ) (b : ℂ)
  have hu t : HasDerivAt u (ωtilde ^ 2) t :=
    (((hasDerivAt_id t).const_mul _).add_const δ).congr_deriv (mul_one _)
  have hs t : HasDerivAt s (s' t) t :=
    (((hu t).pow 2).div_const _).congr_deriv (by dsimp [s']; field_simp [hω.ne'])
  have hs' t : HasDerivAt s' (2 * ωtilde) t :=
    (((hu t).const_mul 2).div_const _).congr_deriv (by field_simp [hω.ne'])
  have hp t : HasDerivAt (fun t ↦ -ωtilde * t ^ 2 / 2 - δ * t / ωtilde) (p' t) t :=
    (((((hasDerivAt_id t).pow 2).const_mul (-ωtilde)).div_const 2).sub
      (((hasDerivAt_id t).const_mul δ).div_const ωtilde)).congr_deriv
      (by dsimp [p', u]; field_simp [hω.ne']; ring)
  have hp' t : HasDerivAt p' (-ωtilde) t := ((hu t).neg.div_const _).congr_deriv
    (by field_simp [hω.ne'])
  let E (t : ℝ) := Complex.exp ((-ωtilde * t ^ 2 / 2 - δ * t / ωtilde : ℝ) : ℂ)
  let U (t : ℝ) := ((u₁ * t + u₀ : ℝ) : ℂ); let N t := M ((s t : ℝ) : ℂ)
  let N' t := (s' t : ℂ) * deriv M ((s t : ℝ) : ℂ)
  let N'' t := ((2 * ωtilde : ℝ) : ℂ) * deriv M ((s t : ℝ) : ℂ) +
    (s' t : ℂ) ^ 2 * deriv (deriv M) ((s t : ℝ) : ℂ)
  have hE t : HasDerivAt E ((p' t : ℂ) * E t) t :=
    (hasDerivAt_ofReal (hp t)).cexp.congr_deriv (by simp [E]; ring)
  have hE' t : HasDerivAt (fun y ↦ (p' y : ℂ) * E y)
      ((((-ωtilde : ℝ) : ℂ) + (p' t : ℂ) ^ 2) * E t) t :=
    ((hasDerivAt_ofReal (hp' t)).mul (hE t)).congr_deriv (by simp; ring)
  have hU t : HasDerivAt U (u₁ : ℂ) t :=
    (hasDerivAt_ofReal (((hasDerivAt_id t).const_mul u₁).add_const u₀)).congr_deriv (by simp)
  have hN t : HasDerivAt N (N' t) t := by
    have hk := (Complex.hasDerivAt_kummerM (a : ℂ) hb ((s t : ℝ) : ℂ)).comp_ofReal
    rw [← (Complex.hasDerivAt_kummerM (a : ℂ) hb ((s t : ℝ) : ℂ)).deriv] at hk
    exact (hk.scomp t (hs t)).congr_deriv (by simp [N', M, Complex.real_smul, mul_comm])
  have hN' t : HasDerivAt N' (N'' t) t := by
    have hd1 : HasDerivAt (deriv M) (deriv (deriv M) ((s t : ℝ) : ℂ)) ((s t : ℝ) : ℂ) := by
      rw [funext (Complex.deriv_kummerM (a : ℂ) hb)]
      exact ((Complex.hasDerivAt_kummerM ((a : ℂ) + 1) (fun n ↦ by
        simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)) _).const_mul
        _).differentiableAt.hasDerivAt
    exact ((hasDerivAt_ofReal (hs' t)).mul (hd1.comp_ofReal.scomp t (hs t))).congr_deriv
      (by dsimp [N'']; simp; ring)
  let Φ t := E t * (U t * N t)
  let Φ' t := (p' t : ℂ) * E t * (U t * N t) + E t * ((u₁ : ℂ) * N t + U t * N' t)
  let Φ'' t := (((-ωtilde : ℝ) : ℂ) + (p' t : ℂ) ^ 2) * E t * (U t * N t) +
    2 * ((p' t : ℂ) * E t) * ((u₁ : ℂ) * N t + U t * N' t) +
    E t * (2 * (u₁ : ℂ) * N' t + U t * N'' t)
  have hΦ t : HasDerivAt Φ (Φ' t) t := ((hE t).mul ((hU t).mul (hN t))).congr_deriv rfl
  have hΦ' t : HasDerivAt Φ' (Φ'' t) t := (((hE' t).mul ((hU t).mul (hN t))).add
    ((hE t).mul (((hN t).const_mul (u₁ : ℂ)).add ((hU t).mul (hN' t))))).congr_deriv
      (by dsimp [Φ'']; ring)
  have halg : (2 * (u₁ : ℂ) * (s' x : ℂ) + U x * ((2 * ωtilde : ℝ) : ℂ) +
        2 * (p' x : ℂ) * U x * (s' x : ℂ) = U x * (4 * ωtilde : ℂ) * ((b : ℂ) - (s x : ℂ))) ∧
      ((((-ωtilde : ℝ) : ℂ) + (p' x : ℂ) ^ 2) * U x + 2 * (p' x : ℂ) * (u₁ : ℂ) +
        U x * ((4 * ωtilde : ℂ) * (a : ℂ)) = ((ωtilde ^ 2 * x ^ 2 + 2 * δ * x + ζ : ℝ) : ℂ) *
          U x) ∧ ((s' x : ℂ) ^ 2 = (4 * ωtilde : ℂ) * ((s x : ℝ) : ℂ)) := by
    rw [show (4 * ωtilde : ℂ) * (a : ℂ) = ((4 * ωtilde * a : ℝ) : ℂ) by push_cast; ring]
    dsimp [s', p', s, U, u]
    rcases hcases with ⟨rfl, rfl, rfl, ha⟩ | ⟨rfl, rfl, rfl, ha⟩ <;>
      · rw [ha]; push_cast; refine ⟨?_, ?_, ?_⟩ <;> field_simp [hω.ne'] <;> ring
  have hΦ_eq : Φ'' x = ((ωtilde ^ 2 * x ^ 2 + 2 * δ * x + ζ : ℝ) : ℂ) * Φ x := by
    have hode := Complex.kummerM_ode (a : ℂ) hb ((s x : ℝ) : ℂ)
    dsimp only [Φ'', Φ, N'', N', N, M]
    linear_combination E x * M ((s x : ℝ) : ℂ) * halg.2.1 + E x * deriv M ((s x : ℝ) : ℂ) *
      halg.1 + E x * U x * deriv (deriv M) ((s x : ℝ) : ℂ) * halg.2.2 +
      E x * U x * (4 * ωtilde : ℂ) * hode
  intro φ; have hre : φ = fun y ↦ (Φ y).re := by
    ext y; dsimp [φ, Φ, E, U, N, s, u]
    rw [← mul_assoc, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [hre, show deriv (fun y : ℝ ↦ (Φ y).re) = fun y ↦ (Φ' y).re from funext fun t ↦
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hΦ t)).deriv, show deriv (fun y : ℝ ↦
      (Φ' y).re) x = (Φ'' x).re from (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hΦ' x)).deriv,
    hΦ_eq, Complex.re_ofReal_mul]; dsimp only; ring
private lemma contDiff_kummer_ansatz (ωtilde δ a b u₁ u₀ : ℝ) (hb : ∀ n : ℕ, (b : ℂ) + n ≠ 0) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp (-ωtilde * x ^ 2 / 2 - δ * x / ωtilde) * (u₁ * x + u₀) *
      (Complex.kummerM (a : ℂ) (b : ℂ) (((ωtilde ^ 2 * x + δ) ^ 2 / ωtilde ^ 3 : ℝ) : ℂ)).re) :=
  ((Real.contDiff_exp.comp (((contDiff_const.mul (contDiff_id.pow 2)).div_const 2).sub
    ((contDiff_const.mul contDiff_id).div_const _))).mul
    ((contDiff_const.mul contDiff_id).add contDiff_const)).mul (Complex.reCLM.contDiff.comp
      (((Complex.analyticOnNhd_kummerM (a : ℂ) hb).contDiff.restrict_scalars ℝ).comp
        (Complex.ofRealCLM.contDiff.comp
          ((((contDiff_const.mul contDiff_id).add contDiff_const).pow 2).div_const _))))
theorem contDiff_trivialGodelOscIIKummerEven (ωtilde δ ζ : ℝ) :
    ContDiff ℝ ⊤ (trivialGodelOscIIKummerEven ωtilde δ ζ) := by
  rw [funext (trivialGodelOscIIKummerEven_def ωtilde δ ζ)]
  simpa using contDiff_kummer_ansatz ωtilde δ (trivialGodelOscIIKummerA ωtilde δ ζ) (1 / 2) 0 1
    (pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 1 / 2))
theorem contDiff_trivialGodelOscIIKummerOdd (ωtilde δ ζ : ℝ) :
    ContDiff ℝ ⊤ (trivialGodelOscIIKummerOdd ωtilde δ ζ) := by
  rw [funext (trivialGodelOscIIKummerOdd_def ωtilde δ ζ)]
  simpa using contDiff_kummer_ansatz ωtilde δ (trivialGodelOscIIKummerB ωtilde δ ζ) (3 / 2)
    (ωtilde ^ 2) δ (pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3 / 2))
/-- **Even Kummer solution ODE**: for `ω̃ > 0`, `trivialGodelOscIIKummerEven` solves Eq.
`(KG-oscillator3)` via `Complex.kummerM_ode`. -/
theorem trivialGodelOscIIKummerEven_ode {ωtilde : ℝ} (hω : 0 < ωtilde) (δ ζ x : ℝ) :
    deriv (deriv (trivialGodelOscIIKummerEven ωtilde δ ζ)) x -
        (ωtilde ^ 2 * x ^ 2 + 2 * δ * x) * trivialGodelOscIIKummerEven ωtilde δ ζ x =
      ζ * trivialGodelOscIIKummerEven ωtilde δ ζ x := by
  rw [funext (trivialGodelOscIIKummerEven_def ωtilde δ ζ)]
  simpa using kummer_ansatz_ode hω δ ζ (trivialGodelOscIIKummerA ωtilde δ ζ) (1 / 2) 0 1
    (pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 1 / 2))
    (Or.inl ⟨rfl, rfl, rfl, by rw [trivialGodelOscIIKummerA_def]; field_simp [hω.ne']⟩) x
/-- **Odd Kummer solution ODE**: for `ω̃ > 0`, `trivialGodelOscIIKummerOdd` solves Eq.
`(KG-oscillator3)` via `Complex.kummerM_ode`. -/
theorem trivialGodelOscIIKummerOdd_ode {ωtilde : ℝ} (hω : 0 < ωtilde) (δ ζ x : ℝ) :
    deriv (deriv (trivialGodelOscIIKummerOdd ωtilde δ ζ)) x -
        (ωtilde ^ 2 * x ^ 2 + 2 * δ * x) * trivialGodelOscIIKummerOdd ωtilde δ ζ x =
      ζ * trivialGodelOscIIKummerOdd ωtilde δ ζ x := by
  rw [funext (trivialGodelOscIIKummerOdd_def ωtilde δ ζ)]
  simpa using kummer_ansatz_ode hω δ ζ (trivialGodelOscIIKummerB ωtilde δ ζ) (3 / 2)
    (ωtilde ^ 2) δ (pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3 / 2))
    (Or.inr ⟨rfl, rfl, rfl, by rw [trivialGodelOscIIKummerB_def]; field_simp [hω.ne']⟩) x
/-- General linear combination `A φ_even + B φ_odd` solves Eq. `(KG-oscillator3)` for `ω̃ > 0`. -/
theorem trivialGodelOscIIKummerSol_ode {ωtilde : ℝ} (hω : 0 < ωtilde) (δ ζ A B x : ℝ) :
    let φ : ℝ → ℝ := fun t ↦ A * trivialGodelOscIIKummerEven ωtilde δ ζ t +
      B * trivialGodelOscIIKummerOdd ωtilde δ ζ t
    deriv (deriv φ) x - (ωtilde ^ 2 * x ^ 2 + 2 * δ * x) * φ x = ζ * φ x := by
  intro φ; have hE := contDiff_trivialGodelOscIIKummerEven ωtilde δ ζ
  have hO := contDiff_trivialGodelOscIIKummerOdd ωtilde δ ζ
  rw [show deriv φ = fun t ↦ A * deriv (trivialGodelOscIIKummerEven ωtilde δ ζ) t +
      B * deriv (trivialGodelOscIIKummerOdd ωtilde δ ζ) t from funext fun t ↦
    (((hE.differentiable (by simp) t).hasDerivAt.const_mul A).add
      ((hO.differentiable (by simp) t).hasDerivAt.const_mul B)).deriv]
  change deriv ((fun t ↦ A * deriv (trivialGodelOscIIKummerEven ωtilde δ ζ) t) +
    fun t ↦ B * deriv (trivialGodelOscIIKummerOdd ωtilde δ ζ) t) x - _ = _
  rw [((((hE.of_le (by simp)).differentiable_deriv_two x).hasDerivAt.const_mul A).add
    (((hO.of_le (by simp)).differentiable_deriv_two x).hasDerivAt.const_mul B)).deriv]
  dsimp only [φ]; linear_combination A * trivialGodelOscIIKummerEven_ode hω δ ζ x +
    B * trivialGodelOscIIKummerOdd_ode hω δ ζ x
/-- Polynomial truncation of `Complex.kummerM (-n) b z` to degree `n` for `n : ℕ`. -/
theorem kummerM_neg_natCast_truncation (n : ℕ) (b z : ℂ) :
    Complex.kummerM (-(n : ℂ)) b z = ∑ k ∈ Finset.range (n + 1),
      (ascPochhammer ℂ k).eval (-(n : ℂ)) / ((ascPochhammer ℂ k).eval b * (k.factorial : ℂ)) *
        z ^ k := by
  have hpn0 (m : ℕ) (h : n < m) : (ascPochhammer ℂ m).eval (-(n : ℂ)) = 0 := by
    induction m with | zero => omega | succ m ih =>
      rw [ascPochhammer_succ_eval]
      if hlt : n < m then rw [ih hlt, zero_mul] else rw [show n = m by omega]; simp
  rw [Complex.kummerM_def]; refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  simp [hpn0 k hk]

/-! ### 5. Truncation Conditions, Unified Energy Equation, and `η = 0` Collapse -/

private lemma kummerParam_trunc_iff {ωtilde : ℝ} (hω : ωtilde ≠ 0) (c δ ζ : ℝ) (n : ℕ) :
    c - δ ^ 2 / (4 * |ωtilde| ^ 3) + ζ / (4 * |ωtilde|) = -(n : ℝ) ↔
      ζ = -(|ωtilde| * (4 * (n : ℝ) + 4 * c)) + δ ^ 2 / ωtilde ^ 2 := by
  have h1 : 4 * |ωtilde| * (c - δ ^ 2 / (4 * |ωtilde| ^ 3) + ζ / (4 * |ωtilde|)) =
      4 * |ωtilde| * c - δ ^ 2 / ωtilde ^ 2 + ζ := by
    rw [← sq_abs ωtilde]; field_simp [abs_ne_zero.mpr hω]
  rw [← mul_right_inj' (by positivity : (4 * |ωtilde| : ℝ) ≠ 0), h1]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Even-parity truncation condition Eq. `(at)`: `ã = -n ↔ ζ = -|ω̃| (4n + 1) + δ² / ω̃²`. -/
theorem trivialGodelOscII_at_iff {ωtilde : ℝ} (hω : ωtilde ≠ 0) (δ ζ : ℝ) (n : ℕ) :
    trivialGodelOscIIKummerA (|ωtilde|) δ ζ = -(n : ℝ) ↔
      ζ = -(|ωtilde| * (4 * (n : ℝ) + 1)) + δ ^ 2 / ωtilde ^ 2 := by
  rw [trivialGodelOscIIKummerA_def]
  simpa [show 4 * (1 / 4 : ℝ) = 1 by ring] using kummerParam_trunc_iff hω (1 / 4) δ ζ n
/-- Odd-parity truncation condition Eq. `(bt)`: `b̃ = -n ↔ ζ = -|ω̃| (4n + 3) + δ² / ω̃²`. -/
theorem trivialGodelOscII_bt_iff {ωtilde : ℝ} (hω : ωtilde ≠ 0) (δ ζ : ℝ) (n : ℕ) :
    trivialGodelOscIIKummerB (|ωtilde|) δ ζ = -(n : ℝ) ↔
      ζ = -(|ωtilde| * (4 * (n : ℝ) + 3)) + δ ^ 2 / ωtilde ^ 2 := by
  rw [trivialGodelOscIIKummerB_def]
  simpa [show 4 * (3 / 4 : ℝ) = 3 by ring] using kummerParam_trunc_iff hω (3 / 4) δ ζ n
/-- Unification of even (`2n`) and odd (`2n + 1`) truncation spectra into
`ζ_n = -|ω̃| (2n + 1) + δ² / ω̃²`. -/
theorem trivialGodelOscII_unified_zeta_eq (ωtilde_abs δ ωtilde2 : ℝ) (n : ℕ) :
    (∀ k : ℕ, n = 2 * k → -(ωtilde_abs * (4 * (k : ℝ) + 1)) + δ ^ 2 / ωtilde2 =
        -(ωtilde_abs * (2 * (n : ℝ) + 1)) + δ ^ 2 / ωtilde2) ∧
    (∀ k : ℕ, n = 2 * k + 1 → -(ωtilde_abs * (4 * (k : ℝ) + 3)) + δ ^ 2 / ωtilde2 =
        -(ωtilde_abs * (2 * (n : ℝ) + 1)) + δ ^ 2 / ωtilde2) :=
  ⟨fun _ hk ↦ by subst hk; push_cast; ring, fun _ hk ↦ by subst hk; push_cast; ring⟩
/-- Sharp unified energy quantization equation valid for all `α, η, E` with
`α * E ≠ 0 ∨ η ≠ 0`. -/
theorem trivialGodelOscII_energy_eq_iff_sharp (α η m k_y k_z E : ℝ) (n : ℕ) :
    m ^ 2 + k_y ^ 2 + k_z ^ 2 - E ^ 2 + η =
        -(Real.sqrt ((α * E) ^ 2 + η ^ 2) * (2 * (n : ℝ) + 1)) +
          (α * E * k_y) ^ 2 / ((α * E) ^ 2 + η ^ 2) ↔
      E ^ 2 - (m ^ 2 + k_y ^ 2 + k_z ^ 2 + η) =
        Real.sqrt ((α * E) ^ 2 + η ^ 2) * (2 * (n : ℝ) + 1) -
          (α ^ 2 * E ^ 2 * k_y ^ 2) / ((α * E) ^ 2 + η ^ 2) := by
  rw [show (α * E * k_y) ^ 2 = α ^ 2 * E ^ 2 * k_y ^ 2 by ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Exact Eq. `(Energy eq)` of Section 2.2 for `α > 0` and `E ≠ 0` (`s = 1` when `E > 0`,
`s = -1` when `E < 0`). -/
theorem trivialGodelOscII_energy_eq_iff_of_pos {α : ℝ} (hα : 0 < α) (η m k_y k_z : ℝ) {E : ℝ}
    (hE : E ≠ 0) (n : ℕ) :
    let s : ℝ := if 0 < E then 1 else -1
    E ^ 2 - (m ^ 2 + k_y ^ 2 + k_z ^ 2 + η) =
        s * (α * E) * Real.sqrt (1 + η ^ 2 / (α ^ 2 * E ^ 2)) * (2 * (n : ℝ) + 1) -
          (α ^ 2 * E ^ 2 * k_y ^ 2) / (α ^ 2 * E ^ 2 + η ^ 2) ↔
      m ^ 2 + k_y ^ 2 + k_z ^ 2 - E ^ 2 + η =
        -(Real.sqrt ((α * E) ^ 2 + η ^ 2) * (2 * (n : ℝ) + 1)) +
          (α * E * k_y) ^ 2 / ((α * E) ^ 2 + η ^ 2) := by
  intro s
  have hαE_pos : 0 < s * (α * E) := by
    dsimp only [s]; split_ifs with h; · simpa using mul_pos hα h
    push Not at h; nlinarith [lt_of_le_of_ne h hE]
  have hsqrt_eq : s * (α * E) * Real.sqrt (1 + η ^ 2 / (α ^ 2 * E ^ 2)) =
      Real.sqrt ((α * E) ^ 2 + η ^ 2) := by
    have hs_sq : (s * (α * E)) ^ 2 = α ^ 2 * E ^ 2 := by dsimp only [s]; split_ifs <;> ring
    rw [← Real.sqrt_sq hαE_pos.le, ← Real.sqrt_mul (by positivity), hs_sq]
    congr 1; field_simp [pow_ne_zero 2 (mul_ne_zero hα.ne' hE)]
  rw [hsqrt_eq, show (α * E) ^ 2 + η ^ 2 = α ^ 2 * E ^ 2 + η ^ 2 by ring,
    show (α * E * k_y) ^ 2 = α ^ 2 * E ^ 2 * k_y ^ 2 by ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Complete 4D deformed Klein–Gordon eigenstates `Ψ_n` for KG-oscillator II when `E` solves
Eq. `(Energy eq)` and `α * E ≠ 0 ∨ η ≠ 0`. -/
theorem trivialGodelOscII_kg_eigenstate {α η m k_y k_z E : ℝ} (hω : α * E ≠ 0 ∨ η ≠ 0) (n : ℕ)
    (hE : E ^ 2 - (m ^ 2 + k_y ^ 2 + k_z ^ 2 + η) =
      Real.sqrt ((α * E) ^ 2 + η ^ 2) * (2 * (n : ℝ) + 1) -
        (α ^ 2 * E ^ 2 * k_y ^ 2) / ((α * E) ^ 2 + η ^ 2)) :
    let φ := trivialGodelOscIIEigenfun (α * E) η k_y n
    ∀ p : Fin 4 → ℝ, trivialGodelKGOscIIOp α η (trivialGodelPlaneWave k_y k_z E φ) p =
      (m ^ 2 : ℂ) * trivialGodelPlaneWave k_y k_z E φ p := by
  intro φ; have hcd := contDiff_trivialGodelOscIIEigenfun (α * E) η k_y n
  rw [trivialGodelKGOscIIOp_planeWave_eq_iff α η m k_y k_z E (hcd.differentiable (by simp))
    (hcd.of_le (by simp)).differentiable_deriv_two]
  intro x; rw [(trivialGodelOscII_energy_eq_iff_sharp α η m k_y k_z E n).mpr hE]
  exact trivialGodelOscIIEigenfun_ode hω k_y n x
/-- **`η = 0` collapse theorem (`main.tex:419`)**: when `η = 0` and `α * E ≠ 0`, `k_y²` cancels
and Eq. `(Energy eq)` collapses to Eq. `(Exact KG-HO-energies 1)` of Section 2.1. -/
theorem trivialGodelOscII_eta_zero_collapse {α : ℝ} (hα : 0 < α) (m k_y k_z : ℝ) {E : ℝ}
    (hE : E ≠ 0) (n : ℕ) :
    E ^ 2 - (m ^ 2 + k_y ^ 2 + k_z ^ 2 + 0) =
        Real.sqrt ((α * E) ^ 2 + 0 ^ 2) * (2 * (n : ℝ) + 1) -
          (α ^ 2 * E ^ 2 * k_y ^ 2) / ((α * E) ^ 2 + 0 ^ 2) ↔
      E = trivialGodelOscIEnergyPos α m k_z n ∨ E = trivialGodelOscIEnergyNeg α m k_z n := by
  have hcancel : (α ^ 2 * E ^ 2 * k_y ^ 2) / ((α * E) ^ 2 + 0 ^ 2) = k_y ^ 2 := by
    field_simp [pow_ne_zero 2 (mul_ne_zero hα.ne' hE)]; ring
  rw [hcancel, show Real.sqrt ((α * E) ^ 2 + 0 ^ 2) = |α * E| by simp [Real.sqrt_sq_eq_abs],
    ← trivialGodelOscIEnergy_quantization_iff hα m k_z n hE, oscI_quant_iff_quad hα.ne' hE,
    abs_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Papers.arxiv_2208_00171
end
