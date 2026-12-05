module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "$\pi$ Flux Phase and
   Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields", arXiv:2205.00835
   (v1), https://arxiv.org/abs/2205.00835. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2205_00835.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gauge-Dependent vs. Gauge-Invariant Superconducting Correlations

This module formalizes the thermal and zero-temperature ground-state expectation states, spectral
convergence as $\beta \to \infty$, fermion-number conservation and the Majorana-to-Cooper pairing
correlation identity, local $\mathrm{U}(1)$ gauge transformations, vanishing of the gauge-averaged
two-site Cooper-pair correlation over the pure-gauge equivalence class, and gauge invariance of the
string Cooper-pair observable from Section 6 of Tohru Koma, *$\pi$ Flux Phase and
Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields* (`arXiv:2205.00835v1`).

## Main declarations

* `Papers.arxiv_2205_00835.fermionHamiltonian`, `Papers.arxiv_2205_00835.thermalExpectation`,
  `Papers.arxiv_2205_00835.groundStateExpectation`: fermionic Hamiltonian
  $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A}) + \bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$,
  Gibbs state at inverse temperature $\beta$, and $\beta \to \infty$ ground-state expectation
  $\omega_0^{(\Lambda)}(\cdots)(\tilde{A})$.
* `Papers.arxiv_2205_00835.minEigenvalue`, `Papers.arxiv_2205_00835.groundSpaceProj`,
  `Papers.arxiv_2205_00835.tendsto_thermalExpectation_atTop`,
  `Papers.arxiv_2205_00835.groundStateExpectation_eq_groundSpace_trace`: spectral ground-space
  projection and proof of convergence of the $\beta \to \infty$ limit under standard Lean axioms.
* `Papers.arxiv_2205_00835.numberPhaseUnitary`,
  `Papers.arxiv_2205_00835.groundStateExpectation_majoranaPairOp1_mul`,
  `Papers.arxiv_2205_00835.groundStateExpectation_majoranaPairOp1_mul_eq_two_re`: global particle
  number $\mathrm{U}(1)$ symmetry and pairing decomposition of
  $\omega_0^{(\Lambda)}(\Gamma_x^{(1)}\Gamma_y^{(1)})(\tilde{A})$.
* `Papers.arxiv_2205_00835.pureGauge`, `Papers.arxiv_2205_00835.gaugeTransformUnitary`,
  `Papers.arxiv_2205_00835.angleMeasure`, `Papers.arxiv_2205_00835.gaugeAngleProdMeasure`,
  `Papers.arxiv_2205_00835.gaugeAvgGroundStateExpectation`,
  `Papers.arxiv_2205_00835.gaugeAvgGroundStateExpectation_cooperPair_eq_zero`: pure-gauge
  configurations $\tilde{A}_{x,y} = \varphi_x - \varphi_y$, local gauge unitaries
  $U^{(\Lambda)}(\varphi)$, uniform product measure $\int d\varphi$, and vanishing of the
  gauge-averaged Cooper-pair correlation for $x \neq y$.
* `Papers.arxiv_2205_00835.LatticePath`, `Papers.arxiv_2205_00835.pathPhase`,
  `Papers.arxiv_2205_00835.stringCooperPairOp`,
  `Papers.arxiv_2205_00835.gaugeAvgGroundStateExpectation_stringCooperPair`: nearest-neighbor
  lattice paths $\gamma$, line sum $\tilde{A}[\gamma]$, gauge-invariant string Cooper-pair
  observable, and equality of its gauge-averaged ground-state expectation with the gauge-fixed
  $\tilde{A} = 0$ correlation.

## Source correspondence

* `main.tex` (`arXiv:2205.00835v1`), Section 6 (`\label{Sec:LRO}`,
  Equations (6.1)–(6.14), lines 888–995).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_00835

open scoped Matrix ComplexOrder
open Complex NormedSpace MeasureTheory Filter

/-! ### Section 6.0: Fermionic Hamiltonian, Gibbs expectation, and $\beta \to \infty$ limit -/

section SpectralGroundState

/-- Minimum eigenvalue (ground-state energy) of a Hermitian matrix $H$ on a nonempty finite index
type. -/
noncomputable def minEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

theorem minEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    minEigenvalue hH = Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues := by rfl

theorem minEigenvalue_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (i : n) :
    minEigenvalue hH ≤ hH.eigenvalues i :=
  Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)

theorem exists_eigenvalue_eq_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∃ i : n, hH.eigenvalues i = minEigenvalue hH := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  exact ⟨i, hi.symm⟩

/-- Orthogonal projection onto the eigenspace of $H$ corresponding to its minimum eigenvalue. -/
noncomputable def groundSpaceProj {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) : Matrix n n ℂ :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  (hH.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i : n ↦ if hH.eigenvalues i = minEigenvalue hH then 1 else 0) *
    (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ

theorem groundSpaceProj_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    groundSpaceProj hH =
      let _ : DecidableEq ℝ := Classical.decEq ℝ
      (hH.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i : n ↦ if hH.eigenvalues i = minEigenvalue hH then 1 else 0) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by rfl

private theorem eigenvectorUnitary_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2

private theorem conjTranspose_mul_eigenvectorUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2

theorem isHermitian_groundSpaceProj {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (groundSpaceProj hH).IsHermitian := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  rw [Matrix.IsHermitian, groundSpaceProj_def]
  dsimp only
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  simp only [Matrix.diagonal_apply, Pi.star_apply]
  split_ifs <;> simp

theorem re_trace_groundSpaceProj_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    0 < RCLike.re (groundSpaceProj hH).trace := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  have htr : (groundSpaceProj hH).trace =
      ∑ i : n, if hH.eigenvalues i = minEigenvalue hH then (1 : ℂ) else 0 := by
    rw [groundSpaceProj_def]
    dsimp only
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      conjTranspose_mul_eigenvectorUnitary hH, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, map_sum]
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_minEigenvalue hH
  have hle : RCLike.re (if hH.eigenvalues i₀ = minEigenvalue hH then (1 : ℂ) else 0) ≤
      ∑ i : n, RCLike.re (if hH.eigenvalues i = minEigenvalue hH then (1 : ℂ) else 0) :=
    Finset.single_le_sum
      (f := fun i : n ↦ RCLike.re (if hH.eigenvalues i = minEigenvalue hH then (1 : ℂ) else 0))
      (fun i _ ↦ by split_ifs <;> simp) (Finset.mem_univ i₀)
  simp only [hi₀, ↓reduceIte, RCLike.one_re] at hle
  linarith

theorem trace_groundSpaceProj_ne_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (groundSpaceProj hH).trace ≠ 0 := by
  intro h0
  have hpos := re_trace_groundSpaceProj_pos hH
  rw [h0, map_zero] at hpos
  exact lt_irrefl 0 hpos

private theorem exp_neg_smul_hermitian_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    NormedSpace.exp ((-β : ℝ) • H) =
      (hH.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i : n ↦ ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let u' : (Matrix n n ℂ)ˣ :=
    ⟨Uᴴ, U, conjTranspose_mul_eigenvectorUnitary hH, eigenvectorUnitary_mul_conjTranspose hH⟩
  have hspec : H = U * Matrix.diagonal (fun i : n ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hsmul :
      (-β : ℝ) • H =
        (↑u'⁻¹ : Matrix n n ℂ) *
          Matrix.diagonal (fun i : n ↦ ((-β * hH.eigenvalues i : ℝ) : ℂ)) *
          (u' : Matrix n n ℂ) := by
    change (-β : ℝ) • H =
      U * Matrix.diagonal (fun i : n ↦ ((-β * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ
    calc
      (-β : ℝ) • H =
          U * ((-β : ℝ) • Matrix.diagonal (fun i : n ↦ (hH.eigenvalues i : ℂ))) * Uᴴ := by
        conv_lhs => rw [hspec]
        rw [← smul_mul_assoc, ← mul_smul_comm]
      _ = U * Matrix.diagonal (fun i : n ↦ ((-β * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        congr 2
        ext i j
        simp only [Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul]
        split_ifs <;> push_cast <;> ring
  rw [hsmul, Matrix.exp_units_conj', Matrix.exp_diagonal]
  change U * Matrix.diagonal _ * Uᴴ = U * Matrix.diagonal _ * Uᴴ
  congr 2
  refine congrArg Matrix.diagonal ?_
  ext i
  rw [congrFun (Pi.exp_def _) i, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- Spectral convergence of finite-dimensional Gibbs expectations to the ground-space expectation
as $\beta \to \infty$. -/
theorem tendsto_gibbs_expectation_atTop {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (O : Matrix n n ℂ) :
    Filter.Tendsto
      (fun β : ℝ ↦ ((gibbsTrace β H : ℂ))⁻¹ * (O * NormedSpace.exp ((-β : ℝ) • H)).trace)
      Filter.atTop
      (nhds (((groundSpaceProj hH).trace)⁻¹ * (O * groundSpaceProj hH).trace)) := by
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let E₀ : ℝ := minEigenvalue hH
  let w : ℝ → n → ℂ := fun β i ↦ ((Real.exp (-β * (hH.eigenvalues i - E₀)) : ℝ) : ℂ)
  let d₀ : n → ℂ := fun i ↦ if hH.eigenvalues i = E₀ then 1 else 0
  let W : ℝ → Matrix n n ℂ := fun β ↦ U * Matrix.diagonal (w β) * Uᴴ
  have hw_tendsto : Filter.Tendsto w Filter.atTop (nhds d₀) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi : hH.eigenvalues i = E₀
    · simp only [w, d₀, hi, sub_self, mul_zero, Real.exp_zero, Complex.ofReal_one, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [w, d₀, hi, ↓reduceIte]
      have hpos : 0 < hH.eigenvalues i - E₀ :=
        sub_pos.mpr (lt_of_le_of_ne (minEigenvalue_le hH i) (Ne.symm hi))
      have hbot : Filter.Tendsto (fun β : ℝ ↦ -β * (hH.eigenvalues i - E₀))
          Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun β : ℝ ↦ β * (hH.eigenvalues i - E₀))
            Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const hpos Filter.tendsto_id
        have h2 : Filter.Tendsto (fun β : ℝ ↦ -(β * (hH.eigenvalues i - E₀)))
            Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp h1
        simpa only [neg_mul] using h2
      have hexp0 : Filter.Tendsto (fun β : ℝ ↦ Real.exp (-β * (hH.eigenvalues i - E₀)))
          Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hbot
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hexp0
  have hcont_W : Continuous (fun v : n → ℂ ↦ U * Matrix.diagonal v * Uᴴ) := by fun_prop
  have hW_tendsto : Filter.Tendsto W Filter.atTop (nhds (groundSpaceProj hH)) := by
    simpa only [Function.comp_def, W, U, d₀, E₀, groundSpaceProj_def] using
      hcont_W.continuousAt.tendsto.comp hw_tendsto
  have htr_tendsto :
      Filter.Tendsto (fun β : ℝ ↦ (W β).trace) Filter.atTop
        (nhds (groundSpaceProj hH).trace) :=
    (Continuous.matrix_trace continuous_id).continuousAt.tendsto.comp hW_tendsto
  have hOtr_tendsto :
      Filter.Tendsto (fun β : ℝ ↦ (O * W β).trace) Filter.atTop
        (nhds (O * groundSpaceProj hH).trace) := by
    have hcont_O : Continuous (fun M : Matrix n n ℂ ↦ (O * M).trace) := by fun_prop
    exact hcont_O.continuousAt.tendsto.comp hW_tendsto
  have hlim :
      Filter.Tendsto (fun β : ℝ ↦ ((W β).trace)⁻¹ * (O * W β).trace) Filter.atTop
        (nhds (((groundSpaceProj hH).trace)⁻¹ * (O * groundSpaceProj hH).trace)) :=
    (htr_tendsto.inv₀ (trace_groundSpaceProj_ne_zero hH)).mul hOtr_tendsto
  refine hlim.congr fun β ↦ ?_
  let s : ℂ := ((Real.exp (β * E₀) : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hscale : s • NormedSpace.exp ((-β : ℝ) • H) = W β := by
    rw [exp_neg_smul_hermitian_eq hH β, ← smul_mul_assoc, ← mul_smul_comm]
    simp only [W, U]
    congr 2
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, w, s]
    split_ifs
    · rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    · simp
  have hZ : s * (gibbsTrace β H : ℂ) = (W β).trace := by
    rw [ofReal_gibbsTrace hH β, ← hscale, Matrix.trace_smul, smul_eq_mul]
  have hO : s * (O * NormedSpace.exp ((-β : ℝ) • H)).trace = (O * W β).trace := by
    rw [← hscale, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  rw [← hZ, ← hO, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hs_ne]

end SpectralGroundState

section FermionExpectation

variable (L d : ℕ) [NeZero L]

/-- Electronic part $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A}) +
\bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$ of the $\pi$-flux-shifted Hamiltonian at fixed
classical gauge field $\tilde{A}$. -/
noncomputable def fermionHamiltonian (κ g : ℝ) (tildeA : GaugeField L d) : FockOp L d :=
  barHopHamiltonian L d κ tildeA + barIntHamiltonian L d g tildeA

theorem fermionHamiltonian_def (κ g : ℝ) (tildeA : GaugeField L d) :
    fermionHamiltonian L d κ g tildeA =
      barHopHamiltonian L d κ tildeA + barIntHamiltonian L d g tildeA := by rfl

theorem isHermitian_fermionHamiltonian (κ g : ℝ) (tildeA : GaugeField L d) :
    (fermionHamiltonian L d κ g tildeA).IsHermitian := by
  rw [fermionHamiltonian_def]
  exact (isHermitian_barHopHamiltonian L d κ tildeA).add
    (isHermitian_barIntHamiltonian L d g tildeA)

/-- Finite-temperature Gibbs expectation value
$Z_\beta^{(\Lambda)}(\tilde{A})^{-1}
\mathrm{Tr}\bigl(O \exp[-\beta H_{\mathrm{fer}}(\tilde{A})]\bigr)$ at inverse temperature
$\beta$. -/
noncomputable def thermalExpectation (κ g β : ℝ) (O : FockOp L d)
    (tildeA : GaugeField L d) : ℂ :=
  ((partitionFun L d κ g β tildeA : ℂ))⁻¹ *
    (O * NormedSpace.exp ((-β : ℝ) • fermionHamiltonian L d κ g tildeA)).trace

theorem thermalExpectation_def (κ g β : ℝ) (O : FockOp L d) (tildeA : GaugeField L d) :
    thermalExpectation L d κ g β O tildeA =
      ((partitionFun L d κ g β tildeA : ℂ))⁻¹ *
        (O * NormedSpace.exp ((-β : ℝ) • fermionHamiltonian L d κ g tildeA)).trace := by rfl

/-- Zero-temperature ground-state expectation value $\omega_0^{(\Lambda)}(O)(\tilde{A})$ defined as
the $\beta \to \infty$ limit of the finite-temperature Gibbs expectation. -/
noncomputable def groundStateExpectation (κ g : ℝ) (O : FockOp L d)
    (tildeA : GaugeField L d) : ℂ :=
  limUnder Filter.atTop (fun β : ℝ ↦ thermalExpectation L d κ g β O tildeA)

theorem groundStateExpectation_def (κ g : ℝ) (O : FockOp L d) (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g O tildeA =
      limUnder Filter.atTop (fun β : ℝ ↦ thermalExpectation L d κ g β O tildeA) := by rfl

/-- Convergence of `thermalExpectation` as $\beta \to \infty$ to the normalized trace against the
ground-space orthogonal projection of `fermionHamiltonian`. -/
theorem tendsto_thermalExpectation_atTop (κ g : ℝ) (O : FockOp L d)
    (tildeA : GaugeField L d) :
    Filter.Tendsto (fun β : ℝ ↦ thermalExpectation L d κ g β O tildeA) Filter.atTop
      (nhds (((groundSpaceProj (isHermitian_fermionHamiltonian L d κ g tildeA)).trace)⁻¹ *
        (O * groundSpaceProj (isHermitian_fermionHamiltonian L d κ g tildeA)).trace)) := by
  have h := tendsto_gibbs_expectation_atTop (isHermitian_fermionHamiltonian L d κ g tildeA) O
  refine h.congr fun β ↦ ?_
  rw [thermalExpectation_def, partitionFun_def, fermionHamiltonian_def]

/-- Spectral trace formula for `groundStateExpectation`. -/
theorem groundStateExpectation_eq_groundSpace_trace (κ g : ℝ) (O : FockOp L d)
    (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g O tildeA =
      ((groundSpaceProj (isHermitian_fermionHamiltonian L d κ g tildeA)).trace)⁻¹ *
        (O * groundSpaceProj (isHermitian_fermionHamiltonian L d κ g tildeA)).trace := by
  rw [groundStateExpectation_def]
  exact (tendsto_thermalExpectation_atTop L d κ g O tildeA).limUnder_eq

@[simp]
theorem groundStateExpectation_zero (κ g : ℝ) (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g 0 tildeA = 0 := by
  rw [groundStateExpectation_eq_groundSpace_trace, Matrix.zero_mul, Matrix.trace_zero, mul_zero]

@[simp]
theorem groundStateExpectation_one (κ g : ℝ) (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g 1 tildeA = 1 := by
  rw [groundStateExpectation_eq_groundSpace_trace, Matrix.one_mul,
    inv_mul_cancel₀ (trace_groundSpaceProj_ne_zero _)]

theorem groundStateExpectation_add (κ g : ℝ) (O₁ O₂ : FockOp L d)
    (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g (O₁ + O₂) tildeA =
      groundStateExpectation L d κ g O₁ tildeA +
        groundStateExpectation L d κ g O₂ tildeA := by
  simp only [groundStateExpectation_eq_groundSpace_trace, Matrix.add_mul, Matrix.trace_add,
    mul_add]

theorem groundStateExpectation_sub (κ g : ℝ) (O₁ O₂ : FockOp L d)
    (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g (O₁ - O₂) tildeA =
      groundStateExpectation L d κ g O₁ tildeA -
        groundStateExpectation L d κ g O₂ tildeA := by
  simp only [groundStateExpectation_eq_groundSpace_trace, Matrix.sub_mul, Matrix.trace_sub,
    mul_sub]

theorem groundStateExpectation_neg (κ g : ℝ) (O : FockOp L d) (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g (-O) tildeA =
      -groundStateExpectation L d κ g O tildeA := by
  simp only [groundStateExpectation_eq_groundSpace_trace, Matrix.neg_mul, Matrix.trace_neg,
    mul_neg]

theorem groundStateExpectation_smul (κ g : ℝ) (c : ℂ) (O : FockOp L d)
    (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g (c • O) tildeA =
      c * groundStateExpectation L d κ g O tildeA := by
  simp only [groundStateExpectation_eq_groundSpace_trace, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, mul_left_comm]

theorem groundStateExpectation_conjTranspose (κ g : ℝ) (O : FockOp L d)
    (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g Oᴴ tildeA =
      star (groundStateExpectation L d κ g O tildeA) := by
  let P := groundSpaceProj (isHermitian_fermionHamiltonian L d κ g tildeA)
  have hP : P.IsHermitian := isHermitian_groundSpaceProj _
  have htr_real : star P.trace = P.trace := by
    rw [← Matrix.trace_conjTranspose, hP.eq]
  have hOP : (Oᴴ * P).trace = star (O * P).trace := by
    calc
      (Oᴴ * P).trace = (Oᴴ * Pᴴ).trace := by rw [hP.eq]
      _ = ((P * O)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = star (P * O).trace := Matrix.trace_conjTranspose (P * O)
      _ = star (O * P).trace := by rw [Matrix.trace_mul_comm]
  rw [groundStateExpectation_eq_groundSpace_trace, groundStateExpectation_eq_groundSpace_trace,
    star_mul', star_inv₀, htr_real, hOP]

/-- Unitary conjugation invariance of general matrix Gibbs traces and expectations. -/
theorem gibbs_expectation_of_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U H H' : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hconj : Uᴴ * H' * U = H)
    (O : Matrix n n ℂ) (β : ℝ) :
    ((gibbsTrace β H' : ℂ))⁻¹ * (O * NormedSpace.exp ((-β : ℝ) • H')).trace =
      ((gibbsTrace β H : ℂ))⁻¹ * ((Uᴴ * O * U) * NormedSpace.exp ((-β : ℝ) • H)).trace := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  let u : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, hU, hU'⟩
  have hsmul : (-β : ℝ) • H = (↑u⁻¹ : Matrix n n ℂ) * ((-β : ℝ) • H') * (u : Matrix n n ℂ) := by
    change (-β : ℝ) • H = Uᴴ * ((-β : ℝ) • H') * U
    rw [mul_smul_comm, smul_mul_assoc, hconj]
  have hexp : NormedSpace.exp ((-β : ℝ) • H) =
      Uᴴ * NormedSpace.exp ((-β : ℝ) • H') * U := by
    rw [hsmul, Matrix.exp_units_conj']
    rfl
  have hZ : gibbsTrace β H = gibbsTrace β H' := by
    rw [gibbsTrace_def, gibbsTrace_def, hexp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU,
      Matrix.one_mul]
  have hO : ((Uᴴ * O * U) * NormedSpace.exp ((-β : ℝ) • H)).trace =
      (O * NormedSpace.exp ((-β : ℝ) • H')).trace := by
    calc
      ((Uᴴ * O * U) * NormedSpace.exp ((-β : ℝ) • H)).trace =
          (Uᴴ * O * (U * Uᴴ) * NormedSpace.exp ((-β : ℝ) • H') * U).trace := by
        simp only [hexp, Matrix.mul_assoc]
      _ = (Uᴴ * (O * NormedSpace.exp ((-β : ℝ) • H')) * U).trace := by
        simp only [hU, Matrix.mul_one, Matrix.mul_assoc]
      _ = (O * NormedSpace.exp ((-β : ℝ) • H')).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [hZ, hO]

/-- Unitary conjugation invariance of `groundStateExpectation` between unitarily intertwined
fermionic Hamiltonians. -/
theorem groundStateExpectation_of_unitary_conj (κ g : ℝ) {U : FockOp L d}
    {tildeA tildeA' : GaugeField L d} (hU : U * Uᴴ = 1)
    (hconj : Uᴴ * fermionHamiltonian L d κ g tildeA' * U =
      fermionHamiltonian L d κ g tildeA)
    (O : FockOp L d) :
    groundStateExpectation L d κ g O tildeA' =
      groundStateExpectation L d κ g (Uᴴ * O * U) tildeA := by
  rw [groundStateExpectation_def, groundStateExpectation_def]
  congr 1
  ext β
  simpa only [thermalExpectation_def, partitionFun_def, fermionHamiltonian_def] using
    gibbs_expectation_of_unitary_conj hU hconj O β

end FermionExpectation

/-! ### Private helper: diagonal site-phase unitaries on $\mathcal{F}(\Lambda)$ -/

section SitePhaseAux

private theorem annihilateOp_entry_support (L d : ℕ) [NeZero L] (x : Site L d) (σ : Spin)
    {s t : FockState L d} (hne0 : annihilateOp L d x σ s t ≠ 0) :
    (x, σ) ∉ s ∧ t = insert (x, σ) s := by
  have hnotmem : (x, σ) ∉ s := by
    intro hmem
    have h0 := congrFun (congrFun (numberOp_mul_annihilateOp_self L d x σ) s) t
    rw [numberOp_eq_diagonal, Matrix.diagonal_mul, Matrix.zero_apply] at h0
    simp only [hmem, ↓reduceIte, one_mul] at h0
    exact hne0 h0
  refine ⟨hnotmem, ?_⟩
  ext ⟨y, τ⟩
  by_cases hxy : (y, τ) = (x, σ)
  · simp only [hxy, Finset.mem_insert_self, iff_true]
    by_contra hnot_t
    have h1 := congrFun (congrFun (annihilateOp_mul_numberOp_self L d x σ) s) t
    rw [numberOp_eq_diagonal, Matrix.mul_diagonal] at h1
    simp only [hnot_t, ↓reduceIte, mul_zero] at h1
    exact hne0 h1.symm
  · rw [Finset.mem_insert, or_iff_right hxy]
    have hcomm := congrFun (congrFun (commute_numberOp_annihilateOp_of_ne L d hxy).eq s) t
    rw [numberOp_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
    by_cases hs : (y, τ) ∈ s <;> by_cases ht : (y, τ) ∈ t
    · exact ⟨fun _ ↦ hs, fun _ ↦ ht⟩
    · simp only [hs, ht, ↓reduceIte, one_mul, mul_zero] at hcomm
      exact absurd hcomm hne0
    · simp only [hs, ht, ↓reduceIte, zero_mul, mul_one] at hcomm
      exact absurd hcomm.symm hne0
    · exact ⟨fun h ↦ absurd h ht, fun h ↦ absurd h hs⟩

private noncomputable def sitePhaseDiag (L d : ℕ) (φ : Site L d → ℝ) : FockOp L d :=
  Matrix.diagonal (fun s : FockState L d ↦ ∏ m ∈ s, Complex.exp (I * (φ m.1 : ℂ)))

private theorem conjTranspose_sitePhaseDiag (L d : ℕ) (φ : Site L d → ℝ) :
    (sitePhaseDiag L d φ)ᴴ = sitePhaseDiag L d (-φ) := by
  rw [sitePhaseDiag, sitePhaseDiag, Matrix.diagonal_conjTranspose]
  congr 1
  ext s
  rw [Pi.star_apply, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [← Complex.exp_conj]
  simp [Complex.conj_ofReal]

private theorem sitePhaseDiag_mul_conjTranspose (L d : ℕ) [NeZero L] (φ : Site L d → ℝ) :
    sitePhaseDiag L d φ * (sitePhaseDiag L d φ)ᴴ = 1 := by
  rw [conjTranspose_sitePhaseDiag, sitePhaseDiag, sitePhaseDiag, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext s
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun m _ ↦ ?_
  rw [← Complex.exp_add]
  simp [Complex.ofReal_neg, mul_neg, add_neg_cancel]

private theorem conjTranspose_mul_sitePhaseDiag (L d : ℕ) [NeZero L] (φ : Site L d → ℝ) :
    (sitePhaseDiag L d φ)ᴴ * sitePhaseDiag L d φ = 1 :=
  mul_eq_one_comm.mp (sitePhaseDiag_mul_conjTranspose L d φ)

private theorem conj_sitePhaseDiag_annihilateOp (L d : ℕ) [NeZero L] (φ : Site L d → ℝ)
    (x : Site L d) (σ : Spin) :
    (sitePhaseDiag L d φ)ᴴ * annihilateOp L d x σ * sitePhaseDiag L d φ =
      Complex.exp (I * (φ x : ℂ)) • annihilateOp L d x σ := by
  rw [conjTranspose_sitePhaseDiag, sitePhaseDiag, sitePhaseDiag]
  ext s t
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h0 : annihilateOp L d x σ s t = 0
  · simp [h0]
  · obtain ⟨hnotmem, rfl⟩ := annihilateOp_entry_support L d x σ h0
    rw [Finset.prod_insert hnotmem]
    have hcancel :
        (∏ m ∈ s, Complex.exp (I * ((-φ) m.1 : ℂ))) *
          (∏ m ∈ s, Complex.exp (I * (φ m.1 : ℂ))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun m _ ↦ ?_
      rw [← Complex.exp_add]
      simp [Complex.ofReal_neg, mul_neg, neg_add_cancel]
    calc
      (∏ m ∈ s, Complex.exp (I * ((-φ) m.1 : ℂ))) * annihilateOp L d x σ s (insert (x, σ) s) *
          (Complex.exp (I * (φ x : ℂ)) * ∏ m ∈ s, Complex.exp (I * (φ m.1 : ℂ))) =
        Complex.exp (I * (φ x : ℂ)) *
          ((∏ m ∈ s, Complex.exp (I * ((-φ) m.1 : ℂ))) *
            (∏ m ∈ s, Complex.exp (I * (φ m.1 : ℂ)))) *
          annihilateOp L d x σ s (insert (x, σ) s) := by ring
      _ = Complex.exp (I * (φ x : ℂ)) * annihilateOp L d x σ s (insert (x, σ) s) := by
        rw [hcancel, mul_one]

private theorem conj_sitePhaseDiag_createOp (L d : ℕ) [NeZero L] (φ : Site L d → ℝ)
    (x : Site L d) (σ : Spin) :
    (sitePhaseDiag L d φ)ᴴ * createOp L d x σ * sitePhaseDiag L d φ =
      Complex.exp (-I * (φ x : ℂ)) • createOp L d x σ := by
  have h := congrArg Matrix.conjTranspose (conj_sitePhaseDiag_annihilateOp L d φ x σ)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_annihilateOp, Matrix.conjTranspose_smul] at h
  have hstar : star (Complex.exp (I * (φ x : ℂ))) = Complex.exp (-I * (φ x : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  rw [Matrix.mul_assoc, h, hstar]

private theorem conj_sitePhaseDiag_cooperPairOp (L d : ℕ) [NeZero L] (φ : Site L d → ℝ)
    (x : Site L d) :
    (sitePhaseDiag L d φ)ᴴ * cooperPairOp L d x * sitePhaseDiag L d φ =
      Complex.exp (2 * I * (φ x : ℂ)) • cooperPairOp L d x := by
  calc
    (sitePhaseDiag L d φ)ᴴ * cooperPairOp L d x * sitePhaseDiag L d φ =
        ((sitePhaseDiag L d φ)ᴴ * annihilateOp L d x .down * sitePhaseDiag L d φ) *
          ((sitePhaseDiag L d φ)ᴴ * annihilateOp L d x .up * sitePhaseDiag L d φ) := by
      rw [cooperPairOp_def]
      simp only [Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc, sitePhaseDiag_mul_conjTranspose, Matrix.one_mul]
    _ = (Complex.exp (I * (φ x : ℂ)) * Complex.exp (I * (φ x : ℂ))) •
          (annihilateOp L d x .down * annihilateOp L d x .up) := by
      rw [conj_sitePhaseDiag_annihilateOp, conj_sitePhaseDiag_annihilateOp, smul_mul_smul]
    _ = Complex.exp (2 * I * (φ x : ℂ)) • cooperPairOp L d x := by
      rw [← Complex.exp_add, ← cooperPairOp_def]
      congr 2
      ring

private theorem conj_sitePhaseDiag_cooperPairOp_conjTranspose (L d : ℕ) [NeZero L]
    (φ : Site L d → ℝ) (x : Site L d) :
    (sitePhaseDiag L d φ)ᴴ * (cooperPairOp L d x)ᴴ * sitePhaseDiag L d φ =
      Complex.exp (-2 * I * (φ x : ℂ)) • (cooperPairOp L d x)ᴴ := by
  have h := congrArg Matrix.conjTranspose (conj_sitePhaseDiag_cooperPairOp L d φ x)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul] at h
  have hstar : star (Complex.exp (2 * I * (φ x : ℂ))) = Complex.exp (-2 * I * (φ x : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
  rw [Matrix.mul_assoc, h, hstar]

private theorem conj_sitePhaseDiag_hopTerm (L d : ℕ) [NeZero L] (φ : Site L d → ℝ)
    (c : ℂ) (x y : Site L d) (σ : Spin) :
    (sitePhaseDiag L d φ)ᴴ * (c • (createOp L d x σ * annihilateOp L d y σ)) *
        sitePhaseDiag L d φ =
      (c * Complex.exp (-I * (φ x : ℂ)) * Complex.exp (I * (φ y : ℂ))) •
        (createOp L d x σ * annihilateOp L d y σ) := by
  have hmid :
      (sitePhaseDiag L d φ)ᴴ * (createOp L d x σ * annihilateOp L d y σ) *
          sitePhaseDiag L d φ =
        ((sitePhaseDiag L d φ)ᴴ * createOp L d x σ * sitePhaseDiag L d φ) *
          ((sitePhaseDiag L d φ)ᴴ * annihilateOp L d y σ * sitePhaseDiag L d φ) := by
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc, sitePhaseDiag_mul_conjTranspose, Matrix.one_mul]
  rw [mul_smul_comm, smul_mul_assoc, hmid, conj_sitePhaseDiag_createOp,
    conj_sitePhaseDiag_annihilateOp, smul_mul_smul, smul_smul, ← mul_assoc]

private theorem conj_sitePhaseDiag_pairTerm (L d : ℕ) [NeZero L] (φ : Site L d → ℝ)
    (c : ℂ) (x y : Site L d) :
    (sitePhaseDiag L d φ)ᴴ * (c • ((cooperPairOp L d x)ᴴ * cooperPairOp L d y)) *
        sitePhaseDiag L d φ =
      (c * Complex.exp (-2 * I * (φ x : ℂ)) * Complex.exp (2 * I * (φ y : ℂ))) •
        ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) := by
  have hmid :
      (sitePhaseDiag L d φ)ᴴ * ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) *
          sitePhaseDiag L d φ =
        ((sitePhaseDiag L d φ)ᴴ * (cooperPairOp L d x)ᴴ * sitePhaseDiag L d φ) *
          ((sitePhaseDiag L d φ)ᴴ * cooperPairOp L d y * sitePhaseDiag L d φ) := by
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc, sitePhaseDiag_mul_conjTranspose, Matrix.one_mul]
  rw [mul_smul_comm, smul_mul_assoc, hmid, conj_sitePhaseDiag_cooperPairOp_conjTranspose,
    conj_sitePhaseDiag_cooperPairOp, smul_mul_smul, smul_smul, ← mul_assoc]

private theorem conj_sitePhaseDiag_fermionHamiltonian_of_shift (L d : ℕ) [NeZero L]
    (κ g : ℝ) (A B : GaugeField L d) (φ : Site L d → ℝ)
    (hshift : ∀ x y : Site L d, B x y = A x y + (φ x - φ y)) :
    (sitePhaseDiag L d φ)ᴴ * fermionHamiltonian L d κ g B * sitePhaseDiag L d φ =
      fermionHamiltonian L d κ g A := by
  rw [fermionHamiltonian_def, fermionHamiltonian_def, Matrix.mul_add, Matrix.add_mul]
  have hhop_pos : ∀ x y : Site L d,
      Complex.exp (I * (B x y : ℂ)) * Complex.exp (-I * (φ x : ℂ)) *
          Complex.exp (I * (φ y : ℂ)) = Complex.exp (I * (A x y : ℂ)) := fun x y ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hshift]; push_cast; ring
  have hhop_neg : ∀ x y : Site L d,
      Complex.exp (-I * (B x y : ℂ)) * Complex.exp (-I * (φ y : ℂ)) *
          Complex.exp (I * (φ x : ℂ)) = Complex.exp (-I * (A x y : ℂ)) := fun x y ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hshift]; push_cast; ring
  have hpair_pos : ∀ x y : Site L d,
      Complex.exp (2 * I * (B x y : ℂ)) * Complex.exp (-2 * I * (φ x : ℂ)) *
          Complex.exp (2 * I * (φ y : ℂ)) = Complex.exp (2 * I * (A x y : ℂ)) := fun x y ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hshift]; push_cast; ring
  have hpair_neg : ∀ x y : Site L d,
      Complex.exp (-2 * I * (B x y : ℂ)) * Complex.exp (-2 * I * (φ y : ℂ)) *
          Complex.exp (2 * I * (φ x : ℂ)) = Complex.exp (-2 * I * (A x y : ℂ)) := fun x y ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hshift]; push_cast; ring
  congr 1
  · rw [barHopHamiltonian_def, barHopHamiltonian_def, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [barHopSpinHamiltonian_def, barHopSpinHamiltonian_def, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [barHopSpinStep_def, barHopSpinStep_def, mul_smul_comm, smul_mul_assoc, Matrix.mul_sum,
      Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul,
      conj_sitePhaseDiag_hopTerm, conj_sitePhaseDiag_hopTerm, hhop_pos, hhop_neg]
  · rw [barIntHamiltonian_def, barIntHamiltonian_def, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Sym2.ind (fun x y ↦ ?_) b
    rw [intBondOp_mk, intBondOp_mk, Matrix.mul_add, Matrix.add_mul,
      conj_sitePhaseDiag_pairTerm, conj_sitePhaseDiag_pairTerm, hpair_pos, hpair_neg]

end SitePhaseAux

/-! ### Section 6.2 (Part 1): Fermion-number conservation and Eq. (6.3) -/

section NumberSymmetry

variable (L d : ℕ)

/-- Global fermion-number $\mathrm{U}(1)$ phase unitary $e^{i \theta N}$ acting as
$e^{i \theta |s|}$ on each occupation state $s \in \mathcal{F}(\Lambda)$. -/
noncomputable def numberPhaseUnitary (θ : ℝ) : FockOp L d :=
  Matrix.diagonal (fun s : FockState L d ↦ Complex.exp (I * (θ : ℂ) * (s.card : ℂ)))

theorem numberPhaseUnitary_def (θ : ℝ) :
    numberPhaseUnitary L d θ =
      Matrix.diagonal (fun s : FockState L d ↦ Complex.exp (I * (θ : ℂ) * (s.card : ℂ))) := by rfl

private theorem numberPhaseUnitary_eq_sitePhaseDiag (θ : ℝ) :
    numberPhaseUnitary L d θ = sitePhaseDiag L d (fun _ ↦ θ) := by
  rw [numberPhaseUnitary_def, sitePhaseDiag]
  congr 1
  ext s
  rw [Finset.prod_const, ← Complex.exp_nat_mul]
  congr 1
  ring

variable [NeZero L]

theorem numberPhaseUnitary_mul_conjTranspose (θ : ℝ) :
    numberPhaseUnitary L d θ * (numberPhaseUnitary L d θ)ᴴ = 1 := by
  rw [numberPhaseUnitary_eq_sitePhaseDiag]
  exact sitePhaseDiag_mul_conjTranspose L d (fun _ ↦ θ)

theorem conjTranspose_mul_numberPhaseUnitary (θ : ℝ) :
    (numberPhaseUnitary L d θ)ᴴ * numberPhaseUnitary L d θ = 1 := by
  rw [numberPhaseUnitary_eq_sitePhaseDiag]
  exact conjTranspose_mul_sitePhaseDiag L d (fun _ ↦ θ)

theorem conj_numberPhaseUnitary_annihilateOp (θ : ℝ) (x : Site L d) (σ : Spin) :
    (numberPhaseUnitary L d θ)ᴴ * annihilateOp L d x σ * numberPhaseUnitary L d θ =
      Complex.exp (I * (θ : ℂ)) • annihilateOp L d x σ := by
  rw [numberPhaseUnitary_eq_sitePhaseDiag]
  exact conj_sitePhaseDiag_annihilateOp L d (fun _ ↦ θ) x σ

theorem conj_numberPhaseUnitary_createOp (θ : ℝ) (x : Site L d) (σ : Spin) :
    (numberPhaseUnitary L d θ)ᴴ * createOp L d x σ * numberPhaseUnitary L d θ =
      Complex.exp (-I * (θ : ℂ)) • createOp L d x σ := by
  rw [numberPhaseUnitary_eq_sitePhaseDiag]
  exact conj_sitePhaseDiag_createOp L d (fun _ ↦ θ) x σ

theorem conj_numberPhaseUnitary_fermionHamiltonian (κ g θ : ℝ)
    (tildeA : GaugeField L d) :
    (numberPhaseUnitary L d θ)ᴴ * fermionHamiltonian L d κ g tildeA *
        numberPhaseUnitary L d θ =
      fermionHamiltonian L d κ g tildeA := by
  rw [numberPhaseUnitary_eq_sitePhaseDiag]
  exact conj_sitePhaseDiag_fermionHamiltonian_of_shift L d κ g tildeA tildeA (fun _ ↦ θ)
    fun _ _ ↦ by ring

theorem commute_numberPhaseUnitary_fermionHamiltonian (κ g θ : ℝ)
    (tildeA : GaugeField L d) :
    Commute (numberPhaseUnitary L d θ) (fermionHamiltonian L d κ g tildeA) := by
  change numberPhaseUnitary L d θ * fermionHamiltonian L d κ g tildeA =
    fermionHamiltonian L d κ g tildeA * numberPhaseUnitary L d θ
  have h := congrArg (numberPhaseUnitary L d θ * ·)
    (conj_numberPhaseUnitary_fermionHamiltonian L d κ g θ tildeA)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, numberPhaseUnitary_mul_conjTranspose,
    Matrix.one_mul] at h
  exact h.symm

/-- Vanishing of $\omega_0^{(\Lambda)}(\Delta_x \Delta_y)(\tilde{A})$ by fermion-number
conservation. -/
theorem groundStateExpectation_cooperPairOp_mul_self (κ g : ℝ) (x y : Site L d)
    (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g (cooperPairOp L d x * cooperPairOp L d y) tildeA = 0 := by
  let θ : ℝ := Real.pi / 4
  let U : FockOp L d := numberPhaseUnitary L d θ
  have hU : U * Uᴴ = 1 := numberPhaseUnitary_mul_conjTranspose L d θ
  have hH : Uᴴ * fermionHamiltonian L d κ g tildeA * U = fermionHamiltonian L d κ g tildeA :=
    conj_numberPhaseUnitary_fermionHamiltonian L d κ g θ tildeA
  have hconjO :
      Uᴴ * (cooperPairOp L d x * cooperPairOp L d y) * U =
        (-1 : ℂ) • (cooperPairOp L d x * cooperPairOp L d y) := by
    have hmid :
        Uᴴ * (cooperPairOp L d x * cooperPairOp L d y) * U =
          (Uᴴ * cooperPairOp L d x * U) * (Uᴴ * cooperPairOp L d y * U) := by
      simp only [Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [hmid]
    simp only [U, numberPhaseUnitary_eq_sitePhaseDiag, conj_sitePhaseDiag_cooperPairOp,
      smul_mul_smul, ← Complex.exp_add]
    congr 1
    have hexp : 2 * I * (θ : ℂ) + 2 * I * (θ : ℂ) = (Real.pi : ℂ) * I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [hexp, Complex.exp_pi_mul_I]
  have heq := groundStateExpectation_of_unitary_conj L d κ g hU hH
    (cooperPairOp L d x * cooperPairOp L d y)
  rw [hconjO, groundStateExpectation_smul, neg_one_mul] at heq
  have h2 : (2 : ℂ) *
      groundStateExpectation L d κ g (cooperPairOp L d x * cooperPairOp L d y) tildeA = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Vanishing of $\omega_0^{(\Lambda)}(\Delta_x^\dagger \Delta_y^\dagger)(\tilde{A})$ by
fermion-number conservation. -/
theorem groundStateExpectation_cooperPairOp_conjTranspose_mul_self (κ g : ℝ)
    (x y : Site L d) (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g
        ((cooperPairOp L d x)ᴴ * (cooperPairOp L d y)ᴴ) tildeA = 0 := by
  have hadj : (cooperPairOp L d x)ᴴ * (cooperPairOp L d y)ᴴ =
      (cooperPairOp L d y * cooperPairOp L d x)ᴴ :=
    (Matrix.conjTranspose_mul _ _).symm
  rw [hadj, groundStateExpectation_conjTranspose,
    groundStateExpectation_cooperPairOp_mul_self, star_zero]

/-- At distinct sites $x \neq y$, $\Delta_x$ and $\Delta_y^\dagger$ commute. -/
theorem commute_cooperPairOp_conjTranspose {x y : Site L d} (hne : x ≠ y) :
    Commute (cooperPairOp L d x) ((cooperPairOp L d y)ᴴ) := by
  change cooperPairOp L d x * (cooperPairOp L d y)ᴴ =
    (cooperPairOp L d y)ᴴ * cooperPairOp L d x
  have hstep : ∀ σ : Spin,
      annihilateOp L d x σ * (cooperPairOp L d y)ᴴ =
        (cooperPairOp L d y)ᴴ * annihilateOp L d x σ := fun σ ↦ by
    have hne1 : (x, σ) ≠ (y, .up) := fun h ↦ hne (congrArg Prod.fst h)
    have hne2 : (x, σ) ≠ (y, .down) := fun h ↦ hne (congrArg Prod.fst h)
    rw [conjTranspose_cooperPairOp, ← Matrix.mul_assoc,
      annihilateOp_mul_createOp_of_ne L d hne1, Matrix.neg_mul, Matrix.mul_assoc,
      annihilateOp_mul_createOp_of_ne L d hne2, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
  rw [cooperPairOp_def, Matrix.mul_assoc, hstep .up, ← Matrix.mul_assoc, hstep .down,
    Matrix.mul_assoc]

theorem cooperPairOp_mul_conjTranspose_eq {x y : Site L d} (hne : x ≠ y) :
    cooperPairOp L d x * (cooperPairOp L d y)ᴴ =
      ((cooperPairOp L d x)ᴴ * cooperPairOp L d y)ᴴ := by
  rw [(commute_cooperPairOp_conjTranspose L d hne).eq, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- Decomposition of the Majorana-like pairing correlation
$\omega_0^{(\Lambda)}(\Gamma_x^{(1)}\Gamma_y^{(1)})(\tilde{A})$ into particle-conserving
Cooper-pair terms. -/
theorem groundStateExpectation_majoranaPairOp1_mul (κ g : ℝ) (x y : Site L d)
    (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g (majoranaPairOp1 L d x * majoranaPairOp1 L d y) tildeA =
      groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) tildeA +
        groundStateExpectation L d κ g (cooperPairOp L d x * (cooperPairOp L d y)ᴴ) tildeA := by
  have hexpand :
      majoranaPairOp1 L d x * majoranaPairOp1 L d y =
        ((cooperPairOp L d x)ᴴ * (cooperPairOp L d y)ᴴ +
          (cooperPairOp L d x)ᴴ * cooperPairOp L d y) +
        (cooperPairOp L d x * (cooperPairOp L d y)ᴴ +
          cooperPairOp L d x * cooperPairOp L d y) := by
    rw [majoranaPairOp1_def, majoranaPairOp1_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  rw [hexpand, groundStateExpectation_add, groundStateExpectation_add, groundStateExpectation_add,
    groundStateExpectation_cooperPairOp_conjTranspose_mul_self,
    groundStateExpectation_cooperPairOp_mul_self, zero_add, add_zero]

/-- Real-part pairing correlation identity for distinct sites $x \neq y$:
$\omega_0^{(\Lambda)}(\Gamma_x^{(1)}\Gamma_y^{(1)})(\tilde{A}) =
2\,\mathrm{Re}\,\omega_0^{(\Lambda)}(a_{x,\uparrow}^\dagger a_{x,\downarrow}^\dagger
a_{y,\downarrow} a_{y,\uparrow})(\tilde{A})$. -/
theorem groundStateExpectation_majoranaPairOp1_mul_eq_two_re (κ g : ℝ) {x y : Site L d}
    (hne : x ≠ y) (tildeA : GaugeField L d) :
    groundStateExpectation L d κ g (majoranaPairOp1 L d x * majoranaPairOp1 L d y) tildeA =
      ((2 * (groundStateExpectation L d κ g
        ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) tildeA).re : ℝ) : ℂ) := by
  rw [groundStateExpectation_majoranaPairOp1_mul, cooperPairOp_mul_conjTranspose_eq L d hne,
    groundStateExpectation_conjTranspose]
  set z := groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) tildeA
  apply Complex.ext <;> simp [two_mul]

end NumberSymmetry

/-! ### Section 6.2 (Part 2): Pure-gauge equivalence class and vanishing of Eq. (6.11) -/

section PureGaugeAverage

/-- Pure-gauge classical gauge field $\tilde{A}_{x,y} = \varphi_x - \varphi_y$ associated with a
site phase function $\varphi : \Lambda \to \mathbb{R}$. -/
def pureGauge {L d : ℕ} (φ : Site L d → ℝ) : GaugeField L d where
  toFun x y := φ x - φ y
  map_swap' x y := by ring

@[simp]
theorem pureGauge_apply {L d : ℕ} (φ : Site L d → ℝ) (x y : Site L d) :
    pureGauge φ x y = φ x - φ y := by rfl

@[simp]
theorem pureGauge_zero {L d : ℕ} : pureGauge (0 : Site L d → ℝ) = 0 := by
  ext x y; simp

/-- Local $\mathrm{U}(1)$ gauge transformation unitary $U^{(\Lambda)}(\varphi)$ acting diagonally
by $\prod_{(x,\sigma) \in s} e^{i \varphi_x}$ on Fock occupation states. -/
noncomputable def gaugeTransformUnitary (L d : ℕ) (φ : Site L d → ℝ) : FockOp L d :=
  Matrix.diagonal (fun s : FockState L d ↦ ∏ m ∈ s, Complex.exp (I * (φ m.1 : ℂ)))

theorem gaugeTransformUnitary_def (L d : ℕ) (φ : Site L d → ℝ) :
    gaugeTransformUnitary L d φ =
      Matrix.diagonal (fun s : FockState L d ↦ ∏ m ∈ s, Complex.exp (I * (φ m.1 : ℂ))) := by rfl

theorem gaugeTransformUnitary_mul_conjTranspose (L d : ℕ) [NeZero L] (φ : Site L d → ℝ) :
    gaugeTransformUnitary L d φ * (gaugeTransformUnitary L d φ)ᴴ = 1 :=
  sitePhaseDiag_mul_conjTranspose L d φ

theorem conjTranspose_mul_gaugeTransformUnitary (L d : ℕ) [NeZero L] (φ : Site L d → ℝ) :
    (gaugeTransformUnitary L d φ)ᴴ * gaugeTransformUnitary L d φ = 1 :=
  conjTranspose_mul_sitePhaseDiag L d φ

/-- Representation of $U^{(\Lambda)}(\varphi)$ as the operator exponential of
$\sum_{\sigma} \sum_{x \in \Lambda} i \varphi_x n_{x,\sigma}$. -/
theorem gaugeTransformUnitary_eq_exp_sum (L d : ℕ) [NeZero L] (φ : Site L d → ℝ) :
    gaugeTransformUnitary L d φ =
      NormedSpace.exp
        (∑ σ : Spin, ∑ x : Site L d, (I * (φ x : ℂ)) • numberOp L d x σ) := by
  have hsum_diag :
      (∑ σ : Spin, ∑ x : Site L d, (I * (φ x : ℂ)) • numberOp L d x σ) =
        Matrix.diagonal (fun s : FockState L d ↦
          ∑ σ : Spin, ∑ x : Site L d, if (x, σ) ∈ s then I * (φ x : ℂ) else 0) := by
    ext s t
    simp only [Matrix.sum_apply, Matrix.smul_apply, numberOp_eq_diagonal, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs with hst
    · subst hst
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    · simp
  rw [hsum_diag, Matrix.exp_diagonal, gaugeTransformUnitary_def]
  congr 1
  ext s
  rw [congrFun (Pi.exp_def _) s, ← Complex.exp_eq_exp_ℂ]
  have hsum_s :
      (∑ σ : Spin, ∑ x : Site L d, if (x, σ) ∈ s then I * (φ x : ℂ) else 0) =
        ∑ m ∈ s, I * (φ m.1 : ℂ) := by
    rw [Finset.sum_comm,
      ← Fintype.sum_prod_type' (fun x σ ↦ if (x, σ) ∈ s then I * (φ x : ℂ) else 0)]
    simp [Finset.sum_ite_mem]
  rw [hsum_s, Complex.exp_sum]

theorem exp_numberOp_eq_diagonal (L d : ℕ) [NeZero L] (c : ℂ) (x : Site L d) (σ : Spin) :
    NormedSpace.exp (c • numberOp L d x σ) =
      Matrix.diagonal (fun s : FockState L d ↦
        Complex.exp (if (x, σ) ∈ s then c else 0)) := by
  have hsmul :
      c • numberOp L d x σ =
        Matrix.diagonal (fun s : FockState L d ↦ if (x, σ) ∈ s then c else 0) := by
    ext s t
    simp only [Matrix.smul_apply, numberOp_eq_diagonal, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hsmul, Matrix.exp_diagonal]
  congr 1
  ext s
  rw [congrFun (Pi.exp_def _) s, ← Complex.exp_eq_exp_ℂ]

private theorem noncommProd_diagonal {L d : ℕ} [NeZero L] {ι : Type*} (S : Finset ι)
    (g : ι → FockState L d → ℂ) (comm) :
    S.noncommProd (fun i ↦ (Matrix.diagonal (g i) : FockOp L d)) comm =
      Matrix.diagonal (fun s ↦ ∏ i ∈ S, g i s) := by
  induction S using Finset.cons_induction with
  | empty =>
    simp [Matrix.diagonal_one]
  | cons a T ha ih =>
    rw [Finset.noncommProd_cons, ih, Matrix.diagonal_mul_diagonal]
    congr 1
    ext s
    rw [Finset.prod_cons]

theorem commute_exp_numberOp (L d : ℕ) [NeZero L] (φ : Site L d → ℝ)
    (x y : Site L d) (σ τ : Spin) :
    Commute (NormedSpace.exp ((I * (φ x : ℂ)) • numberOp L d x σ))
      (NormedSpace.exp ((I * (φ y : ℂ)) • numberOp L d y τ)) := by
  change NormedSpace.exp _ * NormedSpace.exp _ = NormedSpace.exp _ * NormedSpace.exp _
  rw [exp_numberOp_eq_diagonal, exp_numberOp_eq_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext s
  exact mul_comm _ _

theorem commute_noncommProd_exp_numberOp (L d : ℕ) [NeZero L] (φ : Site L d → ℝ)
    (σ τ : Spin) :
    Commute
      (Finset.univ.noncommProd
        (fun x : Site L d ↦ NormedSpace.exp ((I * (φ x : ℂ)) • numberOp L d x σ))
        (fun x _ y _ _ ↦ commute_exp_numberOp L d φ x y σ σ))
      (Finset.univ.noncommProd
        (fun x : Site L d ↦ NormedSpace.exp ((I * (φ x : ℂ)) • numberOp L d x τ))
        (fun x _ y _ _ ↦ commute_exp_numberOp L d φ x y τ τ)) := by
  refine Finset.noncommProd_commute Finset.univ
    (fun x : Site L d ↦ NormedSpace.exp ((I * (φ x : ℂ)) • numberOp L d x τ)) _ _
    fun y _ ↦ ?_
  exact (Finset.noncommProd_commute Finset.univ
    (fun x : Site L d ↦ NormedSpace.exp ((I * (φ x : ℂ)) • numberOp L d x σ)) _ _
    fun x _ ↦ (commute_exp_numberOp L d φ x y σ τ).symm).symm

/-- Product factorization
$U^{(\Lambda)}(\varphi) = \prod_{\sigma = \uparrow, \downarrow} \prod_{x \in \Lambda}
\exp(i \varphi_x n_{x,\sigma})$. -/
theorem gaugeTransformUnitary_eq_noncommProd (L d : ℕ) [NeZero L] (φ : Site L d → ℝ) :
    gaugeTransformUnitary L d φ =
      Finset.univ.noncommProd
        (fun σ : Spin ↦
          Finset.univ.noncommProd
            (fun x : Site L d ↦ NormedSpace.exp ((I * (φ x : ℂ)) • numberOp L d x σ))
            (fun x _ y _ _ ↦ commute_exp_numberOp L d φ x y σ σ))
        (fun σ _ τ _ _ ↦ commute_noncommProd_exp_numberOp L d φ σ τ) := by
  have hinner : ∀ σ : Spin,
      Finset.univ.noncommProd
          (fun x : Site L d ↦ NormedSpace.exp ((I * (φ x : ℂ)) • numberOp L d x σ))
          (fun x _ y _ _ ↦ commute_exp_numberOp L d φ x y σ σ) =
        Matrix.diagonal (fun s : FockState L d ↦
          ∏ x : Site L d, Complex.exp (if (x, σ) ∈ s then I * (φ x : ℂ) else 0)) := fun σ ↦
    (Finset.noncommProd_congr rfl (fun x _ ↦ exp_numberOp_eq_diagonal L d _ x σ) _).trans
      (noncommProd_diagonal _ _ _)
  have houter :
      Finset.univ.noncommProd
          (fun σ : Spin ↦
            Finset.univ.noncommProd
              (fun x : Site L d ↦ NormedSpace.exp ((I * (φ x : ℂ)) • numberOp L d x σ))
              (fun x _ y _ _ ↦ commute_exp_numberOp L d φ x y σ σ))
          (fun σ _ τ _ _ ↦ commute_noncommProd_exp_numberOp L d φ σ τ) =
        Matrix.diagonal (fun s : FockState L d ↦
          ∏ σ : Spin, ∏ x : Site L d,
            Complex.exp (if (x, σ) ∈ s then I * (φ x : ℂ) else 0)) :=
    (Finset.noncommProd_congr (s₁ := (Finset.univ : Finset Spin)) rfl
      (fun σ _ ↦ hinner σ)
      (fun σ _ τ _ _ ↦ commute_noncommProd_exp_numberOp L d φ σ τ)).trans
      (noncommProd_diagonal _ _ _)
  rw [houter, gaugeTransformUnitary_def]
  congr 1
  ext s
  simp only [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset Spin)),
    ← Fintype.sum_prod_type' (fun x σ ↦ if (x, σ) ∈ s then I * (φ x : ℂ) else 0)]
  simp [Finset.sum_ite_mem]

/-- Local gauge transformation of the annihilation operator:
$[U^{(\Lambda)}(\varphi)]^\dagger a_{x,\sigma} U^{(\Lambda)}(\varphi) =
e^{i \varphi_x} a_{x,\sigma}$. -/
theorem conj_gaugeTransformUnitary_annihilateOp (L d : ℕ) [NeZero L] (φ : Site L d → ℝ)
    (x : Site L d) (σ : Spin) :
    (gaugeTransformUnitary L d φ)ᴴ * annihilateOp L d x σ * gaugeTransformUnitary L d φ =
      Complex.exp (I * (φ x : ℂ)) • annihilateOp L d x σ :=
  conj_sitePhaseDiag_annihilateOp L d φ x σ

/-- Local gauge transformation of the creation operator:
$[U^{(\Lambda)}(\varphi)]^\dagger a_{x,\sigma}^\dagger U^{(\Lambda)}(\varphi) =
e^{-i \varphi_x} a_{x,\sigma}^\dagger$. -/
theorem conj_gaugeTransformUnitary_createOp (L d : ℕ) [NeZero L] (φ : Site L d → ℝ)
    (x : Site L d) (σ : Spin) :
    (gaugeTransformUnitary L d φ)ᴴ * createOp L d x σ * gaugeTransformUnitary L d φ =
      Complex.exp (-I * (φ x : ℂ)) • createOp L d x σ :=
  conj_sitePhaseDiag_createOp L d φ x σ

/-- Cancellation of pure-gauge hopping phases under $U^{(\Lambda)}(\varphi)$:
$[U^{(\Lambda)}(\varphi)]^\dagger a_{x,\sigma}^\dagger e^{i(\varphi_x - \varphi_y)} a_{y,\sigma}
U^{(\Lambda)}(\varphi) = a_{x,\sigma}^\dagger a_{y,\sigma}$. -/
theorem conj_gaugeTransformUnitary_pureGauge_hop (L d : ℕ) [NeZero L] (φ : Site L d → ℝ)
    (x y : Site L d) (σ : Spin) :
    (gaugeTransformUnitary L d φ)ᴴ *
        (Complex.exp (I * (pureGauge φ x y : ℂ)) •
          (createOp L d x σ * annihilateOp L d y σ)) *
        gaugeTransformUnitary L d φ =
      createOp L d x σ * annihilateOp L d y σ := by
  change (sitePhaseDiag L d φ)ᴴ * _ * sitePhaseDiag L d φ = _
  rw [conj_sitePhaseDiag_hopTerm, ← Complex.exp_add, ← Complex.exp_add]
  have h0 : I * (pureGauge φ x y : ℂ) + -I * (φ x : ℂ) + I * (φ y : ℂ) = 0 := by
    simp only [pureGauge_apply, Complex.ofReal_sub]
    ring
  rw [h0, Complex.exp_zero, one_smul]

/-- Gauge covariance of `fermionHamiltonian` under a shift $\tilde{A} \mapsto \tilde{A} +
\mathrm{pureGauge}(\varphi)$. -/
theorem conj_gaugeTransformUnitary_fermionHamiltonian_add_pureGauge (L d : ℕ) [NeZero L]
    (κ g : ℝ) (tildeA : GaugeField L d) (φ : Site L d → ℝ) :
    (gaugeTransformUnitary L d φ)ᴴ *
        fermionHamiltonian L d κ g (tildeA + pureGauge φ) *
        gaugeTransformUnitary L d φ =
      fermionHamiltonian L d κ g tildeA :=
  conj_sitePhaseDiag_fermionHamiltonian_of_shift L d κ g tildeA (tildeA + pureGauge φ) φ
    fun _ _ ↦ rfl

/-- Unitary equivalence of the pure-gauge fermionic Hamiltonian with the $\tilde{A} = 0$
Hamiltonian:
$[U^{(\Lambda)}(\varphi)]^\dagger [\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A}) +
\bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})] U^{(\Lambda)}(\varphi) =
\bar{H}_{\mathrm{hop}}^{(\Lambda)}(0) + \bar{H}_{\mathrm{int}}^{(\Lambda)}(0)$. -/
theorem conj_gaugeTransformUnitary_fermionHamiltonian_pureGauge (L d : ℕ) [NeZero L]
    (κ g : ℝ) (φ : Site L d → ℝ) :
    (gaugeTransformUnitary L d φ)ᴴ *
        fermionHamiltonian L d κ g (pureGauge φ) *
        gaugeTransformUnitary L d φ =
      fermionHamiltonian L d κ g 0 := by
  simpa using conj_gaugeTransformUnitary_fermionHamiltonian_add_pureGauge L d κ g 0 φ

/-- Transformation rule for the two-site Cooper-pair ground-state expectation under a gauge shift
$\tilde{A} \mapsto \tilde{A} + \mathrm{pureGauge}(\varphi)$. -/
theorem groundStateExpectation_cooperPair_add_pureGauge (L d : ℕ) [NeZero L] (κ g : ℝ)
    (x y : Site L d) (tildeA : GaugeField L d) (φ : Site L d → ℝ) :
    groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y)
        (tildeA + pureGauge φ) =
      Complex.exp (-2 * I * (φ x : ℂ)) * Complex.exp (2 * I * (φ y : ℂ)) *
        groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) tildeA := by
  have hU := gaugeTransformUnitary_mul_conjTranspose L d φ
  have hH := conj_gaugeTransformUnitary_fermionHamiltonian_add_pureGauge L d κ g tildeA φ
  rw [groundStateExpectation_of_unitary_conj L d κ g hU hH]
  have hpair := conj_sitePhaseDiag_pairTerm L d φ 1 x y
  rw [one_smul, one_mul] at hpair
  change groundStateExpectation L d κ g
      ((sitePhaseDiag L d φ)ᴴ * ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) *
        sitePhaseDiag L d φ) tildeA = _
  rw [hpair, groundStateExpectation_smul]

/-- Phase factorization of the Cooper-pair ground-state expectation in a pure gauge
$\tilde{A}_{x,y} = \varphi_x - \varphi_y$. -/
theorem groundStateExpectation_cooperPair_pureGauge (L d : ℕ) [NeZero L] (κ g : ℝ)
    (x y : Site L d) (φ : Site L d → ℝ) :
    groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) (pureGauge φ) =
      Complex.exp (-2 * I * (φ x : ℂ)) * Complex.exp (2 * I * (φ y : ℂ)) *
        groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) 0 := by
  simpa using groundStateExpectation_cooperPair_add_pureGauge L d κ g x y 0 φ

/-- Normalized uniform probability measure $(2\pi)^{-1} d\theta$ on $(-\pi, \pi]$. -/
noncomputable def angleMeasure : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Ioc (-Real.pi) Real.pi)

theorem angleMeasure_def :
    angleMeasure =
      ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Ioc (-Real.pi) Real.pi) := by rfl

/-- `angleMeasure` has total mass $1$. -/
instance instIsProbabilityMeasureAngleMeasure : IsProbabilityMeasure angleMeasure where
  measure_univ := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [angleMeasure_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
      smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2pi.le)]
    have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [hlen, inv_mul_cancel₀ h2pi.ne', ENNReal.ofReal_one]

theorem isProbabilityMeasure_angleMeasure : IsProbabilityMeasure angleMeasure :=
  instIsProbabilityMeasureAngleMeasure

/-- Product probability measure $\prod_{x \in \Lambda} \frac{d\varphi_x}{2\pi}$ on site gauge
angles $\varphi : \Lambda \to (-\pi, \pi]$. -/
noncomputable def gaugeAngleProdMeasure (L d : ℕ) [NeZero L] : Measure (Site L d → ℝ) :=
  Measure.pi (fun _ : Site L d ↦ angleMeasure)

theorem gaugeAngleProdMeasure_def (L d : ℕ) [NeZero L] :
    gaugeAngleProdMeasure L d = Measure.pi (fun _ : Site L d ↦ angleMeasure) := by rfl

/-- `gaugeAngleProdMeasure` is a probability measure on `Site L d → ℝ`. -/
instance instIsProbabilityMeasureGaugeAngleProdMeasure (L d : ℕ) [NeZero L] :
    IsProbabilityMeasure (gaugeAngleProdMeasure L d) := by
  rw [gaugeAngleProdMeasure_def]
  infer_instance

theorem isProbabilityMeasure_gaugeAngleProdMeasure (L d : ℕ) [NeZero L] :
    IsProbabilityMeasure (gaugeAngleProdMeasure L d) :=
  instIsProbabilityMeasureGaugeAngleProdMeasure L d

theorem integral_exp_neg_two_I_angleMeasure :
    (∫ θ : ℝ, Complex.exp (-2 * I * (θ : ℂ)) ∂angleMeasure) = 0 := by
  have hc : (-2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [angleMeasure_def, integral_smul_measure, ← intervalIntegral.integral_of_le hle,
    integral_exp_mul_complex hc]
  have hpos : Complex.exp (-2 * I * (Real.pi : ℂ)) = 1 := by
    have harg : -2 * I * (Real.pi : ℂ) = -(2 * (Real.pi : ℂ) * I) := by ring
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hneg : Complex.exp (-2 * I * ((-Real.pi : ℝ) : ℂ)) = 1 := by
    have harg : -2 * I * ((-Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * I := by push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  rw [hpos, hneg, sub_self, zero_div, smul_zero]

/-- Ground-state expectation $\omega_0^{(\Lambda)}(\cdots) := \int d\varphi\,
\omega_0^{(\Lambda)}(\cdots)(\tilde{A})$ averaged over the pure-gauge equivalence class
$\tilde{A} = \mathrm{pureGauge}(\varphi)$. -/
noncomputable def gaugeAvgGroundStateExpectation (L d : ℕ) [NeZero L] (κ g : ℝ)
    (O : GaugeField L d → FockOp L d) : ℂ :=
  ∫ φ : Site L d → ℝ,
    groundStateExpectation L d κ g (O (pureGauge φ)) (pureGauge φ)
    ∂gaugeAngleProdMeasure L d

theorem gaugeAvgGroundStateExpectation_def (L d : ℕ) [NeZero L] (κ g : ℝ)
    (O : GaugeField L d → FockOp L d) :
    gaugeAvgGroundStateExpectation L d κ g O =
      ∫ φ : Site L d → ℝ,
        groundStateExpectation L d κ g (O (pureGauge φ)) (pureGauge φ)
        ∂gaugeAngleProdMeasure L d := by rfl

private noncomputable def cooperAngleFactor {L d : ℕ} (x y z : Site L d) (θ : ℝ) : ℂ :=
  if z = x then Complex.exp (-2 * I * (θ : ℂ))
  else if z = y then Complex.exp (2 * I * (θ : ℂ))
  else 1

private theorem integrable_cooperAngleFactor {L d : ℕ} (x y z : Site L d) :
    Integrable (cooperAngleFactor x y z) angleMeasure := by
  have hcont : Continuous (cooperAngleFactor x y z) := by
    unfold cooperAngleFactor
    split_ifs <;> fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ ↦ ?_)
  unfold cooperAngleFactor
  split_ifs
  · have harg : -2 * I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  · have harg : 2 * I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  · simp

private theorem prod_cooperAngleFactor {L d : ℕ} [NeZero L] {x y : Site L d} (hne : x ≠ y)
    (φ : Site L d → ℝ) :
    (∏ z : Site L d, cooperAngleFactor x y z (φ z)) =
      Complex.exp (-2 * I * (φ x : ℂ)) * Complex.exp (2 * I * (φ y : ℂ)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  have hy_mem : y ∈ Finset.univ.erase x :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase x) _ hy_mem]
  have hrest :
      ∏ z ∈ (Finset.univ.erase x).erase y, cooperAngleFactor x y z (φ z) = 1 := by
    refine Finset.prod_eq_one fun z hz ↦ ?_
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    simp [cooperAngleFactor, hzx, hzy]
  rw [hrest, mul_one]
  simp [cooperAngleFactor, hne.symm]

/-- Integrability of the pure-gauge two-site Cooper-pair ground-state expectation with respect to
`gaugeAngleProdMeasure`. -/
theorem integrable_groundStateExpectation_cooperPair_pureGauge (L d : ℕ) [NeZero L]
    (κ g : ℝ) (x y : Site L d) :
    Integrable
      (fun φ : Site L d → ℝ ↦
        groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y)
          (pureGauge φ))
      (gaugeAngleProdMeasure L d) := by
  by_cases hne : x = y
  · subst hne
    have hconst :
        (fun φ : Site L d → ℝ ↦
          groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d x)
            (pureGauge φ)) =
        fun _ ↦ groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d x) 0 := by
      ext φ
      rw [groundStateExpectation_cooperPair_pureGauge, ← Complex.exp_add]
      have h0 : -2 * I * (φ x : ℂ) + 2 * I * (φ x : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul]
    rw [hconst]
    exact integrable_const _
  · have hprod : Integrable
        (fun φ : Site L d → ℝ ↦ ∏ z : Site L d, cooperAngleFactor x y z (φ z))
        (gaugeAngleProdMeasure L d) := by
      rw [gaugeAngleProdMeasure_def]
      exact Integrable.fintype_prod fun z ↦ integrable_cooperAngleFactor x y z
    have hmul := hprod.mul_const
      (groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) 0)
    refine hmul.congr (Filter.Eventually.of_forall fun φ ↦ ?_)
    dsimp only
    rw [prod_cooperAngleFactor hne φ, ← groundStateExpectation_cooperPair_pureGauge]

/-- Vanishing of the gauge-averaged superconducting Cooper-pair correlation for $x \neq y$:
$\omega_0^{(\Lambda)}(a_{x,\uparrow}^\dagger a_{x,\downarrow}^\dagger
a_{y,\downarrow} a_{y,\uparrow}) = 0$. -/
theorem gaugeAvgGroundStateExpectation_cooperPair_eq_zero (L d : ℕ) [NeZero L]
    (κ g : ℝ) {x y : Site L d} (hne : x ≠ y) :
    gaugeAvgGroundStateExpectation L d κ g
        (fun _ ↦ (cooperPairOp L d x)ᴴ * cooperPairOp L d y) = 0 := by
  rw [gaugeAvgGroundStateExpectation_def]
  have heq :
      (fun φ : Site L d → ℝ ↦
        groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y)
          (pureGauge φ)) =
      fun φ : Site L d → ℝ ↦
        (∏ z : Site L d, cooperAngleFactor x y z (φ z)) *
          groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) 0 := by
    ext φ
    rw [prod_cooperAngleFactor hne φ, groundStateExpectation_cooperPair_pureGauge]
  rw [heq, integral_mul_const, gaugeAngleProdMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod]
  have hzero :
      (∏ z : Site L d, ∫ θ : ℝ, cooperAngleFactor x y z θ ∂angleMeasure) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
    simpa [cooperAngleFactor] using integral_exp_neg_two_I_angleMeasure
  rw [hzero, zero_mul]

/-- Vanishing of the gauge-averaged Majorana-like pairing correlation
$\omega_0^{(\Lambda)}(\Gamma_x^{(1)}\Gamma_y^{(1)}) = 0$ for $x \neq y$. -/
theorem gaugeAvgGroundStateExpectation_majoranaPairOp1_eq_zero (L d : ℕ) [NeZero L]
    (κ g : ℝ) {x y : Site L d} (hne : x ≠ y) :
    gaugeAvgGroundStateExpectation L d κ g
        (fun _ ↦ majoranaPairOp1 L d x * majoranaPairOp1 L d y) = 0 := by
  rw [gaugeAvgGroundStateExpectation_def]
  have heq :
      (fun φ : Site L d → ℝ ↦
        groundStateExpectation L d κ g (majoranaPairOp1 L d x * majoranaPairOp1 L d y)
          (pureGauge φ)) =
      fun φ : Site L d → ℝ ↦
        groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y)
          (pureGauge φ) +
        groundStateExpectation L d κ g ((cooperPairOp L d y)ᴴ * cooperPairOp L d x)
          (pureGauge φ) := by
    ext φ
    rw [groundStateExpectation_majoranaPairOp1_mul,
      (commute_cooperPairOp_conjTranspose L d hne).eq]
  rw [heq, integral_add
    (integrable_groundStateExpectation_cooperPair_pureGauge L d κ g x y)
    (integrable_groundStateExpectation_cooperPair_pureGauge L d κ g y x)]
  change gaugeAvgGroundStateExpectation L d κ g
      (fun _ ↦ (cooperPairOp L d x)ᴴ * cooperPairOp L d y) +
    gaugeAvgGroundStateExpectation L d κ g
      (fun _ ↦ (cooperPairOp L d y)ᴴ * cooperPairOp L d x) = 0
  rw [gaugeAvgGroundStateExpectation_cooperPair_eq_zero L d κ g hne,
    gaugeAvgGroundStateExpectation_cooperPair_eq_zero L d κ g hne.symm, add_zero]

end PureGaugeAverage

/-! ### Section 6.2 (Part 3): Gauge-invariant string Cooper-pair observable (Eqs. (6.12)–(6.14)) -/

section StringObservable

/-- Nearest-neighbor lattice path $\gamma = (x_0, x_1, \dots, x_\ell)$ in $\Lambda$ from $x$ to $y$
satisfying $|x_j - x_{j+1}| = 1$ for every $0 \le j < \ell$. -/
structure LatticePath (L d : ℕ) (x y : Site L d) : Type where
  /-- Number of nearest-neighbor steps $\ell$ along the path. -/
  len : ℕ
  /-- Sequence of $\ell + 1$ lattice sites $x_0, x_1, \dots, x_\ell$. -/
  pts : Fin (len + 1) → Site L d
  /-- Initial endpoint $x_0 = x$. -/
  head_eq : pts 0 = x
  /-- Terminal endpoint $x_\ell = y$. -/
  last_eq : pts (Fin.last len) = y
  /-- Nearest-neighbor step condition $|x_j - x_{j+1}| = 1$ for $0 \le j < \ell$. -/
  step_adj : ∀ j : Fin len, IsNearestNeighbor (pts j.castSucc) (pts j.succ)

/-- Trivial zero-step lattice path from a site $x$ to itself. -/
def LatticePath.refl {L d : ℕ} (x : Site L d) : LatticePath L d x x where
  len := 0
  pts := fun _ ↦ x
  head_eq := rfl
  last_eq := rfl
  step_adj j := Fin.elim0 j

/-- Single-step lattice path across a nearest-neighbor bond $|x - y| = 1$. -/
def LatticePath.single {L d : ℕ} {x y : Site L d} (h : IsNearestNeighbor x y) :
    LatticePath L d x y where
  len := 1
  pts := ![x, y]
  head_eq := rfl
  last_eq := rfl
  step_adj j := by
    fin_cases j
    exact h

/-- Path-ordered line sum $\tilde{A}[\gamma] := \sum_{j=0}^{\ell-1} \tilde{A}_{x_j, x_{j+1}}$ of a
classical gauge field along a nearest-neighbor path $\gamma$. -/
def pathPhase {L d : ℕ} {x y : Site L d} (tildeA : GaugeField L d)
    (γ : LatticePath L d x y) : ℝ :=
  ∑ j : Fin γ.len, tildeA (γ.pts j.castSucc) (γ.pts j.succ)

theorem pathPhase_def {L d : ℕ} {x y : Site L d} (tildeA : GaugeField L d)
    (γ : LatticePath L d x y) :
    pathPhase tildeA γ = ∑ j : Fin γ.len, tildeA (γ.pts j.castSucc) (γ.pts j.succ) := by rfl

@[simp]
theorem pathPhase_zero {L d : ℕ} {x y : Site L d} (γ : LatticePath L d x y) :
    pathPhase (0 : GaugeField L d) γ = 0 := by
  simp [pathPhase_def]

theorem pathPhase_add {L d : ℕ} {x y : Site L d} (A B : GaugeField L d)
    (γ : LatticePath L d x y) :
    pathPhase (A + B) γ = pathPhase A γ + pathPhase B γ := by
  simp [pathPhase_def, Finset.sum_add_distrib]

private theorem sum_fin_sub_succ :
    ∀ (n : ℕ) (g : Fin (n + 1) → ℝ),
      (∑ j : Fin n, (g j.castSucc - g j.succ)) = g 0 - g (Fin.last n)
  | 0, g => by simp [Fin.last]
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have hih := sum_fin_sub_succ n (g ∘ Fin.castSucc)
    simp only [Function.comp_apply, Fin.castSucc_zero] at hih
    have hsucc : ∀ j : Fin n, (g (Fin.castSucc j.succ)) = g j.castSucc.succ := fun _ ↦ rfl
    simp only [hsucc] at hih
    have hlast : g (Fin.succ (Fin.last n)) = g (Fin.last (n + 1)) := rfl
    rw [hih, hlast]
    ring

/-- Telescoping of the line sum of a pure gauge field along any path from $x$ to $y$:
$(\mathrm{pureGauge}\,\varphi)[\gamma] = \varphi_x - \varphi_y$. -/
@[simp]
theorem pathPhase_pureGauge {L d : ℕ} {x y : Site L d} (φ : Site L d → ℝ)
    (γ : LatticePath L d x y) :
    pathPhase (pureGauge φ) γ = φ x - φ y := by
  rw [pathPhase_def]
  simp only [pureGauge_apply]
  exact (sum_fin_sub_succ γ.len (φ ∘ γ.pts)).trans
    (by simp [Function.comp_apply, γ.head_eq, γ.last_eq])

theorem pathPhase_add_pureGauge {L d : ℕ} {x y : Site L d} (tildeA : GaugeField L d)
    (φ : Site L d → ℝ) (γ : LatticePath L d x y) :
    pathPhase (tildeA + pureGauge φ) γ = pathPhase tildeA γ + (φ x - φ y) := by
  rw [pathPhase_add, pathPhase_pureGauge]

/-- Gauge-invariant string Cooper-pair observable
$e^{2i \tilde{A}[\gamma]} a_{x,\uparrow}^\dagger a_{x,\downarrow}^\dagger
a_{y,\downarrow} a_{y,\uparrow}$ along a nearest-neighbor path $\gamma$ from $x$ to $y$. -/
noncomputable def stringCooperPairOp (L d : ℕ) [NeZero L] {x y : Site L d}
    (γ : LatticePath L d x y) (tildeA : GaugeField L d) : FockOp L d :=
  Complex.exp (2 * I * (pathPhase tildeA γ : ℂ)) •
    ((cooperPairOp L d x)ᴴ * cooperPairOp L d y)

theorem stringCooperPairOp_def (L d : ℕ) [NeZero L] {x y : Site L d}
    (γ : LatticePath L d x y) (tildeA : GaugeField L d) :
    stringCooperPairOp L d γ tildeA =
      Complex.exp (2 * I * (pathPhase tildeA γ : ℂ)) •
        ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) := by rfl

@[simp]
theorem stringCooperPairOp_zero (L d : ℕ) [NeZero L] {x y : Site L d}
    (γ : LatticePath L d x y) :
    stringCooperPairOp L d γ 0 = (cooperPairOp L d x)ᴴ * cooperPairOp L d y := by
  rw [stringCooperPairOp_def, pathPhase_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_smul]

/-- Exact local $\mathrm{U}(1)$ gauge invariance of the ground-state expectation of the string
Cooper-pair observable for every background gauge field $\tilde{A}$ and site phase $\varphi$. -/
theorem groundStateExpectation_stringCooperPair_add_pureGauge (L d : ℕ) [NeZero L]
    (κ g : ℝ) {x y : Site L d} (γ : LatticePath L d x y)
    (tildeA : GaugeField L d) (φ : Site L d → ℝ) :
    groundStateExpectation L d κ g (stringCooperPairOp L d γ (tildeA + pureGauge φ))
        (tildeA + pureGauge φ) =
      groundStateExpectation L d κ g (stringCooperPairOp L d γ tildeA) tildeA := by
  rw [stringCooperPairOp_def, stringCooperPairOp_def, groundStateExpectation_smul,
    groundStateExpectation_smul, pathPhase_add_pureGauge,
    groundStateExpectation_cooperPair_add_pureGauge, ← mul_assoc, ← mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem groundStateExpectation_stringCooperPair_pureGauge (L d : ℕ) [NeZero L]
    (κ g : ℝ) {x y : Site L d} (γ : LatticePath L d x y) (φ : Site L d → ℝ) :
    groundStateExpectation L d κ g (stringCooperPairOp L d γ (pureGauge φ)) (pureGauge φ) =
      groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) 0 := by
  simpa using groundStateExpectation_stringCooperPair_add_pureGauge L d κ g γ 0 φ

theorem integrable_groundStateExpectation_stringCooperPair_pureGauge (L d : ℕ) [NeZero L]
    (κ g : ℝ) {x y : Site L d} (γ : LatticePath L d x y) :
    Integrable
      (fun φ : Site L d → ℝ ↦
        groundStateExpectation L d κ g (stringCooperPairOp L d γ (pureGauge φ)) (pureGauge φ))
      (gaugeAngleProdMeasure L d) := by
  simp only [groundStateExpectation_stringCooperPair_pureGauge]
  exact integrable_const _

/-- Equality of the pure-gauge-averaged string Cooper-pair correlation with the gauge-fixed
$\tilde{A} = 0$ Cooper-pair correlation:
$\omega_0^{(\Lambda)}(a_{x,\uparrow}^\dagger e^{2i \tilde{A}[\gamma]} a_{x,\downarrow}^\dagger
a_{y,\downarrow} a_{y,\uparrow}) =
\omega_0^{(\Lambda)}(a_{x,\uparrow}^\dagger a_{x,\downarrow}^\dagger
a_{y,\downarrow} a_{y,\uparrow})(0)$. -/
theorem gaugeAvgGroundStateExpectation_stringCooperPair (L d : ℕ) [NeZero L]
    (κ g : ℝ) {x y : Site L d} (γ : LatticePath L d x y) :
    gaugeAvgGroundStateExpectation L d κ g (stringCooperPairOp L d γ) =
      groundStateExpectation L d κ g ((cooperPairOp L d x)ᴴ * cooperPairOp L d y) 0 := by
  rw [gaugeAvgGroundStateExpectation_def]
  simp only [groundStateExpectation_stringCooperPair_pureGauge, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul]

end StringObservable

end Papers.arxiv_2205_00835
