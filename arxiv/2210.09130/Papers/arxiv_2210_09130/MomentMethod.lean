module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Vielma-Leal, Ademir Pastor,
   "Exact Controllability and Stabilization for Linear Dispersive PDE’s on the Two-Dimensional
   Torus", arXiv:2210.09130, https://arxiv.org/abs/2210.09130, DOI:
   https://doi.org/10.1137/22m1529361. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Ingham.Haraux
public import Papers.arxiv_2210_09130.StripControl
public import Papers.arxiv_2210_09130.WellPosedness

import Mathlib.Data.Set.Card

/-!
# Moment Method, Eigenvalue Hypotheses, and Biorthogonal Exponential Bases

Adjoint duality characterization (Lemma 4.1), the Fourier moment equation (Corollary 4.2),
spectral symmetry/multiplicity hypotheses `(H2)` and `(H3)`, maximal eigenvalue transversals `𝕁`
and `𝕀`, uniform and asymptotic eigenvalue gaps `γ` and `γ'` (including Remark 1.3), and the
biorthogonal exponential family `q_k` (Lemma 4.4 and Step 1 extension) under standard Lean axioms,
formalizing Sections 1 and 4.1 of `arXiv:2210.09130`.

## Main declarations

* Adjoint problem & duality (Lemma 4.1): `Papers.arxiv_2210_09130.adjointDualSolution`,
  `Papers.arxiv_2210_09130.adjointDualSolution_properties`,
  `Papers.arxiv_2210_09130.controlledEvolution_eq_iff_adjoint_pairing`,
  `Papers.arxiv_2210_09130.exists_control_iff_adjoint_pairing`.
* Moment equation (Corollary 4.2): `Papers.arxiv_2210_09130.momentEquation_phaseGroup`,
  `Papers.arxiv_2210_09130.controlledEvolution_eq_iff_moment_eq`,
  `Papers.arxiv_2210_09130.exists_control_iff_moment_eq`.
* Spectral hypotheses & transversals: `Papers.arxiv_2210_09130.IsHypH2`,
  `Papers.arxiv_2210_09130.HypH2`, `Papers.arxiv_2210_09130.IsHypH3`,
  `Papers.arxiv_2210_09130.HypH3`, `Papers.arxiv_2210_09130.IsEigenvalueTransversal`,
  `Papers.arxiv_2210_09130.canonicalTransversal`, `Papers.arxiv_2210_09130.eigenvalueGap`,
  `Papers.arxiv_2210_09130.asymptoticEigenvalueGap`,
  `Papers.arxiv_2210_09130.one_le_eigenvalueGap_of_int` (Remark 1.3).
* Biorthogonal basis (Lemma 4.4): `Papers.arxiv_2210_09130.biorthogonalTransversalBasis`,
  `Papers.arxiv_2210_09130.biorthogonalTransversalBasis_unique`,
  `Papers.arxiv_2210_09130.extendedBiorthogonalFamily`,
  `Papers.arxiv_2210_09130.extendedBiorthogonalFamily_intervalIntegral`.

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Section 1 (`(H2)`, `(H3)`,
  `\eqref{gammacon}`–`\eqref{gammalinhacond1}`, Remark 1.3) and Section 4 Lemma 4.1, Corollary
  4.2, Lemma 4.4, and
  `\eqref{defq}`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2210_09130

/-! ### 1. Adjoint Problem and Duality Characterization (Lemma 4.1) -/

/-- Order-shifting isometric equivalences commute with any diagonal phase group `phaseGroup`. -/
@[simp, grind =] theorem weightShiftEquiv_phaseGroup (lam : ℤ × ℤ → ℝ) (s₁ s₂ : ℝ) (t : ℝ)
    (u : TorusSobolev2 s₁) :
    weightShiftEquiv s₁ s₂ (phaseGroup lam s₁ t u) =
      phaseGroup lam s₂ t (weightShiftEquiv s₁ s₂ u) := by
  ext k
  simp only [weightShiftEquiv_coeff, phaseGroup_coeff]
  ring

@[simp, grind =] theorem weightShiftEquiv_dispersiveGroup (b : ℤ × ℤ → ℝ) (s₁ s₂ : ℝ) (t : ℝ)
    (u : TorusSobolev2 s₁) :
    weightShiftEquiv s₁ s₂ (dispersiveGroup b s₁ t u) =
      dispersiveGroup b s₂ t (weightShiftEquiv s₁ s₂ u) := by
  simp only [dispersiveGroup_def, weightShiftEquiv_phaseGroup]

/-- Solution `φ(t) ∈ (H_p^s(𝕋²))'` of the backward adjoint PDE `∂_t φ = ∂_x L φ` with terminal
state `φ(T) = φ₀` (`\eqref{adsis}`). -/
def adjointDualSolution (b : ℤ × ℤ → ℝ) (s : ℝ) (T : ℝ)
    (φ₀ : StrongDual ℂ (TorusSobolev2 s)) (t : ℝ) : StrongDual ℂ (TorusSobolev2 s) :=
  dualityEquiv s (dispersiveGroup b (-s) (t - T) ((dualityEquiv s).symm φ₀))

theorem adjointDualSolution_def (b : ℤ × ℤ → ℝ) (s : ℝ) (T : ℝ)
    (φ₀ : StrongDual ℂ (TorusSobolev2 s)) (t : ℝ) :
    adjointDualSolution b s T φ₀ t =
      dualityEquiv s (dispersiveGroup b (-s) (t - T) ((dualityEquiv s).symm φ₀)) := by rfl

@[simp, grind =] theorem adjointDualSolution_terminal (b : ℤ × ℤ → ℝ) (s : ℝ) (T : ℝ)
    (φ₀ : StrongDual ℂ (TorusSobolev2 s)) :
    adjointDualSolution b s T φ₀ T = φ₀ := by
  rw [adjointDualSolution_def, sub_self, (dispersiveGroup b (-s)).map_zero_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Compatibility between `adjointDualSolution` in `(H_p^s(𝕋²))'` and the Riesz-dual backward
unitary orbit in `H_p^s(𝕋²)`. -/
theorem adjointDualSolution_apply_eq_inner (b : ℤ × ℤ → ℝ) (s : ℝ) (T : ℝ)
    (φ₀ : StrongDual ℂ (TorusSobolev2 s)) (t : ℝ) (w : TorusSobolev2 s) :
    adjointDualSolution b s T φ₀ t w =
      ⟪dispersiveGroup b s (t - T) ((InnerProductSpace.toDual ℂ (TorusSobolev2 s)).symm φ₀),
        w⟫_ℂ := by
  have hsymm : weightShiftEquiv (-s) s ((dualityEquiv s).symm φ₀) =
      (InnerProductSpace.toDual ℂ (TorusSobolev2 s)).symm φ₀ := by
    apply (InnerProductSpace.toDual ℂ (TorusSobolev2 s)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply,
      ← dualityEquiv_def, LinearIsometryEquiv.apply_symm_apply]
  rw [adjointDualSolution_def]
  nth_rw 1 [dualityEquiv_def]
  rw [LinearIsometryEquiv.trans_apply, weightShiftEquiv_dispersiveGroup, hsymm,
    InnerProductSpace.toDual_apply_apply]

/-- Well-posedness and uniqueness of the adjoint terminal-value problem `\eqref{adsis}`:
`adjointDualSolution b s T φ₀` is continuous into `(H_p^s(𝕋²))'`, solves `∂_t φ = ∂_x L φ` in
`H_p^{-s - r}(𝕋²)` with `φ(T) = φ₀`, and is unique on `[0, T]` for `0 < T`. -/
theorem adjointDualSolution_properties (b : ℤ × ℤ → ℝ) {r : ℝ} (hb : IsOrderMultiplier b r)
    (s : ℝ) {T : ℝ} (hT : 0 < T) (φ₀ : StrongDual ℂ (TorusSobolev2 s)) :
    let hinc : -s - r ≤ -s := by linarith [hb.one_le_order]
    let φ := adjointDualSolution b s T φ₀
    Continuous φ ∧
    (∀ t : ℝ, HasDerivAt
      (fun τ ↦ inclusion hinc ((dualityEquiv s).symm (φ τ)))
      (dxL b hb (-s) ((dualityEquiv s).symm (φ t))) t) ∧
    φ T = φ₀ ∧
    (∀ ψ : ℝ → StrongDual ℂ (TorusSobolev2 s),
      ContinuousOn ψ (Set.Icc 0 T) →
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt
        (fun τ ↦ inclusion hinc ((dualityEquiv s).symm (ψ τ)))
        (dxL b hb (-s) ((dualityEquiv s).symm (ψ t))) t) →
      ψ T = φ₀ → ∀ t ∈ Set.Icc 0 T, ψ t = φ t) := by
  intro hinc φ
  set w₀ : TorusSobolev2 (-s) := (dualityEquiv s).symm φ₀
  have hcont : Continuous φ :=
    (dualityEquiv s).continuous.comp
      (((dispersiveGroup b (-s)).continuous_unitaryCLM_apply
        (isUnitary_dispersiveGroup b (-s)) w₀).comp (continuous_id.sub continuous_const))
  have hsymm_φ (τ : ℝ) : (dualityEquiv s).symm (φ τ) = dispersiveGroup b (-s) (τ - T) w₀ := by
    simp [φ, adjointDualSolution_def, w₀]
  have hderiv (t : ℝ) : HasDerivAt
      (fun τ ↦ inclusion hinc ((dualityEquiv s).symm (φ τ)))
      (dxL b hb (-s) ((dualityEquiv s).symm (φ t))) t := by
    simp only [hsymm_φ]
    have hd := (hasDerivAt_inclusion_dispersiveGroup b hb (-s) w₀ (t - T)).scomp t
      ((hasDerivAt_id' t).sub_const T)
    simpa only [Function.comp_def, one_smul] using hd
  refine ⟨hcont, hderiv, adjointDualSolution_terminal b s T φ₀,
    fun ψ hψ_cont hψ_deriv hψT t ht ↦ ?_⟩
  apply (dualityEquiv s).symm.injective
  let w : ℝ → TorusSobolev2 (-s) :=
    fun τ ↦ (dualityEquiv s).symm (ψ τ) - (dualityEquiv s).symm (φ τ)
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    ((dualityEquiv s).symm.continuous.comp_continuousOn hψ_cont).sub
      ((dualityEquiv s).symm.continuous.comp hcont).continuousOn
  have hwT : w T = 0 := by simp [w, hψT, φ]
  suffices hzero : w t = 0 from sub_eq_zero.1 hzero
  ext k; rw [zero_coeff]
  have hw_coeff_cont : ContinuousOn (fun τ ↦ (w τ).coeff k) (Set.Icc 0 T) := by
    simpa only [Function.comp_def, coeffCLM_apply] using
      (coeffCLM (-s) k).continuous.comp_continuousOn hw_cont
  let F : ℝ → ℂ := fun τ ↦
    Complex.exp (-Complex.I * (dispersionEigenvalue b k : ℂ) * (τ : ℂ)) * (w τ).coeff k
  have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn).mul hw_coeff_cont
  have hF_deriv_ioo (τ : ℝ) (hτ : τ ∈ Set.Ioo 0 T) : HasDerivAt F 0 τ := by
    have hd_sub := (hψ_deriv τ hτ).sub (hderiv τ)
    have hfk : HasDerivAt (fun θ : ℝ ↦ (w θ).coeff k)
        (Complex.I * (dispersionEigenvalue b k : ℂ) * (w τ).coeff k) τ := by
      have hcomp := ((coeffCLM (-s - r) k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt τ hd_sub
      simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', Pi.sub_apply,
        coeffCLM_apply, sub_coeff, inclusion_coeff, map_sub, dxL_coeff, mul_sub, w] using hcomp
    have hexp := ((hasDerivAt_id' τ).ofReal_comp.const_mul
      (-Complex.I * (dispersionEigenvalue b k : ℂ))).cexp
    have hprod := hexp.mul hfk
    convert hprod using 1
    push_cast; ring
  have hF_ioo_const (x y : ℝ) (hx : x ∈ Set.Ioo 0 T) (hy : y ∈ Set.Ioo 0 T) : F x = F y :=
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun τ hτ ↦ (hF_deriv_ioo τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hF_deriv_ioo τ hτ).deriv) hx hy
  have hmid : (T / 2 : ℝ) ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
  have hF_eq_mid : Set.EqOn F (fun _ ↦ F (T / 2)) (Set.Icc 0 T) :=
    Set.EqOn.of_subset_closure (fun τ hτ ↦ hF_ioo_const τ (T / 2) hτ hmid)
      hF_cont continuousOn_const Set.Ioo_subset_Icc_self (closure_Ioo hT.ne).symm.subset
  have hFt : F t = 0 := by
    rw [hF_eq_mid ht, ← hF_eq_mid ⟨hT.le, le_rfl⟩]
    simp [F, hwT]
  exact (mul_eq_zero.1 hFt).resolve_left (Complex.exp_ne_zero _)

/-- Lemma 4.1 (`\label{charact}`, `\eqref{CEQ}`) for a given control `h`: exact steering from `0`
to `u₁` at time `T > 0` is equivalent to the adjoint duality identity against every terminal dual
state `φ₀ ∈ (H_p^s(𝕋²))'`. -/
theorem controlledEvolution_eq_iff_adjoint_pairing {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ)
    {T : ℝ} (hT : 0 < T) (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)))
    (u₁ : TorusSobolev2 s) :
    controlledEvolution hg₁ hg₂ b s 0 h T = u₁ ↔
      ∀ φ₀ : StrongDual ℂ (TorusSobolev2 s),
        ∫ t in (0 : ℝ)..T,
          adjointDualSolution b s T φ₀ t (stripOpG hg₁ hg₂ s (h t)) = φ₀ u₁ := by
  rw [controlledEvolution_def, Semigroups.mildEvolution_eq_iff_forall_inner
    (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) (stripOpG hg₁ hg₂ s) hT (Lp.memLp h)]
  constructor
  · intro hfor φ₀
    simpa only [adjointDualSolution_apply_eq_inner, StronglyContinuousGroup.unitaryCLM_apply,
      InnerProductSpace.toDual_symm_apply] using
      hfor ((InnerProductSpace.toDual ℂ (TorusSobolev2 s)).symm φ₀)
  · intro hfor ψ₀
    simpa only [adjointDualSolution_apply_eq_inner, StronglyContinuousGroup.unitaryCLM_apply,
      LinearIsometryEquiv.symm_apply_apply, InnerProductSpace.toDual_apply_apply] using
      hfor (InnerProductSpace.toDual ℂ (TorusSobolev2 s) ψ₀)

/-- Lemma 4.1 (`\label{charact}`, `L545–560`): existence of a control `h ∈ L²([0, T]; H_p^s(𝕋²))`
steering `u₀ = 0` to `u₁` is equivalent to existence of `h` satisfying the adjoint pairing identity
`\eqref{CEQ}` (generalized to arbitrary `u₁ : TorusSobolev2 s`). -/
theorem exists_control_iff_adjoint_pairing {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) {T : ℝ} (hT : 0 < T)
    (u₁ : TorusSobolev2 s) :
    (∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
      controlledEvolution hg₁ hg₂ b s 0 h T = u₁) ↔
    ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
      ∀ φ₀ : StrongDual ℂ (TorusSobolev2 s),
        ∫ t in (0 : ℝ)..T,
          adjointDualSolution b s T φ₀ t (stripOpG hg₁ hg₂ s (h t)) = φ₀ u₁ :=
  exists_congr fun h ↦ controlledEvolution_eq_iff_adjoint_pairing hg₁ hg₂ b s hT h u₁

/-! ### 2. Fourier Moment Equation (Corollary 4.2) -/

/-- General Fourier moment equation for any diagonal phase group `phaseGroup lam s` and bounded
control operator `B : E →L[ℂ] H_p^s(𝕋²)` (`s ≥ 0`, `T > 0`). -/
theorem momentEquation_phaseGroup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam : ℤ × ℤ → ℝ) {s : ℝ} (hs : 0 ≤ s) (B : E →L[ℂ] TorusSobolev2 s) {T : ℝ} (hT : 0 < T)
    {h : ℝ → E} (hh : MemLp h 2 (volume.restrict (Set.Icc 0 T))) (u₁ : TorusSobolev2 s) :
    Semigroups.mildEvolution (phaseGroup lam s) (isUnitary_phaseGroup lam s) B 0 h T = u₁ ↔
      ∀ k : ℤ × ℤ,
        ∫ t in (0 : ℝ)..T,
          ⟪Complex.exp (-Complex.I * (lam k : ℂ) * ((T - t : ℝ) : ℂ)) • psiMode 0 k,
            inclusion hs (B (h t))⟫_ℂ =
          (2 * Real.pi : ℂ) * u₁.coeff k := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [TorusSobolev2.ext_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  have hint := intervalIntegrable_phaseGroup_apply lam s B ⟨hT.le, le_rfl⟩ hh T
  have hlhs : (2 * Real.pi : ℂ) *
      (Semigroups.mildEvolution (phaseGroup lam s) (isUnitary_phaseGroup lam s) B 0 h T).coeff k =
      ∫ t in (0 : ℝ)..T,
        ⟪Complex.exp (-Complex.I * (lam k : ℂ) * ((T - t : ℝ) : ℂ)) • psiMode 0 k,
          inclusion hs (B (h t))⟫_ℂ := by
    rw [Semigroups.mildEvolution_apply, map_zero, zero_add, ← coeffCLM_apply s k,
      ← ContinuousLinearMap.intervalIntegral_comp_comm (coeffCLM s k) hint,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_smul_left, ← Complex.exp_conj, inner_psiMode_zero_left, inclusion_coeff]
    simp only [coeffCLM_apply, StronglyContinuousGroup.unitaryCLM_apply, phaseGroup_coeff,
      map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    ring
  constructor
  · intro heq
    rw [← hlhs, heq]
  · intro heq
    exact mul_left_cancel₀ h2pi (hlhs.trans heq)

/-- Corollary 4.2 (`\label{Momenteq}`, `\eqref{Momenteq1}`) for a given control `h`:
`controlledEvolution` steers `0` to `u₁` at time `T > 0` if and only if every Fourier mode satisfies
the moment equation `\eqref{Momenteq1}`. -/
theorem controlledEvolution_eq_iff_moment_eq {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) (hs : 0 ≤ s) {T : ℝ} (hT : 0 < T)
    (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))) (u₁ : TorusSobolev2 s) :
    controlledEvolution hg₁ hg₂ b s 0 h T = u₁ ↔
      ∀ k : ℤ × ℤ,
        ∫ t in (0 : ℝ)..T,
          ⟪Complex.exp (-Complex.I * (dispersionEigenvalue b k : ℂ) * ((T - t : ℝ) : ℂ)) •
            psiMode 0 k, inclusion hs (stripOpG hg₁ hg₂ s (h t))⟫_ℂ =
          (2 * Real.pi : ℂ) * u₁.coeff k := by
  simpa only [controlledEvolution_def, dispersiveGroup_def] using
    momentEquation_phaseGroup (dispersionEigenvalue b) hs (stripOpG hg₁ hg₂ s) hT
      (Lp.memLp h) u₁

/-- Corollary 4.2 (`\label{Momenteq}`, `L568–575`): for `s ≥ 0`, `T > 0`, and any target
`u₁ ∈ H_p^s(𝕋²)` (including `û₁(0, 0) = 0`), existence of a control
`h ∈ L²([0, T]; H_p^s(𝕋²))` steering `0` to `u₁` is equivalent to existence of `h` solving the
moment system `\eqref{Momenteq1}`. -/
theorem exists_control_iff_moment_eq {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) (hs : 0 ≤ s) {T : ℝ} (hT : 0 < T)
    (u₁ : TorusSobolev2 s) :
    (∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
      controlledEvolution hg₁ hg₂ b s 0 h T = u₁) ↔
    ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
      ∀ k : ℤ × ℤ,
        ∫ t in (0 : ℝ)..T,
          ⟪Complex.exp (-Complex.I * (dispersionEigenvalue b k : ℂ) * ((T - t : ℝ) : ℂ)) •
            psiMode 0 k, inclusion hs (stripOpG hg₁ hg₂ s (h t))⟫_ℂ =
          (2 * Real.pi : ℂ) * u₁.coeff k :=
  exists_congr fun h ↦ controlledEvolution_eq_iff_moment_eq hg₁ hg₂ b s hs hT h u₁

/-! ### 3. Spectral Hypotheses `(H2)` and `(H3)`, Transversals, Remark 1.3, and Lemma 4.4 -/

/-- Eigenvalue level set `I(k') := {k ∈ ℤ² : λ_k = λ_{k'}}` (`L206`). -/
def eigenvalueFiber (lam : ℤ × ℤ → ℝ) (k' : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {k : ℤ × ℤ | lam k = lam k'}

theorem mem_eigenvalueFiber_iff (lam : ℤ × ℤ → ℝ) (k' k : ℤ × ℤ) :
    k ∈ eigenvalueFiber lam k' ↔ lam k = lam k' := Iff.rfl

/-- Cardinality `m(k') := #I(k')` in `ℕ∞` (allowing `⊤` on coordinate axes where eigenvalues may
have infinite multiplicity, `L206`, `L216`). -/
def eigenvalueMultiplicity (lam : ℤ × ℤ → ℝ) (k' : ℤ × ℤ) : ℕ∞ :=
  Set.encard (eigenvalueFiber lam k')

theorem eigenvalueMultiplicity_def (lam : ℤ × ℤ → ℝ) (k' : ℤ × ℤ) :
    eigenvalueMultiplicity lam k' = Set.encard (eigenvalueFiber lam k') := by rfl

/-- Spectral symmetry and off-axis multiplicity hypothesis `(H2)` (`L209–214`) stated on an
eigenvalue map `lam : ℤ × ℤ → ℝ`. -/
structure IsHypH2 (lam : ℤ × ℤ → ℝ) : Prop where
  /-- Evenness in the first frequency: `λ_{(-k₁, k₂)} = λ_{(k₁, k₂)}`. -/
  even_fst : ∀ k₁ k₂ : ℤ, lam (-k₁, k₂) = lam (k₁, k₂)
  /-- Oddness in the second frequency: `λ_{(k₁, -k₂)} = -λ_{(k₁, k₂)}`. -/
  odd_snd : ∀ k₁ k₂ : ℤ, lam (k₁, -k₂) = -lam (k₁, k₂)
  /-- Injectivity in `j₂` when `k₁ ≠ 0`: `λ_{(k₁, j₂)} = λ_{(k₁, k₂)} → j₂ = k₂`. -/
  unique_snd : ∀ {k₁ : ℤ} (k₂ j₂ : ℤ), k₁ ≠ 0 → lam (k₁, j₂) = lam (k₁, k₂) → j₂ = k₂
  /-- Up-to-sign uniqueness in `j₁` when `k₂ ≠ 0`: `λ_{(j₁, k₂)} = λ_{(k₁, k₂)} → j₁ = ±k₁`. -/
  unique_fst : ∀ (k₁ : ℤ) {k₂ : ℤ} (j₁ : ℤ), k₂ ≠ 0 → lam (j₁, k₂) = lam (k₁, k₂) →
    j₁ = k₁ ∨ j₁ = -k₁

/-- Hypothesis `(H2)` for a Fourier multiplier symbol `b : ℤ × ℤ → ℝ` (`λ_k = k₁ b(k)`). -/
def HypH2 (b : ℤ × ℤ → ℝ) : Prop := IsHypH2 (dispersionEigenvalue b)

theorem hypH2_def (b : ℤ × ℤ → ℝ) : HypH2 b ↔ IsHypH2 (dispersionEigenvalue b) := Iff.rfl

/-- Spectral symmetry and off-axis multiplicity hypothesis `(H3)` (`L258–263`) stated on an
eigenvalue map `lam : ℤ × ℤ → ℝ`. -/
structure IsHypH3 (lam : ℤ × ℤ → ℝ) : Prop where
  /-- Oddness in the first frequency: `λ_{(-k₁, k₂)} = -λ_{(k₁, k₂)}`. -/
  odd_fst : ∀ k₁ k₂ : ℤ, lam (-k₁, k₂) = -lam (k₁, k₂)
  /-- Evenness in the second frequency: `λ_{(k₁, -k₂)} = λ_{(k₁, k₂)}`. -/
  even_snd : ∀ k₁ k₂ : ℤ, lam (k₁, -k₂) = lam (k₁, k₂)
  /-- Up-to-sign uniqueness in `j₂` when `k₁ ≠ 0`: `λ_{(k₁, j₂)} = λ_{(k₁, k₂)} → j₂ = ±k₂`. -/
  unique_snd : ∀ {k₁ : ℤ} (k₂ j₂ : ℤ), k₁ ≠ 0 → lam (k₁, j₂) = lam (k₁, k₂) →
    j₂ = k₂ ∨ j₂ = -k₂
  /-- Injectivity in `j₁` when `k₂ ≠ 0`: `λ_{(j₁, k₂)} = λ_{(k₁, k₂)} → j₁ = k₁`. -/
  unique_fst : ∀ (k₁ : ℤ) {k₂ : ℤ} (j₁ : ℤ), k₂ ≠ 0 → lam (j₁, k₂) = lam (k₁, k₂) → j₁ = k₁

/-- Hypothesis `(H3)` for a Fourier multiplier symbol `b : ℤ × ℤ → ℝ` (`λ_k = k₁ b(k)`). -/
def HypH3 (b : ℤ × ℤ → ℝ) : Prop := IsHypH3 (dispersionEigenvalue b)

theorem hypH3_def (b : ℤ × ℤ → ℝ) : HypH3 b ↔ IsHypH3 (dispersionEigenvalue b) := Iff.rfl

theorem IsHypH2.zero_snd {lam : ℤ × ℤ → ℝ} (h : IsHypH2 lam) (k₁ : ℤ) : lam (k₁, 0) = 0 := by
  have hodd := h.odd_snd k₁ 0
  linarith [show lam (k₁, (-0 : ℤ)) = lam (k₁, 0) by simp]

theorem IsHypH2.zero_zero {lam : ℤ × ℤ → ℝ} (h : IsHypH2 lam) : lam (0, 0) = 0 := h.zero_snd 0

theorem IsHypH3.zero_fst {lam : ℤ × ℤ → ℝ} (h : IsHypH3 lam) (k₂ : ℤ) : lam (0, k₂) = 0 := by
  have hodd := h.odd_fst 0 k₂
  linarith [show lam ((-0 : ℤ), k₂) = lam (0, k₂) by simp]

theorem IsHypH3.zero_zero {lam : ℤ × ℤ → ℝ} (h : IsHypH3 lam) : lam (0, 0) = 0 := h.zero_fst 0

theorem IsHypH2.eq_iff_of_fst_ne_zero {lam : ℤ × ℤ → ℝ} (h : IsHypH2 lam) {k₁ : ℤ}
    (hk₁ : k₁ ≠ 0) (k₂ j₂ : ℤ) : lam (k₁, j₂) = lam (k₁, k₂) ↔ j₂ = k₂ :=
  ⟨h.unique_snd k₂ j₂ hk₁, fun heq ↦ heq ▸ rfl⟩

theorem IsHypH2.eq_iff_of_snd_ne_zero {lam : ℤ × ℤ → ℝ} (h : IsHypH2 lam) (k₁ : ℤ) {k₂ : ℤ}
    (hk₂ : k₂ ≠ 0) (j₁ : ℤ) : lam (j₁, k₂) = lam (k₁, k₂) ↔ j₁ = k₁ ∨ j₁ = -k₁ := by
  refine ⟨h.unique_fst k₁ j₁ hk₂, ?_⟩
  rintro (rfl | rfl)
  · rfl
  · exact h.even_fst k₁ k₂

/-- Coordinate swap `(k₁, k₂) ↦ (k₂, k₁)` exchanges `(H2)` and `(H3)`. -/
theorem isHypH2_swap_iff (lam : ℤ × ℤ → ℝ) :
    IsHypH2 (fun k : ℤ × ℤ ↦ lam k.swap) ↔ IsHypH3 lam := by
  constructor
  · intro h
    exact
      { odd_fst := fun k₁ k₂ ↦ h.odd_snd k₂ k₁
        even_snd := fun k₁ k₂ ↦ h.even_fst k₂ k₁
        unique_snd := fun {k₁} k₂ j₂ hk₁ heq ↦ h.unique_fst k₂ j₂ hk₁ heq
        unique_fst := fun k₁ {k₂} j₁ hk₂ heq ↦ h.unique_snd k₁ j₁ hk₂ heq }
  · intro h
    exact
      { even_fst := fun k₁ k₂ ↦ h.even_snd k₂ k₁
        odd_snd := fun k₁ k₂ ↦ h.odd_fst k₂ k₁
        unique_snd := fun {k₁} k₂ j₂ hk₁ heq ↦ h.unique_fst k₂ j₂ hk₁ heq
        unique_fst := fun k₁ {k₂} j₁ hk₂ heq ↦ h.unique_snd k₁ j₁ hk₂ heq }

/-- Maximal subset `J ⊆ ℤ × ℤ` picking exactly one representative for each distinct eigenvalue in
`Set.range lam` (`L218`, `L265`, `L635–638`). -/
structure IsEigenvalueTransversal (lam : ℤ × ℤ → ℝ) (J : Set (ℤ × ℤ)) : Prop where
  /-- Distinct indices in `J` have distinct eigenvalues (`λ_k ≠ λ_{k'}` for `k ≠ k'`). -/
  injOn : Set.InjOn lam J
  /-- Maximality: every eigenvalue `λ_k` (`k ∈ ℤ²`) is represented in `J`. -/
  exists_eq : ∀ k : ℤ × ℤ, ∃ k' ∈ J, lam k = lam k'

/-- Canonical transversal `𝕁 ⊆ ℤ × ℤ` choosing one preimage for every value in `Set.range lam`. -/
def canonicalTransversal (lam : ℤ × ℤ → ℝ) : Set (ℤ × ℤ) :=
  Set.range (fun y : Set.range lam ↦ Classical.choose y.2)

theorem isEigenvalueTransversal_canonicalTransversal (lam : ℤ × ℤ → ℝ) :
    IsEigenvalueTransversal lam (canonicalTransversal lam) := by
  refine ⟨?_, fun k ↦ ?_⟩
  · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ heq
    have hy : y₁ = y₂ := Subtype.ext (by
      rw [← Classical.choose_spec y₁.2, ← Classical.choose_spec y₂.2, heq])
    rw [hy]
  · refine ⟨Classical.choose (Set.mem_range_self k), ⟨⟨lam k, Set.mem_range_self k⟩, rfl⟩, ?_⟩
    exact (Classical.choose_spec (Set.mem_range_self k)).symm

/-- Unique representative `k' ∈ J` of `k ∈ ℤ × ℤ` satisfying `lam k' = lam k`. -/
def IsEigenvalueTransversal.repr {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) (k : ℤ × ℤ) : J :=
  ⟨Classical.choose (hJ.exists_eq k), (Classical.choose_spec (hJ.exists_eq k)).1⟩

theorem IsEigenvalueTransversal.lam_repr {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) (k : ℤ × ℤ) :
    lam (hJ.repr k).1 = lam k :=
  (Classical.choose_spec (hJ.exists_eq k)).2.symm

theorem IsEigenvalueTransversal.repr_eq_iff {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) (k : ℤ × ℤ) (k' : J) :
    hJ.repr k = k' ↔ lam k = lam k'.1 := by
  refine ⟨fun h ↦ by rw [← h, hJ.lam_repr], fun h ↦ Subtype.ext ?_⟩
  exact hJ.injOn (hJ.repr k).2 k'.2 ((hJ.lam_repr k).trans h)

@[simp, grind =] theorem IsEigenvalueTransversal.repr_coe {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) (k' : J) :
    hJ.repr k'.1 = k' :=
  (hJ.repr_eq_iff k'.1 k').2 rfl

theorem IsEigenvalueTransversal.repr_eq_repr_iff {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) (j k : ℤ × ℤ) :
    hJ.repr j = hJ.repr k ↔ lam j = lam k := by
  rw [hJ.repr_eq_iff, hJ.lam_repr]

/-- Eigenvalue-preserving bijection between any two transversals `J₁` and `J₂` of `lam`. -/
def transversalEquiv {lam : ℤ × ℤ → ℝ} {J₁ J₂ : Set (ℤ × ℤ)}
    (hJ₁ : IsEigenvalueTransversal lam J₁) (hJ₂ : IsEigenvalueTransversal lam J₂) :
    J₁ ≃ J₂ where
  toFun x := hJ₂.repr x.1
  invFun y := hJ₁.repr y.1
  left_inv x := (hJ₁.repr_eq_iff (hJ₂.repr x.1).1 x).2 (hJ₂.lam_repr x.1)
  right_inv y := (hJ₂.repr_eq_iff (hJ₁.repr y.1).1 y).2 (hJ₁.lam_repr y.1)

theorem lam_transversalEquiv {lam : ℤ × ℤ → ℝ} {J₁ J₂ : Set (ℤ × ℤ)}
    (hJ₁ : IsEigenvalueTransversal lam J₁) (hJ₂ : IsEigenvalueTransversal lam J₂) (x : J₁) :
    lam (transversalEquiv hJ₁ hJ₂ x).1 = lam x.1 :=
  hJ₂.lam_repr x.1

/-- Uniform distinct-eigenvalue gap `γ := inf_{k ≠ k' ∈ 𝕁} |λ_k - λ_{k'}|` in `ℝ≥0∞`
(`\eqref{gammacon}`, `\eqref{gammacon1}`). -/
def eigenvalueGap (lam : ℤ × ℤ → ℝ) : ℝ≥0∞ :=
  Fourier.freqGap (fun k : canonicalTransversal lam ↦ lam k.1)

theorem eigenvalueGap_def (lam : ℤ × ℤ → ℝ) :
    eigenvalueGap lam = Fourier.freqGap (fun k : canonicalTransversal lam ↦ lam k.1) := by rfl

/-- Asymptotic distinct-eigenvalue gap
`γ' := sup_{S ⊂ 𝕁 finite} inf_{k ≠ k' ∈ 𝕁 \ S} |λ_k - λ_{k'}|` in `ℝ≥0∞`
(`\eqref{gammalinhacond}`, `\eqref{gammalinhacond1}`). -/
def asymptoticEigenvalueGap (lam : ℤ × ℤ → ℝ) : ℝ≥0∞ :=
  Fourier.asymptoticFreqGap (fun k : canonicalTransversal lam ↦ lam k.1)

theorem asymptoticEigenvalueGap_def (lam : ℤ × ℤ → ℝ) :
    asymptoticEigenvalueGap lam =
      Fourier.asymptoticFreqGap (fun k : canonicalTransversal lam ↦ lam k.1) := by rfl

/-- `eigenvalueGap` is independent of the choice of eigenvalue transversal `J`. -/
theorem eigenvalueGap_eq_of_transversal {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) :
    eigenvalueGap lam = Fourier.freqGap (fun k : J ↦ lam k.1) := by
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  rw [eigenvalueGap_def, ← Fourier.freqGap_comp_equiv (fun k : J ↦ lam k.1)
    (transversalEquiv hcan hJ)]
  congr 1; ext x; exact (lam_transversalEquiv hcan hJ x).symm

/-- `asymptoticEigenvalueGap` is independent of the choice of eigenvalue transversal `J`. -/
theorem asymptoticEigenvalueGap_eq_of_transversal {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) :
    asymptoticEigenvalueGap lam = Fourier.asymptoticFreqGap (fun k : J ↦ lam k.1) := by
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  rw [asymptoticEigenvalueGap_def, ← Fourier.asymptoticFreqGap_comp_equiv (fun k : J ↦ lam k.1)
    (transversalEquiv hcan hJ)]
  congr 1; ext x; exact (lam_transversalEquiv hcan hJ x).symm

theorem eigenvalueGap_le_asymptoticEigenvalueGap (lam : ℤ × ℤ → ℝ) :
    eigenvalueGap lam ≤ asymptoticEigenvalueGap lam := by
  rw [eigenvalueGap_def, asymptoticEigenvalueGap_def]
  exact Fourier.freqGap_le_asymptoticFreqGap _

/-- Transversal-free upper bound on `eigenvalueGap`: any two modes with distinct eigenvalues bound
`γ` from above. -/
theorem eigenvalueGap_le_of_lam_ne {lam : ℤ × ℤ → ℝ} {k k' : ℤ × ℤ} (hne : lam k ≠ lam k') :
    eigenvalueGap lam ≤ ENNReal.ofReal |lam k - lam k'| := by
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  have hrepr_ne : hcan.repr k ≠ hcan.repr k' :=
    fun heq ↦ hne ((hcan.repr_eq_repr_iff k k').1 heq)
  rw [eigenvalueGap_def, ← hcan.lam_repr k, ← hcan.lam_repr k']
  exact Fourier.freqGap_le_of_ne (μ := fun x : canonicalTransversal lam ↦ lam x.1) hrepr_ne

/-- Transversal-free lower-bound characterization of `eigenvalueGap`. -/
theorem ofReal_le_eigenvalueGap_iff {lam : ℤ × ℤ → ℝ} {δ : ℝ} :
    ENNReal.ofReal δ ≤ eigenvalueGap lam ↔
      ∀ k k' : ℤ × ℤ, lam k ≠ lam k' → δ ≤ |lam k - lam k'| := by
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  rw [eigenvalueGap_def, Fourier.ofReal_le_freqGap_iff]
  constructor
  · intro h k k' hne
    have hrepr_ne : hcan.repr k ≠ hcan.repr k' :=
      fun heq ↦ hne ((hcan.repr_eq_repr_iff k k').1 heq)
    simpa only [hcan.lam_repr] using h (hcan.repr k) (hcan.repr k') hrepr_ne
  · intro h i j hij
    exact h i.1 j.1 fun heq ↦ hij (Subtype.ext (hcan.injOn i.2 j.2 heq))

/-- Transversal-free sequential upper bound on `asymptoticEigenvalueGap`: if two sequences
`p, q : ℕ → ℤ × ℤ` each take pairwise distinct `lam`-values and satisfy `lam (p n) ≠ lam (q n)` and
`|lam (p n) - lam (q n)| ≤ δ` for all `n`, then `γ' ≤ δ`. -/
theorem asymptoticEigenvalueGap_le_of_seq {lam : ℤ × ℤ → ℝ} {δ : ℝ} {p q : ℕ → ℤ × ℤ}
    (hp : Function.Injective (fun n : ℕ ↦ lam (p n)))
    (hq : Function.Injective (fun n : ℕ ↦ lam (q n)))
    (hne : ∀ n : ℕ, lam (p n) ≠ lam (q n))
    (hle : ∀ n : ℕ, |lam (p n) - lam (q n)| ≤ δ) :
    asymptoticEigenvalueGap lam ≤ ENNReal.ofReal δ := by
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  rw [asymptoticEigenvalueGap_def, Fourier.asymptoticFreqGap_def, iSup_le_iff]
  intro S
  have hp_inj : Function.Injective (fun n : ℕ ↦ hcan.repr (p n)) :=
    fun m n hmn ↦ hp ((hcan.repr_eq_repr_iff (p m) (p n)).1 hmn)
  have hq_inj : Function.Injective (fun n : ℕ ↦ hcan.repr (q n)) :=
    fun m n hmn ↦ hq ((hcan.repr_eq_repr_iff (q m) (q n)).1 hmn)
  have hfin_p : ((fun n : ℕ ↦ hcan.repr (p n)) ⁻¹' (S : Set _)).Finite :=
    S.finite_toSet.preimage hp_inj.injOn
  have hfin_q : ((fun n : ℕ ↦ hcan.repr (q n)) ⁻¹' (S : Set _)).Finite :=
    S.finite_toSet.preimage hq_inj.injOn
  obtain ⟨n, hn⟩ := (hfin_p.union hfin_q).infinite_compl.nonempty
  have hnp : hcan.repr (p n) ∉ S := fun hm ↦ hn (Or.inl hm)
  have hnq : hcan.repr (q n) ∉ S := fun hm ↦ hn (Or.inr hm)
  let ip : {x : canonicalTransversal lam // x ∉ S} := ⟨hcan.repr (p n), hnp⟩
  let iq : {x : canonicalTransversal lam // x ∉ S} := ⟨hcan.repr (q n), hnq⟩
  have hipq : ip ≠ iq := fun heq ↦
    hne n ((hcan.repr_eq_repr_iff (p n) (q n)).1 (congrArg Subtype.val heq))
  calc Fourier.freqGap (fun i : {x : canonicalTransversal lam // x ∉ S} ↦ lam i.1.1)
      ≤ ENNReal.ofReal |lam ip.1.1 - lam iq.1.1| :=
        Fourier.freqGap_le_of_ne
          (μ := fun i : {x : canonicalTransversal lam // x ∉ S} ↦ lam i.1.1) hipq
    _ = ENNReal.ofReal |lam (p n) - lam (q n)| := by
        simp only [ip, iq, hcan.lam_repr]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (hle n)

theorem isEigenvalueTransversal_swap {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) :
    IsEigenvalueTransversal (fun k ↦ lam k.swap) (Prod.swap ⁻¹' J) := by
  refine ⟨fun x hx y hy heq ↦ ?_, fun k ↦ ?_⟩
  · have hswap := hJ.injOn hx hy heq
    exact Prod.swap_injective hswap
  · obtain ⟨k', hk', heq⟩ := hJ.exists_eq k.swap
    exact ⟨k'.swap, by simp [hk'], by simp [heq]⟩

theorem eigenvalueGap_swap (lam : ℤ × ℤ → ℝ) :
    eigenvalueGap (fun k : ℤ × ℤ ↦ lam k.swap) = eigenvalueGap lam := by
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  rw [eigenvalueGap_eq_of_transversal (isEigenvalueTransversal_swap hcan), eigenvalueGap_def]
  let e : (Prod.swap ⁻¹' canonicalTransversal lam : Set (ℤ × ℤ)) ≃ canonicalTransversal lam :=
    { toFun := fun x ↦ ⟨x.1.swap, x.2⟩
      invFun := fun y ↦ ⟨y.1.swap, by simp [y.2]⟩
      left_inv := fun x ↦ Subtype.ext (Prod.swap_swap x.1)
      right_inv := fun y ↦ Subtype.ext (Prod.swap_swap y.1) }
  exact Fourier.freqGap_comp_equiv (fun y : canonicalTransversal lam ↦ lam y.1) e

theorem asymptoticEigenvalueGap_swap (lam : ℤ × ℤ → ℝ) :
    asymptoticEigenvalueGap (fun k : ℤ × ℤ ↦ lam k.swap) = asymptoticEigenvalueGap lam := by
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  rw [asymptoticEigenvalueGap_eq_of_transversal (isEigenvalueTransversal_swap hcan),
    asymptoticEigenvalueGap_def]
  let e : (Prod.swap ⁻¹' canonicalTransversal lam : Set (ℤ × ℤ)) ≃ canonicalTransversal lam :=
    { toFun := fun x ↦ ⟨x.1.swap, x.2⟩
      invFun := fun y ↦ ⟨y.1.swap, by simp [y.2]⟩
      left_inv := fun x ↦ Subtype.ext (Prod.swap_swap x.1)
      right_inv := fun y ↦ Subtype.ext (Prod.swap_swap y.1) }
  exact Fourier.asymptoticFreqGap_comp_equiv (fun y : canonicalTransversal lam ↦ lam y.1) e

/-- Remark 1.3 (`L292–294`): if `λ_k ∈ ℤ` for all `k ∈ J` on an eigenvalue transversal `J`, then
`γ ≥ 1` and `γ' ≥ 1`. -/
theorem one_le_eigenvalueGap_of_transversal_int {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) (hint : ∀ k ∈ J, ∃ n : ℤ, lam k = n) :
    1 ≤ eigenvalueGap lam ∧ 1 ≤ asymptoticEigenvalueGap lam := by
  rw [eigenvalueGap_eq_of_transversal hJ, asymptoticEigenvalueGap_eq_of_transversal hJ]
  exact Fourier.one_le_freqGap_and_asymptoticFreqGap_of_int
    (fun i j hij ↦ Subtype.ext (hJ.injOn i.2 j.2 hij))
    (fun i ↦ hint i.1 i.2)

/-- Remark 1.3 (`L292–294`): if `λ_k ∈ ℤ` for all `k ∈ ℤ × ℤ`, then `γ ≥ 1` and `γ' ≥ 1`. -/
theorem one_le_eigenvalueGap_of_int {lam : ℤ × ℤ → ℝ}
    (hint : ∀ k : ℤ × ℤ, ∃ n : ℤ, lam k = n) :
    1 ≤ eigenvalueGap lam ∧ 1 ≤ asymptoticEigenvalueGap lam :=
  one_le_eigenvalueGap_of_transversal_int (isEigenvalueTransversal_canonicalTransversal lam)
    fun k _ ↦ hint k

/-- Closed exponential subspace `H := closure(span {e^{-i λ_k t} : k ∈ J})` in `L²([0, T])`
(Lemma 4.4, `L613`). -/
def transversalExpSubspace (lam : ℤ × ℤ → ℝ) (J : Set (ℤ × ℤ)) (T : ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) :=
  Fourier.expSpanSubmodule T (fun k : J ↦ lam k.1)

theorem transversalExpSubspace_def (lam : ℤ × ℤ → ℝ) (J : Set (ℤ × ℤ)) (T : ℝ) :
    transversalExpSubspace lam J T = Fourier.expSpanSubmodule T (fun k : J ↦ lam k.1) := by rfl

/-- Lemma 4.4 (`\label{basislemma}`, `L612–621`): Riesz basis property of `{e^{-i λ_k t}}_{k ∈ J}`
in `H` when `γ > 0` and `T > 2π / γ'`. -/
theorem exists_isRieszBasis_transversalExp {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ
      (Fourier.expSpanFamily T (fun k : J ↦ lam k.1)) A B := by
  rw [eigenvalueGap_eq_of_transversal hJ] at hγ
  rw [asymptoticEigenvalueGap_eq_of_transversal hJ] at hγ'
  exact Fourier.exists_isRieszBasis_expSpanSubmodule hT hγ hγ'

/-- Lemma 4.4: unique biorthogonal family `{q_k}_{k ∈ J} ⊆ H` in
`L²([0, T])`. -/
def biorthogonalTransversalBasis {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) :
    J → Lp ℂ 2 (volume.restrict (Set.Icc 0 T)) :=
  Fourier.biorthogonalExpBasis (μ := fun k : J ↦ lam k.1) hT
    (by rwa [← eigenvalueGap_eq_of_transversal hJ])
    (by rwa [← asymptoticEigenvalueGap_eq_of_transversal hJ])

theorem biorthogonalTransversalBasis_def {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) :
    biorthogonalTransversalBasis hJ hT hγ hγ' =
      Fourier.biorthogonalExpBasis (μ := fun k : J ↦ lam k.1) hT
        (by rwa [← eigenvalueGap_eq_of_transversal hJ])
        (by rwa [← asymptoticEigenvalueGap_eq_of_transversal hJ]) := by rfl

theorem biorthogonalTransversalBasis_mem {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (k : J) :
    biorthogonalTransversalBasis hJ hT hγ hγ' k ∈ transversalExpSubspace lam J T := by
  rw [biorthogonalTransversalBasis_def, transversalExpSubspace_def]
  exact Fourier.biorthogonalExpBasis_mem hT _ _ k

/-- Lemma 4.4 (`\eqref{dualbg}`, `L615`): biorthogonality identity
`∫₀^T e^{-i λ_j t} conj(q_k(t)) dt = δ_{j, k}` for all `j, k ∈ J`. -/
theorem biorthogonalTransversalBasis_intervalIntegral {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (j k : J) :
    (∫ t in (0 : ℝ)..T,
      Complex.exp (-Complex.I * (lam j.1 : ℂ) * (t : ℂ)) *
        starRingEnd ℂ (biorthogonalTransversalBasis hJ hT hγ hγ' k t)) =
      if j = k then 1 else 0 := by
  rw [biorthogonalTransversalBasis_def]
  exact Fourier.biorthogonalExpBasis_intervalIntegral (μ := fun x : J ↦ lam x.1) hT _ _ j k

/-- Lemma 4.4 (`\label{basislemma}`, `L612–618`): uniqueness of the biorthogonal basis in `H`
together with its Riesz-sequence property on `L²([0, T])`. -/
theorem biorthogonalTransversalBasis_unique {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    {q' : J → Lp ℂ 2 (volume.restrict (Set.Icc 0 T))}
    (hmem : ∀ k : J, q' k ∈ transversalExpSubspace lam J T)
    (hbi : ∀ j k : J,
      (∫ t in (0 : ℝ)..T,
        Complex.exp (-Complex.I * (lam j.1 : ℂ) * (t : ℂ)) * starRingEnd ℂ (q' k t)) =
        if j = k then 1 else 0) :
    q' = biorthogonalTransversalBasis hJ hT hγ hγ' := by
  rw [biorthogonalTransversalBasis_def]
  refine Fourier.biorthogonalExpBasis_unique (μ := fun x : J ↦ lam x.1) hT _ _
    (fun k ↦ by simpa only [← transversalExpSubspace_def] using hmem k) fun j k ↦ ?_
  rw [Fourier.inner_right_expIccZeroLp hT.le]
  convert hbi j k using 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

theorem exists_isRieszSequence_biorthogonalTransversalBasis {lam : ℤ × ℤ → ℝ} {J : Set (ℤ × ℤ)}
    (hJ : IsEigenvalueTransversal lam J) {T : ℝ} (hT : 0 < T) (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
      (biorthogonalTransversalBasis hJ hT hγ hγ') A B := by
  rw [biorthogonalTransversalBasis_def]
  exact Fourier.exists_isRieszSequence_biorthogonalExpBasis (μ := fun x : J ↦ lam x.1) hT _ _

/-- Step 1 extension (`\eqref{defq}`, `L635–638`): `q_k := q_{k'}` for all `k ∈ ℤ × ℤ`, where
`k' ∈ 𝕁` is the unique representative with `λ_k = λ_{k'}`. -/
def extendedBiorthogonalFamily {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (k : ℤ × ℤ) : Lp ℂ 2 (volume.restrict (Set.Icc 0 T)) :=
  biorthogonalTransversalBasis (isEigenvalueTransversal_canonicalTransversal lam) hT hγ hγ'
    ((isEigenvalueTransversal_canonicalTransversal lam).repr k)

theorem extendedBiorthogonalFamily_def {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (k : ℤ × ℤ) :
    extendedBiorthogonalFamily hT hγ hγ' k =
      biorthogonalTransversalBasis (isEigenvalueTransversal_canonicalTransversal lam) hT hγ hγ'
        ((isEigenvalueTransversal_canonicalTransversal lam).repr k) := by rfl

theorem extendedBiorthogonalFamily_eq_of_lam_eq {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    {j k : ℤ × ℤ} (heq : lam j = lam k) :
    extendedBiorthogonalFamily hT hγ hγ' j = extendedBiorthogonalFamily hT hγ hγ' k := by
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  rw [extendedBiorthogonalFamily_def, extendedBiorthogonalFamily_def,
    (hcan.repr_eq_repr_iff j k).2 heq]

/-- Key biorthogonality identity of the extended family (`\eqref{dualbg}`–`\eqref{defq}`):
`∫₀^T e^{-i λ_k t} conj(q_j(t)) dt = 1` if `λ_k = λ_j`, and `0` otherwise. -/
theorem extendedBiorthogonalFamily_intervalIntegral {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T)
    (k j : ℤ × ℤ) :
    (∫ t in (0 : ℝ)..T,
      Complex.exp (-Complex.I * (lam k : ℂ) * (t : ℂ)) *
        starRingEnd ℂ (extendedBiorthogonalFamily hT hγ hγ' j t)) =
      if lam k = lam j then 1 else 0 := by
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  have hlk : lam k = lam (hcan.repr k).1 := (hcan.lam_repr k).symm
  rw [extendedBiorthogonalFamily_def, hlk,
    biorthogonalTransversalBasis_intervalIntegral hcan hT hγ hγ' (hcan.repr k) (hcan.repr j)]
  simp only [hcan.repr_eq_repr_iff, hcan.lam_repr]

/-- Uniform `L²([0, T])` norm bound `‖q_k‖² ≤ C` across all `k ∈ ℤ × ℤ` (`L1032–1037`). -/
theorem exists_norm_extendedBiorthogonalFamily_sq_le {lam : ℤ × ℤ → ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : 0 < eigenvalueGap lam)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticEigenvalueGap lam * ENNReal.ofReal T) :
    ∃ C > 0, ∀ k : ℤ × ℤ,
      ‖extendedBiorthogonalFamily hT hγ hγ' k‖ ^ 2 ≤ C ∧
        (∫ t in (0 : ℝ)..T, ‖extendedBiorthogonalFamily hT hγ hγ' k t‖ ^ 2) ≤ C := by
  have hcan := isEigenvalueTransversal_canonicalTransversal lam
  obtain ⟨C, hC, hbound⟩ := Fourier.exists_norm_biorthogonalExpBasis_sq_le (T := T)
    (μ := fun x : canonicalTransversal lam ↦ lam x.1) hT
    (by rwa [← eigenvalueGap_eq_of_transversal hcan])
    (by rwa [← asymptoticEigenvalueGap_eq_of_transversal hcan])
  refine ⟨C, hC, fun k ↦ ?_⟩
  simpa only [extendedBiorthogonalFamily_def, biorthogonalTransversalBasis_def] using
    hbound (hcan.repr k)

end Papers.arxiv_2210_09130
