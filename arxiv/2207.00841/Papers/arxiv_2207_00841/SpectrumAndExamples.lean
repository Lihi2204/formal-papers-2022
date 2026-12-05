module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Local Max-Entropy and Free
   Energy Principles Solved by Belief Propagation", arXiv:2207.00841 (v1),
   https://arxiv.org/abs/2207.00841. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00841.CorrespondenceTheorems

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Powerset

/-!
# Energy Spectrum, Singularities, and Counterexamples

This module formalizes the temperature-scaling equivalence, linearization of the consistency map
and singular potentials, the Bethe–Kikuchi energy spectrum, graph zero-homology uniformity,
compiling counterexamples for source discrepancies, and an intended-domain witness on an
intersection-closed loopy CVM hypergraph:

1. **Temperature-scaling equivalence and energy spectrum**: `scaling_equivalence`,
   `energySpectrum`, `mem_energySpectrum_iff`, and `energySpectrum_nonempty_iff`.
2. **Linearization and singular potentials**: `gibbsMapLinearization`,
   `consistentManifoldOneLinearization`, `hasFDerivAt_coboundary_gibbsMap_zeta`,
   `IsSingularPotential`, `isSingularPotential_def`, and `isSingularPotential_iff`.
3. **Graph hypergraph uniformity at zero potential**: `zetaTransform_boundary_eq` and
   `gibbsMap_zeta_eq_uniform_of_mem_homologyClass_zero_graph`.
4. **Counterexamples and loopy CVM witness**: `thm2_strict_pos_counterexample`,
   `retractionEnergyMinusSign`, `retractionMinusSign`, `thm3_retraction_sign_counterexample`,
   `loopyCVMHypergraph`, `isIntersectionClosed_loopyCVMHypergraph`, and
   `exists_nontrivial_loopy_cvm_witness`.

## Main declarations

* `Papers.arxiv_2207_00841.scaling_equivalence`.
* `Papers.arxiv_2207_00841.consistentManifoldOneLinearization`,
  `Papers.arxiv_2207_00841.hasFDerivAt_coboundary_gibbsMap_zeta`,
  `Papers.arxiv_2207_00841.IsSingularPotential`.
* `Papers.arxiv_2207_00841.energySpectrum`,
  `Papers.arxiv_2207_00841.energySpectrum_nonempty_iff`.
* `Papers.arxiv_2207_00841.gibbsMap_zeta_eq_uniform_of_mem_homologyClass_zero_graph`.
* `Papers.arxiv_2207_00841.thm2_strict_pos_counterexample`,
  `Papers.arxiv_2207_00841.retractionEnergyMinusSign`,
  `Papers.arxiv_2207_00841.retractionMinusSign`,
  `Papers.arxiv_2207_00841.thm3_retraction_sign_counterexample`,
  `Papers.arxiv_2207_00841.loopyCVMHypergraph`,
  `Papers.arxiv_2207_00841.isIntersectionClosed_loopyCVMHypergraph`,
  `Papers.arxiv_2207_00841.exists_nontrivial_loopy_cvm_witness`.

## Source correspondence

* `conclusion.tex`, `fig1.tex`, and
  `section3.tex` in `arXiv:2207.00841v1`.

## Formalization Notes

* `thm2_strict_pos_counterexample`: counterexample showing `IsCriticalEntropy` can hold without
  a positive multiplier `\beta > 0` when the constrained mean energy lies above the uniform mean.
* `thm3_retraction_sign_counterexample`: counterexample showing the displayed formula for `R^\beta`
  with `- F^\beta_b(V_b)` fails to fix `0 \in \mathrm{Fix}^1` and fails to preserve `[0]`.
-/

@[expose] public section

namespace Papers.arxiv_2207_00841

section ScalingAndSpectrum

variable {Ω : Type*}

private lemma gibbsMap_smul_inv {K : Finset (Finset Ω)} {E : Ω → Type*}
    [∀ i, Fintype (E i)] {β : ℝ} (hβ : β ≠ 0) (H : C0 K E) :
    gibbsMap K E β (β⁻¹ • H) = gibbsMap K E 1 H := by
  classical
  ext a x
  simp only [gibbsMap_apply, localGibbsState_def, localPartitionFn_apply, Pi.smul_apply,
    smul_eq_mul]
  have hexp : ∀ y : RegionState E a.1,
      Real.exp (-β * (β⁻¹ * H a y)) = Real.exp (-1 * H a y) := fun y ↦ by
    congr 1
    field_simp [hβ]
  simp_rw [hexp]

/-- Temperature-scaling equivalence: for `\beta > 0`, `\bar{v} \in [\beta h] \cap \mathrm{Fix}^1`
if and only if `\beta^{-1} \bar{v} \in [h] \cap \mathrm{Fix}^\beta`, and both induce the exact
same Gibbs belief `\rho^1(\zeta \bar{v}) = \rho^\beta(\zeta(\beta^{-1} \bar{v}))`. -/
theorem scaling_equivalence (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)]
    {β : ℝ} (hβ : 0 < β) (h : C0 K E) (vBar : C0 K E) :
    (vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E ↔
      β⁻¹ • vBar ∈ homologyClass K E h ∩ consistentManifold K E β) ∧
      gibbsMap K E 1 (zetaTransform K E vBar) =
        gibbsMap K E β (zetaTransform K E (β⁻¹ • vBar)) := by
  have hgibbs : gibbsMap K E 1 (zetaTransform K E vBar) =
      gibbsMap K E β (zetaTransform K E (β⁻¹ • vBar)) := by
    rw [map_smul, gibbsMap_smul_inv hβ.ne']
  refine ⟨?_, hgibbs⟩
  have hhom : vBar ∈ homologyClass K E (β • h) ↔ β⁻¹ • vBar ∈ homologyClass K E h := by
    simp only [mem_homologyClass_iff]
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨β⁻¹ • φ, ?_⟩
      rw [map_smul, smul_add, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
    · rintro ⟨φ, hφ⟩
      refine ⟨β • φ, ?_⟩
      have h1 : β • (β⁻¹ • vBar) = β • (h + boundary K E φ) := congr_arg (β • ·) hφ
      rwa [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, smul_add, ← map_smul] at h1
  have hman : vBar ∈ consistentManifoldOne K E ↔ β⁻¹ • vBar ∈ consistentManifold K E β := by
    rw [mem_consistentManifoldOne_iff, mem_consistentManifold_iff, mem_consistentManifold_iff,
      hgibbs]
  exact and_congr hhom hman

/-- Bethe–Kikuchi energy spectrum `\bar{\mathcal{U}}_h(\beta)`, defined as the image of
`[h] \cap \mathrm{Fix}^\beta` under `v \mapsto \langle \rho^\beta(\zeta v), h \rangle`. -/
noncomputable def energySpectrum (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (h : C0 K E) (β : ℝ) : Set ℝ :=
  { U | ∃ v ∈ homologyClass K E h ∩ consistentManifold K E β,
    pairing0 K E (gibbsMap K E β (zetaTransform K E v)) h = U }

@[simp, grind =]
theorem mem_energySpectrum_iff (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (h : C0 K E) (β U : ℝ) :
    U ∈ energySpectrum K E h β ↔
      ∃ v ∈ homologyClass K E h ∩ consistentManifold K E β,
        pairing0 K E (gibbsMap K E β (zetaTransform K E v)) h = U := Iff.rfl

/-- The energy spectrum `\bar{\mathcal{U}}_h(\beta)` is nonempty if and only if
`[h] \cap \mathrm{Fix}^\beta` is nonempty. -/
theorem energySpectrum_nonempty_iff (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (h : C0 K E) (β : ℝ) :
    (energySpectrum K E h β).Nonempty ↔
      (homologyClass K E h ∩ consistentManifold K E β).Nonempty := by
  constructor
  · rintro ⟨U, v, hv, _⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨pairing0 K E (gibbsMap K E β (zetaTransform K E v)) h, v, hv, rfl⟩

end ScalingAndSpectrum

section LinearizationAndSingularities

variable {Ω : Type*}

private noncomputable def coordCLM' (K : Finset (Finset Ω)) (E : Ω → Type*)
    (a : K) (x : RegionState E a.1) : C0 K E →L[ℝ] ℝ where
  toFun W := W a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply x).comp (continuous_apply a)

private lemma sum_fintype_congr' {α M : Type*} [AddCommMonoid M] (f : α → M)
    {inst1 inst2 : Fintype α} :
    @Finset.sum _ _ _ (@Finset.univ _ inst1) f =
      @Finset.sum _ _ _ (@Finset.univ _ inst2) f := by rw [Subsingleton.elim inst1 inst2]

/-- Differential `D_V \rho^1` of the unit-temperature Gibbs map `\rho^1 : C_0 \to C_0^*` at
`V \in C_0`, given by `D_V \rho^1_a(U_a)(x_a) = -p_a(x_a)(U_a(x_a) - \mathbb{E}_{p_a}[U_a])`
where `p = \rho^1(V)`. -/
noncomputable def gibbsMapLinearization (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (V : C0 K E) : C0 K E →ₗ[ℝ] C0Dual K E :=
  let _ : DecidableEq Ω := Classical.decEq Ω
  { toFun := fun U a x ↦
      -(gibbsMap K E 1 V a x) *
        (U a x - ∑ y : RegionState E a.1, gibbsMap K E 1 V a y * U a y)
    map_add' := fun U₁ U₂ ↦ by
      ext a x
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    map_smul' := fun r U ↦ by
      ext a x
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hmul : (∑ y : RegionState E a.1, gibbsMap K E 1 V a y * (r * U a y)) =
          r * ∑ y : RegionState E a.1, gibbsMap K E 1 V a y * U a y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hmul]
      ring }

@[simp, grind =]
theorem gibbsMapLinearization_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (V U : C0 K E) (a : K) (x : RegionState E a.1) :
    gibbsMapLinearization K E V U a x =
      -(gibbsMap K E 1 V a x) *
        (U a x - ∑ y : RegionState E a.1, gibbsMap K E 1 V a y * U a y) := by
  dsimp only [gibbsMapLinearization, LinearMap.coe_mk, AddHom.coe_mk]
  congr 2
  exact sum_fintype_congr' _

/-- Fréchet differentiability of the unit-temperature Gibbs map `\rho^1 : C_0 \to C_0^*` at
any `V \in C_0`. -/
theorem hasFDerivAt_gibbsMap_one (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (V : C0 K E) :
    HasFDerivAt (gibbsMap K E 1) (gibbsMapLinearization K E V).toContinuousLinearMap V := by
  classical
  let L : (a : K) → (x : RegionState E a.1) → C0 K E →L[ℝ] ℝ := fun a x ↦
    let num : C0 K E → ℝ := fun W ↦ Real.exp (-1 * W a x)
    let den : C0 K E → ℝ := fun W ↦ localPartitionFn E 1 (W a)
    let f' : C0 K E →L[ℝ] ℝ := Real.exp (-1 * V a x) • ((-1 : ℝ) • coordCLM' K E a x)
    let g' : C0 K E →L[ℝ] ℝ :=
      ∑ y : RegionState E a.1, Real.exp (-1 * V a y) • ((-1 : ℝ) • coordCLM' K E a y)
    num V • (-(den V ^ 2)⁻¹ • g') + (den V)⁻¹ • f'
  have hpi : HasFDerivAt (gibbsMap K E 1)
      (ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.pi fun x ↦ L a x) V := by
    rw [hasFDerivAt_pi]
    intro a
    rw [hasFDerivAt_pi]
    intro x
    let num : C0 K E → ℝ := fun W ↦ Real.exp (-1 * W a x)
    let den : C0 K E → ℝ := fun W ↦ localPartitionFn E 1 (W a)
    let f' : C0 K E →L[ℝ] ℝ := Real.exp (-1 * V a x) • ((-1 : ℝ) • coordCLM' K E a x)
    let g' : C0 K E →L[ℝ] ℝ :=
      ∑ y : RegionState E a.1, Real.exp (-1 * V a y) • ((-1 : ℝ) • coordCLM' K E a y)
    have hnum : HasFDerivAt num f' V :=
      ((coordCLM' K E a x).hasFDerivAt.const_mul (-1 : ℝ)).exp
    have hden : HasFDerivAt den g' V := by
      have hfun : den = fun W : C0 K E ↦ ∑ y : RegionState E a.1, Real.exp (-1 * W a y) := by
        ext W
        exact localPartitionFn_apply E 1 (W a)
      rw [hfun]
      exact HasFDerivAt.fun_sum fun y _ ↦
        ((coordCLM' K E a y).hasFDerivAt.const_mul (-1 : ℝ)).exp
    have hZ_ne : den V ≠ 0 := (localPartitionFn_pos E 1 (V a)).ne'
    have hdiv := hnum.mul ((hasFDerivAt_inv hZ_ne).comp V hden)
    have hfun_eq : (num * (fun x ↦ x⁻¹) ∘ den) = fun W : C0 K E ↦ gibbsMap K E 1 W a x := by
      ext W
      simp only [Pi.mul_apply, Function.comp_apply, num, den, gibbsMap_apply, localGibbsState_def,
        div_eq_mul_inv]
    have hder_eq :
        (num V • ContinuousLinearMap.toSpanSingleton ℝ (-(den V ^ 2)⁻¹) ∘SL g' +
          ((fun x ↦ x⁻¹) ∘ den) V • f') = L a x := by
      ext U
      change num V * (g' U * -(den V ^ 2)⁻¹) + (den V)⁻¹ * f' U =
        (num V • (-(den V ^ 2)⁻¹ • g') + (den V)⁻¹ • f') U
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rwa [hfun_eq, hder_eq] at hdiv
  have heq : (ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.pi fun x ↦ L a x) =
      (gibbsMapLinearization K E V).toContinuousLinearMap := by
    ext U a x
    change L a x U = gibbsMapLinearization K E V U a x
    rw [gibbsMapLinearization_apply, gibbsMap_apply, localGibbsState_def]
    simp only [L, add_apply, smul_apply, smul_eq_mul, sum_apply, coordCLM',
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    simp only [gibbsMap_apply, localGibbsState_def]
    have hsum1 :
        (∑ y : RegionState E a.1, Real.exp (-1 * V a y) * (-1 * U a y)) =
        - ∑ y : RegionState E a.1, Real.exp (-1 * V a y) * U a y := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hsum2 :
        (∑ y : RegionState E a.1, Real.exp (-1 * V a y) / localPartitionFn E 1 (V a) * U a y) =
        (localPartitionFn E 1 (V a))⁻¹ *
          ∑ y : RegionState E a.1, Real.exp (-1 * V a y) * U a y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsum1, hsum2, ← inv_pow, div_eq_mul_inv]
    ring
  rwa [heq] at hpi

/-- Linearization `D_{\bar{v}}(d \circ \rho^1 \circ \zeta) : C_0 \to C_1^*` of the consistency
map at `\bar{v} \in C_0`. -/
noncomputable def consistentManifoldOneLinearization (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (vBar : C0 K E) : C0 K E →ₗ[ℝ] C1Dual K E :=
  (coboundary K E).comp
    ((gibbsMapLinearization K E (zetaTransform K E vBar)).comp
      (zetaTransform K E : C0 K E →ₗ[ℝ] C0 K E))

@[simp, grind =]
theorem consistentManifoldOneLinearization_apply (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (vBar u : C0 K E) :
    consistentManifoldOneLinearization K E vBar u =
      coboundary K E (gibbsMapLinearization K E (zetaTransform K E vBar)
        (zetaTransform K E u)) := rfl

/-- `consistentManifoldOneLinearization K E vBar` is the Fréchet derivative of
`v ↦ coboundary K E (gibbsMap K E 1 (zetaTransform K E v))` at `vBar`. -/
theorem hasFDerivAt_coboundary_gibbsMap_zeta (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (vBar : C0 K E) :
    HasFDerivAt (fun v : C0 K E ↦ coboundary K E (gibbsMap K E 1 (zetaTransform K E v)))
      (consistentManifoldOneLinearization K E vBar).toContinuousLinearMap vBar := by
  classical
  have h1 : HasFDerivAt (fun v : C0 K E ↦ zetaTransform K E v)
      (zetaTransform K E : C0 K E →ₗ[ℝ] C0 K E).toContinuousLinearMap vBar :=
    (zetaTransform K E : C0 K E →ₗ[ℝ] C0 K E).toContinuousLinearMap.hasFDerivAt
  have h2 : HasFDerivAt (gibbsMap K E 1)
      (gibbsMapLinearization K E (zetaTransform K E vBar)).toContinuousLinearMap
      (zetaTransform K E vBar) :=
    hasFDerivAt_gibbsMap_one K E (zetaTransform K E vBar)
  have h3 : HasFDerivAt (coboundary K E) (coboundary K E).toContinuousLinearMap
      (gibbsMap K E 1 (zetaTransform K E vBar)) :=
    (coboundary K E).toContinuousLinearMap.hasFDerivAt
  have hcomp := h3.comp vBar (h2.comp vBar h1)
  have heq : (coboundary K E).toContinuousLinearMap.comp
      ((gibbsMapLinearization K E (zetaTransform K E vBar)).toContinuousLinearMap.comp
        (zetaTransform K E : C0 K E →ₗ[ℝ] C0 K E).toContinuousLinearMap) =
      (consistentManifoldOneLinearization K E vBar).toContinuousLinearMap := by
    ext u e x
    rfl
  rwa [heq] at hcomp

/-- A potential `\bar{v} \in [\beta h] \cap \mathrm{Fix}^1` is singular if
`T_{\bar{v}} \mathrm{Fix}^1 \cap \delta C_1` contains a boundary `\delta \varphi` that acts
nontrivially modulo local energy constants
(`D_{\zeta \bar{v}} \rho^1 (\zeta \delta \varphi) \neq 0`) while remaining tangent to
`\mathrm{Fix}^1` (`D_{\bar{v}}(d \circ \rho^1 \circ \zeta)(\delta \varphi) = 0`). -/
def IsSingularPotential (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (β : ℝ) (h vBar : C0 K E) : Prop :=
  vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E ∧
    ∃ φ : C1 K E,
      gibbsMapLinearization K E (zetaTransform K E vBar)
        (zetaTransform K E (boundary K E φ)) ≠ 0 ∧
      consistentManifoldOneLinearization K E vBar (boundary K E φ) = 0

theorem isSingularPotential_def (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (β : ℝ) (h vBar : C0 K E) :
    IsSingularPotential K E β h vBar ↔
      vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E ∧
        ∃ φ : C1 K E,
          gibbsMapLinearization K E (zetaTransform K E vBar)
            (zetaTransform K E (boundary K E φ)) ≠ 0 ∧
          consistentManifoldOneLinearization K E vBar (boundary K E φ) = 0 := Iff.rfl

@[simp, grind =]
theorem isSingularPotential_iff (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (β : ℝ) (h vBar : C0 K E) :
    IsSingularPotential K E β h vBar ↔
      vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E ∧
        ∃ φ : C1 K E,
          gibbsMapLinearization K E (zetaTransform K E vBar)
            (zetaTransform K E (boundary K E φ)) ≠ 0 ∧
          consistentManifoldOneLinearization K E vBar (boundary K E φ) = 0 := Iff.rfl

end LinearizationAndSingularities

section GraphZeroHomology

variable {Ω : Type*}

/-- Explicit boundary-crossing formula for `\zeta(\delta\varphi)`: for `a \in K` and
`x_a \in E_a`, `(\zeta\delta\varphi)_a(x_a) = \sum_{c \subseteq a} \sum_{d \supset c,\,
d \not\subseteq a} \varphi_{d,c}(x_a|_c)`. -/
theorem zetaTransform_boundary_eq [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) (φ : C1 K E) (a : K) (x : RegionState E a.1) :
    zetaTransform K E (boundary K E φ) a x =
      ∑ c : K, if hca : c.1 ⊆ a.1 then
        ∑ d : K, if hcd : c.1 ⊂ d.1 then
          if ¬ d.1 ⊆ a.1 then φ ⟨(d, c), hcd⟩ (restrictState hca x) else 0
        else 0
      else 0 := by
  rw [zetaTransform_apply]
  have hsplit :
      (∑ b : K, if hba : b.1 ⊆ a.1 then boundary K E φ b (restrictState hba x) else 0) =
      (∑ c : K, if hca : c.1 ⊆ a.1 then
        ∑ d : K, if hcd : c.1 ⊂ d.1 then φ ⟨(d, c), hcd⟩ (restrictState hca x) else 0 else 0) -
      (∑ d : K, if hda : d.1 ⊆ a.1 then
        ∑ c : K, if hcd : c.1 ⊂ d.1 then
          φ ⟨(d, c), hcd⟩ (restrictState (hcd.le.trans hda) x) else 0 else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hba : b.1 ⊆ a.1
    · rw [dite_eq_left hba, dite_eq_left hba, dite_eq_left hba, boundary_apply]
      rfl
    · rw [dite_eq_right hba, dite_eq_right hba, dite_eq_right hba, sub_zero]
  rw [hsplit]
  have hswap :
      (∑ d : K, if hda : d.1 ⊆ a.1 then
        ∑ c : K, if hcd : c.1 ⊂ d.1 then
          φ ⟨(d, c), hcd⟩ (restrictState (hcd.le.trans hda) x) else 0 else 0) =
      ∑ c : K, if hca : c.1 ⊆ a.1 then
        ∑ d : K, if hcd : c.1 ⊂ d.1 then
          if d.1 ⊆ a.1 then φ ⟨(d, c), hcd⟩ (restrictState hca x) else 0
        else 0
      else 0 := by
    have h1 : ∀ d : K,
        (if hda : d.1 ⊆ a.1 then
          ∑ c : K, if hcd : c.1 ⊂ d.1 then
            φ ⟨(d, c), hcd⟩ (restrictState (hcd.le.trans hda) x) else 0 else 0) =
        ∑ c : K, if hda : d.1 ⊆ a.1 then
          (if hcd : c.1 ⊂ d.1 then
            φ ⟨(d, c), hcd⟩ (restrictState (hcd.le.trans hda) x) else 0) else 0 := fun d ↦ by
      by_cases hda : d.1 ⊆ a.1 <;> simp [hda]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hca : c.1 ⊆ a.1
    · rw [dite_eq_left hca]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hda : d.1 ⊆ a.1 <;> by_cases hcd : c.1 ⊂ d.1 <;> simp [hda, hcd]
    · rw [dite_eq_right hca]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases hda : d.1 ⊆ a.1
      · rw [dite_eq_left hda]
        by_cases hcd : c.1 ⊂ d.1
        · exact absurd (hcd.le.trans hda) hca
        · exact dite_eq_right hcd
      · exact dite_eq_right hda
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hca : c.1 ⊆ a.1
  · simp only [hca, ↓reduceDIte, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hcd : c.1 ⊂ d.1
    · simp only [hcd, ↓reduceDIte]
      by_cases hda : d.1 ⊆ a.1 <;> simp [hda]
    · simp [hcd]
  · simp [hca]

private lemma sum_prod_eq_marginal_single [DecidableEq Ω] (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] {a b : Finset Ω} (hba : b ⊆ a)
    (r : (i : a) → E i.1 → ℝ) (hr_sum : ∀ i : a, (∑ z : E i.1, r i z) = 1)
    {i₀ : Ω} (hb_eq : b = {i₀}) (hi₀a : i₀ ∈ a) (x_b : RegionState E b) :
    (∑ x : RegionState E a,
      if restrictState hba x = x_b then ∏ i : a, r i (x i) else 0) =
      r ⟨i₀, hi₀a⟩ (x_b ⟨i₀, hb_eq ▸ Finset.mem_singleton_self i₀⟩) := by
  subst hb_eq
  let y₀ : E i₀ := x_b ⟨i₀, Finset.mem_singleton_self i₀⟩
  let r' : (i : a) → E i.1 → ℝ := fun i z ↦
    if hi : i.1 = i₀ then
      if (hi ▸ z) = y₀ then r i z else 0
    else r i z
  have hprod_eq : ∀ x : RegionState E a,
      (if restrictState hba x = x_b then ∏ i : a, r i (x i) else 0) =
      ∏ i : a, r' i (x i) := by
    intro x
    by_cases hx : restrictState hba x = x_b
    · rw [ite_eq_left hx]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 = i₀
      · have hi' : i = ⟨i₀, hi₀a⟩ := Subtype.ext hi
        subst hi'
        have hxi : x ⟨i₀, hi₀a⟩ = y₀ := by
          simpa [y₀, restrictState_apply] using
            congr_fun hx ⟨i₀, Finset.mem_singleton_self i₀⟩
        simp [r', hxi]
      · simp [r', hi]
    · rw [ite_eq_right hx]
      have hne : x ⟨i₀, hi₀a⟩ ≠ y₀ := by
        intro hxi
        apply hx
        ext j
        have hj : j = ⟨i₀, Finset.mem_singleton_self i₀⟩ := by
          ext
          exact Finset.mem_singleton.mp j.2
        subst hj
        simpa [y₀, restrictState_apply] using hxi
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨i₀, hi₀a⟩) ?_
      simp [r', hne]
  simp_rw [hprod_eq, ← Fintype.prod_sum]
  rw [Finset.prod_eq_single ⟨i₀, hi₀a⟩]
  · simp only [r', ↓reduceDIte]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ y₀)]
  · intro i _ hi
    have hi1 : i.1 ≠ i₀ := fun h ↦ hi (Subtype.ext h)
    have hsum_i : (∑ z : E i.1, r' i z) = ∑ z : E i.1, r i z :=
      Finset.sum_congr rfl fun z _ ↦ by simp [r', hi1]
    rw [hsum_i, hr_sum i]
  · intro hi
    exact absurd (Finset.mem_univ (⟨i₀, hi₀a⟩ : a)) hi

private lemma sum_ite_region_eq {Ω : Type*} [DecidableEq Ω] (K : Finset (Finset Ω))
    (S : Finset Ω) (f : K → ℝ) :
    (∑ c : K, if c.1 = S then f c else 0) = if hS : S ∈ K then f ⟨S, hS⟩ else 0 := by
  by_cases hS : S ∈ K
  · rw [dite_eq_left hS, Finset.sum_eq_single ⟨S, hS⟩]
    · exact ite_eq_left rfl
    · intro c _ hc
      exact ite_eq_right fun hcS ↦ hc (Subtype.ext hcS)
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hS]
    exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun (hcS : c.1 = S) ↦ hS (hcS ▸ c.2)

/-- On any graph hypergraph (`\forall a \in K,\, |a| \le 2`), every potential
`v \in [0] \cap \mathrm{Fix}^\beta` (`\beta \neq 0`) induces the uniform belief on every
region `a \in K`. -/
theorem gibbsMap_zeta_eq_uniform_of_mem_homologyClass_zero_graph
    {Ω : Type*} [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (hK : ∀ a ∈ K, a.card ≤ 2) {β : ℝ} (hβ : β ≠ 0)
    {v : C0 K E} (hv : v ∈ homologyClass K E 0 ∩ consistentManifold K E β) :
    gibbsMap K E β (zetaTransform K E v) =
      fun a _ ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹ := by
  classical
  obtain ⟨φ, hv_eq⟩ := (mem_homologyClass_iff K E 0 v).mp hv.1
  rw [zero_add] at hv_eq
  let V : C0 K E := zetaTransform K E v
  let p : C0Dual K E := gibbsMap K E β V
  have hp_cons : p ∈ consistentBeliefs K E := (mem_consistentManifold_iff K E β v).mp hv.2
  have hp_pos := (mem_positiveBeliefs_iff K E p).mp hp_cons.1
  have hp_dens : p ∈ consistentDensities K E := hp_cons.2
  let eSing : ∀ i : Ω, E i ≃ RegionState E ({i} : Finset Ω) := fun i ↦
    { toFun := fun y j ↦ (Finset.mem_singleton.mp j.2).symm ▸ y
      invFun := fun z ↦ z ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by
        ext j
        have hj : j = ⟨i, Finset.mem_singleton_self i⟩ :=
          Subtype.ext (Finset.mem_singleton.mp j.2)
        subst hj
        rfl }
  let q : ∀ i : Ω, E i → ℝ := fun i y ↦
    if hi : ({i} : Finset Ω) ∈ K then p ⟨{i}, hi⟩ (eSing i y) else (Fintype.card (E i) : ℝ)⁻¹
  have hq_pos : ∀ (i : Ω) (y : E i), 0 < q i y := by
    intro i y
    dsimp only [q]
    split_ifs with hi
    · exact (hp_pos ⟨{i}, hi⟩).1 _
    · exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hq_sum : ∀ i : Ω, (∑ y : E i, q i y) = 1 := by
    intro i
    by_cases hi : ({i} : Finset Ω) ∈ K
    · have h1 : (∑ y : E i, q i y) = ∑ y : E i, p ⟨{i}, hi⟩ (eSing i y) :=
        Finset.sum_congr rfl fun y _ ↦ dite_eq_left hi
      rw [h1, Fintype.sum_equiv (eSing i) _ _ fun _ ↦ rfl]
      exact (hp_pos ⟨{i}, hi⟩).2
    · have h1 : (∑ y : E i, q i y) = ∑ _y : E i, (Fintype.card (E i) : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun y _ ↦ dite_eq_right hi
      rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  have hp_prod : ∀ (a : K) (x : RegionState E a.1),
      p a x = ∏ i : a.1, q i.1 (x i) := by
    intro a
    let Ca : ℝ :=
      ∑ d : K, if h0d : (∅ : Finset Ω) ⊂ d.1 then
        if ¬ d.1 ⊆ a.1 then
          if h0K : (∅ : Finset Ω) ∈ K then
            φ ⟨(d, (⟨∅, h0K⟩ : K)), h0d⟩ (fun j ↦ False.elim (Finset.notMem_empty j.1 j.2))
          else 0
        else 0
      else 0
    let fa : (i : a.1) → E i.1 → ℝ := fun i y ↦
      if hiK : ({i.1} : Finset Ω) ∈ K then
        ∑ d : K, if hid : ({i.1} : Finset Ω) ⊂ d.1 then
          if ¬ d.1 ⊆ a.1 then φ ⟨(d, (⟨{i.1}, hiK⟩ : K)), hid⟩ (eSing i.1 y) else 0
        else 0
      else 0
    have hVa : ∀ x : RegionState E a.1, V a x = Ca + ∑ i : a.1, fa i (x i) := by
      intro x
      change zetaTransform K E v a x = _
      rw [hv_eq, zetaTransform_boundary_eq]
      let term : K → ℝ := fun c ↦
        if hca : c.1 ⊆ a.1 then
          ∑ d : K, if hcd : c.1 ⊂ d.1 then
            if ¬ d.1 ⊆ a.1 then φ ⟨(d, c), hcd⟩ (restrictState hca x) else 0
          else 0
        else 0
      have hterm_zero : ∀ c : K, c.1 ≠ ∅ → (∀ i : a.1, c.1 ≠ {i.1}) → term c = 0 := by
        intro c hc0 hcsing
        by_cases hca : c.1 ⊆ a.1
        · simp only [term, dite_eq_left hca]
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          by_cases hcd : c.1 ⊂ d.1
          · rw [dite_eq_left hcd]
            by_cases hda : d.1 ⊆ a.1
            · exact ite_eq_right (not_not.mpr hda)
            · exfalso
              have hcard_lt : c.1.card < d.1.card := Finset.card_lt_card hcd
              have hd_le : d.1.card ≤ 2 := hK d.1 d.2
              have hc_le1 : c.1.card ≤ 1 := by omega
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc_le1 with hc_card0 | hc_card1
              · exact hc0 (Finset.card_eq_zero.mp hc_card0)
              · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc_card1
                have hia : i ∈ a.1 := hca (hi ▸ Finset.mem_singleton_self i)
                exact hcsing ⟨i, hia⟩ hi
          · exact dite_eq_right hcd
        · exact dite_eq_right hca
      have hdecomp : ∀ c : K,
          term c = (if c.1 = ∅ then term c else 0) +
            ∑ i : a.1, if c.1 = {i.1} then term c else 0 := by
        intro c
        by_cases hc0 : c.1 = ∅
        · rw [ite_eq_left hc0]
          have hsum0 : (∑ i : a.1, if c.1 = {i.1} then term c else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦
              ite_eq_right (by rw [hc0]; exact Finset.empty_ne_singleton _)
          rw [hsum0, add_zero]
        · rw [ite_eq_right hc0, zero_add]
          by_cases hcsing : ∃ i : a.1, c.1 = {i.1}
          · obtain ⟨i₀, hi₀⟩ := hcsing
            rw [Finset.sum_eq_single i₀]
            · exact (ite_eq_left hi₀).symm
            · intro i _ hii₀
              refine ite_eq_right fun hi ↦ hii₀ ?_
              ext
              exact Finset.singleton_injective (hi.symm.trans hi₀)
            · intro hi₀_mem
              exact absurd (Finset.mem_univ i₀) hi₀_mem
          · push Not at hcsing
            rw [hterm_zero c hc0 hcsing]
            exact (Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hcsing i)).symm
      have hCa_eq : Ca = ∑ c : K, if c.1 = ∅ then term c else 0 := by
        rw [sum_ite_region_eq K ∅ term]
        by_cases h0K : (∅ : Finset Ω) ∈ K
        · rw [dite_eq_left h0K]
          have h0a : (∅ : Finset Ω) ⊆ a.1 := Finset.empty_subset _
          simp only [term, dite_eq_left h0a, Ca]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          by_cases h0d : (∅ : Finset Ω) ⊂ d.1
          · rw [dite_eq_left h0d, dite_eq_left h0d]
            by_cases hda : ¬ d.1 ⊆ a.1
            · rw [ite_eq_left hda, ite_eq_left hda, dite_eq_left h0K]
              congr 1
              ext j
              exact False.elim (Finset.notMem_empty j.1 j.2)
            · rw [ite_eq_right hda, ite_eq_right hda]
          · rw [dite_eq_right h0d, dite_eq_right h0d]
        · rw [dite_eq_right h0K]
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          split_ifs <;> rfl
      have hfa_eq : (∑ i : a.1, fa i (x i)) =
          ∑ c : K, ∑ i : a.1, if c.1 = {i.1} then term c else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_ite_region_eq K {i.1} term]
        by_cases hiK : ({i.1} : Finset Ω) ∈ K
        · rw [dite_eq_left hiK]
          have hia : ({i.1} : Finset Ω) ⊆ a.1 := Finset.singleton_subset_iff.mpr i.2
          simp only [fa, dite_eq_left hiK, term, dite_eq_left hia]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          by_cases hid : ({i.1} : Finset Ω) ⊂ d.1
          · rw [dite_eq_left hid, dite_eq_left hid]
            by_cases hda : ¬ d.1 ⊆ a.1
            · rw [ite_eq_left hda, ite_eq_left hda]
              congr 1
              ext j
              have hj : j = ⟨i.1, Finset.mem_singleton_self i.1⟩ :=
                Subtype.ext (Finset.mem_singleton.mp j.2)
              subst hj
              rfl
            · rw [ite_eq_right hda, ite_eq_right hda]
          · rw [dite_eq_right hid, dite_eq_right hid]
        · rw [dite_eq_right hiK]
          simp [fa, hiK]
      calc
        (∑ c : K, term c) =
            ∑ c : K, ((if c.1 = ∅ then term c else 0) +
              ∑ i : a.1, if c.1 = {i.1} then term c else 0) :=
          Finset.sum_congr rfl fun c _ ↦ hdecomp c
        _ = (∑ c : K, if c.1 = ∅ then term c else 0) +
            ∑ c : K, ∑ i : a.1, if c.1 = {i.1} then term c else 0 := Finset.sum_add_distrib
        _ = Ca + ∑ i : a.1, fa i (x i) := by rw [← hCa_eq, ← hfa_eq]
    let Z : a.1 → ℝ := fun i ↦ ∑ z : E i.1, Real.exp (-β * fa i z)
    have hZ_pos : ∀ i : a.1, 0 < Z i := fun i ↦
      Finset.sum_pos (fun z _ ↦ Real.exp_pos (-β * fa i z)) Finset.univ_nonempty
    let r : (i : a.1) → E i.1 → ℝ := fun i z ↦ Real.exp (-β * fa i z) / Z i
    have hr_sum : ∀ i : a.1, (∑ z : E i.1, r i z) = 1 := fun i ↦ by
      simp only [r, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (hZ_pos i).ne'
    have hprod_exp : ∀ x : RegionState E a.1,
        (∏ i : a.1, Real.exp (-β * fa i (x i))) = Real.exp (β * Ca) * Real.exp (-β * V a x) := by
      intro x
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      rw [hVa x, ← Finset.mul_sum]
      ring
    have hprod_Z : (∏ i : a.1, Z i) = Real.exp (β * Ca) * localPartitionFn E β (V a) := by
      calc
        (∏ i : a.1, Z i) = ∑ x : RegionState E a.1, ∏ i : a.1, Real.exp (-β * fa i (x i)) :=
          Fintype.prod_sum fun i z ↦ Real.exp (-β * fa i z)
        _ = ∑ x : RegionState E a.1, Real.exp (β * Ca) * Real.exp (-β * V a x) :=
          Finset.sum_congr rfl fun x _ ↦ hprod_exp x
        _ = Real.exp (β * Ca) * localPartitionFn E β (V a) := by
          rw [← Finset.mul_sum, ← localPartitionFn_apply]
    have hp_eq_r : ∀ x : RegionState E a.1, p a x = ∏ i : a.1, r i (x i) := by
      intro x
      have h1 : (∏ i : a.1, r i (x i)) =
          (∏ i : a.1, Real.exp (-β * fa i (x i))) / ∏ i : a.1, Z i :=
        Finset.prod_div_distrib (fun i : a.1 ↦ Real.exp (-β * fa i (x i))) Z
      rw [h1, hprod_exp x, hprod_Z,
        mul_div_mul_left _ _ (Real.exp_ne_zero (β * Ca))]
      rfl
    have hr_eq_q : ∀ (i : a.1) (y : E i.1), r i y = q i.1 y := by
      intro i y
      by_cases hiK : ({i.1} : Finset Ω) ∈ K
      · dsimp only [q]
        rw [dite_eq_left hiK]
        let bi : K := ⟨{i.1}, hiK⟩
        have hbi : bi.1 ⊆ a.1 := Finset.singleton_subset_iff.mpr i.2
        have hmarg := consistentDensities_marginal_eq K E hp_dens (a := a) (b := bi) hbi
        have hev := congr_fun hmarg (eSing i.1 y)
        rw [marginalProj_apply] at hev
        have hsum_r :
            (∑ x : RegionState E a.1, if restrictState hbi x = eSing i.1 y then p a x else 0) =
            r i y := by
          have hcongr :
              (∑ x : RegionState E a.1, if restrictState hbi x = eSing i.1 y then p a x else 0) =
              ∑ x : RegionState E a.1,
                if restrictState hbi x = eSing i.1 y then ∏ k : a.1, r k (x k) else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by
              split_ifs
              · exact hp_eq_r x
              · rfl
          rw [hcongr]
          exact sum_prod_eq_marginal_single E hbi r hr_sum (i₀ := i.1) rfl i.2 (eSing i.1 y)
        exact hsum_r.symm.trans hev
      · dsimp only [q]
        rw [dite_eq_right hiK]
        have hfa0 : ∀ z : E i.1, fa i z = 0 := fun z ↦ dite_eq_right hiK
        have hZi : Z i = Fintype.card (E i.1) := by
          simp [Z, hfa0]
        simp [r, hfa0, hZi]
    intro x
    rw [hp_eq_r x]
    exact Finset.prod_congr rfl fun i _ ↦ hr_eq_q i (x i)
  let g : ∀ i : Ω, E i → ℝ := fun i y ↦ -(1 / β) * Real.log (q i y)
  have hV_eq_g : ∀ (a : K) (x : RegionState E a.1),
      V a x = localFreeEnergy E β (V a) + ∑ i : a.1, g i.1 (x i) := by
    intro a x
    have hlog := log_localGibbsState_eq_neg_mul E hβ (V a) x
    have hp_log : Real.log (p a x) = ∑ i : a.1, Real.log (q i.1 (x i)) := by
      rw [hp_prod a x]
      exact Real.log_prod fun i _ ↦ (hq_pos i.1 (x i)).ne'
    have hV1 : V a x = localFreeEnergy E β (V a) - (1 / β) * Real.log (p a x) := by
      have hp_eq : p a x = localGibbsState E β (V a) x := rfl
      rw [hp_eq, hlog]
      field_simp [hβ]
      ring
    rw [hV1, hp_log, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g]
  let U : Finset Ω := K.biUnion id
  let Ctot : ℝ := ∑ a : K, (betheKikuchiCoeff K a : ℝ) * localFreeEnergy E β (V a)
  let C₀ : ℝ := ∑ i ∈ U,
    if ({i} : Finset Ω) ∈ K then 0
    else ((∑ a : K, if i ∈ a.1 then (betheKikuchiCoeff K a : ℝ) else 0) - 1) *
      (-(1 / β) * Real.log (Fintype.card (E i) : ℝ)⁻¹)
  have hsum_g : ∀ x : (i : Ω) → E i, (∑ i ∈ U, g i (x i)) = -(Ctot + C₀) := by
    intro x
    have hglob0 : globalEnergy K E v x = 0 := by
      rw [hv_eq]
      exact globalEnergy_boundary_eq_zero K E φ x
    rw [globalEnergy_eq_sum_betheKikuchiCoeff] at hglob0
    have hV_glob :
        (∑ a : K, (betheKikuchiCoeff K a : ℝ) * V a (restrictGlobal x a.1)) =
        Ctot + ∑ a : K, (betheKikuchiCoeff K a : ℝ) * ∑ i : a.1, g i.1 (x i.1) := by
      simp_rw [hV_eq_g, restrictGlobal_apply, mul_add, Finset.sum_add_distrib]
      rfl
    have hswap_g :
        (∑ a : K, (betheKikuchiCoeff K a : ℝ) * ∑ i : a.1, g i.1 (x i.1)) =
        ∑ i ∈ U, (∑ a : K, if i ∈ a.1 then (betheKikuchiCoeff K a : ℝ) else 0) * g i (x i) := by
      have ha_rew : ∀ a : K,
          (∑ i : a.1, g i.1 (x i.1)) = ∑ i ∈ U, if i ∈ a.1 then g i (x i) else 0 := by
        intro a
        have hsub : a.1 ⊆ U := Finset.subset_biUnion_of_mem id a.2
        have h1 : (∑ i : a.1, g i.1 (x i.1)) = ∑ i ∈ a.1, g i (x i) :=
          Finset.sum_coe_sort a.1 fun i ↦ g i (x i)
        rw [h1, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp [hsub]) fun _ _ ↦ rfl
      simp_rw [ha_rew, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    have hcoeff_g :
        (∑ i ∈ U, (∑ a : K, if i ∈ a.1 then (betheKikuchiCoeff K a : ℝ) else 0) * g i (x i)) =
        (∑ i ∈ U, g i (x i)) + C₀ := by
      dsimp only [C₀]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hiK : ({i} : Finset Ω) ∈ K
      · let bi : K := ⟨{i}, hiK⟩
        have hle : ∀ a : K, (i ∈ a.1) ↔ bi ≤ a := fun a ↦ by
          change i ∈ a.1 ↔ ({i} : Finset Ω) ⊆ a.1
          exact Finset.singleton_subset_iff.symm
        have hsum1 : (∑ a : K, if i ∈ a.1 then (betheKikuchiCoeff K a : ℝ) else 0) = 1 := by
          have hcast :
              ((∑ a : K, if bi ≤ a then betheKikuchiCoeff K a else 0 : ℤ) : ℝ) = 1 := by
            rw [sum_betheKikuchiCoeff_eq_one K bi, Int.cast_one]
          have h2 : (∑ a : K, if bi ≤ a then (betheKikuchiCoeff K a : ℝ) else 0) = 1 := by
            simpa [apply_ite (Int.cast : ℤ → ℝ)] using hcast
          refine Eq.trans ?_ h2
          exact Finset.sum_congr rfl fun a _ ↦ by
            by_cases hia : i ∈ a.1
            · rw [ite_eq_left hia, ite_eq_left ((hle a).mp hia)]
            · rw [ite_eq_right hia, ite_eq_right (fun h ↦ hia ((hle a).mpr h))]
        rw [ite_eq_left hiK, hsum1, one_mul, add_zero]
      · have hg0 : g i (x i) = -(1 / β) * Real.log (Fintype.card (E i) : ℝ)⁻¹ := by
          simp [g, q, hiK]
        rw [ite_eq_right hiK, hg0]
        ring
    change (∑ a : K, (betheKikuchiCoeff K a : ℝ) * V a (restrictGlobal x a.1)) = 0 at hglob0
    linarith
  let x₀ : (i : Ω) → E i := fun i ↦ Classical.arbitrary (E i)
  have hq_unif : ∀ (i : Ω) (y : E i), q i y = (Fintype.card (E i) : ℝ)⁻¹ := by
    intro i
    have hq_const : ∀ y : E i, q i y = q i (x₀ i) := by
      intro y
      by_cases hiU : i ∈ U
      · have hg_eq : g i y = g i (x₀ i) := by
          have h1 := hsum_g (Function.update x₀ i y)
          have h2 := hsum_g x₀
          rw [← Finset.add_sum_erase U _ hiU] at h1 h2
          have herase :
              (∑ j ∈ U.erase i, g j (Function.update x₀ i y j)) =
              ∑ j ∈ U.erase i, g j (x₀ j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have hupd : Function.update x₀ i y i = y := Function.update_self i y x₀
          rw [herase, hupd] at h1
          exact add_right_cancel (h1.trans h2.symm)
        have hlog_eq : Real.log (q i y) = Real.log (q i (x₀ i)) := by
          simp only [g] at hg_eq
          have hneg : -(1 / β) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hβ)
          exact mul_left_cancel₀ hneg hg_eq
        exact Real.log_injOn_pos (hq_pos i y) (hq_pos i (x₀ i)) hlog_eq
      · have hiK : ¬ ({i} : Finset Ω) ∈ K := fun hmem ↦
          hiU (Finset.mem_biUnion.mpr ⟨{i}, hmem, Finset.mem_singleton_self i⟩)
        simp [q, hiK]
    intro y
    have hsum1 := hq_sum i
    have hsum2 : (∑ z : E i, q i z) = (Fintype.card (E i) : ℝ) * q i y := by
      calc
        (∑ z : E i, q i z) = ∑ _z : E i, q i y :=
          Finset.sum_congr rfl fun z _ ↦ (hq_const z).trans (hq_const y).symm
        _ = (Fintype.card (E i) : ℝ) * q i y := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact eq_inv_of_mul_eq_one_right (hsum2.symm.trans hsum1)
  ext a x
  change p a x = (Fintype.card (RegionState E a.1) : ℝ)⁻¹
  rw [hp_prod a x]
  have hprod_inv :
      (∏ i : a.1, q i.1 (x i)) = (∏ i : a.1, (Fintype.card (E i.1) : ℝ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hq_unif i.1 (x i)
  have hcard_pi : (Fintype.card (RegionState E a.1) : ℝ) =
      ∏ i : a.1, (Fintype.card (E i.1) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
  rw [hprod_inv, hcard_pi]

end GraphZeroHomology

section CounterexamplesAndWitnesses

private def singletonBoolEquiv {a : Finset (Fin 1)} (ha : a = {0}) :
    RegionState (fun _ : Fin 1 ↦ Bool) a ≃ Bool where
  toFun x := x ⟨0, ha ▸ Finset.mem_singleton_self 0⟩
  invFun b _ := b
  left_inv x := by
    ext i
    have hi : i = ⟨0, ha ▸ Finset.mem_singleton_self 0⟩ :=
      Subtype.ext (Finset.mem_singleton.mp (ha ▸ i.2))
    subst hi
    rfl
  right_inv _ := rfl

private lemma empty_regionEdge_singleton {Ω : Type*} (u : Finset Ω)
    (e : RegionEdge ({u} : Finset (Finset Ω))) : False := by
  rcases e with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hba⟩
  rw [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  exact ssubset_irrefl _ hba

/-- Counterexample showing `IsCriticalEntropy` can hold without a strictly positive Lagrange
multiplier `\beta > 0` when the constrained mean energy `\mathcal{U}` exceeds the uniform mean.
On the `1`-vertex binary system `K = \{\{0\}\}`, `h(x_0) = \mathbf{1}_{x_0 = \mathrm{true}}`,
and `\mathcal{U} = 3 / 4`, the unique consistent belief `p` with `\langle p, h \rangle = 3 / 4`
is critical for `\check{S}`, while any unit-temperature potential representing `p` requires
`\beta < 0`. -/
theorem thm2_strict_pos_counterexample :
    ∃ (K : Finset (Finset (Fin 1))) (E : Fin 1 → Type)
      (_ : ∀ i, Fintype (E i)) (_ : ∀ i, Nonempty (E i))
      (h : C0 K E) (U : ℝ) (p : C0Dual K E),
      IsCriticalEntropy K E h U p ∧
      (∀ β : ℝ, ∀ vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E,
        gibbsMap K E 1 (zetaTransform K E vBar) = p → β < 0) := by
  let K : Finset (Finset (Fin 1)) := {{0}}
  let E : Fin 1 → Type := fun _ ↦ Bool
  have h0K : ({0} : Finset (Fin 1)) ∈ K := by decide
  let a₀ : K := ⟨{0}, h0K⟩
  let h : C0 K E := fun a x ↦
    if x ⟨0, (Finset.mem_singleton.mp a.2) ▸ Finset.mem_singleton_self 0⟩ then 1 else 0
  let p : C0Dual K E := fun a x ↦
    if x ⟨0, (Finset.mem_singleton.mp a.2) ▸ Finset.mem_singleton_self 0⟩ then 3 / 4 else 1 / 4
  have hp_cons : p ∈ consistentBeliefs K E := by
    rw [mem_consistentBeliefs_iff]
    refine ⟨fun a ↦ ⟨fun x ↦ ?_, ?_⟩, ?_⟩
    · dsimp only [p]
      split_ifs <;> norm_num
    · have ha : a.1 = {0} := Finset.mem_singleton.mp a.2
      rw [Fintype.sum_equiv (singletonBoolEquiv ha) (p a)
        (fun b ↦ if b then (3 / 4 : ℝ) else 1 / 4) (fun _ ↦ rfl), Fintype.sum_bool]
      norm_num
    · ext e
      exact False.elim (empty_regionEdge_singleton {0} e)
  have hpU : pairing0 K E p h = 3 / 4 := by
    rw [pairing0_apply, Finset.sum_eq_single a₀]
    · rw [Fintype.sum_equiv (singletonBoolEquiv rfl) (fun x ↦ p a₀ x * h a₀ x)
        (fun b ↦ (if b then (3 / 4 : ℝ) else 1 / 4) * (if b then 1 else 0)) (fun _ ↦ rfl),
        Fintype.sum_bool]
      norm_num
    · intro a _ ha
      exact absurd (Subtype.ext ((Finset.mem_singleton.mp a.2).trans
        (Finset.mem_singleton.mp a₀.2).symm)) ha
    · intro hm
      exact absurd (Finset.mem_univ a₀) hm
  have hcrit : IsCriticalEntropy K E h (3 / 4) p := by
    rw [isCriticalEntropy_iff_pairing0 K E h (3 / 4) hp_cons hpU (fun _ _ ↦ rfl)]
    intro q hq
    rw [mem_tangentConstrainedBeliefs_iff] at hq
    have hsum := hq.1 a₀
    rw [Fintype.sum_equiv (singletonBoolEquiv rfl) (q a₀)
      (fun b ↦ q a₀ ((singletonBoolEquiv rfl).symm b))
      (fun x ↦ congrArg (q a₀) ((singletonBoolEquiv rfl).left_inv x).symm),
      Fintype.sum_bool] at hsum
    have hpair := hq.2.2
    rw [pairing0_apply, Finset.sum_eq_single a₀] at hpair
    · rw [Fintype.sum_equiv (singletonBoolEquiv rfl) (fun x ↦ q a₀ x * h a₀ x)
        (fun b ↦ q a₀ ((singletonBoolEquiv rfl).symm b) * (if b then (1 : ℝ) else 0))
        (fun x ↦ congrArg (fun y ↦ q a₀ y * h a₀ y) ((singletonBoolEquiv rfl).left_inv x).symm),
        Fintype.sum_bool] at hpair
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero] at hpair
      have hqt : q a₀ ((singletonBoolEquiv rfl).symm true) = 0 := hpair
      have hqf : q a₀ ((singletonBoolEquiv rfl).symm false) = 0 := by linarith
      have hq0 : ∀ x : RegionState E a₀.1, q a₀ x = 0 := fun x ↦ by
        cases hbx : singletonBoolEquiv rfl x
        · rw [((singletonBoolEquiv rfl).symm_apply_eq.mpr hbx.symm).symm]
          exact hqf
        · rw [((singletonBoolEquiv rfl).symm_apply_eq.mpr hbx.symm).symm]
          exact hqt
      rw [pairing0_apply, Finset.sum_eq_single a₀]
      · exact Finset.sum_eq_zero fun x _ ↦ by rw [hq0 x, zero_mul]
      · intro a _ ha
        exact absurd (Subtype.ext ((Finset.mem_singleton.mp a.2).trans
          (Finset.mem_singleton.mp a₀.2).symm)) ha
      · intro hm
        exact absurd (Finset.mem_univ a₀) hm
    · intro a _ ha
      exact absurd (Subtype.ext ((Finset.mem_singleton.mp a.2).trans
        (Finset.mem_singleton.mp a₀.2).symm)) ha
    · intro hm
      exact absurd (Finset.mem_univ a₀) hm
  refine ⟨K, E, inferInstance, inferInstance, h, 3 / 4, p, hcrit, ?_⟩
  intro β vBar hvBar hgp
  obtain ⟨φ, hvBar_eq⟩ := (mem_homologyClass_iff K E (β • h) vBar).mp hvBar.1
  have hφ0 : φ = 0 := funext fun e ↦ False.elim (empty_regionEdge_singleton {0} e)
  rw [hφ0, map_zero, add_zero] at hvBar_eq
  have hV : zetaTransform K E vBar a₀ = vBar a₀ := by
    ext x
    rw [zetaTransform_apply, Finset.sum_eq_single a₀]
    · simp [restrictState_self]
    · intro b _ hb
      exact absurd (Subtype.ext ((Finset.mem_singleton.mp b.2).trans
        (Finset.mem_singleton.mp a₀.2).symm)) hb
    · intro hm
      exact absurd (Finset.mem_univ a₀) hm
  have hp_ev := congr_fun (congr_fun hgp a₀) (fun _ ↦ true)
  rw [gibbsMap_apply, localGibbsState_def, hV, hvBar_eq, localPartitionFn_apply,
    Fintype.sum_equiv (singletonBoolEquiv rfl)
      (fun x ↦ Real.exp (-1 * ((β • h) a₀ x)))
      (fun b ↦ Real.exp (-1 * ((β • h) a₀ ((singletonBoolEquiv rfl).symm b))))
      (fun x ↦ congrArg (fun y ↦ Real.exp (-1 * ((β • h) a₀ y)))
        ((singletonBoolEquiv rfl).left_inv x).symm),
    Fintype.sum_bool] at hp_ev
  have hexp_eq : Real.exp (-β) = 3 := by
    have hnum : (-1 : ℝ) * (β • h) a₀ (fun _ ↦ true) = -β := by
      simp [h, a₀]
    have hf : (-1 : ℝ) * (β • h) a₀ ((singletonBoolEquiv rfl).symm false) = 0 := by
      simp [h, a₀, singletonBoolEquiv]
    have ht : (-1 : ℝ) * (β • h) a₀ ((singletonBoolEquiv rfl).symm true) = -β := by
      simp [h, a₀, singletonBoolEquiv]
    have hp0 : p a₀ (fun _ ↦ true) = 3 / 4 := by simp [p, a₀]
    rw [hnum, hf, ht, hp0, Real.exp_zero] at hp_ev
    have hpos : 0 < Real.exp (-β) + 1 := by positivity
    rw [div_eq_div_iff hpos.ne' (by norm_num)] at hp_ev
    linarith
  have hlog : -β = Real.log 3 := by
    rw [← Real.log_exp (-β), hexp_eq]
  have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- Conjugate retraction energy with the erroneous `- F_b^\beta(V_b)` sign displayed in the
source preprint: `R_-^\beta(V)_b(x_b) = -\frac{1}{\beta} \ln (\zeta^*(c\,\rho^\beta(V)))_b(x_b)
- F_b^\beta(V_b)`. -/
noncomputable def retractionEnergyMinusSign {Ω : Type*} (K : Finset (Finset Ω)) (E : Ω → Type*)
    [DecidableEq Ω] [∀ i, Fintype (E i)] (β : ℝ) (V : C0 K E) : C0 K E :=
  fun b x ↦
    -(1 / β) * Real.log (zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β V)) b x) -
      localFreeEnergy E β (V b)

/-- Potential-space retraction `r_-^\beta = \mu \circ R_-^\beta \circ \zeta` induced by
`retractionEnergyMinusSign`. -/
noncomputable def retractionMinusSign {Ω : Type*} (K : Finset (Finset Ω)) (E : Ω → Type*)
    [DecidableEq Ω] [∀ i, Fintype (E i)] (β : ℝ) (w : C0 K E) : C0 K E :=
  moebiusTransform K E (retractionEnergyMinusSign K E β (zetaTransform K E w))

/-- Counterexample showing `retractionMinusSign` (`- F_b^\beta(V_b)`) fails to fix
`0 \in [0] \cap \mathrm{Fix}^1` and fails to preserve `[0]`, whereas `retraction` fixes `0`. -/
theorem thm3_retraction_sign_counterexample :
    ∃ (K : Finset (Finset (Fin 1))) (E : Fin 1 → Type)
      (_ : ∀ i, Fintype (E i)) (_ : ∀ i, Nonempty (E i)),
      (0 : C0 K E) ∈ homologyClass K E 0 ∩ consistentManifold K E 1 ∧
      retraction K E 1 (0 : C0 K E) = 0 ∧
      retractionMinusSign K E 1 (0 : C0 K E) ≠ 0 ∧
      retractionMinusSign K E 1 (0 : C0 K E) ∉ homologyClass K E 0 := by
  let K : Finset (Finset (Fin 1)) := {{0}}
  let E : Fin 1 → Type := fun _ ↦ Bool
  have h0K : ({0} : Finset (Fin 1)) ∈ K := by decide
  let a₀ : K := ⟨{0}, h0K⟩
  have hsing : ∀ a : K, a = a₀ := fun a ↦
    Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp a₀.2).symm)
  have hZ : localPartitionFn E 1 ((0 : C0 K E) a₀) = 2 := by
    rw [localPartitionFn_apply, Fintype.sum_equiv (singletonBoolEquiv rfl) _
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ by simp), Fintype.sum_bool]
    norm_num
  have hgibbs : ∀ (a : K) (x : RegionState E a.1),
      gibbsMap K E 1 (zetaTransform K E (0 : C0 K E)) a x = 1 / 2 := by
    intro a x
    obtain rfl : a = a₀ := hsing a
    rw [map_zero, gibbsMap_apply, localGibbsState_def, hZ]
    simp
  have h0_man : (0 : C0 K E) ∈ consistentManifold K E 1 := by
    rw [mem_consistentManifold_iff, mem_consistentBeliefs_iff]
    refine ⟨fun a ↦ ⟨fun x ↦ ?_, ?_⟩, ?_⟩
    · rw [hgibbs a x]; norm_num
    · have h1 : (∑ x : RegionState E a.1, gibbsMap K E 1 (zetaTransform K E (0 : C0 K E)) a x) =
          ∑ _x : RegionState E a.1, (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun x _ ↦ hgibbs a x
      have ha : a.1 = {0} := Finset.mem_singleton.mp a.2
      rw [h1, Fintype.sum_equiv (singletonBoolEquiv ha) _ (fun _ ↦ (1 / 2 : ℝ))
        (fun _ ↦ rfl), Fintype.sum_bool]
      norm_num
    · ext e; exact False.elim (empty_regionEdge_singleton {0} e)
  have h0_mem : (0 : C0 K E) ∈ homologyClass K E 0 ∩ consistentManifold K E 1 :=
    ⟨⟨0, by simp⟩, h0_man⟩
  have hcoeff : betheKikuchiCoeff K a₀ = 1 := by
    rw [betheKikuchiCoeff_def, Finset.sum_eq_single a₀]
    · simp [IncidenceAlgebra.mu_self]
    · intro b _ hb; exact absurd (hsing b) hb
    · intro hm; exact absurd (Finset.mem_univ a₀) hm
  have hre : retractionEnergyMinusSign K E 1 (0 : C0 K E) a₀ (fun _ ↦ true) = 2 * Real.log 2 := by
    rw [retractionEnergyMinusSign]
    have hzetaAdj :
        zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E 1 (0 : C0 K E)))
          a₀ (fun _ ↦ true) = 1 / 2 := by
      rw [zetaAdjoint_apply, Finset.sum_eq_single a₀]
      · simp [restrictState_self, betheKikuchiMul_apply, hcoeff]
        simpa using hgibbs a₀ (fun _ ↦ true)
      · intro b _ hb; exact absurd (hsing b) hb
      · intro hm; exact absurd (Finset.mem_univ a₀) hm
    have hFE : localFreeEnergy E 1 ((0 : C0 K E) a₀) = -Real.log 2 := by
      rw [localFreeEnergy_def, hZ]; simp
    rw [hzetaAdj, hFE, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]; ring
  have hret_val : retractionMinusSign K E 1 (0 : C0 K E) a₀ (fun _ ↦ true) = 2 * Real.log 2 := by
    rw [retractionMinusSign, map_zero, moebiusTransform_apply, Finset.sum_eq_single a₀]
    · simp only [Std.le_refl, ↓reduceDIte, IncidenceAlgebra.mu_self, Int.cast_one,
        restrictState_self, one_mul]
      exact hre
    · intro b _ hb; exact absurd (hsing b) hb
    · intro hm; exact absurd (Finset.mem_univ a₀) hm
  have hne0 : retractionMinusSign K E 1 (0 : C0 K E) ≠ 0 := by
    intro h0
    have hev := congr_fun (congr_fun h0 a₀) (fun _ ↦ true)
    rw [hret_val, Pi.zero_apply, Pi.zero_apply] at hev
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hnot_hom : retractionMinusSign K E 1 (0 : C0 K E) ∉ homologyClass K E 0 := by
    rintro ⟨φ, hφ⟩
    have hφ0 : φ = 0 := funext fun e ↦ False.elim (empty_regionEdge_singleton {0} e)
    rw [hφ0, map_zero, zero_add] at hφ
    exact hne0 hφ
  exact ⟨K, E, inferInstance, inferInstance, h0_mem, retraction_eq_self K E one_ne_zero h0_man,
    hne0, hnot_hom⟩

/-- An intersection-closed `2`-dimensional CVM cluster hypergraph on `4` vertices with two
maximal `3`-vertex regions `\{0, 1, 2\}` and `\{0, 1, 3\}` sharing edge `\{0, 1\}`. -/
def loopyCVMHypergraph : Finset (Finset (Fin 4)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {0}, {1}, {2}, {3}, ∅}

/-- `loopyCVMHypergraph` is closed under intersections. -/
theorem isIntersectionClosed_loopyCVMHypergraph :
    IsIntersectionClosed loopyCVMHypergraph := by
  rw [isIntersectionClosed_iff]
  decide

private lemma marginalProj_prod_eq {Ω : Type*} (E : Ω → Type*) [∀ i, Fintype (E i)]
    (q : ∀ i : Ω, E i → ℝ) (hq_sum : ∀ i : Ω, (∑ z : E i, q i z) = 1)
    {a b : Finset Ω} (hba : b ⊆ a) (x_b : RegionState E b) :
    marginalProj hba (fun x : RegionState E a ↦ ∏ i : a, q i.1 (x i)) x_b =
      ∏ i : b, q i.1 (x_b i) := by
  classical
  rw [marginalProj_apply]
  let e : RegionState E a ≃ RegionState E b × RegionState E (a \ b) :=
    { toFun := fun x ↦ (restrictState hba x, restrictState Finset.sdiff_subset x)
      invFun := fun p i ↦
        if hi : i.1 ∈ b then p.1 ⟨i.1, hi⟩
        else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
      left_inv := fun x ↦ by
        ext i
        by_cases hi : i.1 ∈ b
        · exact dite_eq_left hi
        · exact dite_eq_right hi
      right_inv := fun p ↦ by
        ext i
        · exact dite_eq_left i.2
        · exact dite_eq_right (Finset.mem_sdiff.mp i.2).2 }
  have hprod_split : ∀ p : RegionState E b × RegionState E (a \ b),
      (∏ i : a, q i.1 (e.symm p i)) =
        (∏ i : b, q i.1 (p.1 i)) * (∏ i : ↑(a \ b), q i.1 (p.2 i)) := by
    intro p
    let g : Ω → ℝ := fun i ↦
      if hi : i ∈ b then q i (p.1 ⟨i, hi⟩)
      else if hi' : i ∈ a \ b then q i (p.2 ⟨i, hi'⟩) else 1
    have ha_eq : (∏ i : a, q i.1 (e.symm p i)) = ∏ i ∈ a, g i := by
      rw [← Finset.prod_coe_sort a g]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change q i.1 (if hi : i.1 ∈ b then p.1 ⟨i.1, hi⟩
        else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩) =
        if hi : i.1 ∈ b then q i.1 (p.1 ⟨i.1, hi⟩)
        else if hi' : i.1 ∈ a \ b then q i.1 (p.2 ⟨i.1, hi'⟩) else 1
      by_cases hi : i.1 ∈ b
      · rw [dite_eq_left hi, dite_eq_left hi]
      · have hi' : i.1 ∈ a \ b := Finset.mem_sdiff.mpr ⟨i.2, hi⟩
        rw [dite_eq_right hi, dite_eq_right hi, dite_eq_left hi']
    have hb_eq : (∏ i : b, q i.1 (p.1 i)) = ∏ i ∈ b, g i := by
      rw [← Finset.prod_coe_sort b g]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change q i.1 (p.1 i) = if hi : i.1 ∈ b then q i.1 (p.1 ⟨i.1, hi⟩) else _
      rw [dite_eq_left i.2]
    have hsdiff_eq : (∏ i : ↑(a \ b), q i.1 (p.2 i)) = ∏ i ∈ a \ b, g i := by
      rw [← Finset.prod_coe_sort (a \ b) g]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : ¬ i.1 ∈ b := (Finset.mem_sdiff.mp i.2).2
      change q i.1 (p.2 i) = if hi : i.1 ∈ b then _ else if hi' : i.1 ∈ a \ b then _ else _
      rw [dite_eq_right hi, dite_eq_left i.2]
    rw [ha_eq, hb_eq, hsdiff_eq, ← Finset.prod_sdiff hba, mul_comm]
  rw [Fintype.sum_equiv e _
    (fun p ↦ if p.1 = x_b then ∏ i : a, q i.1 (e.symm p i) else 0)
    (fun x ↦ by
      have h1 : restrictState hba x = (e x).1 := rfl
      have h2 : (∏ i : a, q i.1 (x i)) = ∏ i : a, q i.1 (e.symm (e x) i) :=
        congrArg (fun y : RegionState E a ↦ ∏ i : a, q i.1 (y i)) (e.left_inv x).symm
      rw [h1, h2]),
    Fintype.sum_prod_type]
  simp_rw [hprod_split]
  have hinner : ∀ y : RegionState E b,
      (∑ z : RegionState E (a \ b),
        if y = x_b then (∏ i : b, q i.1 (y i)) * (∏ i : ↑(a \ b), q i.1 (z i)) else 0) =
      if y = x_b then ∏ i : b, q i.1 (y i) else 0 := by
    intro y
    by_cases hy : y = x_b
    · have hsum_z :
          (∑ z : RegionState E (a \ b),
            if y = x_b then (∏ i : b, q i.1 (y i)) * (∏ i : ↑(a \ b), q i.1 (z i)) else 0) =
          ∑ z : RegionState E (a \ b),
            (∏ i : b, q i.1 (y i)) * (∏ i : ↑(a \ b), q i.1 (z i)) :=
        Finset.sum_congr rfl fun z _ ↦ ite_eq_left hy
      rw [ite_eq_left hy, hsum_z, ← Finset.mul_sum,
        (Fintype.prod_sum (fun (i : ↑(a \ b)) z ↦ q i.1 z)).symm]
      simp [hq_sum]
    · simp [hy]
  simp_rw [hinner, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x_b)]

/-- Intended-domain non-vacuity witness on `loopyCVMHypergraph` (`2`-dimensional CVM complex
with `3`-vertex clusters): exhibits a nonzero potential `h \neq 0` with a non-uniform
consistent Gibbs belief `\rho^1(\zeta h) \in \Gamma_0`, together with a strictly weakly
consistent potential `w \in [h] \cap (\mathrm{Fix}_+^1 \setminus \mathrm{Fix}^1)` whose
retraction `r^1(w)` lies in `[h] \cap \mathrm{Fix}^1`. -/
theorem exists_nontrivial_loopy_cvm_witness :
    let K := loopyCVMHypergraph
    let E : Fin 4 → Type := fun _ ↦ Bool
    IsIntersectionClosed K ∧
    (∃ a : K, a.1.card = 3) ∧
    ∃ h : C0 K E,
      h ≠ 0 ∧
      (∃ v ∈ homologyClass K E h ∩ consistentManifold K E 1,
        gibbsMap K E 1 (zetaTransform K E v) ≠
          fun a _ ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹) ∧
      ∃ w ∈ homologyClass K E h ∩ weaklyConsistentManifold K E 1,
        w ∉ consistentManifold K E 1 ∧
        retraction K E 1 w ∈ homologyClass K E h ∩ consistentManifold K E 1 := by
  let K := loopyCVMHypergraph
  let E : Fin 4 → Type := fun _ ↦ Bool
  let a₀ : K := ⟨{0}, by decide⟩
  let a₂ : K := ⟨{2}, by decide⟩
  let a₀₂ : K := ⟨{0, 2}, by decide⟩
  let a₀₁₂ : K := ⟨{0, 1, 2}, by decide⟩
  let h : C0 K E := fun a x ↦
    if ha : a.1 = {0} then (if x ⟨0, ha ▸ Finset.mem_singleton_self 0⟩ then 1 else 0) else 0
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    have hev := congr_fun (congr_fun h0 a₀) (fun _ ↦ true)
    simp [h, a₀] at hev
  let f0 : Fin 4 → Bool → ℝ := fun i b ↦ if i = 0 then (if b then Real.exp (-1) else 1) else 1
  let q : Fin 4 → Bool → ℝ := fun i b ↦
    if i = 0 then
      (if b then Real.exp (-1) / (1 + Real.exp (-1)) else 1 / (1 + Real.exp (-1)))
    else 1 / 2
  have hq_sum : ∀ i : Fin 4, (∑ b : Bool, q i b) = 1 := by
    intro i
    fin_cases i
    · have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      simp only [Fintype.sum_bool, q, h0, Bool.false_eq_true, ↓reduceIte]
      have hne : 1 + Real.exp (-1) ≠ 0 := by positivity
      field_simp [hne]; ring
    all_goals simp [q]
  have hq_pos : ∀ (i : Fin 4) (b : Bool), 0 < q i b := fun i b ↦ by
    fin_cases i <;> cases b <;> dsimp [q] <;> positivity
  have hzeta_h_val : ∀ (a : K) (x : RegionState E a.1),
      zetaTransform K E h a x =
        if h0a : (0 : Fin 4) ∈ a.1 then (if x ⟨0, h0a⟩ then 1 else 0) else 0 := by
    intro a x
    rw [zetaTransform_apply]
    by_cases h0a : (0 : Fin 4) ∈ a.1
    · rw [dite_eq_left h0a]
      have hsub : a₀.1 ⊆ a.1 := Finset.singleton_subset_iff.mpr h0a
      rw [Finset.sum_eq_single a₀]
      · simp only [h, a₀, dite_eq_left rfl, dite_eq_left hsub, restrictState_apply]
        rfl
      · intro b _ hb
        split_ifs with hba
        · have hb0 : b.1 ≠ {0} := fun heq ↦ hb (Subtype.ext heq)
          simp [h, hb0]
        · rfl
      · intro hm
        exact absurd (Finset.mem_univ a₀) hm
    · rw [dite_eq_right h0a]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hba
      · have hb0 : b.1 ≠ {0} := fun heq ↦ h0a (hba (heq ▸ Finset.mem_singleton_self 0))
        simp [h, hb0]
      · rfl
  have hzeta_h_exp : ∀ (a : K) (x : RegionState E a.1),
      Real.exp (-1 * zetaTransform K E h a x) = ∏ i : a.1, f0 i.1 (x i) := by
    intro a x
    rw [hzeta_h_val]
    by_cases h0a : (0 : Fin 4) ∈ a.1
    · rw [dite_eq_left h0a]
      let g : Fin 4 → ℝ := fun i ↦ f0 i (if hi : i ∈ a.1 then x ⟨i, hi⟩ else false)
      have hprod : (∏ i : a.1, f0 i.1 (x i)) = ∏ i ∈ a.1, g i := by
        rw [← Finset.prod_coe_sort a.1 g]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [g]
      rw [hprod, ← Finset.mul_prod_erase a.1 g h0a,
        Finset.prod_eq_one (fun i hi ↦ by simp [g, f0, Finset.ne_of_mem_erase hi]), mul_one]
      simp only [g, f0, ↓reduceIte, dite_eq_left h0a]
      cases x ⟨0, h0a⟩ <;> simp
    · rw [dite_eq_right h0a,
        Finset.prod_eq_one (fun i _ ↦ by simp [f0, show i.1 ≠ 0 from fun e ↦ h0a (e ▸ i.2)])]
      simp
  have hgibbs_h : ∀ (a : K) (x : RegionState E a.1),
      gibbsMap K E 1 (zetaTransform K E h) a x = ∏ i : a.1, q i.1 (x i) := by
    intro a x
    rw [gibbsMap_apply, localGibbsState_def, hzeta_h_exp, localPartitionFn_apply]
    simp_rw [hzeta_h_exp]
    rw [(Fintype.prod_sum (fun (i : a.1) b ↦ f0 i.1 b)).symm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases i with ⟨i_val, hi_mem⟩
    fin_cases i_val <;> cases hxi : x ⟨_, hi_mem⟩ <;> simp [f0, q] <;> ring
  have hh_man : h ∈ consistentManifold K E 1 := by
    rw [mem_consistentManifold_iff, mem_consistentBeliefs_iff]
    refine ⟨fun a ↦ ⟨fun x ↦ ?_, ?_⟩, ?_⟩
    · rw [hgibbs_h]
      exact Finset.prod_pos fun i _ ↦ hq_pos i.1 (x i)
    · simp_rw [hgibbs_h]
      rw [(Fintype.prod_sum (fun (i : a.1) b ↦ q i.1 b)).symm]
      exact Finset.prod_eq_one fun i _ ↦ hq_sum i.1
    · ext e x_b
      rcases e with ⟨⟨a, b⟩, hba⟩
      rw [coboundary_apply, Pi.zero_apply, Pi.zero_apply, sub_eq_zero, funext (hgibbs_h a),
        hgibbs_h b x_b, marginalProj_prod_eq E q hq_sum hba.le x_b]
  have hnonunif :
      gibbsMap K E 1 (zetaTransform K E h) ≠
        fun a _ ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹ := by
    intro heq
    have hev := congr_fun (congr_fun heq a₀) (fun _ ↦ true)
    rw [hgibbs_h, Fintype.prod_unique] at hev
    have hdef : (default : a₀.1).1 = 0 := Finset.mem_singleton.mp (default : a₀.1).2
    have hcard : (Fintype.card (RegionState E a₀.1) : ℝ) = 2 := by
      have h1 : Fintype.card (RegionState E a₀.1) = 2 := by
        rw [Fintype.card_pi]
        simp [E, a₀]
      rw [h1]
      norm_num
    rw [hdef, hcard] at hev
    have hpos : 0 < 1 + Real.exp (-1) := by positivity
    have hinv : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    simp only [q, ↓reduceIte] at hev
    rw [hinv, div_eq_div_iff hpos.ne' (by norm_num)] at hev
    have hexp1 : Real.exp (-1) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have hcontr := Real.exp_injective hexp1
    norm_num at hcontr
  have he0 : ({0, 2} : Finset (Fin 4)) ⊂ ({0, 1, 2} : Finset (Fin 4)) := by decide
  let e₀ : RegionEdge K := ⟨(a₀₁₂, a₀₂), he0⟩
  let φ : C1 K E := fun e x ↦
    if he : e = e₀ then
      (if x ⟨0, he ▸ (by decide : (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)))⟩ ∧
          x ⟨2, he ▸ (by decide : (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)))⟩ then 1 else 0)
    else 0
  let w : C0 K E := h + boundary K E φ
  have hw_hom : w ∈ homologyClass K E h := ⟨φ, rfl⟩
  have hzeta_bdy : ∀ (a : K) (x : RegionState E a.1),
      zetaTransform K E (boundary K E φ) a x =
        if ha : a.1 = {0, 2} then
          (if x ⟨0, ha ▸ (by decide : (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)))⟩ ∧
              x ⟨2, ha ▸ (by decide : (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)))⟩ then 1 else 0)
        else 0 := by
    intro a x
    rw [zetaTransform_boundary_eq]
    have hsum :
        (∑ c : K, if hca : c.1 ⊆ a.1 then
          ∑ d : K, if hcd : c.1 ⊂ d.1 then
            if ¬ d.1 ⊆ a.1 then φ ⟨(d, c), hcd⟩ (restrictState hca x) else 0
          else 0
        else 0) =
        if hca : a₀₂.1 ⊆ a.1 then
          if ¬ a₀₁₂.1 ⊆ a.1 then φ e₀ (restrictState hca x) else 0
        else 0 := by
      rw [Finset.sum_eq_single a₀₂]
      · by_cases hca : a₀₂.1 ⊆ a.1
        · rw [dite_eq_left hca, dite_eq_left hca, Finset.sum_eq_single a₀₁₂]
          · rw [dite_eq_left he0]
          · intro d _ hd
            by_cases hcd : a₀₂.1 ⊂ d.1
            · rw [dite_eq_left hcd]
              by_cases hda : ¬ d.1 ⊆ a.1
              · rw [ite_eq_left hda]
                exact dite_eq_right fun he ↦ hd (congrArg (fun e' : RegionEdge K ↦ e'.1.1) he)
              · rw [ite_eq_right hda]
            · rw [dite_eq_right hcd]
          · intro hm; exact absurd (Finset.mem_univ a₀₁₂) hm
        · rw [dite_eq_right hca, dite_eq_right hca]
      · intro c _ hc
        by_cases hca : c.1 ⊆ a.1
        · rw [dite_eq_left hca]
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          by_cases hcd : c.1 ⊂ d.1
          · rw [dite_eq_left hcd]
            by_cases hda : ¬ d.1 ⊆ a.1
            · rw [ite_eq_left hda]
              exact dite_eq_right fun he ↦ hc (congrArg (fun e' : RegionEdge K ↦ e'.1.2) he)
            · rw [ite_eq_right hda]
          · rw [dite_eq_right hcd]
        · rw [dite_eq_right hca]
      · intro hm; exact absurd (Finset.mem_univ a₀₂) hm
    rw [hsum]
    rcases a with ⟨a_val, ha_mem⟩
    change (if hca : ({0, 2} : Finset (Fin 4)) ⊆ a_val then
      if ¬ ({0, 1, 2} : Finset (Fin 4)) ⊆ a_val then
        φ e₀ (restrictState (show a₀₂.1 ⊆ a_val from hca) x) else 0 else 0) =
      if ha : a_val = {0, 2} then
        (if x ⟨0, ha ▸ (by decide : (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)))⟩ ∧
            x ⟨2, ha ▸ (by decide : (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)))⟩ then 1 else 0)
      else 0
    fin_cases ha_mem <;> first
      | (rw [dite_eq_left (by decide), ite_eq_left (by decide), dite_eq_left rfl]; simp [φ, e₀])
      | rw [dite_eq_right (by decide), dite_eq_right (by decide)]
      | rw [dite_eq_left (by decide), ite_eq_right (by decide), dite_eq_right (by decide)]
  have hcoeff_012 : betheKikuchiCoeff K a₀₁₂ = 1 := by
    have h1 := sum_betheKikuchiCoeff_eq_one K a₀₁₂
    rw [Finset.sum_eq_single a₀₁₂] at h1
    · simpa using h1
    · intro b _ hb
      have hnot : ¬ a₀₁₂ ≤ b := by
        rcases b with ⟨b_val, hb_mem⟩
        change ¬ ({0, 1, 2} : Finset (Fin 4)) ≤ b_val
        fin_cases hb_mem <;> first | exact absurd rfl hb | decide
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ a₀₁₂) hm
  have hcoeff_02 : betheKikuchiCoeff K a₀₂ = 0 := by
    have h2 := sum_betheKikuchiCoeff_eq_one K a₀₂
    have hcongr : ∀ a : K, (if a₀₂ ≤ a then betheKikuchiCoeff K a else 0) =
        (if a = a₀₂ then betheKikuchiCoeff K a₀₂ else 0) +
          (if a = a₀₁₂ then betheKikuchiCoeff K a₀₁₂ else 0) := by
      intro a
      by_cases h1 : a = a₀₂
      · subst h1
        simp [show a₀₂ ≠ a₀₁₂ from fun e ↦ absurd (congrArg Subtype.val e) (by decide)]
      · by_cases h2' : a = a₀₁₂
        · subst h2'
          simp [show a₀₂ ≤ a₀₁₂ from show ({0, 2} : Finset (Fin 4)) ⊆ {0, 1, 2} by decide, h1]
        · have hnle : ¬ a₀₂ ≤ a := by
            rcases a with ⟨a_val, ha_mem⟩
            change ¬ ({0, 2} : Finset (Fin 4)) ≤ a_val
            fin_cases ha_mem <;> first | exact absurd rfl h1 | exact absurd rfl h2' | decide
          simp [hnle, h1, h2']
    rw [Finset.sum_congr rfl fun a _ ↦ hcongr a, Finset.sum_add_distrib] at h2
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcoeff_012] at h2
    linarith
  have hker : betheKikuchiMul K E (zetaTransform K E (boundary K E φ)) = 0 := by
    ext a x
    change betheKikuchiMul K E (zetaTransform K E (boundary K E φ)) a x = 0
    rw [betheKikuchiMul_apply, hzeta_bdy]
    by_cases ha : a.1 = {0, 2}
    · rw [dite_eq_left ha]
      obtain rfl : a = a₀₂ := Subtype.ext ha
      simp [hcoeff_02]
    · rw [dite_eq_right ha, mul_zero]
  have hw_weak : w ∈ weaklyConsistentManifold K E 1 := ⟨h, hh_man, boundary K E φ, hker, rfl⟩
  have hw_not_man : w ∉ consistentManifold K E 1 := by
    intro hw_man
    have hcob := ((mem_consistentBeliefs_iff K E _).mp
      ((mem_consistentManifold_iff K E 1 w).mp hw_man)).2
    have he2 : ({2} : Finset (Fin 4)) ⊂ ({0, 2} : Finset (Fin 4)) := by decide
    have hev := congr_fun (congr_fun hcob ⟨(a₀₂, a₂), he2⟩) (fun _ ↦ true)
    rw [coboundary_apply, Pi.zero_apply, Pi.zero_apply, sub_eq_zero] at hev
    have hrhs : gibbsMap K E 1 (zetaTransform K E w) a₂ (fun _ ↦ true) = 1 / 2 := by
      have hw2 : ∀ x : RegionState E a₂.1, zetaTransform K E w a₂ x = 0 := fun x ↦ by
        simp only [w, map_add, Pi.add_apply, hzeta_h_val, hzeta_bdy]
        rw [dite_eq_right (show (0 : Fin 4) ∉ ({2} : Finset (Fin 4)) by decide),
          dite_eq_right (show ({2} : Finset (Fin 4)) ≠ {0, 2} by decide), add_zero]
      rw [gibbsMap_apply, localGibbsState_def, hw2, localPartitionFn_apply]
      simp_rw [hw2]
      simp [E, a₂]
    have h0_02 : (0 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) := by decide
    have h2_02 : (2 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) := by decide
    let e02 : RegionState E a₀₂.1 ≃ Bool × Bool :=
      { toFun := fun x ↦ (x ⟨0, h0_02⟩, x ⟨2, h2_02⟩)
        invFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
        left_inv := fun x ↦ by
          ext i
          rcases i with ⟨i_val, hi_mem⟩
          have hi : i_val = 0 ∨ i_val = 2 := by
            fin_cases i_val
            · exact Or.inl rfl
            · exact absurd hi_mem (show (1 : Fin 4) ∉ ({0, 2} : Finset (Fin 4)) by decide)
            · exact Or.inr rfl
            · exact absurd hi_mem (show (3 : Fin 4) ∉ ({0, 2} : Finset (Fin 4)) by decide)
          rcases hi with rfl | rfl <;> rfl
        right_inv := fun p ↦ by rcases p with ⟨b0, b2⟩; rfl }
    have hw02 : ∀ p : Bool × Bool,
        Real.exp (-1 * zetaTransform K E w a₀₂ (e02.symm p)) =
          (if p.1 then Real.exp (-1) else 1) * (if p.1 && p.2 then Real.exp (-1) else 1) := by
      rintro ⟨b0, b2⟩
      simp only [w, map_add, Pi.add_apply, hzeta_h_val, hzeta_bdy, a₀₂, dite_eq_left,
        e02, Equiv.coe_fn_symm_mk]
      cases b0 <;> cases b2 <;> simp [← Real.exp_add]
    have hZ02 : localPartitionFn E 1 (zetaTransform K E w a₀₂) =
        Real.exp (-2) + Real.exp (-1) + 2 := by
      rw [localPartitionFn_apply, Fintype.sum_equiv e02 _
        (fun p ↦ Real.exp (-1 * zetaTransform K E w a₀₂ (e02.symm p)))
        (fun x ↦ congrArg (fun y ↦ Real.exp (-1 * zetaTransform K E w a₀₂ y))
          (e02.left_inv x).symm)]
      simp_rw [hw02]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and,
        ← Real.exp_add]
      ring_nf
    have hlhs : marginalProj he2.le (gibbsMap K E 1 (zetaTransform K E w) a₀₂) (fun _ ↦ true) =
        (Real.exp (-2) + 1) / (Real.exp (-2) + Real.exp (-1) + 2) := by
      rw [marginalProj_apply]
      simp only [gibbsMap_apply, localGibbsState_def, hZ02]
      rw [Fintype.sum_equiv e02 _
        (fun p ↦ if restrictState he2.le (e02.symm p) = (fun _ ↦ true) then
          Real.exp (-1 * zetaTransform K E w a₀₂ (e02.symm p)) /
            (Real.exp (-2) + Real.exp (-1) + 2) else 0)
        (fun x ↦ congrArg (fun y ↦ if restrictState he2.le y = (fun _ ↦ true) then
          Real.exp (-1 * zetaTransform K E w a₀₂ y) /
            (Real.exp (-2) + Real.exp (-1) + 2) else 0) (e02.left_inv x).symm)]
      have hcond : ∀ p : Bool × Bool,
          (restrictState he2.le (e02.symm p) = (fun _ ↦ true)) ↔ p.2 = true := by
        rintro ⟨b0, b2⟩
        refine ⟨fun h ↦ by
          simpa [e02, restrictState_apply] using congr_fun h ⟨2, Finset.mem_singleton_self 2⟩,
          fun hb2 ↦ ?_⟩
        subst hb2
        ext i
        obtain rfl : i = ⟨2, Finset.mem_singleton_self 2⟩ :=
          Subtype.ext (Finset.mem_singleton.mp i.2)
        simp [e02, restrictState_apply]
      simp_rw [hcond, hw02]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and,
        ← Real.exp_add]
      ring_nf
    rw [hlhs, hrhs] at hev
    have hpos : 0 < Real.exp (-2) + Real.exp (-1) + 2 := by positivity
    rw [eq_div_iff hpos.ne'] at hev
    have hcontr := Real.exp_injective (by linarith : Real.exp (-2) = Real.exp (-1))
    norm_num at hcontr
  exact ⟨isIntersectionClosed_loopyCVMHypergraph,
    ⟨a₀₁₂, show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide⟩, h, hh_ne,
    ⟨h, ⟨⟨0, by simp⟩, hh_man⟩, hnonunif⟩, w, ⟨hw_hom, hw_weak⟩, hw_not_man,
    retraction_mem_homologyClass_inter_consistentManifold K E one_ne_zero ⟨hw_hom, hw_weak⟩⟩

end CounterexamplesAndWitnesses
end Papers.arxiv_2207_00841
