module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Structured model order reduction for vibro-acoustic problems using interpolation and
   balancing methods", arXiv:2201.06518v1, https://arxiv.org/abs/2201.06518, DOI:
   https://doi.org/10.1016/j.jsv.2022.117363. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.StructuredHermite.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Frequency-Domain Vibro-Acoustic Systems and Model Hierarchy

Frequency-domain vibro-acoustic linear systems, regularity, input-output transfer functions,
Euclidean `L²` spectral operator norm bounds (`Matrix.Norms.L2Operator`) for reduced-order
surrogates, structural and acoustical damping models, the Case A–C model problem hierarchy, and
concrete `Fin 2` benchmark witnesses under standard Lean axioms.

## Main declarations

* `vibroDynStiff`, `vibroDynStiff_def`, `vibroDynStiff_zero`,
  `IsRegularVibroSystem`, `isRegularVibroSystem_iff`,
  `vibroTransfer`, `vibroTransfer_def`, `vibroTransfer_eq_mul_inv_mul`.
* `vibroSystem_state_iff`, `vibroSystem_existsUnique_state`, `vibroSystem_state_and_output`,
  `vibroSystem_output_error_le`.
* `sotfTransfer`, `sotfTransfer_def`, `sotfTransfer_eq_mul_inv_mul`,
  `rayleighDamping`, `rayleighDamping_def`, `structuralDamping`, `structuralDamping_def`,
  `smul_structuralDamping_add_stiff`, `vibroTransfer_structuralDamping_eq_sotfTransfer`,
  `acousticCavityTransfer`, `acousticCavityTransfer_def`,
  `acousticExteriorTransfer`, `acousticExteriorTransfer_def`,
  `acousticExteriorTransfer_tuned_eq_acousticCavityTransfer`.
* `caseADynStiff`, `caseADynStiff_def`, `caseATransfer`, `caseATransfer_def`,
  `caseBDynStiff`, `caseBDynStiff_def`, `caseBTransfer`, `caseBTransfer_def`,
  `caseCDynStiff`, `caseCDynStiff_def`, `caseCTransfer`, `caseCTransfer_def`,
  `caseATransfer_eq_caseBTransfer`, `caseBTransfer_eq_caseCTransfer`,
  `caseCTransfer_eq_vibroTransfer`.
* `caseA_coupled_witness_fin_two`, `caseB_cavity_witness_fin_two`, `caseC_visco_witness_fin_two`.

## Source correspondence

Formalizes Sections 1 and 2 of Q. Aumann and S. W. R. Werner,
*Structured model order reduction for vibro-acoustic problems using interpolation and balancing
methods* (`arXiv:2201.06518v1`):
* Equations (1)–(4) (`sections/intro.tex`, lines 13–87):
  `vibroDynStiff`, `IsRegularVibroSystem`, `vibroTransfer`,
  `vibroSystem_state_iff`, `vibroSystem_existsUnique_state`,
  `vibroSystem_state_and_output`, `vibroSystem_output_error_le`.
* Sections 2.1–2.3 and Equations (5)–(7) (`sections/vibro.tex`, lines 9–130):
  `sotfTransfer`, `rayleighDamping`, `structuralDamping`, `smul_structuralDamping_add_stiff`,
  `vibroTransfer_structuralDamping_eq_sotfTransfer`, `acousticCavityTransfer`,
  `acousticExteriorTransfer`, `acousticExteriorTransfer_tuned_eq_acousticCavityTransfer`.
* Section 2.4 (Cases A–C) and Equation (8) (`sections/vibro.tex`, lines 133–176):
  `caseADynStiff`, `caseATransfer`, `caseBDynStiff`, `caseBTransfer`, `caseCDynStiff`,
  `caseCTransfer`, `caseATransfer_eq_caseBTransfer`, `caseBTransfer_eq_caseCTransfer`,
  `caseCTransfer_eq_vibroTransfer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06518

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Frequency-Domain Vibro-Acoustic Systems and Surrogate Error Bounds -/

section VibroSystem

/-- Frequency-domain dynamic stiffness matrix `s^2 • M(s) + s • C(s) + K(s)`. -/
def vibroDynStiff {n : Type*} (M C K : ℂ → Matrix n n ℂ) (s : ℂ) : Matrix n n ℂ :=
  (s ^ 2) • M s + s • C s + K s

/-- Definitional expansion of `vibroDynStiff`. -/
theorem vibroDynStiff_def {n : Type*} (M C K : ℂ → Matrix n n ℂ) (s : ℂ) :
    vibroDynStiff M C K s = (s ^ 2) • M s + s • C s + K s := by
  rfl

/-- Evaluation of `vibroDynStiff` at `s = 0` reduces to `K 0`. -/
@[simp, grind =]
theorem vibroDynStiff_zero {n : Type*} (M C K : ℂ → Matrix n n ℂ) :
    vibroDynStiff M C K 0 = K 0 := by
  simp [vibroDynStiff_def]

/-- A frequency-domain vibro-acoustic system `(M, C, K)` is regular if its dynamic stiffness
`vibroDynStiff M C K s` is invertible at some complex frequency `s : ℂ`. -/
def IsRegularVibroSystem {n : Type*} [Fintype n] [DecidableEq n]
    (M C K : ℂ → Matrix n n ℂ) : Prop :=
  ∃ s : ℂ, IsUnit (vibroDynStiff M C K s)

/-- Equivalence characterization of `IsRegularVibroSystem`. -/
@[simp, grind =]
theorem isRegularVibroSystem_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M C K : ℂ → Matrix n n ℂ) :
    IsRegularVibroSystem M C K ↔ ∃ s : ℂ, IsUnit (vibroDynStiff M C K s) := by
  exact Iff.rfl

/-- Frequency-domain transfer function `H(s) = G * (s^2 • M(s) + s • C(s) + K(s))⁻¹ * F(s)`. -/
noncomputable def vibroTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    Matrix p m ℂ :=
  Matrix.structuredTransfer (fun _ ↦ G) (vibroDynStiff M C K) F s

/-- Definitional expansion of `vibroTransfer`. -/
theorem vibroTransfer_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    vibroTransfer M C K F G s =
      Matrix.structuredTransfer (fun _ ↦ G) (vibroDynStiff M C K) F s := by
  rfl

/-- Explicit matrix product representation `G * (vibroDynStiff M C K s)⁻¹ * F s` of
`vibroTransfer`. -/
theorem vibroTransfer_eq_mul_inv_mul {n m p : Type*} [Fintype n] [DecidableEq n]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    vibroTransfer M C K F G s = G * (vibroDynStiff M C K s)⁻¹ * F s := by
  rw [vibroTransfer_def, structuredTransfer_def]

/-- Equivalence between the state equation `vibroDynStiff M C K s *ᵥ x = F s *ᵥ u` and the
explicit inverse solution `x = (vibroDynStiff M C K s)⁻¹ *ᵥ (F s *ᵥ u)` at a nonsingular
frequency `s`. -/
theorem vibroSystem_state_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {M C K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ} {s : ℂ}
    (hs : IsUnit (vibroDynStiff M C K s)) {u : m → ℂ} {x : n → ℂ} :
    vibroDynStiff M C K s *ᵥ x = F s *ᵥ u ↔ x = (vibroDynStiff M C K s)⁻¹ *ᵥ (F s *ᵥ u) := by
  constructor
  · intro hx
    have hinv : (vibroDynStiff M C K s)⁻¹ * vibroDynStiff M C K s = 1 :=
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hs)
    calc x = (1 : Matrix n n ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((vibroDynStiff M C K s)⁻¹ * vibroDynStiff M C K s) *ᵥ x := by rw [hinv]
      _ = (vibroDynStiff M C K s)⁻¹ *ᵥ (vibroDynStiff M C K s *ᵥ x) := by
        rw [Matrix.mulVec_mulVec]
      _ = (vibroDynStiff M C K s)⁻¹ *ᵥ (F s *ᵥ u) := by rw [hx]
  · rintro rfl
    have hinv : vibroDynStiff M C K s * (vibroDynStiff M C K s)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs)
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Existence and uniqueness of the state vector solving `vibroDynStiff M C K s *ᵥ x = F s *ᵥ u`
at a nonsingular frequency `s`. -/
theorem vibroSystem_existsUnique_state {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M C K : ℂ → Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) {s : ℂ}
    (hs : IsUnit (vibroDynStiff M C K s)) (u : m → ℂ) :
    ∃! x : n → ℂ, vibroDynStiff M C K s *ᵥ x = F s *ᵥ u :=
  ⟨(vibroDynStiff M C K s)⁻¹ *ᵥ (F s *ᵥ u), (vibroSystem_state_iff hs).mpr rfl,
    fun _ hx ↦ (vibroSystem_state_iff hs).mp hx⟩

/-- State recovery and input-to-output transfer identity at a nonsingular frequency `s`: if
`vibroDynStiff M C K s *ᵥ x = F s *ᵥ u` and `y = G *ᵥ x`, then
`x = (vibroDynStiff M C K s)⁻¹ *ᵥ (F s *ᵥ u)` and `y = vibroTransfer M C K F G s *ᵥ u`. -/
theorem vibroSystem_state_and_output {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {M C K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ} {G : Matrix p n ℂ} {s : ℂ}
    (hs : IsUnit (vibroDynStiff M C K s)) {u : m → ℂ} {x : n → ℂ} {y : p → ℂ}
    (hx : vibroDynStiff M C K s *ᵥ x = F s *ᵥ u) (hy : y = G *ᵥ x) :
    x = (vibroDynStiff M C K s)⁻¹ *ᵥ (F s *ᵥ u) ∧ y = vibroTransfer M C K F G s *ᵥ u := by
  have hx_eq := (vibroSystem_state_iff hs).mp hx
  refine ⟨hx_eq, ?_⟩
  rw [hy, hx_eq, vibroTransfer_eq_mul_inv_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Input-to-output surrogate error bound**: if full-order and reduced-order vibro-acoustic
systems solve their frequency-domain state and output equations at a nonsingular frequency `s`
for the same input `u : EuclideanSpace ℂ m`, and the Euclidean `L²` spectral norm satisfies
`‖H(s) - H_r(s)‖ ≤ τ`, then `‖WithLp.toLp 2 y - WithLp.toLp 2 y_r‖ ≤ τ * ‖u‖`. -/
theorem vibroSystem_output_error_le {n n_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype n_r] [DecidableEq n_r]
    [Fintype m] [DecidableEq m] [Fintype p]
    {M C K : ℂ → Matrix n n ℂ} {F : ℂ → Matrix n m ℂ} {G : Matrix p n ℂ}
    {M_r C_r K_r : ℂ → Matrix n_r n_r ℂ} {F_r : ℂ → Matrix n_r m ℂ} {G_r : Matrix p n_r ℂ}
    {s : ℂ} {u : EuclideanSpace ℂ m} {x : n → ℂ} {y : p → ℂ} {x_r : n_r → ℂ} {y_r : p → ℂ}
    {τ : ℝ}
    (hs : IsUnit (vibroDynStiff M C K s)) (hs_r : IsUnit (vibroDynStiff M_r C_r K_r s))
    (hx : vibroDynStiff M C K s *ᵥ x = F s *ᵥ u.ofLp) (hy : y = G *ᵥ x)
    (hx_r : vibroDynStiff M_r C_r K_r s *ᵥ x_r = F_r s *ᵥ u.ofLp) (hy_r : y_r = G_r *ᵥ x_r)
    (hτ : ‖vibroTransfer M C K F G s - vibroTransfer M_r C_r K_r F_r G_r s‖ ≤ τ) :
    ‖WithLp.toLp 2 y - WithLp.toLp 2 y_r‖ ≤ τ * ‖u‖ := by
  have hy_eq : y = vibroTransfer M C K F G s *ᵥ u.ofLp :=
    (vibroSystem_state_and_output hs hx hy).2
  have hy_r_eq : y_r = vibroTransfer M_r C_r K_r F_r G_r s *ᵥ u.ofLp :=
    (vibroSystem_state_and_output hs_r hx_r hy_r).2
  have hdiff : WithLp.toLp 2 y - WithLp.toLp 2 y_r =
      (EuclideanSpace.equiv p ℂ).symm
        ((vibroTransfer M C K F G s - vibroTransfer M_r C_r K_r F_r G_r s) *ᵥ u.ofLp) := by
    rw [← WithLp.toLp_sub, hy_eq, hy_r_eq, Matrix.sub_mulVec]
    rfl
  rw [hdiff]
  exact (Matrix.l2_opNorm_mulVec _ u).trans
    (mul_le_mul_of_nonneg_right hτ (norm_nonneg u))

end VibroSystem

/-! ### 2. Structural, Acoustical, and Coupled Vibro-Acoustic Models -/

section Models

/-- Transfer function `G * (s^2 • M + s • C + K)⁻¹ * F` of a classical constant-coefficient
second-order structural system. -/
noncomputable def sotfTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    (M C K : Matrix n n ℂ) (F : Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) : Matrix p m ℂ :=
  vibroTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) (fun _ ↦ F) G s

/-- Definitional expansion of `sotfTransfer`. -/
theorem sotfTransfer_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (M C K : Matrix n n ℂ) (F : Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    sotfTransfer M C K F G s =
      vibroTransfer (fun _ ↦ M) (fun _ ↦ C) (fun _ ↦ K) (fun _ ↦ F) G s := by
  rfl

/-- Explicit matrix product formula `G * (s^2 • M + s • C + K)⁻¹ * F` for
`sotfTransfer`. -/
theorem sotfTransfer_eq_mul_inv_mul {n m p : Type*} [Fintype n] [DecidableEq n]
    (M C K : Matrix n n ℂ) (F : Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    sotfTransfer M C K F G s = G * ((s ^ 2) • M + s • C + K)⁻¹ * F := by
  rw [sotfTransfer_def, vibroTransfer_eq_mul_inv_mul, vibroDynStiff_def]

/-- Proportional Rayleigh damping matrix `α • M + β • K`. -/
def rayleighDamping {n : Type*} (α β : ℂ) (M K : Matrix n n ℂ) : Matrix n n ℂ :=
  α • M + β • K

/-- Definitional expansion of `rayleighDamping`. -/
theorem rayleighDamping_def {n : Type*} (α β : ℂ) (M K : Matrix n n ℂ) :
    rayleighDamping α β M K = α • M + β • K := by
  rfl

/-- Frequency-dependent structural damping matrix `(η / s * Complex.I) • K`. -/
noncomputable def structuralDamping {n : Type*} (η : ℂ) (K : Matrix n n ℂ) (s : ℂ) :
    Matrix n n ℂ :=
  (η / s * Complex.I) • K

/-- Definitional expansion of `structuralDamping`. -/
theorem structuralDamping_def {n : Type*} (η : ℂ) (K : Matrix n n ℂ) (s : ℂ) :
    structuralDamping η K s = (η / s * Complex.I) • K := by
  rfl

/-- For nonzero frequency `s ≠ 0`, `s • structuralDamping η K s + K` collapses to the complex
stiffness `(1 + η * Complex.I) • K`. -/
theorem smul_structuralDamping_add_stiff {n : Type*} (η : ℂ) (K : Matrix n n ℂ) {s : ℂ}
    (hs : s ≠ 0) :
    s • structuralDamping η K s + K = (1 + η * Complex.I) • K := by
  rw [structuralDamping_def, smul_smul]
  have hscalar : s * (η / s * Complex.I) = η * Complex.I := by
    calc s * (η / s * Complex.I) = (s * (η / s)) * Complex.I := by ring
      _ = η * Complex.I := by rw [mul_div_cancel₀ _ hs]
  rw [hscalar, add_smul, one_smul, add_comm]

/-- For nonzero frequency `s ≠ 0`, structural damping yields the same transfer matrix as an
undamped second-order model with complex stiffness `(1 + η * Complex.I) • K`. -/
theorem vibroTransfer_structuralDamping_eq_sotfTransfer {n m p : Type*}
    [Fintype n] [DecidableEq n] (η : ℂ) (M K : Matrix n n ℂ) (F : Matrix n m ℂ)
    (G : Matrix p n ℂ) {s : ℂ} (hs : s ≠ 0) :
    vibroTransfer (fun _ ↦ M) (structuralDamping η K) (fun _ ↦ K) (fun _ ↦ F) G s =
      sotfTransfer M 0 ((1 + η * Complex.I) • K) F G s := by
  rw [sotfTransfer_def, vibroTransfer_eq_mul_inv_mul, vibroTransfer_eq_mul_inv_mul]
  have hstiff : vibroDynStiff (fun _ ↦ M) (structuralDamping η K) (fun _ ↦ K) s =
      vibroDynStiff (fun _ ↦ M) (fun _ ↦ 0) (fun _ ↦ (1 + η * Complex.I) • K) s := by
    rw [vibroDynStiff_def, vibroDynStiff_def, add_assoc, smul_structuralDamping_add_stiff η K hs,
      smul_zero, add_zero]
  rw [hstiff]

/-- Transfer function `G * ((s^2 / c^2) • M + s • C + K)⁻¹ * F(s)` of an interior acoustic
cavity with wave speed `c`. -/
noncomputable def acousticCavityTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M C K : Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    Matrix p m ℂ :=
  vibroTransfer (fun _ ↦ (c ^ 2)⁻¹ • M) (fun _ ↦ C) (fun _ ↦ K) F G s

/-- Definitional expansion of `acousticCavityTransfer`. -/
theorem acousticCavityTransfer_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M C K : Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    acousticCavityTransfer c M C K F G s =
      vibroTransfer (fun _ ↦ (c ^ 2)⁻¹ • M) (fun _ ↦ C) (fun _ ↦ K) F G s := by
  rfl

/-- Transfer function `G * ((s^2 / c^2) • M + C_ext(s) + K)⁻¹ * F(s)` of an unbounded exterior
acoustic model with frequency-dependent damping `C_ext`. -/
noncomputable def acousticExteriorTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M : Matrix n n ℂ) (C_ext : ℂ → Matrix n n ℂ) (K : Matrix n n ℂ)
    (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) : Matrix p m ℂ :=
  Matrix.structuredTransfer (fun _ ↦ G) (fun s ↦ (s ^ 2 / c ^ 2) • M + C_ext s + K) F s

/-- Definitional expansion of `acousticExteriorTransfer`. -/
theorem acousticExteriorTransfer_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M : Matrix n n ℂ) (C_ext : ℂ → Matrix n n ℂ) (K : Matrix n n ℂ)
    (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    acousticExteriorTransfer c M C_ext K F G s =
      Matrix.structuredTransfer (fun _ ↦ G) (fun s ↦ (s ^ 2 / c ^ 2) • M + C_ext s + K) F s := by
  rfl

/-- When a perfectly matched layer or exterior condition is tuned to a fixed frequency so that
`C_ext s = s • C₀ + K_pml`, `acousticExteriorTransfer` equals
`acousticCavityTransfer` with shifted stiffness `K + K_pml`. -/
theorem acousticExteriorTransfer_tuned_eq_acousticCavityTransfer {n m p : Type*}
    [Fintype n] [DecidableEq n] (c : ℂ) (M : Matrix n n ℂ) (C_ext : ℂ → Matrix n n ℂ)
    (K C₀ K_pml : Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ)
    (hC : ∀ s, C_ext s = s • C₀ + K_pml) :
    acousticExteriorTransfer c M C_ext K F G = acousticCavityTransfer c M C₀ (K + K_pml) F G := by
  funext s
  rw [acousticExteriorTransfer_def, acousticCavityTransfer_def, vibroTransfer_def]
  have hstiff : (fun w ↦ (w ^ 2 / c ^ 2) • M + C_ext w + K) =
      vibroDynStiff (fun _ ↦ (c ^ 2)⁻¹ • M) (fun _ ↦ C₀) (fun _ ↦ K + K_pml) := by
    funext w
    rw [vibroDynStiff_def, hC w, div_eq_mul_inv, smul_smul]
    abel
  rw [hstiff]

end Models

/-! ### 3. Model Problem Hierarchy: Cases A, B, and C -/

section Hierarchy

/-- Dynamic stiffness matrix of a Case A structural or proportionally damped interior
vibro-acoustic system. -/
def caseADynStiff {n : Type*} (d₁ d₂ : ℂ) (M K : Matrix n n ℂ) (s : ℂ) : Matrix n n ℂ :=
  vibroDynStiff (fun _ ↦ M) (fun _ ↦ rayleighDamping d₁ d₂ M K) (fun _ ↦ K) s

/-- Definitional expansion of `caseADynStiff`. -/
theorem caseADynStiff_def {n : Type*} (d₁ d₂ : ℂ) (M K : Matrix n n ℂ) (s : ℂ) :
    caseADynStiff d₁ d₂ M K s =
      vibroDynStiff (fun _ ↦ M) (fun _ ↦ rayleighDamping d₁ d₂ M K) (fun _ ↦ K) s := by
  rfl

/-- Transfer function of a Case A structural or interior vibro-acoustic system with proportional
damping `(d₁, d₂)` and constant input/output matrices. -/
noncomputable def caseATransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    (d₁ d₂ : ℂ) (M K : Matrix n n ℂ) (F : Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    Matrix p m ℂ :=
  sotfTransfer M (rayleighDamping d₁ d₂ M K) K F G s

/-- Definitional expansion of `caseATransfer`. -/
theorem caseATransfer_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (d₁ d₂ : ℂ) (M K : Matrix n n ℂ) (F : Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    caseATransfer d₁ d₂ M K F G s = sotfTransfer M (rayleighDamping d₁ d₂ M K) K F G s := by
  rfl

/-- Dynamic stiffness matrix of a Case B acoustic or vibro-acoustic system with wave speed `c`. -/
noncomputable def caseBDynStiff {n : Type*} (c : ℂ) (M C K : Matrix n n ℂ) (s : ℂ) :
    Matrix n n ℂ :=
  vibroDynStiff (fun _ ↦ (c ^ 2)⁻¹ • M) (fun _ ↦ C) (fun _ ↦ K) s

/-- Definitional expansion of `caseBDynStiff`. -/
theorem caseBDynStiff_def {n : Type*} (c : ℂ) (M C K : Matrix n n ℂ) (s : ℂ) :
    caseBDynStiff c M C K s =
      vibroDynStiff (fun _ ↦ (c ^ 2)⁻¹ • M) (fun _ ↦ C) (fun _ ↦ K) s := by
  rfl

/-- Transfer function of a Case B interior acoustic/vibro-acoustic system with frequency-dependent
input `F`. -/
noncomputable def caseBTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M C K : Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    Matrix p m ℂ :=
  acousticCavityTransfer c M C K F G s

/-- Definitional expansion of `caseBTransfer`. -/
theorem caseBTransfer_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M C K : Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    caseBTransfer c M C K F G s = acousticCavityTransfer c M C K F G s := by
  rfl

/-- Dynamic stiffness matrix `s^2 • M + s • C + K + ∑ i, φ i s • C_visc i` of a Case C
vibro-acoustic system with affine frequency-dependent material terms. -/
def caseCDynStiff {n ι : Type*} [Fintype ι] (M C K : Matrix n n ℂ)
    (φ : ι → ℂ → ℂ) (C_visc : ι → Matrix n n ℂ) (s : ℂ) : Matrix n n ℂ :=
  (s ^ 2) • M + s • C + K + ∑ i : ι, φ i s • C_visc i

/-- Definitional expansion of `caseCDynStiff`. -/
theorem caseCDynStiff_def {n ι : Type*} [Fintype ι] (M C K : Matrix n n ℂ)
    (φ : ι → ℂ → ℂ) (C_visc : ι → Matrix n n ℂ) (s : ℂ) :
    caseCDynStiff M C K φ C_visc s =
      (s ^ 2) • M + s • C + K + ∑ i : ι, φ i s • C_visc i := by
  rfl

/-- Transfer function of a Case C vibro-acoustic system with affine frequency-dependent material
properties and frequency-dependent forcing `F`. -/
noncomputable def caseCTransfer {n m p ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (M C K : Matrix n n ℂ) (φ : ι → ℂ → ℂ) (C_visc : ι → Matrix n n ℂ)
    (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) : Matrix p m ℂ :=
  Matrix.structuredTransfer (fun _ ↦ G) (caseCDynStiff M C K φ C_visc) F s

/-- Definitional expansion of `caseCTransfer`. -/
theorem caseCTransfer_def {n m p ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (M C K : Matrix n n ℂ) (φ : ι → ℂ → ℂ) (C_visc : ι → Matrix n n ℂ)
    (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) (s : ℂ) :
    caseCTransfer M C K φ C_visc F G s =
      Matrix.structuredTransfer (fun _ ↦ G) (caseCDynStiff M C K φ C_visc) F s := by
  rfl

/-- Embedding of Case A into Case B with wave speed `c = 1`, Rayleigh damping
`rayleighDamping d₁ d₂ M K`, and constant input matrix `fun _ ↦ F`. -/
theorem caseATransfer_eq_caseBTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    (d₁ d₂ : ℂ) (M K : Matrix n n ℂ) (F : Matrix n m ℂ) (G : Matrix p n ℂ) :
    caseATransfer d₁ d₂ M K F G =
      caseBTransfer 1 M (rayleighDamping d₁ d₂ M K) K (fun _ ↦ F) G := by
  funext s
  rw [caseATransfer_def, sotfTransfer_def, caseBTransfer_def, acousticCavityTransfer_def]
  simp only [one_pow, inv_one, one_smul]

/-- Embedding of Case B into Case C with scaled mass `(c ^ 2)⁻¹ • M` and empty affine material
index `Empty`. -/
theorem caseBTransfer_eq_caseCTransfer {n m p : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (M C K : Matrix n n ℂ) (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) :
    caseBTransfer c M C K F G =
      caseCTransfer ((c ^ 2)⁻¹ • M) C K (Empty.elim : Empty → ℂ → ℂ) Empty.elim F G := by
  funext s
  rw [caseBTransfer_def, acousticCavityTransfer_def, vibroTransfer_def, caseCTransfer_def]
  have hstiff : vibroDynStiff (fun _ ↦ (c ^ 2)⁻¹ • M) (fun _ ↦ C) (fun _ ↦ K) =
      caseCDynStiff ((c ^ 2)⁻¹ • M) C K (Empty.elim : Empty → ℂ → ℂ) Empty.elim := by
    funext w
    rw [vibroDynStiff_def, caseCDynStiff_def, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [hstiff]

/-- Embedding of Case C into the general frequency-domain transfer function `vibroTransfer`
via `K(s) = K + ∑ i, φ i s • C_visc i`. -/
theorem caseCTransfer_eq_vibroTransfer {n m p ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (M C K : Matrix n n ℂ) (φ : ι → ℂ → ℂ) (C_visc : ι → Matrix n n ℂ)
    (F : ℂ → Matrix n m ℂ) (G : Matrix p n ℂ) :
    caseCTransfer M C K φ C_visc F G =
      vibroTransfer (fun _ ↦ M) (fun _ ↦ C) (fun s ↦ K + ∑ i, φ i s • C_visc i) F G := by
  funext s
  rw [caseCTransfer_def, vibroTransfer_def]
  have hstiff : caseCDynStiff M C K φ C_visc =
      vibroDynStiff (fun _ ↦ M) (fun _ ↦ C) (fun w ↦ K + ∑ i, φ i w • C_visc i) := by
    funext w
    rw [caseCDynStiff_def, vibroDynStiff_def, add_assoc]
  rw [hstiff]

end Hierarchy

/-! ### 4. Concrete Non-Degenerate `Fin 2` Benchmark Witnesses -/

section Witnesses

private lemma isUnit_and_inv_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : A * B = 1) : IsUnit A ∧ A⁻¹ = B :=
  ⟨(isUnit_iff_isUnit_det A).mpr
    (IsUnit.of_mul_eq_one B.det (by rw [← det_mul, h, det_one])),
   Matrix.inv_eq_right_inv h⟩

/-- **Concrete `Fin 2` Case A benchmark witness**: a coupled non-symmetric fluid-structure system
(`Mᵀ ≠ M`) with Rayleigh damping `d₁ = 1`, `d₂ = 1 / 2`, proving regularity and the explicit
nonzero transfer matrix value `7 / 53` at `s = 1`. -/
theorem caseA_coupled_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => -1 | 1, 1 => 1
    let K : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 4 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2
    let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let G : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    Mᵀ ≠ M ∧
      IsRegularVibroSystem (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 (1 / 2) M K) (fun _ ↦ K) ∧
      IsUnit (caseADynStiff 1 (1 / 2) M K 1) ∧
      caseATransfer 1 (1 / 2) M K F G 1 = Matrix.of (fun _ _ ↦ (7 / 53 : ℂ)) ∧
      caseATransfer 1 (1 / 2) M K F G 1 ≠ 0 := by
  intro M K F G
  have hM_nsym : Mᵀ ≠ M := fun heq ↦ by
    have h01 := congrFun (congrFun heq 0) 1
    simp [M] at h01
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 5 | 0, 1 => -(3 / 2) | 1, 0 => 2 | 1, 1 => 10
  let B : Matrix (Fin 2) (Fin 2) ℂ := (53 : ℂ)⁻¹ • B₀
  have hmul : caseADynStiff 1 (1 / 2) M K 1 * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caseADynStiff_def, vibroDynStiff_def, rayleighDamping_def, M, K, B, B₀,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  obtain ⟨hunit, hinv⟩ := isUnit_and_inv_of_mul_eq_one hmul
  have hreg : IsRegularVibroSystem (fun _ ↦ M) (fun _ ↦ rayleighDamping 1 (1 / 2) M K)
      (fun _ ↦ K) :=
    ⟨1, by simpa only [caseADynStiff_def] using hunit⟩
  have hval : caseATransfer 1 (1 / 2) M K F G 1 = Matrix.of fun _ _ ↦ (7 / 53 : ℂ) := by
    rw [caseATransfer_def, sotfTransfer_def, vibroTransfer_eq_mul_inv_mul,
      ← caseADynStiff_def, hinv]
    ext i j
    fin_cases i; fin_cases j
    simp [G, B, B₀, F, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hne : caseATransfer 1 (1 / 2) M K F G 1 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    rw [hval] at h00
    norm_num at h00
  exact ⟨hM_nsym, hreg, hunit, hval, hne⟩

/-- **Concrete `Fin 2` Case B benchmark witness**: a coupled acoustic cavity with wave speed
`c = 343` and frequency-dependent forcing `F(s) = s • F₀`, proving regularity, nontrivial
frequency dependence `F 0 ≠ F 343`, and the explicit nonzero transfer matrix value `343 / 348`
at `s = 343`. -/
theorem caseB_cavity_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2
    let C : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 2
    let K : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 3 | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 3
    let F₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ match i with | 0 => 1 | 1 => 2
    let F : ℂ → Matrix (Fin 2) (Fin 1) ℂ := fun s ↦ s • F₀
    let G : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 0
    F 0 ≠ F 343 ∧
      IsRegularVibroSystem (fun _ ↦ ((343 : ℂ) ^ 2)⁻¹ • M) (fun _ ↦ C) (fun _ ↦ K) ∧
      IsUnit (caseBDynStiff 343 M C K 343) ∧
      caseBTransfer 343 M C K F G 343 = Matrix.of (fun _ _ ↦ (343 / 348 : ℂ)) ∧
      caseBTransfer 343 M C K F G 343 ≠ 0 := by
  intro M C K F₀ F G
  have hF_freq : F 0 ≠ F 343 := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    simp [F, F₀] at h00
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 348⁻¹ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 691⁻¹
  have hmul : caseBDynStiff 343 M C K 343 * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caseBDynStiff_def, vibroDynStiff_def, M, C, K, B,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  obtain ⟨hunit, hinv⟩ := isUnit_and_inv_of_mul_eq_one hmul
  have hreg : IsRegularVibroSystem (fun _ ↦ ((343 : ℂ) ^ 2)⁻¹ • M) (fun _ ↦ C) (fun _ ↦ K) :=
    ⟨343, by simpa only [caseBDynStiff_def] using hunit⟩
  have hval : caseBTransfer 343 M C K F G 343 = Matrix.of fun _ _ ↦ (343 / 348 : ℂ) := by
    rw [caseBTransfer_def, acousticCavityTransfer_def, vibroTransfer_eq_mul_inv_mul,
      ← caseBDynStiff_def, hinv]
    ext i j
    fin_cases i; fin_cases j
    simp [G, B, F, F₀, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hne : caseBTransfer 343 M C K F G 343 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    rw [hval] at h00
    norm_num at h00
  exact ⟨hF_freq, hreg, hunit, hval, hne⟩

/-- **Concrete `Fin 2` Case C benchmark witness**: a non-symmetric vibro-acoustic system with
frequency-dependent material coefficient `φ(s) = (s + 1)⁻¹`, proving regularity of the embedded
`vibroDynStiff` system, invertibility of `caseCDynStiff` at `s = 1`, and the explicit nonzero
transfer matrix value `16 / 47` at `s = 1`. -/
theorem caseC_visco_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 2
    let C : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 1
    let K : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 3
    let φ : Fin 1 → ℂ → ℂ := fun _ s ↦ (s + 1)⁻¹
    let C_visc : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 2
    let F : ℂ → Matrix (Fin 2) (Fin 1) ℂ :=
      fun s ↦ Matrix.of fun i _ ↦ match i with | 0 => 1 | 1 => s
    let G : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    IsRegularVibroSystem (fun _ ↦ M) (fun _ ↦ C) (fun s ↦ K + ∑ i, φ i s • C_visc i) ∧
      IsUnit (caseCDynStiff M C K φ C_visc 1) ∧
      caseCTransfer M C K φ C_visc F G 1 = Matrix.of (fun _ _ ↦ (16 / 47 : ℂ)) ∧
      caseCTransfer M C K φ C_visc F G 1 ≠ 0 := by
  intro M C K φ C_visc F G
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 7 | 0, 1 => -(1 / 2) | 1, 0 => 1 / 2 | 1, 1 => 5
  let B : Matrix (Fin 2) (Fin 2) ℂ := (4 / 141 : ℂ) • B₀
  have hmul : caseCDynStiff M C K φ C_visc 1 * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caseCDynStiff_def, M, C, K, φ, C_visc, B, B₀, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  obtain ⟨hunit, hinv⟩ := isUnit_and_inv_of_mul_eq_one hmul
  have hreg : IsRegularVibroSystem (fun _ ↦ M) (fun _ ↦ C)
      (fun s ↦ K + ∑ i, φ i s • C_visc i) := by
    refine ⟨1, ?_⟩
    simpa only [vibroDynStiff_def, caseCDynStiff_def, add_assoc] using hunit
  have hval : caseCTransfer M C K φ C_visc F G 1 = Matrix.of fun _ _ ↦ (16 / 47 : ℂ) := by
    rw [caseCTransfer_def, structuredTransfer_def, hinv]
    ext i j
    fin_cases i; fin_cases j
    simp [G, B, B₀, F, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hne : caseCTransfer M C K φ C_visc F G 1 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    rw [hval] at h00
    norm_num at h00
  exact ⟨hreg, hunit, hval, hne⟩

end Witnesses

end Papers.arxiv_2201_06518
