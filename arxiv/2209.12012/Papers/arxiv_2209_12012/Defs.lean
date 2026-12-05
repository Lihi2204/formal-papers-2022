module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic Sz.-Nagy Dilation",
arXiv:2209.12012 (v1), https://arxiv.org/abs/2209.12012. Original paper copyright (c) 2022
K. Mahesh Krishna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Normed.PadicHilbertAdjoint

/-!
# p-adic Hilbert Spaces, Canonical Model Spaces, and Magic Contractions

This module formalizes the paper-specific model recalls, magic defect pairs, and p-adic magic
contractions for K. Mahesh Krishna, *p-adic Magic Contractions, p-adic von Neumann Inequality and
p-adic Sz.-Nagy Dilation* (`arXiv:2209.12012v1`).

General non-Archimedean inner product spaces, direct sums (`X × Y`, `ι → X`, `C₀(I, X)`),
adjointable operators, isometries, unitaries, self-adjoint operators, and projections are imported
from `PaperLib.Analysis.NormedSpace.PadicHilbert`,
`PaperLib.Analysis.Normed.PadicHilbertDirectSum`, and
`PaperLib.Analysis.Normed.PadicHilbertAdjoint`.

## Main declarations

- **Canonical paper examples and bilateral model space**:
  - `Papers.arxiv_2209_12012.example_2_2_padicHilbertSpace`,
    `Papers.arxiv_2209_12012.inner_fin_fun_eq`,
    `Papers.arxiv_2209_12012.norm_fin_fun_eq`: Example 2.2 (`K^d` with sup norm and dot product).
  - `Papers.arxiv_2209_12012.example_2_3_padicHilbertSpace`,
    `Papers.arxiv_2209_12012.inner_c0Nat_eq`,
    `Papers.arxiv_2209_12012.norm_c0Nat_eq_iSup`,
    `Papers.arxiv_2209_12012.tendsto_c0Nat_atTop`: Example 2.3 (`c₀(ℕ, K)` sequence space).
  - `Papers.arxiv_2209_12012.bilateral_c0_padicHilbertSpace`,
    `Papers.arxiv_2209_12012.inner_c0Int_eq`,
    `Papers.arxiv_2209_12012.norm_c0Int_eq_iSup`: bilateral `c₀`-sum `⊕_{n=-∞}^∞ X`
    represented as `C₀(ℤ, X)`.
- **Magic defect pairs and p-adic magic contractions (Definition 2.4)**:
  - `Papers.arxiv_2209_12012.IsMagicDefectPair`,
    `Papers.arxiv_2209_12012.isMagicDefectPair_def`,
    `Papers.arxiv_2209_12012.isMagicDefectPair_iff`,
    `Papers.arxiv_2209_12012.IsMagicDefectPair.of_isPadicAdjointPair`,
    `Papers.arxiv_2209_12012.IsMagicDefectPair.isPadicAdjointable`,
    `Papers.arxiv_2209_12012.IsMagicDefectPair.defect_selfAdjoint`,
    `Papers.arxiv_2209_12012.IsMagicDefectPair.defectStar_selfAdjoint`,
    `Papers.arxiv_2209_12012.IsMagicDefectPair.defect_sq`,
    `Papers.arxiv_2209_12012.IsMagicDefectPair.defectStar_sq`,
    `Papers.arxiv_2209_12012.IsMagicDefectPair.mul_defect`,
    `Papers.arxiv_2209_12012.IsMagicDefectPair.defect_mul_adjoint`,
    `Papers.arxiv_2209_12012.IsMagicDefectPair.symm`: magic defect pair predicate and
    intertwining calculus.
  - `Papers.arxiv_2209_12012.IsMagicContraction`,
    `Papers.arxiv_2209_12012.isMagicContraction_def`,
    `Papers.arxiv_2209_12012.isMagicContraction_iff`,
    `Papers.arxiv_2209_12012.IsMagicContraction.isPadicAdjointable`,
    `Papers.arxiv_2209_12012.IsMagicContraction.adjoint`,
    `Papers.arxiv_2209_12012.IsMagicContraction.defect`,
    `Papers.arxiv_2209_12012.IsMagicContraction.defectStar`,
    `Papers.arxiv_2209_12012.IsMagicContraction.isPadicAdjointPair`,
    `Papers.arxiv_2209_12012.IsMagicContraction.isMagicDefectPair`,
    `Papers.arxiv_2209_12012.IsMagicContraction.defect_selfAdjoint`,
    `Papers.arxiv_2209_12012.IsMagicContraction.defectStar_selfAdjoint`,
    `Papers.arxiv_2209_12012.IsMagicContraction.defect_sq`,
    `Papers.arxiv_2209_12012.IsMagicContraction.defectStar_sq`,
    `Papers.arxiv_2209_12012.IsMagicContraction.mul_defect`,
    `Papers.arxiv_2209_12012.IsMagicContraction.defect_mul_adjoint`,
    `Papers.arxiv_2209_12012.IsMagicContraction.of_isPadicUnitary`,
    `Papers.arxiv_2209_12012.IsMagicContraction.adjoint_isMagicContraction`: p-adic magic
    contractions and their defect operators.

## Source correspondence

- Definition 2.1 (, lines 120–128): `NormedSpace.IsPadicHilbertSpace` and
  `NormedSpace.PadicInnerProductSpace`.
- Example 2.2 (lines 130–143): `example_2_2_padicHilbertSpace`, `inner_fin_fun_eq`,
  `norm_fin_fun_eq`.
- Example 2.3 (lines 144–157): `example_2_3_padicHilbertSpace`, `inner_c0Nat_eq`,
  `norm_c0Nat_eq_iSup`, `tendsto_c0Nat_atTop`.
- Adjointable, unitary, projection, isometry, and self-adjoint operators (line 158):
  `ContinuousLinearMap.IsPadicAdjointPair`, `ContinuousLinearMap.IsPadicAdjointable`,
  `ContinuousLinearMap.IsPadicUnitary`, `ContinuousLinearMap.IsPadicProjection`,
  `ContinuousLinearMap.IsPadicIsometry`, `ContinuousLinearMap.IsPadicSelfAdjoint`.
- Definition 2.4 (, lines 159–165): `IsMagicDefectPair`, `IsMagicContraction`.
- Bilateral `c₀`-direct sum `⊕_{n=-∞}^∞ X` (lines 253–264): `bilateral_c0_padicHilbertSpace`,
  `inner_c0Int_eq`, `norm_c0Int_eq_iSup`.
-/

public section

namespace Papers.arxiv_2209_12012

open Filter Topology NormedSpace ContinuousLinearMap
open scoped ZeroAtInfty

/-! ### Canonical paper model spaces (Examples 2.2, 2.3, and bilateral `c₀`-sum) -/

section ModelSpaces

/-- **Example 2.2** (`arXiv:2209.12012v1`, lines 130–143): for any `d : ℕ` and complete
ultrametric normed field `K`, the coordinate space `Fin d → K` with the supremum norm is a
p-adic Hilbert space. -/
theorem example_2_2_padicHilbertSpace (K : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (d : ℕ) :
    IsPadicHilbertSpace K (Fin d → K) :=
  isPadicHilbertSpace_pi K (Fin d)

/-- Explicit inner product formula on `Fin d → K`: `padicInner K x y = ∑ j : Fin d, x j * y j`. -/
theorem inner_fin_fun_eq {K : Type*} [NormedField K] [IsUltrametricDist K] {d : ℕ}
    (x y : Fin d → K) :
    padicInner K x y = ∑ j : Fin d, x j * y j :=
  rfl

/-- Explicit sup-norm formula on `Fin d → K`: `‖x‖ = max_{j} ‖x j‖`. -/
theorem norm_fin_fun_eq {K : Type*} [SeminormedAddCommGroup K] {d : ℕ} (x : Fin d → K) :
    ‖x‖ = ↑(Finset.univ.sup fun j : Fin d ↦ ‖x j‖₊) :=
  Pi.norm_def x

/-- **Example 2.3** (`arXiv:2209.12012v1`, lines 144–157): for any complete ultrametric normed
field `K`, the sequence space `C₀(ℕ, K)` with the supremum norm is a p-adic Hilbert space. -/
theorem example_2_3_padicHilbertSpace (K : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] :
    IsPadicHilbertSpace K C₀(ℕ, K) :=
  isPadicHilbertSpace_c0 K ℕ

/-- Explicit inner product formula on `C₀(ℕ, K)`: `padicInner K x y = ∑' n : ℕ, x n * y n`. -/
theorem inner_c0Nat_eq {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (x y : C₀(ℕ, K)) :
    padicInner K x y = ∑' n : ℕ, x n * y n :=
  rfl

/-- Explicit sup-norm formula on `C₀(ℕ, K)`: `‖x‖ = ⨆ n : ℕ, ‖x n‖`. -/
theorem norm_c0Nat_eq_iSup {K : Type*} [SeminormedAddCommGroup K] (x : C₀(ℕ, K)) :
    ‖x‖ = ⨆ n : ℕ, ‖x n‖ :=
  ZeroAtInftyContinuousMap.norm_eq_iSup_norm x

/-- Every element `x ∈ C₀(ℕ, K)` satisfies `lim_{n → ∞} ‖x n‖ = 0`. -/
theorem tendsto_c0Nat_atTop {K : Type*} [SeminormedAddCommGroup K] (x : C₀(ℕ, K)) :
    Tendsto (fun n : ℕ ↦ ‖x n‖) atTop (𝓝 0) := by
  simpa only [Nat.cofinite_eq_atTop, norm_zero] using x.tendsto_cofinite.norm

/-- **Bilateral `c₀`-direct sum `⊕_{n=-∞}^∞ X`** (`arXiv:2209.12012v1`, lines 253–264): for a
complete non-Archimedean inner product space `X` over a complete ultrametric normed field `K`,
`C₀(ℤ, X)` with the supremum norm is a p-adic Hilbert space. -/
theorem bilateral_c0_padicHilbertSpace (K X : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [CompleteSpace X] [PadicInnerProductSpace K X] :
    IsPadicHilbertSpace K C₀(ℤ, X) :=
  isPadicHilbertSpace_c0_of_space K X ℤ

/-- Explicit inner product formula on the bilateral `c₀`-space `C₀(ℤ, X)`. -/
theorem inner_c0Int_eq {K X : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]
    (x y : C₀(ℤ, X)) :
    padicInner K x y = ∑' n : ℤ, padicInner K (x n) (y n) :=
  rfl

/-- Explicit sup-norm formula on the bilateral space `C₀(ℤ, X)`: `‖x‖ = ⨆ n : ℤ, ‖x n‖`. -/
theorem norm_c0Int_eq_iSup {X : Type*} [SeminormedAddCommGroup X] (x : C₀(ℤ, X)) :
    ‖x‖ = ⨆ n : ℤ, ‖x n‖ :=
  ZeroAtInftyContinuousMap.norm_eq_iSup_norm x

end ModelSpaces

/-! ### Definition 2.4: Magic defect pairs and p-adic magic contractions -/

section MagicContractions

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]

/-- **Definition 2.4**: operators `M_T, M_Tstar : X →L[K] X` form a *magic defect
pair* for `T : X →L[K] X` if `T` is p-adic adjointable, `M_T` and `M_Tstar` are p-adic
self-adjoint, `M_T ^ 2 = 1 - T* * T`, `M_Tstar ^ 2 = 1 - T * T*`, and
`T * M_T = M_Tstar * T`. -/
def IsMagicDefectPair (T M_T M_Tstar : X →L[K] X) : Prop :=
  ∃ hT : IsPadicAdjointable T,
    IsPadicSelfAdjoint M_T ∧ IsPadicSelfAdjoint M_Tstar ∧
    M_T ^ 2 = 1 - hT.adjoint * T ∧
    M_Tstar ^ 2 = 1 - T * hT.adjoint ∧
    T * M_T = M_Tstar * T

/-- Definitional unfolding equality for `IsMagicDefectPair`. -/
theorem isMagicDefectPair_def (T M_T M_Tstar : X →L[K] X) :
    IsMagicDefectPair T M_T M_Tstar =
      ∃ hT : IsPadicAdjointable T,
        IsPadicSelfAdjoint M_T ∧ IsPadicSelfAdjoint M_Tstar ∧
        M_T ^ 2 = 1 - hT.adjoint * T ∧
        M_Tstar ^ 2 = 1 - T * hT.adjoint ∧
        T * M_T = M_Tstar * T := by
  unfold IsMagicDefectPair
  rfl

@[simp, grind =]
theorem isMagicDefectPair_iff {T M_T M_Tstar : X →L[K] X} :
    IsMagicDefectPair T M_T M_Tstar ↔
      ∃ Tstar : X →L[K] X,
        IsPadicAdjointPair T Tstar ∧
        IsPadicAdjointPair M_T M_T ∧
        IsPadicAdjointPair M_Tstar M_Tstar ∧
        M_T ^ 2 = 1 - Tstar * T ∧
        M_Tstar ^ 2 = 1 - T * Tstar ∧
        T * M_T = M_Tstar * T := by
  constructor
  · rintro ⟨hT, hM, hMs, hsq, hssq, hmul⟩
    exact ⟨hT.adjoint, hT.isPadicAdjointPair, isPadicSelfAdjoint_iff.mp hM,
      isPadicSelfAdjoint_iff.mp hMs, hsq, hssq, hmul⟩
  · rintro ⟨Tstar, hT, hM, hMs, hsq, hssq, hmul⟩
    have hTadj : IsPadicAdjointable T := isPadicAdjointable_iff.mpr ⟨Tstar, hT⟩
    refine ⟨hTadj, isPadicSelfAdjoint_iff.mpr hM, isPadicSelfAdjoint_iff.mpr hMs, ?_, ?_, hmul⟩
    · rwa [hT.adjoint_eq hTadj]
    · rwa [hT.adjoint_eq hTadj]

/-- Construct a magic defect pair from an explicit adjoint `Tstar` of `T`. -/
theorem IsMagicDefectPair.of_isPadicAdjointPair {T Tstar M_T M_Tstar : X →L[K] X}
    (hT : IsPadicAdjointPair T Tstar)
    (hM : IsPadicSelfAdjoint M_T) (hMstar : IsPadicSelfAdjoint M_Tstar)
    (hsq : M_T ^ 2 = 1 - Tstar * T) (hstarsq : M_Tstar ^ 2 = 1 - T * Tstar)
    (hmul : T * M_T = M_Tstar * T) :
    IsMagicDefectPair T M_T M_Tstar :=
  isMagicDefectPair_iff.mpr ⟨Tstar, hT, isPadicSelfAdjoint_iff.mp hM,
    isPadicSelfAdjoint_iff.mp hMstar, hsq, hstarsq, hmul⟩

/-- Any operator admitting a magic defect pair is p-adic adjointable. -/
theorem IsMagicDefectPair.isPadicAdjointable {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) : IsPadicAdjointable T :=
  h.choose

/-- `M_T` in a magic defect pair is p-adic self-adjoint. -/
theorem IsMagicDefectPair.defect_selfAdjoint {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) : IsPadicSelfAdjoint M_T :=
  h.choose_spec.1

/-- `M_Tstar` in a magic defect pair is p-adic self-adjoint. -/
theorem IsMagicDefectPair.defectStar_selfAdjoint {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) : IsPadicSelfAdjoint M_Tstar :=
  h.choose_spec.2.1

/-- First defect-square identity `M_T ^ 2 = 1 - T* * T`. -/
theorem IsMagicDefectPair.defect_sq {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    M_T ^ 2 = 1 - h.isPadicAdjointable.adjoint * T :=
  h.choose_spec.2.2.1

/-- Second defect-square identity `M_Tstar ^ 2 = 1 - T * T*`. -/
theorem IsMagicDefectPair.defectStar_sq {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    M_Tstar ^ 2 = 1 - T * h.isPadicAdjointable.adjoint :=
  h.choose_spec.2.2.2.1

/-- Intertwining identity `T * M_T = M_Tstar * T`. -/
theorem IsMagicDefectPair.mul_defect {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    T * M_T = M_Tstar * T :=
  h.choose_spec.2.2.2.2

/-- Adjoint intertwining identity `M_T * T* = T* * M_Tstar`, obtained by taking p-adic adjoints of
`T * M_T = M_Tstar * T`. -/
theorem IsMagicDefectPair.defect_mul_adjoint {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    M_T * h.isPadicAdjointable.adjoint = h.isPadicAdjointable.adjoint * M_Tstar := by
  have h1 : IsPadicAdjointPair (T * M_T) (M_T * h.isPadicAdjointable.adjoint) :=
    h.isPadicAdjointable.isPadicAdjointPair.mul (isPadicSelfAdjoint_iff.mp h.defect_selfAdjoint)
  have h2 : IsPadicAdjointPair (M_Tstar * T) (h.isPadicAdjointable.adjoint * M_Tstar) :=
    (isPadicSelfAdjoint_iff.mp h.defectStar_selfAdjoint).mul
      h.isPadicAdjointable.isPadicAdjointPair
  rw [h.mul_defect] at h1
  exact h1.unique h2

/-- Swapping `M_T` and `M_Tstar` yields a magic defect pair for `T*`. -/
theorem IsMagicDefectPair.symm {T M_T M_Tstar : X →L[K] X}
    (h : IsMagicDefectPair T M_T M_Tstar) :
    IsMagicDefectPair h.isPadicAdjointable.adjoint M_Tstar M_T :=
  ⟨h.isPadicAdjointable.adjoint_isPadicAdjointable,
    h.defectStar_selfAdjoint, h.defect_selfAdjoint,
    by simp [h.defectStar_sq], by simp [h.defect_sq], h.defect_mul_adjoint.symm⟩

/-- **Definition 2.4**: a bounded linear operator `T : X →L[K] X` is a *p-adic magic
contraction* if it admits self-adjoint defect operators `M_T` and `M_Tstar` forming a magic defect
pair for `T`. -/
def IsMagicContraction (T : X →L[K] X) : Prop :=
  ∃ M_T M_Tstar : X →L[K] X, IsMagicDefectPair T M_T M_Tstar

/-- Definitional unfolding equality for `IsMagicContraction`. -/
theorem isMagicContraction_def (T : X →L[K] X) :
    IsMagicContraction T = ∃ M_T M_Tstar : X →L[K] X, IsMagicDefectPair T M_T M_Tstar := by
  unfold IsMagicContraction
  rfl

@[simp, grind =]
theorem isMagicContraction_iff {T : X →L[K] X} :
    IsMagicContraction T ↔ ∃ M_T M_Tstar : X →L[K] X, IsMagicDefectPair T M_T M_Tstar :=
  Iff.rfl

/-- Every magic contraction is p-adic adjointable. -/
theorem IsMagicContraction.isPadicAdjointable {T : X →L[K] X} (hT : IsMagicContraction T) :
    IsPadicAdjointable T :=
  (isMagicContraction_iff.mp hT).choose_spec.choose_spec.isPadicAdjointable

/-- The unique p-adic adjoint `T*` of a magic contraction `T`. -/
noncomputable def IsMagicContraction.adjoint {T : X →L[K] X} (hT : IsMagicContraction T) :
    X →L[K] X :=
  hT.isPadicAdjointable.adjoint

/-- Chosen self-adjoint defect operator `M_T` for a magic contraction `T`. -/
noncomputable def IsMagicContraction.defect {T : X →L[K] X} (hT : IsMagicContraction T) :
    X →L[K] X :=
  (isMagicContraction_iff.mp hT).choose

/-- Chosen self-adjoint defect operator `M_{T*}` for a magic contraction `T`. -/
noncomputable def IsMagicContraction.defectStar {T : X →L[K] X} (hT : IsMagicContraction T) :
    X →L[K] X :=
  (isMagicContraction_iff.mp hT).choose_spec.choose

/-- `T` and `hT.adjoint` form a p-adic adjoint pair. -/
theorem IsMagicContraction.isPadicAdjointPair {T : X →L[K] X} (hT : IsMagicContraction T) :
    IsPadicAdjointPair T hT.adjoint :=
  hT.isPadicAdjointable.isPadicAdjointPair

/-- The chosen defect operators `(hT.defect, hT.defectStar)` form a magic defect pair for `T`. -/
theorem IsMagicContraction.isMagicDefectPair {T : X →L[K] X} (hT : IsMagicContraction T) :
    IsMagicDefectPair T hT.defect hT.defectStar :=
  (isMagicContraction_iff.mp hT).choose_spec.choose_spec

/-- `hT.defect` is p-adic self-adjoint. -/
theorem IsMagicContraction.defect_selfAdjoint {T : X →L[K] X} (hT : IsMagicContraction T) :
    IsPadicSelfAdjoint hT.defect :=
  hT.isMagicDefectPair.defect_selfAdjoint

/-- `hT.defectStar` is p-adic self-adjoint. -/
theorem IsMagicContraction.defectStar_selfAdjoint {T : X →L[K] X} (hT : IsMagicContraction T) :
    IsPadicSelfAdjoint hT.defectStar :=
  hT.isMagicDefectPair.defectStar_selfAdjoint

/-- Defect-square identity `hT.defect ^ 2 = 1 - hT.adjoint * T`. -/
theorem IsMagicContraction.defect_sq {T : X →L[K] X} (hT : IsMagicContraction T) :
    hT.defect ^ 2 = 1 - hT.adjoint * T :=
  hT.isMagicDefectPair.defect_sq

/-- Defect-square identity `hT.defectStar ^ 2 = 1 - T * hT.adjoint`. -/
theorem IsMagicContraction.defectStar_sq {T : X →L[K] X} (hT : IsMagicContraction T) :
    hT.defectStar ^ 2 = 1 - T * hT.adjoint :=
  hT.isMagicDefectPair.defectStar_sq

/-- Intertwining identity `T * hT.defect = hT.defectStar * T`. -/
theorem IsMagicContraction.mul_defect {T : X →L[K] X} (hT : IsMagicContraction T) :
    T * hT.defect = hT.defectStar * T :=
  hT.isMagicDefectPair.mul_defect

/-- Adjoint intertwining identity `hT.defect * hT.adjoint = hT.adjoint * hT.defectStar`. -/
theorem IsMagicContraction.defect_mul_adjoint {T : X →L[K] X} (hT : IsMagicContraction T) :
    hT.defect * hT.adjoint = hT.adjoint * hT.defectStar :=
  hT.isMagicDefectPair.defect_mul_adjoint

/-- Every p-adic unitary operator is a magic contraction (with zero defect operators). -/
theorem IsMagicContraction.of_isPadicUnitary {U : X →L[K] X} (hU : IsPadicUnitary U) :
    IsMagicContraction U :=
  isMagicContraction_iff.mpr
    ⟨0, 0, hU.isPadicAdjointable, isPadicSelfAdjoint_zero, isPadicSelfAdjoint_zero,
      by simp [hU.adjoint_mul], by simp [hU.mul_adjoint], by simp⟩

/-- The p-adic adjoint of a magic contraction is again a magic contraction. -/
theorem IsMagicContraction.adjoint_isMagicContraction {T : X →L[K] X}
    (hT : IsMagicContraction T) :
    IsMagicContraction hT.adjoint :=
  isMagicContraction_iff.mpr ⟨hT.defectStar, hT.defect, hT.isMagicDefectPair.symm⟩

end MagicContractions

end Papers.arxiv_2209_12012
