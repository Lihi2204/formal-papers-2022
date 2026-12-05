module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.Controllability.Hautus
public import Papers.arxiv_2205_04080.LinearQuantumSystem

/-!
# Hurwitz Stability, Controllability, Observability, QND/QMFS/BAE, and Structural Duality

Formalizes Section 3 and Proposition 6.1 of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum
systems: a tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms.

## Main declarations
- `BosonicSLH.toQuadratureSLH`, `QuadratureSLH.IsHurwitzStable`, `QuadratureSLH.IsControllable`,
  `QuadratureSLH.IsObservable`, `decoherenceFreeSubmodule`, `uncontrollableUnobservableSubmodule`.
- `IsContinuousQND`, `IsQMFSFamily`, `IsQuadratureQND`, `IsQuadratureQMFS`, `quadLinearObs`,
  `openQuadCommKernel`, `IsOpenQuadratureQND`, `IsOpenQuadratureQMFS`, `openQuadCommKernel_eq`,
  `isOpenQuadratureQMFS_iff`, `exists_hom_quadComm_ne_openQuadCommKernel`, `quadTransferMatrix`,
  `IsBAEMeasurement`, `mem_unobservableSubmodule_iff_symplectic_orth`,
  `QuadratureSLH.isControllable_iff_isObservable`,
  `QuadratureSLH.isControllable_and_isObservable_of_isHurwitzStable`,
  `BosonicSLH.IsPassive.isHurwitzStable_iff_isControllable_and_isObservable`.

## Source correspondence
- Section 3 (`eq:real_sys_mean`, Definitions 3.1–3.5, `tf_uy`, lines 1143–1230):
  `BosonicSLH.toQuadratureSLH`, `meanOutput`, `hasDerivAt_exp_realSysA_mulVec`,
  `QuadratureSLH.IsHurwitzStable`, `QuadratureSLH.IsControllable`, `QuadratureSLH.IsObservable`,
  `decoherenceFreeSubmodule`, `uncontrollableUnobservableSubmodule`, `IsContinuousQND`,
  `IsQMFSFamily`, `IsQuadratureQND`, `IsQuadratureQMFS`, `quadLinearObs`, `openQuadCommKernel`,
  `IsOpenQuadratureQND`, `IsOpenQuadratureQMFS`, `openQuadCommKernel_eq`,
  `isOpenQuadratureQMFS_iff`, `exists_hom_quadComm_ne_openQuadCommKernel`, `quadTransferMatrix`,
  `IsBAEMeasurement`.
- Section 6, Proposition 6.1 (`\label{prop:3nov}`, lines 1999–2019):
  `mem_unobservableSubmodule_iff_symplectic_orth`, `QuadratureSLH.isControllable_iff_isObservable`,
  `QuadratureSLH.isControllable_and_isObservable_of_isHurwitzStable`,
  `BosonicSLH.IsPassive.isHurwitzStable_iff_isControllable_and_isObservable`,
  `aeval_neg_charpoly_realJSymp_mul_H_iff`, `re_eq_zero_of_unobservable_eigenpair_of_posSemidef`,
  `re_eq_zero_of_passive_unobservable_eigenpair`,
  `exists_active_uncontrollable_unobservable_real_pole_ne_zero`.
-/

@[expose] public section
namespace Papers.arxiv_2205_04080
open Matrix Filter Topology
open scoped Matrix ComplexOrder

variable {ι κ μ ν ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private lemma passiveA_unfold (Ωminus : Matrix ι ι ℂ) (Cminus : Matrix κ ι ℂ) :
    passiveA Ωminus Cminus = -Complex.I • Ωminus - (1 / 2 : ℂ) • (Cminusᴴ * Cminus) := rfl
section UnfoldHelpers
variable (B : BosonicSLH ι κ μ)
private lemma quadH_unfold :
    quadH B = quadratureUnitary ι * omegaMat B * (quadratureUnitary ι)ᴴ := rfl
private lemma quadD_unfold : quadD B = quadratureUnitary κ * sysD B * (quadratureUnitary κ)ᴴ := rfl
private lemma quadC_unfold : quadC B = quadratureUnitary κ * sysC B * (quadratureUnitary ι)ᴴ := rfl
private lemma quadB_unfold : quadB B = quadratureUnitary ι * sysB B * (quadratureUnitary κ)ᴴ := rfl
private lemma quadA_unfold : quadA B = quadratureUnitary ι * sysA B * (quadratureUnitary ι)ᴴ := rfl
end UnfoldHelpers
private lemma map_ofReal_re_of_conjMat_eq {m n : Type*} {M : Matrix m n ℂ} (hM : conjMat M = M) :
    (M.map Complex.re).map Complex.ofReal = M := by
  ext i j; have h := congrArg Complex.im (congr_fun (congr_fun hM i) j); simp at h
  apply Complex.ext <;> simp [show (M i j).im = 0 by linarith]
private lemma map_ofReal_injective {m n : Type*} :
    Function.Injective (fun M : Matrix m n ℝ ↦ M.map Complex.ofReal) := fun _ _ h ↦ by
  ext i j; exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)
private lemma mulVec_dotProduct {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (M : Matrix m n R) (u : n → R) (w : m → R) : (M *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [← vecMul_transpose, dotProduct_mulVec]
private lemma realJSymp_mulVec_self (x : ι ⊕ ι → ℝ) : realJSymp ι *ᵥ (realJSymp ι *ᵥ x) = -x := by
  rw [mulVec_mulVec, realJSymp_mul_self, neg_mulVec, one_mulVec]
private lemma jSymp_mulVec_self (v : ι ⊕ ι → ℂ) : jSymp ι *ᵥ (jSymp ι *ᵥ v) = -v := by
  rw [mulVec_mulVec, jSymp_mul_self, neg_mulVec, one_mulVec]
private lemma jSymp_mulVec_ne_zero {v : ι ⊕ ι → ℂ} (hv : v ≠ 0) : jSymp ι *ᵥ v ≠ 0 := fun h0 ↦
  hv <| by have h := jSymp_mulVec_self v; rw [h0, mulVec_zero, eq_comm, neg_eq_zero] at h; exact h
private lemma star_dotProduct_conjTranspose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (u : m → ℂ) (v : n → ℂ) : star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma map_ofReal_sub_half_smul {n : Type*} (X Y : Matrix n n ℝ) :
    (X - (1 / 2 : ℝ) • Y).map Complex.ofReal =
      X.map Complex.ofReal - (1 / 2 : ℂ) • Y.map Complex.ofReal := by ext; simp

/-! ### Bosonic-to-Quadrature SLH Bridge and Mean Classical System Concepts -/
/-- Canonical real quadrature SLH system $(\mathbb{H}, \mathbb{C}, \mathbb{D})$ of `B`. -/
noncomputable def BosonicSLH.toQuadratureSLH (B : BosonicSLH ι κ μ) : QuadratureSLH ι κ where
  H := (quadH B).map Complex.re; C := (quadC B).map Complex.re; D := (quadD B).map Complex.re
  hH := by
    have hreal : conjMat (quadH B) = quadH B := by
      rw [quadH_unfold]; exact (isDoubledUp_iff_conjMat_quadrature _).mp (isDoubledUp_omegaMat B)
    have hHerm : (quadH B)ᴴ = quadH B := by
      simp [quadH_unfold, conjTranspose_mul, (omegaMat_isHermitian B).eq, Matrix.mul_assoc]
    have hsymm : (quadH B)ᵀ = quadH B := by rw [← conjMat_conjTranspose, hHerm, hreal]
    ext i j; simpa [transpose_apply] using congrArg Complex.re (congr_fun (congr_fun hsymm i) j)
  hD := by
    rcases (isBogoliubov_iff_isSymplecticMat_and_real (sysD B)).mp (isBogoliubov_sysD B) with
      ⟨hreal, hR, hL⟩
    rw [← quadD_unfold] at hreal hR hL; have hDmap := map_ofReal_re_of_conjMat_eq hreal
    have h1 : (1 : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ).map Complex.ofReal = 1 := by
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [isRealSymplecticMat_def]; refine ⟨map_ofReal_injective ?_, map_ofReal_injective ?_⟩ <;>
      dsimp only
    · rw [map_ofReal_mul, hDmap, map_ofReal_realSharpAdjoint, hDmap, h1, hR]
    · rw [map_ofReal_mul, map_ofReal_realSharpAdjoint, hDmap, h1, hL]
section QuadratureBridge
variable (B : BosonicSLH ι κ μ)
@[simp, grind =] theorem BosonicSLH.toQuadratureSLH_H :
    B.toQuadratureSLH.H = (quadH B).map Complex.re := rfl
@[simp, grind =] theorem BosonicSLH.toQuadratureSLH_C :
    B.toQuadratureSLH.C = (quadC B).map Complex.re := rfl
@[simp, grind =] theorem BosonicSLH.toQuadratureSLH_D :
    B.toQuadratureSLH.D = (quadD B).map Complex.re := rfl
@[grind =] theorem map_ofReal_toQuadratureSLH_H :
    B.toQuadratureSLH.H.map Complex.ofReal = quadH B :=
  map_ofReal_re_of_conjMat_eq ((isDoubledUp_iff_conjMat_quadrature _).mp (isDoubledUp_omegaMat B))
@[grind =] theorem map_ofReal_toQuadratureSLH_C :
    B.toQuadratureSLH.C.map Complex.ofReal = quadC B :=
  map_ofReal_re_of_conjMat_eq ((isDoubledUp_iff_conjMat_quadrature _).mp (isDoubledUp_sysC B))
@[grind =] theorem map_ofReal_toQuadratureSLH_D :
    B.toQuadratureSLH.D.map Complex.ofReal = quadD B :=
  map_ofReal_re_of_conjMat_eq (((isBogoliubov_iff_isSymplecticMat_and_real _).mp
    (isBogoliubov_sysD B)).1)
@[simp, grind =] theorem map_ofReal_realSysB_toQuadratureSLH :
    (realSysB B.toQuadratureSLH).map Complex.ofReal = quadB B := by
  rw [realSysB_def, map_ofReal_mul, map_ofReal_neg, map_ofReal_realSharpAdjoint,
    map_ofReal_toQuadratureSLH_C, map_ofReal_toQuadratureSLH_D, quadB_eq]
@[simp, grind =] theorem map_ofReal_realSysA_toQuadratureSLH :
    (realSysA B.toQuadratureSLH).map Complex.ofReal = quadA B := by
  rw [realSysA_def, map_ofReal_sub_half_smul, map_ofReal_mul, map_ofReal_realJSymp,
    map_ofReal_toQuadratureSLH_H, map_ofReal_mul, map_ofReal_realSharpAdjoint,
    map_ofReal_toQuadratureSLH_C, quadA_eq]
end QuadratureBridge
/-- Classical expectation output $\mathbb{C} x(t) + \mathbb{D} u(t)$. -/
def meanOutput (P : QuadratureSLH ι κ) (xMean : ℝ → ι ⊕ ι → ℝ) (uMean : ℝ → κ ⊕ κ → ℝ) (t : ℝ) :
    κ ⊕ κ → ℝ := P.C *ᵥ xMean t + P.D *ᵥ uMean t
theorem meanOutput_def (P : QuadratureSLH ι κ) (xMean : ℝ → ι ⊕ ι → ℝ) (uMean : ℝ → κ ⊕ κ → ℝ)
    (t : ℝ) : meanOutput P xMean uMean t = P.C *ᵥ xMean t + P.D *ᵥ uMean t := rfl
section MeanODE
open scoped Matrix.Norms.Operator
/-- Unforced expectation trajectory ODE $\frac{d}{dt}(e^{\mathbb{A} t} x_0) = \mathbb{A} x(t)$. -/
theorem hasDerivAt_exp_realSysA_mulVec (P : QuadratureSLH ι κ) (x₀ : ι ⊕ ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • realSysA P) *ᵥ x₀)
      (realSysA P *ᵥ (NormedSpace.exp (t • realSysA P) *ᵥ x₀)) t := by
  let _ : NormedAlgebra ℚ (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := .restrictScalars ℚ ℝ _
  let ev : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ →ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    ⟨⟨fun X ↦ X *ᵥ x₀, fun X Y ↦ add_mulVec X Y x₀⟩, fun r X ↦ smul_mulVec r X x₀⟩
  exact (mulVec_mulVec x₀ (realSysA P) (NormedSpace.exp (t • realSysA P))).symm ▸
    ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (realSysA P) t)
end MeanODE
/-- Propagator $t \mapsto e^{\mathbb{A} t} x_0$ solves $(\mathbb{A}, \mathbb{B})$ at zero input. -/
theorem isControlledLinearTrajectory_exp_realSysA (P : QuadratureSLH ι κ) (x₀ : ι ⊕ ι → ℝ) :
    Matrix.IsControlledLinearTrajectory (realSysA P) (realSysB P) 0
      (fun s : ℝ ↦ NormedSpace.exp (s • realSysA P) *ᵥ x₀) :=
  Matrix.isControlledLinearTrajectory_iff.mpr fun t ↦ by
    simpa using hasDerivAt_exp_realSysA_mulVec P x₀ t
namespace QuadratureSLH
section Predicates
variable (P : QuadratureSLH ι κ)
/-- Hurwitz stability predicate for a real quadrature linear quantum system. -/
def IsHurwitzStable : Prop := Matrix.IsHurwitzStable (realSysA P)
theorem isHurwitzStable_def : P.IsHurwitzStable = Matrix.IsHurwitzStable (realSysA P) := rfl
@[simp, grind =] theorem isHurwitzStable_iff :
    P.IsHurwitzStable ↔ Matrix.IsHurwitzStable (realSysA P) := Iff.rfl
/-- Controllability predicate for a real quadrature linear quantum system. -/
def IsControllable : Prop := Matrix.IsControllable (realSysA P) (realSysB P)
theorem isControllable_def :
    P.IsControllable = Matrix.IsControllable (realSysA P) (realSysB P) := rfl
@[simp, grind =] theorem isControllable_iff :
    P.IsControllable ↔ Matrix.IsControllable (realSysA P) (realSysB P) := Iff.rfl
/-- Observability predicate for a real quadrature linear quantum system. -/
def IsObservable : Prop := Matrix.IsObservable (realSysA P) P.C
theorem isObservable_def : P.IsObservable = Matrix.IsObservable (realSysA P) P.C := rfl
@[simp, grind =] theorem isObservable_iff :
    P.IsObservable ↔ Matrix.IsObservable (realSysA P) P.C := Iff.rfl
end Predicates
/-- Under Hurwitz stability, every unforced expectation trajectory decays to zero at $+\infty$. -/
theorem IsHurwitzStable.tendsto_exp_realSysA_mulVec_zero {P : QuadratureSLH ι κ}
    (hP : P.IsHurwitzStable) (x₀ : ι ⊕ ι → ℝ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • realSysA P) *ᵥ x₀) atTop (𝓝 0) :=
  Matrix.IsHurwitzStable.tendsto_atTop_zero hP (hasDerivAt_exp_realSysA_mulVec P x₀)
end QuadratureSLH

/-! ### Decoherence-Free Subsystems (DFS), QND Variables, and QMFS Subsystems -/
/-- Standard `dotProduct` orthogonal complement $\{x \mid \forall y \in W, y \cdot x = 0\}$. -/
def dotOrthogonal {R n : Type*} [CommRing R] [Fintype n] (W : Submodule R (n → R)) :
    Submodule R (n → R) where
  carrier := { x | ∀ y ∈ W, y ⬝ᵥ x = 0 }; zero_mem' y _ := dotProduct_zero y
  add_mem' h₁ h₂ y hy := by simp [dotProduct_add, h₁ y hy, h₂ y hy]
  smul_mem' _ _ hx y hy := by simp [dotProduct_smul, hx y hy]
@[simp, grind =] theorem mem_dotOrthogonal_iff {R n : Type*} [CommRing R] [Fintype n]
    {W : Submodule R (n → R)} {x : n → R} : x ∈ dotOrthogonal W ↔ ∀ y ∈ W, y ⬝ᵥ x = 0 := Iff.rfl
/-- `dotOrthogonal (Matrix.reachableSubmodule A B)` equals `Matrix.unobservableSubmodule Aᵀ Bᵀ`. -/
theorem dotOrthogonal_reachableSubmodule_eq_unobservableSubmodule_transpose {R n m : Type*}
    [CommRing R] [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n R) (B : Matrix n m R) :
    dotOrthogonal (Matrix.reachableSubmodule A B) = Matrix.unobservableSubmodule Aᵀ Bᵀ := by
  classical
  ext x; rw [mem_dotOrthogonal_iff, Matrix.mem_unobservableSubmodule_iff]
  refine ⟨fun hx k ↦ funext fun j ↦ ?_, fun hx y hy ↦ ?_⟩
  · have hdot := hx _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule A B k (Pi.single j 1))
    rw [mulVec_dotProduct, transpose_mul, transpose_pow, single_dotProduct, one_mul] at hdot
    simpa [mulVec_mulVec] using hdot
  · let S : Submodule R (n → R) :=
      { carrier := { z | z ⬝ᵥ x = 0 }, zero_mem' := zero_dotProduct x,
        add_mem' := fun h₁ h₂ ↦ by simp_all [add_dotProduct],
        smul_mem' := fun _ _ hz ↦ by simp_all [smul_dotProduct] }
    refine (?_ : Matrix.reachableSubmodule A B ≤ S) hy; rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_; rintro _ ⟨u, rfl⟩; change ((A ^ k * B) *ᵥ u) ⬝ᵥ x = 0
    rw [mulVec_dotProduct, transpose_mul, transpose_pow, hx k, dotProduct_zero]
/-- Drift invariance $\mathbb{A} x \in \mathscr{U}(\mathbb{A}, \mathbb{C})$ on the unobservable
subspace. -/
theorem realSysA_mulVec_mem_unobservableSubmodule (P : QuadratureSLH ι κ) {x : ι ⊕ ι → ℝ}
    (hx : x ∈ Matrix.unobservableSubmodule (realSysA P) P.C) :
    realSysA P *ᵥ x ∈ Matrix.unobservableSubmodule (realSysA P) P.C :=
  Matrix.map_mulVecLin_unobservableSubmodule_le (realSysA P) P.C ⟨x, hx, rfl⟩
/-- Vanishing output coupling $\mathbb{C} x = 0$ on the unobservable subspace. -/
theorem mulVec_C_eq_zero_of_mem_unobservableSubmodule (P : QuadratureSLH ι κ) {x : ι ⊕ ι → ℝ}
    (hx : x ∈ Matrix.unobservableSubmodule (realSysA P) P.C) : P.C *ᵥ x = 0 := by
  simpa using Matrix.mem_unobservableSubmodule_iff.mp hx 0
/-- Joint Euclidean-uncontrollable and unobservable intersection $\mathscr{R}^\perp \cap
\mathscr{U}$. -/
theorem dotOrthogonal_reachable_inf_unobservable_eq_inf_unobservable (P : QuadratureSLH ι κ) :
    dotOrthogonal (Matrix.reachableSubmodule (realSysA P) (realSysB P)) ⊓
        Matrix.unobservableSubmodule (realSysA P) P.C =
      Matrix.unobservableSubmodule (realSysA P)ᵀ (realSysB P)ᵀ ⊓
        Matrix.unobservableSubmodule (realSysA P) P.C := by
  rw [dotOrthogonal_reachableSubmodule_eq_unobservableSubmodule_transpose]
/-- Uncontrollable and unobservable ($\bar{c}\bar{o}$) decoherence-free subsystem (DFS) subspace
$W_{\bar{c}\bar{o}} = \mathscr{U} \cap (\mathscr{R} \cap \mathscr{U})^\perp$ (Definition 3.2,
dimension $2n_2$). -/
noncomputable def decoherenceFreeSubmodule (P : QuadratureSLH ι κ) : Submodule ℝ (ι ⊕ ι → ℝ) :=
  Matrix.unobservableSubmodule (realSysA P) P.C ⊓
    dotOrthogonal (Matrix.reachableSubmodule (realSysA P) (realSysB P) ⊓
      Matrix.unobservableSubmodule (realSysA P) P.C)
theorem decoherenceFreeSubmodule_def (P : QuadratureSLH ι κ) :
    decoherenceFreeSubmodule P =
      Matrix.unobservableSubmodule (realSysA P) P.C ⊓
        dotOrthogonal (Matrix.reachableSubmodule (realSysA P) (realSysB P) ⊓
          Matrix.unobservableSubmodule (realSysA P) P.C) := rfl
@[simp, grind =] theorem mem_decoherenceFreeSubmodule_iff (P : QuadratureSLH ι κ)
    {x : ι ⊕ ι → ℝ} : x ∈ decoherenceFreeSubmodule P ↔
      x ∈ Matrix.unobservableSubmodule (realSysA P) P.C ∧
        ∀ y ∈ Matrix.reachableSubmodule (realSysA P) (realSysB P) ⊓
          Matrix.unobservableSubmodule (realSysA P) P.C, y ⬝ᵥ x = 0 := Iff.rfl
/-- Uncontrollable/unobservable DFS subspace alias matching `decoherenceFreeSubmodule P`. -/
noncomputable abbrev uncontrollableUnobservableSubmodule (P : QuadratureSLH ι κ) :
    Submodule ℝ (ι ⊕ ι → ℝ) :=
  decoherenceFreeSubmodule P
theorem decoherenceFreeSubmodule_le_unobservable (P : QuadratureSLH ι κ) :
    decoherenceFreeSubmodule P ≤ Matrix.unobservableSubmodule (realSysA P) P.C := inf_le_left
/-- Vanishing output coupling $\mathbb{C} x = 0$ on `decoherenceFreeSubmodule P`. -/
theorem mulVec_C_eq_zero_of_mem_decoherenceFreeSubmodule (P : QuadratureSLH ι κ) {x : ι ⊕ ι → ℝ}
    (hx : x ∈ decoherenceFreeSubmodule P) : P.C *ᵥ x = 0 :=
  mulVec_C_eq_zero_of_mem_unobservableSubmodule P (decoherenceFreeSubmodule_le_unobservable P hx)
section OperatorQNDAndQMFS
variable {A α : Type*} [Ring A]
/-- Continuous-time QND property $[F(t_1), F(t_2)] = 0$ for all $t_1, t_2 \ge 0$. -/
def IsContinuousQND (F : ℝ → A) : Prop :=
  ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → Commute (F t₁) (F t₂)
@[simp, grind =] theorem isContinuousQND_iff {F : ℝ → A} :
    IsContinuousQND F ↔ ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → Commute (F t₁) (F t₂) := Iff.rfl
theorem isContinuousQND_iff_sub_eq_zero (F : ℝ → A) :
    IsContinuousQND F ↔ ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → F t₁ * F t₂ - F t₂ * F t₁ = 0 := by
  simp [IsContinuousQND, Commute, SemiconjBy, sub_eq_zero]
/-- QMFS property $[F_i(t_1), F_j(t_2)] = 0$ for all $i, j$ and $t_1, t_2 \ge 0$. -/
def IsQMFSFamily (F : α → ℝ → A) : Prop :=
  ∀ i j, ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → Commute (F i t₁) (F j t₂)
@[simp, grind =] theorem isQMFSFamily_iff {F : α → ℝ → A} :
    IsQMFSFamily F ↔ ∀ i j, ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → Commute (F i t₁) (F j t₂) :=
  Iff.rfl
theorem isQMFSFamily_iff_sub_eq_zero (F : α → ℝ → A) : IsQMFSFamily F ↔
    ∀ i j, ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → F i t₁ * F j t₂ - F j t₂ * F i t₁ = 0 := by
  simp [IsQMFSFamily, Commute, SemiconjBy, sub_eq_zero]
/-- Each member of a quantum mechanics-free family is a continuous-time QND observable. -/
theorem IsQMFSFamily.isContinuousQND {F : α → ℝ → A} (hF : IsQMFSFamily F) (i : α) :
    IsContinuousQND (F i) := hF i i
/-- A single observable forms a one-element QMFS family iff it is continuous-time QND. -/
theorem isQMFSFamily_punit_iff (F : ℝ → A) :
    IsQMFSFamily (fun (_ : Unit) ↦ F) ↔ IsContinuousQND F :=
  ⟨fun h ↦ h.isContinuousQND (), fun h _ _ ↦ h⟩
end OperatorQNDAndQMFS
/-- Symplectic commutation criterion for a linear quadrature observable to be QND. -/
def IsQuadratureQND (P : QuadratureSLH ι κ) (f : ι ⊕ ι → ℝ) : Prop :=
  ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → ((NormedSpace.exp (t₁ • realSysA P))ᵀ *ᵥ f) ⬝ᵥ
    (realJSymp ι *ᵥ ((NormedSpace.exp (t₂ • realSysA P))ᵀ *ᵥ f)) = 0
@[simp, grind =] theorem isQuadratureQND_iff (P : QuadratureSLH ι κ) {f : ι ⊕ ι → ℝ} :
    IsQuadratureQND P f ↔ ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ →
      ((NormedSpace.exp (t₁ • realSysA P))ᵀ *ᵥ f) ⬝ᵥ
        (realJSymp ι *ᵥ ((NormedSpace.exp (t₂ • realSysA P))ᵀ *ᵥ f)) = 0 := Iff.rfl
/-- Symplectic commutation criterion for linear quadrature observables to form a QMFS. -/
def IsQuadratureQMFS {α : Type*} (P : QuadratureSLH ι κ) (f : α → ι ⊕ ι → ℝ) : Prop :=
  ∀ i j, ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → ((NormedSpace.exp (t₁ • realSysA P))ᵀ *ᵥ f i) ⬝ᵥ
    (realJSymp ι *ᵥ ((NormedSpace.exp (t₂ • realSysA P))ᵀ *ᵥ f j)) = 0
@[simp, grind =] theorem isQuadratureQMFS_iff {α : Type*} (P : QuadratureSLH ι κ)
    {f : α → ι ⊕ ι → ℝ} : IsQuadratureQMFS P f ↔ ∀ i j, ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ →
      ((NormedSpace.exp (t₁ • realSysA P))ᵀ *ᵥ f i) ⬝ᵥ
        (realJSymp ι *ᵥ ((NormedSpace.exp (t₂ • realSysA P))ᵀ *ᵥ f j)) = 0 := Iff.rfl
/-- A single linear quadrature observable forms a one-element QMFS iff it is quadrature QND. -/
theorem isQuadratureQMFS_punit_iff (P : QuadratureSLH ι κ) (f : ι ⊕ ι → ℝ) :
    IsQuadratureQMFS P (fun (_ : Unit) ↦ f) ↔ IsQuadratureQND P f :=
  ⟨fun h ↦ h () (), fun h _ _ ↦ h⟩
section QuadLinearObs
variable {A α : Type*} [Ring A] [Algebra ℂ A]
/-- Homogeneous linear quadrature observable $(e^{\mathbb{A}t}^\top f)^\top \mathbf{x}(0)$. -/
noncomputable def quadLinearObs (X₀ : ι ⊕ ι → A) (P : QuadratureSLH ι κ) (f : ι ⊕ ι → ℝ)
    (t : ℝ) : A := ∑ p : ι ⊕ ι, (((NormedSpace.exp (t • realSysA P))ᵀ *ᵥ f) p : ℂ) • X₀ p
theorem quadLinearObs_def (X₀ : ι ⊕ ι → A) (P : QuadratureSLH ι κ) (f : ι ⊕ ι → ℝ) (t : ℝ) :
    quadLinearObs X₀ P f t =
      ∑ p : ι ⊕ ι, (((NormedSpace.exp (t • realSysA P))ᵀ *ᵥ f) p : ℂ) • X₀ p := rfl
/-- Two-time commutator identity under canonical quadrature commutation relations. -/
theorem quadLinearObs_comm_sub_eq (X₀ : ι ⊕ ι → A)
    (hCCR : ∀ p q : ι ⊕ ι, X₀ p * X₀ q - X₀ q * X₀ p =
      (Complex.I * (realJSymp ι p q : ℂ)) • (1 : A))
    (P : QuadratureSLH ι κ) (f₁ f₂ : ι ⊕ ι → ℝ) (t₁ t₂ : ℝ) :
    quadLinearObs X₀ P f₁ t₁ * quadLinearObs X₀ P f₂ t₂ -
        quadLinearObs X₀ P f₂ t₂ * quadLinearObs X₀ P f₁ t₁ =
      (Complex.I * ((((NormedSpace.exp (t₁ • realSysA P))ᵀ *ᵥ f₁) ⬝ᵥ
        (realJSymp ι *ᵥ ((NormedSpace.exp (t₂ • realSysA P))ᵀ *ᵥ f₂)) : ℝ) : ℂ)) • (1 : A) := by
  let u := (NormedSpace.exp (t₁ • realSysA P))ᵀ *ᵥ f₁
  let v := (NormedSpace.exp (t₂ • realSysA P))ᵀ *ᵥ f₂
  change (∑ p, (u p : ℂ) • X₀ p) * (∑ q, (v q : ℂ) • X₀ q) -
    (∑ q, (v q : ℂ) • X₀ q) * (∑ p, (u p : ℂ) • X₀ p) =
      (Complex.I * ((u ⬝ᵥ (realJSymp ι *ᵥ v) : ℝ) : ℂ)) • (1 : A)
  rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun q p ↦ (v q : ℂ) • X₀ q * (u p : ℂ) • X₀ p),
    ← Finset.sum_sub_distrib]
  have hterm : ∀ p q : ι ⊕ ι, (u p : ℂ) • X₀ p * (v q : ℂ) • X₀ q -
      (v q : ℂ) • X₀ q * (u p : ℂ) • X₀ p =
        ((u p : ℂ) * (v q : ℂ) * (Complex.I * (realJSymp ι p q : ℂ))) • (1 : A) := fun p q ↦ by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, smul_smul, mul_comm (v q : ℂ) (u p : ℂ), ← smul_sub,
      hCCR p q, smul_smul]
  simp_rw [← Finset.sum_sub_distrib, hterm, ← Finset.sum_smul]; congr 1
  simp only [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Equivalence between operator QMFS and symplectic quadrature QMFS in a nontrivial CCR algebra. -/
theorem isQMFSFamily_quadLinearObs_iff [Nontrivial A] {X₀ : ι ⊕ ι → A}
    (hCCR : ∀ p q : ι ⊕ ι, X₀ p * X₀ q - X₀ q * X₀ p =
      (Complex.I * (realJSymp ι p q : ℂ)) • (1 : A)) (P : QuadratureSLH ι κ) (f : α → ι ⊕ ι → ℝ) :
    IsQMFSFamily (fun i ↦ quadLinearObs X₀ P (f i)) ↔ IsQuadratureQMFS P f := by
  have hsmul : ∀ c : ℂ, c • (1 : A) = 0 ↔ c = 0 := fun c ↦ by
    rw [← Algebra.algebraMap_eq_smul_one, map_eq_zero]
  rw [isQMFSFamily_iff_sub_eq_zero, isQuadratureQMFS_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun t₁ ↦
    imp_congr_right fun _ ↦ forall_congr' fun t₂ ↦ imp_congr_right fun _ ↦ ?_
  rw [quadLinearObs_comm_sub_eq X₀ hCCR, hsmul, mul_eq_zero,
    or_iff_right Complex.I_ne_zero, Complex.ofReal_eq_zero]
/-- Equivalence between operator QND and symplectic quadrature QND in a nontrivial CCR algebra. -/
theorem isContinuousQND_quadLinearObs_iff [Nontrivial A] {X₀ : ι ⊕ ι → A}
    (hCCR : ∀ p q : ι ⊕ ι, X₀ p * X₀ q - X₀ q * X₀ p =
      (Complex.I * (realJSymp ι p q : ℂ)) • (1 : A)) (P : QuadratureSLH ι κ) (f : ι ⊕ ι → ℝ) :
    IsContinuousQND (quadLinearObs X₀ P f) ↔ IsQuadratureQND P f := by
  rw [← isQMFSFamily_punit_iff, isQMFSFamily_quadLinearObs_iff hCCR, isQuadratureQMFS_punit_iff]
end QuadLinearObs

section OpenSystemQND
open scoped Matrix.Norms.Operator

/-- Open-system two-time commutator kernel for linear quadrature observables
$f_1^\top\mathbf{x}(t_1)$ and $f_2^\top\mathbf{x}(t_2)$ solving
$d\mathbf{x}=\mathbb{A}\mathbf{x}\,dt+\mathbb{B}\,d\mathcal{U}$ (`eq:real_sys_2`), summing the
homogeneous initial-state bracket and the driven bath-noise convolution
$\int_0^{\min(t_1,t_2)} f_1^\top e^{\mathbb{A}(t_1-r)} \mathbb{B}\mathbb{J}_\kappa
\mathbb{B}^\top e^{\mathbb{A}^\top(t_2-r)} f_2\,dr$. -/
noncomputable def openQuadCommKernel (P : QuadratureSLH ι κ) (f₁ f₂ : ι ⊕ ι → ℝ)
    (t₁ t₂ : ℝ) : ℝ :=
  ((NormedSpace.exp (t₁ • realSysA P))ᵀ *ᵥ f₁) ⬝ᵥ
      (realJSymp ι *ᵥ ((NormedSpace.exp (t₂ • realSysA P))ᵀ *ᵥ f₂)) +
    ∫ r in (0 : ℝ)..min t₁ t₂,
      ((NormedSpace.exp ((t₁ - r) • realSysA P))ᵀ *ᵥ f₁) ⬝ᵥ
        ((realSysB P * realJSymp κ * (realSysB P)ᵀ) *ᵥ
          ((NormedSpace.exp ((t₂ - r) • realSysA P))ᵀ *ᵥ f₂))

/-- Open-system continuous-time QND predicate requiring the full two-time commutator kernel
(homogeneous plus driven bath noise) to vanish for all $t_1, t_2 \ge 0$. -/
def IsOpenQuadratureQND (P : QuadratureSLH ι κ) (f : ι ⊕ ι → ℝ) : Prop :=
  ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → openQuadCommKernel P f f t₁ t₂ = 0

/-- Open-system QMFS predicate requiring the full two-time commutator kernel to vanish for all
$i, j$ and $t_1, t_2 \ge 0$. -/
def IsOpenQuadratureQMFS {α : Type*} (P : QuadratureSLH ι κ) (f : α → ι ⊕ ι → ℝ) : Prop :=
  ∀ i j, ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ t₂ : ℝ, 0 ≤ t₂ → openQuadCommKernel P (f i) (f j) t₁ t₂ = 0

private lemma hasDerivAt_exp_sub_mul_dotProduct (P : QuadratureSLH ι κ) (f₁ f₂ : ι ⊕ ι → ℝ)
    (t₁ t₂ r : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        ((NormedSpace.exp ((t₁ - s) • realSysA P))ᵀ *ᵥ f₁) ⬝ᵥ
          (realJSymp ι *ᵥ ((NormedSpace.exp ((t₂ - s) • realSysA P))ᵀ *ᵥ f₂)))
      (((NormedSpace.exp ((t₁ - r) • realSysA P))ᵀ *ᵥ f₁) ⬝ᵥ
        ((realSysB P * realJSymp κ * (realSysB P)ᵀ) *ᵥ
          ((NormedSpace.exp ((t₂ - r) • realSysA P))ᵀ *ᵥ f₂)))
      r := by
  let _ : NormedAlgebra ℚ (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := .restrictScalars ℚ ℝ _
  let A := realSysA P
  let u : ℝ → ι ⊕ ι → ℝ := fun s ↦ (NormedSpace.exp ((t₁ - s) • A))ᵀ *ᵥ f₁
  let v : ℝ → ι ⊕ ι → ℝ := fun s ↦ (NormedSpace.exp ((t₂ - s) • A))ᵀ *ᵥ f₂
  let evT (f : ι ⊕ ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ →ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    ⟨⟨fun X ↦ Xᵀ *ᵥ f, fun X Y ↦ by rw [transpose_add, add_mulVec]⟩,
      fun c X ↦ by dsimp; simp [smul_mulVec]⟩
  have hderiv_vec (t : ℝ) (f : ι ⊕ ι → ℝ) :
      HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((t - s) • A))ᵀ *ᵥ f)
        (-(Aᵀ *ᵥ ((NormedSpace.exp ((t - r) • A))ᵀ *ᵥ f))) r := by
    have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) r := (hasDerivAt_id r).const_sub t
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A))
        ((-1 : ℝ) • (A * NormedSpace.exp ((t - r) • A))) r :=
      HasDerivAt.scomp r (hasDerivAt_exp_smul_const' A (t - r)) hsub
    have hcomp := (evT f).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hexp
    have hcomm : Commute A (NormedSpace.exp ((t - r) • A)) := by
      simpa using ((Commute.refl A).smul_right (t - r)).exp_right
    have heq_f : (fun s : ℝ ↦ (NormedSpace.exp ((t - s) • A))ᵀ *ᵥ f) =
        ⇑(evT f).toContinuousLinearMap ∘ fun s : ℝ ↦ NormedSpace.exp ((t - s) • A) := rfl
    rw [heq_f]
    convert hcomp using 1
    change -(Aᵀ *ᵥ (NormedSpace.exp ((t - r) • A))ᵀ *ᵥ f) =
      ((-1 : ℝ) • (A * NormedSpace.exp ((t - r) • A)))ᵀ *ᵥ f
    rw [hcomm.eq, neg_one_smul, transpose_neg, neg_mulVec, transpose_mul, mulVec_mulVec]
  have hu := hderiv_vec t₁ f₁
  have hv := hderiv_vec t₂ f₂
  let hJ : (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) := (realJSymp ι).mulVecLin.toContinuousLinearMap
  have hJv := hJ.hasFDerivAt.comp_hasDerivAt r hv
  have hterm : ∀ i : ι ⊕ ι, HasDerivAt (fun s : ℝ ↦ u s i * (realJSymp ι *ᵥ v s) i)
      ((-(Aᵀ *ᵥ u r)) i * (realJSymp ι *ᵥ v r) i +
        u r i * (realJSymp ι *ᵥ (-(Aᵀ *ᵥ v r))) i) r := fun i ↦ by
    have hui :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        r hu
    have hvi :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ⊕ ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        r hJv
    exact hui.mul hvi
  have hsum : HasDerivAt (fun s : ℝ ↦ u s ⬝ᵥ (realJSymp ι *ᵥ v s))
      (∑ i : ι ⊕ ι,
        ((-(Aᵀ *ᵥ u r)) i * (realJSymp ι *ᵥ v r) i +
          u r i * (realJSymp ι *ᵥ (-(Aᵀ *ᵥ v r))) i)) r := by
    have hs := HasDerivAt.sum (fun i (_ : i ∈ (Finset.univ : Finset (ι ⊕ ι))) ↦ hterm i)
    convert hs using 1
    ext s; simp [dotProduct, Finset.sum_apply]
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  change (-(Aᵀ *ᵥ u r)) ⬝ᵥ (realJSymp ι *ᵥ v r) + u r ⬝ᵥ (realJSymp ι *ᵥ (-(Aᵀ *ᵥ v r))) = _
  have hLyap := realSysA_mul_realJSymp_add_mul_transpose P
  have hLyap_eq : realSysB P * realJSymp κ * (realSysB P)ᵀ =
      -(A * realJSymp ι + realJSymp ι * Aᵀ) :=
    eq_neg_of_add_eq_zero_right hLyap
  rw [hLyap_eq]
  have h1 : (-(Aᵀ *ᵥ u r)) ⬝ᵥ (realJSymp ι *ᵥ v r) =
      u r ⬝ᵥ ((-(A * realJSymp ι)) *ᵥ v r) := by
    rw [neg_dotProduct, mulVec_dotProduct, transpose_transpose, mulVec_mulVec, ← dotProduct_neg,
      ← neg_mulVec]
  have h2 : u r ⬝ᵥ (realJSymp ι *ᵥ (-(Aᵀ *ᵥ v r))) =
      u r ⬝ᵥ ((-(realJSymp ι * Aᵀ)) *ᵥ v r) := by
    rw [mulVec_neg, dotProduct_neg, mulVec_mulVec, neg_mulVec, dotProduct_neg]
  rw [h1, h2, ← dotProduct_add, ← add_mulVec]
  dsimp [u, v]
  congr 2; ext i j; simp [A]; ring

/-- By physical realizability $\mathbb{A}\mathbb{J}_\iota + \mathbb{J}_\iota\mathbb{A}^\top +
\mathbb{B}\mathbb{J}_\kappa\mathbb{B}^\top = 0$ and the Fundamental Theorem of Calculus, the
open-system two-time commutator reduces to the relative-time propagation at $\min(t_1, t_2)$:
`(exp ((t₁ - min t₁ t₂) • A)ᵀ *ᵥ f₁) ⬝ᵥ (J *ᵥ (exp ((t₂ - min t₁ t₂) • A)ᵀ *ᵥ f₂))`. -/
theorem openQuadCommKernel_eq (P : QuadratureSLH ι κ) (f₁ f₂ : ι ⊕ ι → ℝ) (t₁ t₂ : ℝ) :
    openQuadCommKernel P f₁ f₂ t₁ t₂ =
      ((NormedSpace.exp ((t₁ - min t₁ t₂) • realSysA P))ᵀ *ᵥ f₁) ⬝ᵥ
        (realJSymp ι *ᵥ ((NormedSpace.exp ((t₂ - min t₁ t₂) • realSysA P))ᵀ *ᵥ f₂)) := by
  let g : ℝ → ℝ := fun r ↦
    ((NormedSpace.exp ((t₁ - r) • realSysA P))ᵀ *ᵥ f₁) ⬝ᵥ
      (realJSymp ι *ᵥ ((NormedSpace.exp ((t₂ - r) • realSysA P))ᵀ *ᵥ f₂))
  let h : ℝ → ℝ := fun r ↦
    ((NormedSpace.exp ((t₁ - r) • realSysA P))ᵀ *ᵥ f₁) ⬝ᵥ
      ((realSysB P * realJSymp κ * (realSysB P)ᵀ) *ᵥ
        ((NormedSpace.exp ((t₂ - r) • realSysA P))ᵀ *ᵥ f₂))
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (min t₁ t₂), HasDerivAt g (h r) r := fun r _ ↦
    hasDerivAt_exp_sub_mul_dotProduct P f₁ f₂ t₁ t₂ r
  have hint : IntervalIntegrable h MeasureTheory.volume 0 (min t₁ t₂) := by
    have hcont : Continuous h := by
      dsimp [h]
      fun_prop
    exact hcont.intervalIntegrable 0 (min t₁ t₂)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  dsimp [openQuadCommKernel]
  have hg0 : g 0 = ((NormedSpace.exp (t₁ • realSysA P))ᵀ *ᵥ f₁) ⬝ᵥ
      (realJSymp ι *ᵥ ((NormedSpace.exp (t₂ • realSysA P))ᵀ *ᵥ f₂)) := by
    simp [g]
  rw [← hg0, show (∫ r in (0 : ℝ)..min t₁ t₂, h r) = g (min t₁ t₂) - g 0 from hftc]
  ring

/-- When $t_1 = t_2$, physical realizability makes the open-system equal-time commutator coincide
with the homogeneous initial-state commutator, which vanishes identically when `f₁ = f₂`. -/
theorem openQuadCommKernel_self_eq_zero (P : QuadratureSLH ι κ) (f : ι ⊕ ι → ℝ) (t : ℝ) :
    openQuadCommKernel P f f t t = 0 := by
  rw [openQuadCommKernel_eq P f f t t, min_self, sub_self, zero_smul, NormedSpace.exp_zero,
    transpose_one, one_mulVec]
  have hskew := mulVec_dotProduct (realJSymp ι) f f
  rw [realJSymp_transpose, neg_mulVec, dotProduct_neg,
    dotProduct_comm (realJSymp ι *ᵥ f) f] at hskew
  linarith

/-- Whenever `f` satisfies the open-system two-time commutator criterion (`IsOpenQuadratureQMFS`),
two-time commutators vanish for all $t_1, t_2 \ge 0$; in particular, `IsOpenQuadratureQMFS P f` is
equivalent to $f_i^\top (e^{\tau \mathbb{A}}) \mathbb{J}_\iota f_j = 0$ for all $\tau \ge 0$. -/
theorem isOpenQuadratureQMFS_iff {α : Type*} (P : QuadratureSLH ι κ) {f : α → ι ⊕ ι → ℝ} :
    IsOpenQuadratureQMFS P f ↔ ∀ i j, ∀ τ : ℝ, 0 ≤ τ →
      ((NormedSpace.exp (τ • realSysA P))ᵀ *ᵥ f i) ⬝ᵥ (realJSymp ι *ᵥ f j) = 0 := by
  refine ⟨fun h i j τ hτ ↦ ?_, fun h i j t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · have h0 := h i j τ hτ 0 le_rfl
    rw [openQuadCommKernel_eq, min_eq_right hτ, sub_zero, sub_self, zero_smul,
      NormedSpace.exp_zero, transpose_one, one_mulVec] at h0
    exact h0
  · rw [openQuadCommKernel_eq]
    rcases le_total t₁ t₂ with hle | hle
    · rw [min_eq_left hle, sub_self, zero_smul, NormedSpace.exp_zero, transpose_one, one_mulVec]
      have hskew := h j i (t₂ - t₁) (sub_nonneg.mpr hle)
      have hc := mulVec_dotProduct (realJSymp ι) ((NormedSpace.exp ((t₂ - t₁) • realSysA P))ᵀ *ᵥ
        f j) (f i)
      rw [realJSymp_transpose, neg_mulVec, dotProduct_neg, dotProduct_comm] at hc
      linarith
    · rw [min_eq_right hle, sub_self, zero_smul, NormedSpace.exp_zero, transpose_one, one_mulVec]
      exact h i j (t₁ - t₂) (sub_nonneg.mpr hle)

/-- Single-observable specialization of `isOpenQuadratureQMFS_iff`. -/
theorem isOpenQuadratureQND_iff (P : QuadratureSLH ι κ) {f : ι ⊕ ι → ℝ} :
    IsOpenQuadratureQND P f ↔ ∀ τ : ℝ, 0 ≤ τ →
      ((NormedSpace.exp (τ • realSysA P))ᵀ *ᵥ f) ⬝ᵥ (realJSymp ι *ᵥ f) = 0 := by
  have h : IsOpenQuadratureQND P f ↔ IsOpenQuadratureQMFS P (fun (_ : Unit) ↦ f) :=
    ⟨fun h _ _ ↦ h, fun h ↦ h () ()⟩
  rw [h, isOpenQuadratureQMFS_iff]
  exact ⟨fun h0 τ hτ ↦ h0 () () τ hτ, fun h0 _ _ τ hτ ↦ h0 τ hτ⟩

/-- The homogeneous two-time criterion `IsQuadratureQMFS P f` implies the full open-system
criterion `IsOpenQuadratureQMFS P f` (by evaluating at `t₂ = 0` and applying physical
realizability via `isOpenQuadratureQMFS_iff`). -/
theorem IsQuadratureQMFS.isOpenQuadratureQMFS {α : Type*} {P : QuadratureSLH ι κ}
    {f : α → ι ⊕ ι → ℝ} (hf : IsQuadratureQMFS P f) : IsOpenQuadratureQMFS P f :=
  isOpenQuadratureQMFS_iff P |>.mpr fun i j τ hτ ↦ by
    simpa [NormedSpace.exp_zero] using hf i j τ hτ 0 le_rfl

/-- Homogeneous `IsQuadratureQND P f` implies `IsOpenQuadratureQND P f`. -/
theorem IsQuadratureQND.isOpenQuadratureQND {P : QuadratureSLH ι κ} {f : ι ⊕ ι → ℝ}
    (hf : IsQuadratureQND P f) : IsOpenQuadratureQND P f := fun t₁ ht₁ t₂ ht₂ ↦
  (IsQuadratureQMFS.isOpenQuadratureQMFS (P := P) (f := fun (_ : Unit) ↦ f)
    (fun _ _ s₁ hs₁ s₂ hs₂ ↦ hf s₁ hs₁ s₂ hs₂)) () () t₁ ht₁ t₂ ht₂

/-- In general, `openQuadCommKernel` separates from the homogeneous two-time bracket at
`t₁ ≠ t₂` because of the driven bath-noise convolution. Witness: a 2-mode passive cavity coupled on
mode 0 (`C_- = [1, 0]`) with `f₁ = [1, 0, 0, 0]`, `f₂ = [0, 0, 1, 0]` has distinct homogeneous and
open-system two-time brackets at `t₁ = 1, t₂ = 2`. -/
theorem exists_hom_quadComm_ne_openQuadCommKernel :
    ∃ (P : BosonicSLH (Fin 2) (Fin 1) (Fin 0)) (f₁ f₂ : Fin 2 ⊕ Fin 2 → ℝ),
      ((NormedSpace.exp ((1 : ℝ) • realSysA P.toQuadratureSLH))ᵀ *ᵥ f₁) ⬝ᵥ
          (realJSymp (Fin 2) *ᵥ ((NormedSpace.exp ((2 : ℝ) • realSysA P.toQuadratureSLH))ᵀ *ᵥ f₂)) ≠
        openQuadCommKernel P.toQuadratureSLH f₁ f₂ 1 2 := by
  let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]
  let P : BosonicSLH (Fin 2) (Fin 1) (Fin 0) :=
    ⟨0, 0, C, 0, 1, 0, isHermitian_zero, transpose_zero, by simp, by simp⟩
  let f₁ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] 0
  let f₂ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim 0 ![1, 0]
  refine ⟨P, f₁, f₂, ?_⟩
  let Q := P.toQuadratureSLH
  have hH : Q.H = 0 := map_ofReal_injective <| by
    change P.toQuadratureSLH.H.map Complex.ofReal = (0 : Matrix (Fin 2 ⊕ Fin 2) _ ℝ).map _
    rw [map_ofReal_toQuadratureSLH_H P, quadH_unfold, omegaMat_def]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [P]
  have hC : Q.C = fromBlocks (Matrix.of ![![1, 0]]) 0 0 (Matrix.of ![![1, 0]]) :=
    map_ofReal_injective <| by
      change P.toQuadratureSLH.C.map Complex.ofReal = _
      rw [map_ofReal_toQuadratureSLH_C P, quadC_eq_fromBlocks]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [P, C]
  have hA : realSysA Q = fromBlocks (Matrix.of ![![-(1 / 2 : ℝ), 0], ![0, 0]]) 0 0
      (Matrix.of ![![-(1 / 2 : ℝ), 0], ![0, 0]]) := by
    rw [realSysA_def, hH, hC, Matrix.mul_zero, zero_sub, realSharpAdjoint_def,
      fromBlocks_transpose, transpose_zero]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [realJSymp_def, Matrix.mul_apply, Fintype.sum_sum_type]
  have hAd : realSysA Q = Matrix.diagonal (Sum.elim ![-(1 / 2 : ℝ), 0] ![-(1 / 2 : ℝ), 0]) := by
    rw [hA]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
  have hexp (t : ℝ) : NormedSpace.exp (t • realSysA Q) =
      Matrix.diagonal (Sum.elim ![Real.exp (-(t / 2)), 1] ![Real.exp (-(t / 2)), 1]) := by
    rw [hAd, show t • Matrix.diagonal (Sum.elim ![-(1 / 2 : ℝ), 0] ![-(1 / 2 : ℝ), 0]) =
      Matrix.diagonal (t • Sum.elim ![-(1 / 2 : ℝ), 0] ![-(1 / 2 : ℝ), 0]) from
      (Matrix.diagonal_smul t _).symm, Matrix.exp_diagonal]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Real.exp_eq_exp_ℝ.symm, div_eq_mul_inv]
  rw [openQuadCommKernel_eq Q f₁ f₂ 1 2, min_eq_left (by norm_num : (1 : ℝ) ≤ 2), sub_self,
    zero_smul, NormedSpace.exp_zero, transpose_one, one_mulVec, hexp 1, hexp 2, hexp (2 - 1)]
  simp only [Matrix.diagonal_transpose, Matrix.mulVec_diagonal, f₁, f₂, realJSymp_def,
    fromBlocks_mulVec, one_mulVec, neg_mulVec, Fintype.sum_sum_type, dotProduct, Fin.sum_univ_two,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  intro heq
  have hL : (diagonal (Sum.elim ![Real.exp (-(2 / 2 : ℝ)), (1 : ℝ)]
      ![Real.exp (-(2 / 2 : ℝ)), 1]) *ᵥ (0 ⊕ᵥ ![1, 0])) =
      Sum.elim (0 : Fin 2 → ℝ) ![Real.exp (-1), 0] := by
    ext (i | i) <;> fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have hR : (diagonal (Sum.elim ![Real.exp (-((2 - 1 : ℝ) / 2)), (1 : ℝ)]
      ![Real.exp (-((2 - 1 : ℝ) / 2)), 1]) *ᵥ (0 ⊕ᵥ ![1, 0])) =
      Sum.elim (0 : Fin 2 → ℝ) ![Real.exp (-(1 / 2)), 0] := by
    ext (i | i) <;> fin_cases i <;> simp [Matrix.mulVec_diagonal]
    norm_num
  rw [hL, hR] at heq
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, Pi.zero_apply,
    zero_add, Matrix.cons_val_zero, mul_one, mul_zero] at heq
  have hpos := Real.exp_pos (-(1 / 2 : ℝ))
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith
end OpenSystemQND

/-! ### Quadrature Transfer Matrix, Sign Discrepancy Witness, and Back-Action Evasion -/
omit [Fintype κ] [DecidableEq κ] in
/-- Quadrature transfer matrix $\mathbb{D} + \mathbb{C}(s I - \mathbb{A})^{-1}\mathbb{B}$. -/
noncomputable def quadTransferMatrix (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ)
    (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ) (D : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) (s : ℂ) :
    Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ :=
  D.map Complex.ofReal + C.map Complex.ofReal * (s • 1 - A.map Complex.ofReal)⁻¹ *
    B.map Complex.ofReal
omit [Fintype κ] [DecidableEq κ] in
theorem quadTransferMatrix_def (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (B : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ)
    (C : Matrix (κ ⊕ κ) (ι ⊕ ι) ℝ) (D : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) (s : ℂ) :
    quadTransferMatrix A B C D s = D.map Complex.ofReal +
      C.map Complex.ofReal * (s • 1 - A.map Complex.ofReal)⁻¹ * B.map Complex.ofReal := rfl
/-- Rewrites `quadTransferMatrix` via $\mathbb{B} = -\mathbb{C}^\sharp \mathbb{D}$. -/
theorem quadTransferMatrix_realSys_eq_sub_sharpAdjoint (P : QuadratureSLH ι κ) (s : ℂ) :
    quadTransferMatrix (realSysA P) (realSysB P) P.C P.D s = P.D.map Complex.ofReal -
      P.C.map Complex.ofReal * (s • 1 - (realSysA P).map Complex.ofReal)⁻¹ *
        sharpAdjoint (P.C.map Complex.ofReal) * P.D.map Complex.ofReal := by
  rw [quadTransferMatrix_def, realSysB_def, map_ofReal_mul, map_ofReal_neg,
    map_ofReal_realSharpAdjoint]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
private lemma quadratureUnitary_inv_conjTranspose (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    (quadratureUnitary ι * M * (quadratureUnitary ι)ᴴ)⁻¹ =
      quadratureUnitary ι * M⁻¹ * (quadratureUnitary ι)ᴴ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv conjTranspose_mul_quadratureUnitary,
    inv_eq_right_inv quadratureUnitary_mul_conjTranspose, Matrix.mul_assoc]
/-- Unitary intertwining $V_\kappa \Xi_G[s] V_\kappa^\dagger = \Xi_{\mathrm{quad}}[s]$. -/
theorem quadratureUnitary_transferMatrix_conjTranspose (B : BosonicSLH ι κ μ) (s : ℂ) :
    quadratureUnitary κ * transferMatrix (sysA B) (sysB B) (sysC B) (sysD B) s *
        (quadratureUnitary κ)ᴴ =
      quadTransferMatrix (realSysA B.toQuadratureSLH) (realSysB B.toQuadratureSLH)
        B.toQuadratureSLH.C B.toQuadratureSLH.D s := by
  have hs : quadratureUnitary ι * (s • 1 - sysA B) * (quadratureUnitary ι)ᴴ = s • 1 - quadA B := by
    simp [quadA_unfold, Matrix.mul_sub, Matrix.sub_mul]
  have hinv : quadratureUnitary ι * (s • 1 - sysA B)⁻¹ * (quadratureUnitary ι)ᴴ =
      (s • 1 - quadA B)⁻¹ := by rw [← hs, quadratureUnitary_inv_conjTranspose]
  rw [quadTransferMatrix_def, map_ofReal_toQuadratureSLH_D, map_ofReal_toQuadratureSLH_C,
    map_ofReal_realSysA_toQuadratureSLH, map_ofReal_realSysB_toQuadratureSLH, transferMatrix_def,
    Matrix.mul_add, Matrix.add_mul, ← quadD_unfold]
  have hterm : quadratureUnitary κ * (sysC B * (s • 1 - sysA B)⁻¹ * sysB B) *
      (quadratureUnitary κ)ᴴ = quadC B * (s • 1 - quadA B)⁻¹ * quadB B := by
    rw [quadC_unfold, quadB_unfold, ← hinv]; simp [Matrix.mul_assoc]
  rw [hterm, add_comm]
/-- Passive `Fin 1` cavity witness refuting the minus sign in quadrature transfer matrices. -/
theorem quadTransferMatrix_ne_sub_formula :
    ∃ (B : BosonicSLH (Fin 1) (Fin 1) (Fin 1)), B.IsPassive ∧
      quadratureUnitary (Fin 1) * transferMatrix (sysA B) (sysB B) (sysC B) (sysD B) 1 *
          (quadratureUnitary (Fin 1))ᴴ ≠
        B.toQuadratureSLH.D.map Complex.ofReal - B.toQuadratureSLH.C.map Complex.ofReal *
          ((1 : ℂ) • 1 - (realSysA B.toQuadratureSLH).map Complex.ofReal)⁻¹ *
            (realSysB B.toQuadratureSLH).map Complex.ofReal := by
  let B : BosonicSLH (Fin 1) (Fin 1) (Fin 1) :=
    ⟨0, 0, 1, 0, 1, 0, isHermitian_zero, transpose_zero, by simp, by simp⟩
  refine ⟨B, ⟨rfl, rfl⟩, ?_⟩; rw [quadratureUnitary_transferMatrix_conjTranspose,
    quadTransferMatrix_def, map_ofReal_toQuadratureSLH_D, map_ofReal_toQuadratureSLH_C,
    map_ofReal_realSysA_toQuadratureSLH, map_ofReal_realSysB_toQuadratureSLH]
  have hD : quadD B = 1 := by
    rw [quadD_eq_fromBlocks]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [B]
  have hC : quadC B = 1 := by
    rw [quadC_eq_fromBlocks]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [B]
  have hH : quadH B = 0 := by simp [quadH_unfold, omegaMat_def, B]
  have hB : quadB B = -1 := by rw [quadB_eq, hC, hD]; simp
  have hA : quadA B = -(1 / 2 : ℂ) • 1 := by rw [quadA_eq, hH, hC]; simp
  have hM : ((1 : ℂ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) - quadA B) =
      (3 / 2 : ℂ) • 1 := by rw [hA]; ext; simp; ring
  have hMinv : (((3 / 2 : ℂ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)))⁻¹ =
      (2 / 3 : ℂ) • 1 := inv_eq_right_inv (by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  rw [hD, hC, hB, hM, hMinv]; intro heq
  have h00 := congr_fun (congr_fun heq (Sum.inl 0)) (Sum.inl 0); simp at h00; norm_num at h00
/-- Back-action evasion (BAE) measurement predicate from `uProj` to `yProj`. -/
def IsBAEMeasurement (P : QuadratureSLH ι κ) (uProj : Matrix (κ ⊕ κ) ν ℝ)
    (yProj : Matrix ρ (κ ⊕ κ) ℝ) : Prop :=
  ∀ s : ℂ, yProj.map Complex.ofReal * quadTransferMatrix (realSysA P) (realSysB P) P.C P.D s *
    uProj.map Complex.ofReal = 0
@[simp, grind =] theorem isBAEMeasurement_iff (P : QuadratureSLH ι κ) {uProj : Matrix (κ ⊕ κ) ν ℝ}
    {yProj : Matrix ρ (κ ⊕ κ) ℝ} : IsBAEMeasurement P uProj yProj ↔
      ∀ s : ℂ, yProj.map Complex.ofReal * quadTransferMatrix (realSysA P) (realSysB P) P.C P.D s *
        uProj.map Complex.ofReal = 0 := Iff.rfl
/-- Under `yProj * P.D * uProj = 0`, `IsBAEMeasurement` reduces to vanishing of the strict part. -/
theorem isBAEMeasurement_iff_of_feedthrough_eq_zero (P : QuadratureSLH ι κ)
    {uProj : Matrix (κ ⊕ κ) ν ℝ} {yProj : Matrix ρ (κ ⊕ κ) ℝ} (hD0 : yProj * P.D * uProj = 0) :
    IsBAEMeasurement P uProj yProj ↔ ∀ s : ℂ, yProj.map Complex.ofReal * P.C.map Complex.ofReal *
      (s • 1 - (realSysA P).map Complex.ofReal)⁻¹ * (realSysB P).map Complex.ofReal *
        uProj.map Complex.ofReal = 0 := by
  have hD0_c : yProj.map Complex.ofReal * P.D.map Complex.ofReal * uProj.map Complex.ofReal = 0 :=
    by rw [← map_ofReal_mul, ← map_ofReal_mul, hD0]; ext; simp
  rw [isBAEMeasurement_iff]; refine forall_congr' fun s ↦ ?_
  rw [quadTransferMatrix_def, Matrix.mul_add, Matrix.add_mul, hD0_c, zero_add]
  simp only [Matrix.mul_assoc]
/-! ### Symplectic Duality and Structural Properties of Linear Quantum Systems -/
/-- Output-injection invariance of the unobservable submodule of `realSysA P`. -/
theorem unobservableSubmodule_realSysA_eq (P : QuadratureSLH ι κ) :
    Matrix.unobservableSubmodule (realSysA P) P.C =
      Matrix.unobservableSubmodule (realJSymp ι * P.H) P.C := by
  have hA : realSysA P = realJSymp ι * P.H + (-(1 / 2 : ℝ) • realSharpAdjoint P.C) * P.C := by
    rw [realSysA_def, sub_eq_add_neg, Matrix.smul_mul, neg_smul]
  rw [hA, Matrix.unobservableSubmodule_add_mul]
/-- State-feedback reduction of the reachable submodule of `(realSysA P, realSysB P)`. -/
theorem reachableSubmodule_realSysA_eq (P : QuadratureSLH ι κ) :
    Matrix.reachableSubmodule (realSysA P) (realSysB P) =
      Matrix.reachableSubmodule (realJSymp ι * P.H) (realJSymp ι * P.Cᵀ) := by
  have hBB : realSysB P * realSharpAdjoint (realSysB P) = realSharpAdjoint P.C * P.C := by
    simp only [realSysB_def, realSharpAdjoint_mul, realSharpAdjoint_neg,
      realSharpAdjoint_realSharpAdjoint, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      ← Matrix.mul_assoc, Matrix.mul_assoc (realSharpAdjoint P.C), P.hD.1, Matrix.mul_one]
  have hA : realSysA P =
      realJSymp ι * P.H + realSysB P * (-(1 / 2 : ℝ) • realSharpAdjoint (realSysB P)) := by
    rw [realSysA_def, ← hBB, sub_eq_add_neg, Matrix.mul_smul, neg_smul]
  rw [hA, Matrix.reachableSubmodule_add_mul]; let M := realJSymp ι * P.H
  let Q := realJSymp κ * P.D; let Qinv := -realSharpAdjoint P.D * realJSymp κ
  have hB_eq : realSysB P = (realJSymp ι * P.Cᵀ) * Q := by
    simp [realSysB_def, realSharpAdjoint_def, Q, Matrix.mul_assoc]
  have hQQ : Q * Qinv = 1 := by
    calc Q * Qinv = -(realJSymp κ * (P.D * realSharpAdjoint P.D) * realJSymp κ) := by
          simp [Q, Qinv, Matrix.mul_assoc]
      _ = 1 := by rw [P.hD.1, Matrix.mul_one, realJSymp_mul_self, neg_neg]
  have hC_eq : realJSymp ι * P.Cᵀ = realSysB P * Qinv := by rw [hB_eq, Matrix.mul_assoc, hQQ]; simp
  have hle : ∀ (N K : Matrix (ι ⊕ ι) (κ ⊕ κ) ℝ) (R : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ),
      N = K * R → Matrix.reachableSubmodule M N ≤ Matrix.reachableSubmodule M K :=
    fun N K R hNK ↦ by
      rw [Matrix.reachableSubmodule_def, Matrix.reachableSubmodule_def]; refine iSup_le fun k ↦ ?_
      rintro _ ⟨u, rfl⟩
      refine le_iSup (fun j : ℕ ↦ LinearMap.range ((M ^ j * K).mulVecLin)) k ⟨R *ᵥ u, ?_⟩
      change (M ^ k * K) *ᵥ (R *ᵥ u) = (M ^ k * N) *ᵥ u; rw [mulVec_mulVec, hNK, Matrix.mul_assoc]
  exact le_antisymm (hle _ _ Q hB_eq) (hle _ _ Qinv hC_eq)
/-- Symplectic power intertwining for $(\mathbb{J}_\iota \mathbb{H})^\top$. -/
theorem realJSymp_mul_transpose_pow (P : QuadratureSLH ι κ) (k : ℕ) :
    realJSymp ι * ((realJSymp ι * P.H)ᵀ ^ k) =
      (-1 : ℝ) ^ k • ((realJSymp ι * P.H) ^ k * realJSymp ι) := by
  have hstep : realJSymp ι * (realJSymp ι * P.H)ᵀ = -(realJSymp ι * P.H * realJSymp ι) := by
    rw [transpose_mul, P.hH, realJSymp_transpose, Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc _ (realJSymp ι),
      hstep, Matrix.mul_neg, smul_neg, pow_succ, mul_neg_one, neg_smul, ← Matrix.mul_assoc,
      ← pow_succ]
/-- Symplectic reachability–observability duality on $\mathscr{U}(\mathbb{A}, \mathbb{C})$. -/
theorem mem_unobservableSubmodule_iff_symplectic_orth (P : QuadratureSLH ι κ) (x : ι ⊕ ι → ℝ) :
    x ∈ Matrix.unobservableSubmodule (realSysA P) P.C ↔
      ∀ y ∈ Matrix.reachableSubmodule (realSysA P) (realSysB P), y ⬝ᵥ (realJSymp ι *ᵥ x) = 0 := by
  rw [unobservableSubmodule_realSysA_eq, reachableSubmodule_realSysA_eq, ← mem_dotOrthogonal_iff,
    dotOrthogonal_reachableSubmodule_eq_unobservableSubmodule_transpose,
    Matrix.mem_unobservableSubmodule_iff, Matrix.mem_unobservableSubmodule_iff]
  let M := realJSymp ι * P.H; refine forall_congr' fun k ↦ ?_
  have hmat : ((realJSymp ι * P.Cᵀ)ᵀ * Mᵀ ^ k) * realJSymp ι = (-1 : ℝ) ^ k • (P.C * M ^ k) := by
    calc ((realJSymp ι * P.Cᵀ)ᵀ * Mᵀ ^ k) * realJSymp ι
      _ = -(P.C * (realJSymp ι * Mᵀ ^ k) * realJSymp ι) := by simp [transpose_mul, Matrix.mul_assoc]
      _ = (-1 : ℝ) ^ k • (-(P.C * M ^ k * (realJSymp ι * realJSymp ι))) := by
        rw [realJSymp_mul_transpose_pow P k, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
        simp only [Matrix.mul_assoc, M]
      _ = (-1 : ℝ) ^ k • (P.C * M ^ k) := by
        rw [realJSymp_mul_self, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  rw [mulVec_mulVec, hmat, smul_mulVec, smul_eq_zero, or_iff_right (pow_ne_zero k (by norm_num))]
/-- Symplectic dual $\mathbb{J}_\iota x$ of any vector $x \in W_{\bar{c}\bar{o}}$ in the DFS
belongs to $\mathscr{R}^\perp$ (uncontrollable/unobservable observable covector). -/
theorem realJSymp_mulVec_mem_dotOrthogonal_reachable_of_mem_dfs (P : QuadratureSLH ι κ)
    {x : ι ⊕ ι → ℝ} (hx : x ∈ decoherenceFreeSubmodule P) :
    realJSymp ι *ᵥ x ∈ dotOrthogonal (Matrix.reachableSubmodule (realSysA P) (realSysB P)) :=
  mem_dotOrthogonal_iff.mpr ((mem_unobservableSubmodule_iff_symplectic_orth P x).mp
    (decoherenceFreeSubmodule_le_unobservable P hx))
/-- Controllability and observability are equivalent for every quadrature linear quantum system. -/
theorem QuadratureSLH.isControllable_iff_isObservable (P : QuadratureSLH ι κ) :
    P.IsControllable ↔ P.IsObservable := by
  rw [QuadratureSLH.isControllable_iff, Matrix.isControllable_iff_isObservable_transpose_field,
    QuadratureSLH.isObservable_iff, Matrix.isObservable_iff, Matrix.isObservable_iff,
    ← dotOrthogonal_reachableSubmodule_eq_unobservableSubmodule_transpose,
    Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  refine ⟨fun hC x hx ↦ ?_, fun hO z hz ↦ ?_⟩
  · have hJx := hC (realJSymp ι *ᵥ x) ((mem_unobservableSubmodule_iff_symplectic_orth P x).mp hx)
    have h := realJSymp_mulVec_self x; rw [hJx, mulVec_zero, eq_comm, neg_eq_zero] at h; exact h
  · have hJz : realJSymp ι *ᵥ (-(realJSymp ι *ᵥ z)) = z := by
      rw [mulVec_neg, realJSymp_mulVec_self, neg_neg]
    have hxU :=
      (mem_unobservableSubmodule_iff_symplectic_orth P _).mpr (hJz ▸ mem_dotOrthogonal_iff.mp hz)
    rw [← hJz, hO _ hxU, mulVec_zero]
private lemma transpose_eigenpair_of_unobservable_eigenpair (P : QuadratureSLH ι κ) {μ : ℂ}
    {v : ι ⊕ ι → ℂ} (hAv : (realSysA P).map Complex.ofReal *ᵥ v = μ • v)
    (hCv : P.C.map Complex.ofReal *ᵥ v = 0) :
    ((realSysA P)ᵀ.map Complex.ofReal) *ᵥ (jSymp ι *ᵥ v) = (-μ) • (jSymp ι *ᵥ v) ∧
      ((realSysB P)ᵀ.map Complex.ofReal) *ᵥ (jSymp ι *ᵥ v) = 0 := by
  let w := jSymp ι *ᵥ v; have hJw : jSymp ι *ᵥ w = -v := jSymp_mulVec_self v
  have hBw : ((realSysB P)ᵀ.map Complex.ofReal) *ᵥ w = 0 := by
    rw [show (realSysB P)ᵀ = P.Dᵀ * (-realJSymp κ) * P.C * (-realJSymp ι) by
      simp [realSysB_def, realSharpAdjoint_def, transpose_mul, Matrix.mul_assoc]]
    simp only [map_ofReal_mul, map_ofReal_neg, map_ofReal_realJSymp, ← mulVec_mulVec, neg_mulVec,
      hJw, neg_neg, hCv, mulVec_zero]
  have hadd (X Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
      (X + Y).map Complex.ofReal = X.map Complex.ofReal + Y.map Complex.ofReal := by ext; simp
  have hLyap : (realSysA P).map Complex.ofReal * jSymp ι +
      jSymp ι * ((realSysA P)ᵀ.map Complex.ofReal) +
      (realSysB P).map Complex.ofReal * jSymp κ * ((realSysB P)ᵀ.map Complex.ofReal) = 0 := by
    have h := congrArg (·.map Complex.ofReal) (realSysA_mul_realJSymp_add_mul_transpose P)
    rwa [hadd, hadd, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul, map_ofReal_mul,
      map_ofReal_realJSymp, map_ofReal_realJSymp,
      show (0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).map Complex.ofReal = 0 by ext; simp] at h
  have hw0 := congrArg (· *ᵥ w) hLyap
  simp only [add_mulVec, zero_mulVec, ← mulVec_mulVec, hJw, mulVec_neg, hAv, hBw,
    mulVec_zero, add_zero] at hw0
  have hmul := congrArg (jSymp ι *ᵥ ·) (eq_of_neg_add_eq_zero hw0).symm
  rw [jSymp_mulVec_self, mulVec_smul, neg_eq_iff_eq_neg, ← neg_smul] at hmul; exact ⟨hmul, hBw⟩
/-- Every Hurwitz-stable quadrature linear quantum system is both controllable and observable. -/
theorem QuadratureSLH.isControllable_and_isObservable_of_isHurwitzStable {P : QuadratureSLH ι κ}
    (hP : P.IsHurwitzStable) : P.IsControllable ∧ P.IsObservable := by
  have hObs : P.IsObservable := by
    rw [QuadratureSLH.isObservable_iff, Matrix.isObservable_real_iff_pbh]
    intro μ v hv hAv hCv; have hcoe : (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal := rfl
    rw [hcoe] at hAv hCv
    have hμ_neg : μ.re < 0 := (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hP μ v hv
      (by simpa [hcoe] using hAv)
    obtain ⟨hAtw, _⟩ := transpose_eigenpair_of_unobservable_eigenpair P hAv hCv
    have hneg_re : (-μ).re < 0 := (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hP.transpose
      (-μ) (jSymp ι *ᵥ v) (jSymp_mulVec_ne_zero hv) (by simpa [hcoe] using hAtw)
    simp at hneg_re; linarith
  exact ⟨P.isControllable_iff_isObservable.mpr hObs, hObs⟩
omit [DecidableEq ι] [DecidableEq κ] in
private lemma passiveA_eigenpair_re_balance (Ωminus : Matrix ι ι ℂ) (Cminus : Matrix κ ι ℂ)
    (hΩ : Ωminus.IsHermitian) {lam : ℂ} {u : ι → ℂ} (hAu : passiveA Ωminus Cminus *ᵥ u = lam • u) :
    2 * lam.re * (∑ i : ι, ‖u i‖ ^ 2) = -(∑ k : κ, ‖(Cminus *ᵥ u) k‖ ^ 2) := by
  let A₀ := passiveA Ωminus Cminus
  have hsumA : A₀ + A₀ᴴ = -(Cminusᴴ * Cminus) := by
    dsimp [A₀]; rw [passiveA_unfold]; simp only [conjTranspose_sub, conjTranspose_smul,
      conjTranspose_mul, conjTranspose_conjTranspose, hΩ.eq]; ext; simp; ring
  have hcomb : (lam + star lam) * (star u ⬝ᵥ u) = -(star (Cminus *ᵥ u) ⬝ᵥ (Cminus *ᵥ u)) := by
    calc (lam + star lam) * (star u ⬝ᵥ u) = star u ⬝ᵥ ((A₀ + A₀ᴴ) *ᵥ u) := by
          rw [add_mulVec, dotProduct_add, star_dotProduct_conjTranspose_mulVec A₀ᴴ u u,
            conjTranspose_conjTranspose, hAu, star_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, add_mul]
      _ = -(star (Cminus *ᵥ u) ⬝ᵥ (Cminus *ᵥ u)) := by
        rw [hsumA, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
          star_dotProduct_conjTranspose_mulVec, conjTranspose_conjTranspose]
  have hnu : star u ⬝ᵥ u = ((∑ i : ι, ‖u i‖ ^ 2 : ℝ) : ℂ) := by simp [dotProduct, Complex.conj_mul']
  have hnc : star (Cminus *ᵥ u) ⬝ᵥ (Cminus *ᵥ u) = ((∑ k : κ, ‖(Cminus *ᵥ u) k‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  rw [hnu, hnc] at hcomb; have hre := congrArg Complex.re hcomb
  simp only [Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im] at hre; linarith
private lemma sum_norm_sq_pos_of_ne_zero {n : Type*} [Fintype n] {u : n → ℂ} (hu : u ≠ 0) :
    0 < ∑ i : n, ‖u i‖ ^ 2 :=
  let ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, by simp, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
private lemma exists_passiveA_eigenpair_of_quad_eigenpair {B : BosonicSLH ι κ μ} (hP : B.IsPassive)
    {lam : ℂ} {v : ι ⊕ ι → ℂ} (hv : v ≠ 0)
    (hAv : (realSysA B.toQuadratureSLH).map Complex.ofReal *ᵥ v = lam • v) :
    ∃ (η : ℂ) (u : ι → ℂ), η.re = lam.re ∧ u ≠ 0 ∧ passiveA B.Ωminus B.Cminus *ᵥ u = η • u ∧
      (B.toQuadratureSLH.C.map Complex.ofReal *ᵥ v = 0 → B.Cminus *ᵥ u = 0) := by
  rw [map_ofReal_realSysA_toQuadratureSLH, quadA_unfold] at hAv
  let z : ι ⊕ ι → ℂ := (quadratureUnitary ι)ᴴ *ᵥ v
  have hz_ne : z ≠ 0 := fun hz0 ↦ hv <| by
    simpa [z, mulVec_mulVec] using congrArg (quadratureUnitary ι *ᵥ ·) hz0
  have hAz : sysA B *ᵥ z = lam • z := by
    simpa [z, mulVec_mulVec, Matrix.mul_assoc, mulVec_smul] using
      congrArg ((quadratureUnitary ι)ᴴ *ᵥ ·) hAv
  rw [sysA_eq_doubledUp_passiveA B hP, doubledUp_def, conjMat_zero] at hAz
  let z₁ : ι → ℂ := z ∘ Sum.inl; let z₂ : ι → ℂ := z ∘ Sum.inr
  have hz_elim : Sum.elim z₁ z₂ = z := by ext (i | i) <;> rfl
  simp only [← hz_elim, fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at hAz
  have hCz_imp : B.toQuadratureSLH.C.map Complex.ofReal *ᵥ v = 0 →
      B.Cminus *ᵥ z₁ = 0 ∧ conjMat B.Cminus *ᵥ z₂ = 0 := fun hCv ↦ by
    rw [map_ofReal_toQuadratureSLH_C, quadC_unfold] at hCv
    have hCz : sysC B *ᵥ z = 0 := by
      simpa [z, mulVec_mulVec, Matrix.mul_assoc] using congrArg ((quadratureUnitary κ)ᴴ *ᵥ ·) hCv
    simp only [sysC_def, hP.1, doubledUp_def, conjMat_zero, ← hz_elim, fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add] at hCz
    exact ⟨funext fun k ↦ congrFun hCz (Sum.inl k), funext fun k ↦ congrFun hCz (Sum.inr k)⟩
  by_cases hz₁ : z₁ = 0
  · have hz₂ : z₂ ≠ 0 := fun hz₂0 ↦ hz_ne (by rw [← hz_elim, hz₁, hz₂0]; ext (i | i) <;> rfl)
    refine ⟨star lam, star z₂, by simp, star_ne_zero.mpr hz₂, ?_, fun hCv ↦ ?_⟩
    · have hst := congrArg star (funext fun i ↦ congrFun hAz (Sum.inr i) :
        conjMat (passiveA B.Ωminus B.Cminus) *ᵥ z₂ = lam • z₂)
      ext i; simpa [Matrix.mulVec, dotProduct, conjMat_apply, star_sum, star_mul'] using
        congrFun hst i
    · have hst := congrArg star (hCz_imp hCv).2
      ext k; simpa [Matrix.mulVec, dotProduct, conjMat_apply, star_sum, star_mul'] using
        congrFun hst k
  · exact ⟨lam, z₁, rfl, hz₁, funext fun i ↦ congrFun hAz (Sum.inl i), fun hCv ↦ (hCz_imp hCv).1⟩
private lemma aeval_charpoly_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℝ) (z : ℂ) : Polynomial.aeval z N.charpoly = 0 ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ N.map Complex.ofReal *ᵥ v = z • v := by
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff, show (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal from rfl]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
/-- For a passive bosonic SLH system, Hurwitz stability is equivalent to observability. -/
theorem BosonicSLH.IsPassive.isHurwitzStable_iff_isObservable {B : BosonicSLH ι κ μ}
    (hP : B.IsPassive) : B.toQuadratureSLH.IsHurwitzStable ↔ B.toQuadratureSLH.IsObservable := by
  refine ⟨fun hH ↦ (B.toQuadratureSLH.isControllable_and_isObservable_of_isHurwitzStable hH).2,
    fun hObs ↦ ?_⟩
  rw [QuadratureSLH.isHurwitzStable_iff, Matrix.isHurwitzStable_iff_forall_eigenvector]
  have hcoe : (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal := rfl; intro lam v hv hAv
  obtain ⟨η, u, hre, hu, hAu, _⟩ :=
    exists_passiveA_eigenpair_of_quad_eigenpair hP hv (by simpa [hcoe] using hAv)
  have hbal := passiveA_eigenpair_re_balance B.Ωminus B.Cminus B.hΩminus hAu
  have hu_pos := sum_norm_sq_pos_of_ne_zero hu
  have hCu_nonneg : 0 ≤ ∑ k : κ, ‖(B.Cminus *ᵥ u) k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases lt_or_eq_of_le (by nlinarith : η.re ≤ 0) with hlt | heq0; · linarith
  · exfalso; have hCu_sum : ∑ k : κ, ‖(B.Cminus *ᵥ u) k‖ ^ 2 = 0 := by rw [heq0] at hbal; linarith
    have hCu : B.Cminus *ᵥ u = 0 := funext fun k ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hCu_sum k (Finset.mem_univ k)
    let wm : ι ⊕ ι → ℂ := Sum.elim u 0; let vm : ι ⊕ ι → ℂ := quadratureUnitary ι *ᵥ wm
    have hU : (quadratureUnitary ι)ᴴ *ᵥ vm = wm := by simp [vm, mulVec_mulVec]
    have hvm_ne : vm ≠ 0 := fun h0 ↦ hu <| funext fun i ↦
      congrFun (by simpa [h0] using hU.symm : wm = 0) (Sum.inl i)
    have hA_wm : sysA B *ᵥ wm = η • wm := by
      ext (i | i) <;> simp [sysA_eq_doubledUp_passiveA B hP, doubledUp_def, wm, fromBlocks_mulVec,
        congrFun hAu i]
    have hC_wm : sysC B *ᵥ wm = 0 := by
      ext (k | k) <;> simp [sysC_def, hP.1, doubledUp_def, wm, fromBlocks_mulVec, congrFun hCu k]
    have hA_vm : (realSysA B.toQuadratureSLH).map (algebraMap ℝ ℂ) *ᵥ vm = η • vm := by
      rw [hcoe, map_ofReal_realSysA_toQuadratureSLH, quadA_unfold, Matrix.mul_assoc,
        ← mulVec_mulVec, ← mulVec_mulVec vm, hU, hA_wm, mulVec_smul]
    have hC_vm : B.toQuadratureSLH.C.map (algebraMap ℝ ℂ) *ᵥ vm = 0 := by
      rw [hcoe, map_ofReal_toQuadratureSLH_C, quadC_unfold, Matrix.mul_assoc,
        ← mulVec_mulVec, ← mulVec_mulVec vm, hU, hC_wm, mulVec_zero]
    exact (Matrix.isObservable_real_iff_pbh.mp hObs) η vm hvm_ne hA_vm hC_vm
/-- For a passive bosonic SLH system, Hurwitz stability is equivalent to controllability. -/
theorem BosonicSLH.IsPassive.isHurwitzStable_iff_isControllable {B : BosonicSLH ι κ μ}
    (hP : B.IsPassive) : B.toQuadratureSLH.IsHurwitzStable ↔ B.toQuadratureSLH.IsControllable :=
  hP.isHurwitzStable_iff_isObservable.trans B.toQuadratureSLH.isControllable_iff_isObservable.symm
/-- Passive Hurwitz stability is equivalent to controllability and observability. -/
theorem BosonicSLH.IsPassive.isHurwitzStable_iff_isControllable_and_isObservable
    {B : BosonicSLH ι κ μ} (hP : B.IsPassive) : B.toQuadratureSLH.IsHurwitzStable ↔
      B.toQuadratureSLH.IsControllable ∧ B.toQuadratureSLH.IsObservable :=
  ⟨B.toQuadratureSLH.isControllable_and_isObservable_of_isHurwitzStable, fun h ↦
    hP.isHurwitzStable_iff_isObservable.mpr h.2⟩
/-- On $\ker \mathbb{C}$, complexified `realSysA P` acts as $\mathbb{J}_\iota \mathbb{H}$. -/
theorem map_ofReal_realSysA_mulVec_eq_of_C_mulVec_eq_zero (P : QuadratureSLH ι κ)
    {v : ι ⊕ ι → ℂ} (hCv : P.C.map Complex.ofReal *ᵥ v = 0) :
    (realSysA P).map Complex.ofReal *ᵥ v = ((realJSymp ι * P.H).map Complex.ofReal) *ᵥ v := by
  have hsub : (realSysA P).map Complex.ofReal = (realJSymp ι * P.H).map Complex.ofReal -
      (1 / 2 : ℂ) • ((realSharpAdjoint P.C).map Complex.ofReal * P.C.map Complex.ofReal) := by
    rw [realSysA_def, map_ofReal_sub_half_smul, map_ofReal_mul, map_ofReal_mul]
  rw [hsub, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hCv, mulVec_zero, smul_zero, sub_zero]
/-- Unobservable eigenvalues of `realSysA P` appear in opposite-sign pairs in its charpoly. -/
theorem aeval_neg_charpoly_realSysA_of_unobservable_eigenpair (P : QuadratureSLH ι κ)
    {lam : ℂ} {v : ι ⊕ ι → ℂ} (hv : v ≠ 0) (hAv : (realSysA P).map Complex.ofReal *ᵥ v = lam • v)
    (hCv : P.C.map Complex.ofReal *ᵥ v = 0) :
    Polynomial.aeval (-lam) (realSysA P).charpoly = 0 := by
  rw [← Matrix.charpoly_transpose (realSysA P), aeval_charpoly_eq_zero_iff]
  exact ⟨jSymp ι *ᵥ v, jSymp_mulVec_ne_zero hv,
    (transpose_eigenpair_of_unobservable_eigenpair P hAv hCv).1⟩
/-- Hamiltonian spectral reflection symmetry of `(realJSymp ι * P.H).charpoly`. -/
theorem aeval_neg_charpoly_realJSymp_mul_H_iff (P : QuadratureSLH ι κ) (lam : ℂ) :
    Polynomial.aeval (-lam) (realJSymp ι * P.H).charpoly = 0 ↔
      Polynomial.aeval lam (realJSymp ι * P.H).charpoly = 0 := by
  let P₀ : QuadratureSLH ι ι := ⟨P.H, 0, 1, P.hH, isRealSymplecticMat_one⟩
  have hA₀ : realSysA P₀ = realJSymp ι * P.H := by simp [realSysA_def, P₀]
  have himp : ∀ z : ℂ, Polynomial.aeval z (realJSymp ι * P.H).charpoly = 0 →
      Polynomial.aeval (-z) (realJSymp ι * P.H).charpoly = 0 := fun z hz ↦ by
    rw [← hA₀] at hz ⊢; obtain ⟨v, hv, hAv⟩ := (aeval_charpoly_eq_zero_iff _ z).mp hz
    exact aeval_neg_charpoly_realSysA_of_unobservable_eigenpair P₀ hv hAv
      (by simp [P₀, show (0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).map Complex.ofReal = 0 by ext; simp])
  exact ⟨fun h ↦ by simpa using himp (-lam) h, himp lam⟩
/-- When $\mathbb{H} \succeq 0$, unobservable complex eigenvalues lie on the imaginary axis. -/
theorem re_eq_zero_of_unobservable_eigenpair_of_posSemidef (P : QuadratureSLH ι κ)
    (hH : P.H.PosSemidef) {lam : ℂ} {v : ι ⊕ ι → ℂ} (hv : v ≠ 0)
    (hAv : (realSysA P).map Complex.ofReal *ᵥ v = lam • v)
    (hCv : P.C.map Complex.ofReal *ᵥ v = 0) : lam.re = 0 := by
  have hJHv := (map_ofReal_realSysA_mulVec_eq_of_C_mulVec_eq_zero P hCv).symm.trans hAv
  let x : ι ⊕ ι → ℝ := fun i ↦ (v i).re; let y : ι ⊕ ι → ℝ := fun i ↦ (v i).im
  have hre_M : ∀ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ,
      (fun i ↦ ((M.map Complex.ofReal *ᵥ v) i).re) = M *ᵥ x := fun M ↦ funext fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, x]
  have him_M : ∀ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ,
      (fun i ↦ ((M.map Complex.ofReal *ᵥ v) i).im) = M *ᵥ y := fun M ↦ funext fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Complex.im_sum, y]
  have hre_eq : realJSymp ι *ᵥ (P.H *ᵥ x) = lam.re • x - lam.im • y := by
    rw [mulVec_mulVec, ← hre_M, hJHv]; ext i; simp [x, y]
  have him_eq : realJSymp ι *ᵥ (P.H *ᵥ y) = lam.im • x + lam.re • y := by
    rw [mulVec_mulVec, ← him_M, hJHv]; ext i; simp [x, y, add_comm]
  by_cases hxy : P.H *ᵥ x = 0 ∧ P.H *ᵥ y = 0
  · have h0 : (realJSymp ι * P.H).map Complex.ofReal *ᵥ v = 0 := funext fun i ↦ Complex.ext
      (by rw [congrFun (hre_M _) i, ← mulVec_mulVec, hxy.1, mulVec_zero]; rfl)
      (by rw [congrFun (him_M _) i, ← mulVec_mulVec, hxy.2, mulVec_zero]; rfl)
    rcases smul_eq_zero.mp (hJHv.symm.trans h0) with rfl | hv0; · simp
    · exact absurd hv0 hv
  · have hnn (z : ι ⊕ ι → ℝ) : 0 ≤ z ⬝ᵥ (P.H *ᵥ z) := by simpa using hH.dotProduct_mulVec_nonneg z
    have hpos : ∀ z : ι ⊕ ι → ℝ, P.H *ᵥ z ≠ 0 → 0 < z ⬝ᵥ (P.H *ᵥ z) := fun z hz ↦
      lt_of_le_of_ne (hnn z)
        (Ne.symm fun h0 ↦ hz (hH.dotProduct_mulVec_zero_iff.mp (by simpa using h0)))
    have hq_pos : 0 < x ⬝ᵥ (P.H *ᵥ x) + y ⬝ᵥ (P.H *ᵥ y) := (not_and_or.mp hxy).elim
      (fun hx ↦ add_pos_of_pos_of_nonneg (hpos x hx) (hnn y))
      (fun hy ↦ add_pos_of_nonneg_of_pos (hnn x) (hpos y hy))
    have hJ0 : ∀ w : ι ⊕ ι → ℝ, w ⬝ᵥ (realJSymp ι *ᵥ w) = 0 := fun w ↦ by
      have h := mulVec_dotProduct (realJSymp ι) w w
      rw [realJSymp_transpose, neg_mulVec, dotProduct_neg, dotProduct_comm (realJSymp ι *ᵥ w)] at h
      linarith
    have hs : (P.H *ᵥ y) ⬝ᵥ x = (P.H *ᵥ x) ⬝ᵥ y := by rw [mulVec_dotProduct, P.hH, dotProduct_comm]
    have h1 := congrArg ((P.H *ᵥ x) ⬝ᵥ ·) hre_eq; have h2 := congrArg ((P.H *ᵥ y) ⬝ᵥ ·) him_eq
    rw [hJ0, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (P.H *ᵥ x) x] at h1
    rw [hJ0, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hs,
      dotProduct_comm (P.H *ᵥ y) y] at h2; nlinarith
/-- Passive unobservable complex eigenvalues lie on the imaginary axis (`lam.re = 0`). -/
theorem re_eq_zero_of_passive_unobservable_eigenpair (B : BosonicSLH ι κ μ) (hP : B.IsPassive)
    {lam : ℂ} {v : ι ⊕ ι → ℂ} (hv : v ≠ 0)
    (hAv : (realSysA B.toQuadratureSLH).map Complex.ofReal *ᵥ v = lam • v)
    (hCv : B.toQuadratureSLH.C.map Complex.ofReal *ᵥ v = 0) : lam.re = 0 := by
  obtain ⟨η, u, hre, hu, hAu, hCu_imp⟩ := exists_passiveA_eigenpair_of_quad_eigenpair hP hv hAv
  have hbal := passiveA_eigenpair_re_balance B.Ωminus B.Cminus B.hΩminus hAu
  have hpos := sum_norm_sq_pos_of_ne_zero hu; rw [hCu_imp hCv] at hbal
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, neg_zero] at hbal; nlinarith
/-- Active `Fin 1` squeezing witness: uncontrollable, unobservable, with real eigenvalue $1$. -/
theorem exists_active_uncontrollable_unobservable_real_pole_ne_zero :
    ∃ (B : BosonicSLH (Fin 1) (Fin 1) (Fin 1)) (v : Fin 1 ⊕ Fin 1 → ℝ), v ≠ 0 ∧
      Matrix.reachableSubmodule (realSysA B.toQuadratureSLH) (realSysB B.toQuadratureSLH) = ⊥ ∧
      Matrix.unobservableSubmodule (realSysA B.toQuadratureSLH) B.toQuadratureSLH.C = ⊤ ∧
      v ∈ uncontrollableUnobservableSubmodule B.toQuadratureSLH ∧
      realSysA B.toQuadratureSLH *ᵥ v = (1 : ℝ) • v ∧ (1 : ℂ).re ≠ 0 := by
  let B : BosonicSLH (Fin 1) (Fin 1) (Fin 1) :=
    ⟨0, 1, 0, 0, 1, 0, isHermitian_zero, transpose_one, by simp, by simp⟩
  let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim 1 (-1)
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 (Sum.inl 0); simp [v] at h
  have hC0 : B.toQuadratureSLH.C = 0 := map_ofReal_injective <| by
    dsimp only; rw [map_ofReal_toQuadratureSLH_C, quadC_eq_fromBlocks]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [B]
  have hH : B.toQuadratureSLH.H = fromBlocks 1 0 0 (-1) := map_ofReal_injective <| by
    dsimp only; rw [map_ofReal_toQuadratureSLH_H, quadH_unfold, omegaMat_def,
      quadratureUnitary_doubledUp_conjTranspose]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [B]
  have hA : realSysA B.toQuadratureSLH = fromBlocks 0 (-1) (-1) 0 := by
    rw [realSysA_def, hC0, hH, realJSymp_def, realSharpAdjoint_zero, Matrix.zero_mul, smul_zero,
      sub_zero, fromBlocks_multiply]; simp
  have hreach : Matrix.reachableSubmodule (realSysA B.toQuadratureSLH)
      (realSysB B.toQuadratureSLH) = ⊥ := by
    rw [Matrix.reachableSubmodule_def, realSysB_def, hC0]; simp
  have hunobs : Matrix.unobservableSubmodule (realSysA B.toQuadratureSLH)
      B.toQuadratureSLH.C = ⊤ := eq_top_iff.mpr fun _ _ ↦
    Matrix.mem_unobservableSubmodule_iff.mpr fun _ ↦ by rw [hC0]; simp
  have hv_mem : v ∈ uncontrollableUnobservableSubmodule B.toQuadratureSLH := by
    rw [mem_decoherenceFreeSubmodule_iff, hreach, hunobs]
    exact ⟨Submodule.mem_top, fun y hy ↦ by rw [bot_inf_eq, Submodule.mem_bot] at hy; simp [hy]⟩
  have hAv : realSysA B.toQuadratureSLH *ᵥ v = (1 : ℝ) • v := by
    rw [hA]; ext (i | i) <;> fin_cases i <;> simp [v, Matrix.mulVec, dotProduct]
  exact ⟨B, v, hv_ne, hreach, hunobs, hv_mem, hAv, by simp⟩

end Papers.arxiv_2205_04080
