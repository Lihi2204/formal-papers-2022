module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, "A cohomological study of
   modified Rota-Baxter algebras", arXiv:2207.02273, https://arxiv.org/abs/2207.02273. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02273.Cohomology
public import PaperLib.Algebra.Lie.Frobenius.Rigidity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Formal Deformations and Rigidity of Modified Rota–Baxter Algebras

This module formalizes Section 4 ("Deformations of modified Rota-Baxter algebras") of Apurba Das,
*A cohomological study of modified Rota-Baxter algebras* (`arXiv:2207.02273v1`, lines 715–823), on
the canonical formal power-series carriers `FormalSeriesModule` over `k⟦X⟧` from
`PaperLib.Algebra.Lie.Frobenius.Deformation` and `Rigidity`, under standard Lean axioms:

1. **Formal one-parameter deformations** (`main.tex`, lines 720–740):
   `IsFormalMRBADeformation`, `FormalMRBADeformation`, `DeformedAlgebra` (bundled associative
   `k⟦X⟧`-algebra with modified Rota–Baxter operator of weight `PowerSeries.C κ`), and the
   coefficientwise equivalence `isFormalMRBADeformation_iff_coeff`.
2. **Infinitesimal 2-cocycle** (`main.tex`, lines 743–756):
   `FormalMRBADeformation.infinitesimal`, `infinitesimal_mem_cocycles`, `infinitesimalClass`.
3. **Equivalence of formal deformations** (`main.tex`, lines 758–791):
   `IsFormalMRBAEquiv`, `FormalMRBADeformation.Equiv`, `equiv_iff_coeff`, and invariance of the
   infinitesimal cohomology class `infinitesimalClass_eq_of_equiv`.
4. **Trivial deformation and rigidity** (`main.tex`, lines 796–823):
   `FormalMRBADeformation.trivial`, `IsRigid`, and
   `isRigid_of_subsingleton_adjointMRBACohomology_two` ($H^2_{\mathrm{mRBA}}((A, R), (A, R)) = 0
   \implies (A, R)$ is rigid).
5. **Non-vacuity and concrete benchmarks**:
   `adjointMRBACohomology_two_prodSign_subsingleton`, `isRigid_prodSignModifiedOp`, and an
   explicit nontrivial formal deformation of `prodSignModifiedOp ℚ`.

Minor typographical slips in `main.tex` (line 739 printing `R_j(b)` for `R_k(b)` in the
`i + j + k = n` sum, and line 745 printing `μ_n` for `μ_1`) are formalized cleanly as
`Rseq q.2 b` and `μ 1`.
-/

public section

namespace Papers.arxiv_2207_02273

open FormalSeriesModule
open scoped PowerSeries

universe u v

/-! ### Formal power-series helpers -/

section SeriesHelpers

private lemma coeff_C_smul {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (κ : k) (x : FormalSeriesModule k M) (n : ℕ) :
    ((PowerSeries.C κ : k⟦X⟧) • x).coeff n = κ • x.coeff n := by
  rw [← PowerSeries.algebraMap_eq, algebraMap_smul, coeff_smul_base]

private lemma inl_smul_base {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (c : k) (m : M) :
    inl (R := k) (c • m) = (PowerSeries.C c : k⟦X⟧) • inl (R := k) m := by
  rw [← PowerSeries.algebraMap_eq, algebraMap_smul, map_smul]

private lemma seriesComp_zero {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    (φ ψ : ℕ → (M →ₗ[k] M)) : seriesComp φ ψ 0 = (φ 0).comp (ψ 0) := by
  ext a
  have h := congrArg (fun s : FormalSeriesModule k M ↦ s.coeff 0)
    (LinearMap.congr_fun (seriesLinearMap_comp φ ψ) (inl a))
  rw [LinearMap.comp_apply, coeff_seriesLinearMap, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, coeff_seriesLinearMap_inl, coeff_seriesLinearMap_inl] at h
  exact h.symm

private lemma seriesComp_eq_of_fst_vanish {k M : Type*} [CommRing k] [AddCommGroup M]
    [Module k M] {ψ φ : ℕ → (M →ₗ[k] M)} (hψ0 : ψ 0 = LinearMap.id) {n : ℕ}
    (hψ : ∀ i, 1 ≤ i → i ≤ n → ψ i = 0) : seriesComp ψ φ n = φ n := by
  ext a
  have h := congrArg (fun s : FormalSeriesModule k M ↦ s.coeff n)
    (LinearMap.congr_fun (seriesLinearMap_comp ψ φ) (inl a))
  rw [LinearMap.comp_apply, coeff_seriesLinearMap, coeff_seriesLinearMap_inl] at h
  simp_rw [coeff_seriesLinearMap_inl] at h
  rw [← h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
  · simp [hψ0]
  · intro i hi hi0; rw [Finset.mem_range] at hi; rw [hψ i (by omega) (by omega)]; simp
  · simp

private lemma coeff_seriesLinearMap_congr_series {k M N : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {φ ψ : ℕ → (M →ₗ[k] N)} {x : FormalSeriesModule k M} {N₀ n : ℕ}
    (hn : n ≤ N₀) (hφψ : ∀ m ≤ N₀, φ m = ψ m) :
    (seriesLinearMap φ x).coeff n = (seriesLinearMap ψ x).coeff n := by
  simp only [coeff_seriesLinearMap]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [hφψ ij.1 (by omega)]

private lemma coeff_formalBracket_congr_series {k M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] {μ ν : ℕ → (M →ₗ[k] M →ₗ[k] M)}
    {x y : FormalSeriesModule k M} {N₀ n : ℕ} (hn : n ≤ N₀) (hμν : ∀ m ≤ N₀, μ m = ν m) :
    (formalBracket μ x y).coeff n = (formalBracket ν x y).coeff n := by
  simp only [coeff_formalBracket]
  refine Finset.sum_congr rfl fun pb hpb ↦ Finset.sum_congr rfl fun ia hia ↦ ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpb
  have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hia
  rw [hμν ia.1 (by omega)]

private lemma seriesLinearMap_bilinear_eq_of_inl {k M N P : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
    (B₁ B₂ : FormalSeriesModule k M →ₗ[k⟦X⟧] FormalSeriesModule k N →ₗ[k⟦X⟧]
      FormalSeriesModule k P)
    (hinl : ∀ (a : M) (b : N), B₁ (inl a) (inl b) = B₂ (inl a) (inl b))
    (hlocal : ∀ (x : FormalSeriesModule k M) (y : FormalSeriesModule k N) (n : ℕ),
      (B₁ x y).coeff n = (B₁ (trunc n x) (trunc n y)).coeff n ∧
      (B₂ x y).coeff n = (B₂ (trunc n x) (trunc n y)).coeff n)
    (x : FormalSeriesModule k M) (y : FormalSeriesModule k N) : B₁ x y = B₂ x y := by
  refine FormalSeriesModule.ext fun n ↦ ?_
  have htrunc : B₁ (trunc n x) (trunc n y) = B₂ (trunc n x) (trunc n y) := by
    simp only [trunc_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply, hinl]
  rw [(hlocal x y n).1, (hlocal x y n).2, htrunc]

private lemma seriesLinearMap_unary_eq_of_inl {k M N : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (L₁ L₂ : FormalSeriesModule k M →ₗ[k⟦X⟧] FormalSeriesModule k N)
    (hinl : ∀ a : M, L₁ (inl a) = L₂ (inl a))
    (hlocal : ∀ (x : FormalSeriesModule k M) (n : ℕ),
      (L₁ x).coeff n = (L₁ (trunc n x)).coeff n ∧
      (L₂ x).coeff n = (L₂ (trunc n x)).coeff n)
    (x : FormalSeriesModule k M) : L₁ x = L₂ x := by
  refine FormalSeriesModule.ext fun n ↦ ?_
  have htrunc : L₁ (trunc n x) = L₂ (trunc n x) := by
    simp only [trunc_def, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_smul, hinl]
  rw [(hlocal x n).1, (hlocal x n).2, htrunc]

private lemma coeff_seriesLinearMap_formalBracket_inl_left {k M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (μ : ℕ → (M →ₗ[k] M →ₗ[k] M))
    (φ : ℕ → (M →ₗ[k] M)) (a b : M) (n : ℕ) :
    (formalBracket μ (seriesLinearMap φ (inl a)) (inl b)).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 (φ ij.2 a) b := by
  rw [coeff_formalBracket]
  simp_rw [coeff_seriesLinearMap_inl]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single n]
  · simp
  · intro m hm _; rw [Finset.mem_range] at hm; simp [show n - m ≠ 0 by omega]
  · simp

private lemma coeff_seriesLinearMap_formalBracket_inl_right {k M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (μ : ℕ → (M →ₗ[k] M →ₗ[k] M))
    (φ : ℕ → (M →ₗ[k] M)) (a b : M) (n : ℕ) :
    (formalBracket μ (inl a) (seriesLinearMap φ (inl b))).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 a (φ ij.2 b) := by
  rw [coeff_formalBracket]
  refine Finset.sum_congr rfl fun pb _ ↦ ?_
  rw [coeff_seriesLinearMap_inl, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single pb.1]
  · simp
  · intro m hm _; rw [Finset.mem_range] at hm; simp [show pb.1 - m ≠ 0 by omega]
  · simp

private lemma coeff_formalBracket_three_inl {k M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (μ : ℕ → (M →ₗ[k] M →ₗ[k] M))
    (φ ψ : ℕ → (M →ₗ[k] M)) (a b : M) (n : ℕ) :
    (formalBracket μ (seriesLinearMap φ (inl a)) (seriesLinearMap ψ (inl b))).coeff n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, μ p.1 (φ q.1 a) (ψ q.2 b) := by
  rw [coeff_formalBracket]; simp_rw [coeff_seriesLinearMap_inl]
  exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n (fun i j l ↦ μ i (φ j a) (ψ l b))

private lemma coeff_formalBracket_assoc_left_inl {k M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (μ : ℕ → (M →ₗ[k] M →ₗ[k] M)) (a b c : M) (n : ℕ) :
    (formalBracket μ (formalBracket μ (inl a) (inl b)) (inl c)).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 (μ ij.2 a b) c := by
  rw [coeff_formalBracket, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single n]
  · simp only [Nat.sub_self, coeff_inl, ↓reduceIte, coeff_formalBracket_inl]
  · intro m hm _; rw [Finset.mem_range] at hm; simp [show n - m ≠ 0 by omega]
  · simp

private lemma coeff_formalBracket_assoc_right_inl {k M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (μ : ℕ → (M →ₗ[k] M →ₗ[k] M)) (a b c : M) (n : ℕ) :
    (formalBracket μ (inl a) (formalBracket μ (inl b) (inl c))).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 a (μ ij.2 b c) := by
  rw [coeff_formalBracket]
  refine Finset.sum_congr rfl fun pb _ ↦ ?_
  rw [coeff_formalBracket_inl, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single pb.1]
  · simp
  · intro m hm _; rw [Finset.mem_range] at hm; simp [show pb.1 - m ≠ 0 by omega]
  · simp

private lemma coeff_seriesLinearMap_formalBracket_inl {k M : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] (φ : ℕ → (M →ₗ[k] M))
    (μ : ℕ → (M →ₗ[k] M →ₗ[k] M)) (a b : M) (n : ℕ) :
    (seriesLinearMap φ (formalBracket μ (inl a) (inl b))).coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, φ ij.1 (μ ij.2 a b) := by
  rw [coeff_seriesLinearMap]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [coeff_formalBracket_inl]

end SeriesHelpers

/-! ### Formal one-parameter deformations (`main.tex`, lines 720–740) -/

section FormalDeformationDef

variable {k : Type u} {A : Type v} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] {κ : k}

/-- A pair `(μ, Rseq)` of formal power-series coefficients defines a **formal one-parameter
deformation** of the modified Rota–Baxter algebra `(A, R)` of weight `κ` if `μ 0 = mul`,
`Rseq 0 = R`, `formalBracket μ` is associative on `FormalSeriesModule k A`, and
`seriesLinearMap Rseq` is a modified Rota–Baxter operator of weight `PowerSeries.C κ` with
respect to `formalBracket μ`. -/
structure IsFormalMRBADeformation (R : ModifiedRotaBaxterOp κ A)
    (μ : ℕ → (A →ₗ[k] A →ₗ[k] A)) (Rseq : ℕ → (A →ₗ[k] A)) : Prop where
  /-- Degree-zero multiplication agrees with multiplication on `A`. -/
  mul_zero : μ 0 = LinearMap.mul k A
  /-- Degree-zero operator agrees with `R`. -/
  op_zero : Rseq 0 = R.toLinearMap
  /-- Associativity of the `k⟦X⟧`-bilinear deformed multiplication on `FormalSeriesModule k A`. -/
  mul_assoc : ∀ x y z : FormalSeriesModule k A,
    formalBracket μ (formalBracket μ x y) z = formalBracket μ x (formalBracket μ y z)
  /-- Modified Rota–Baxter identity of weight `PowerSeries.C κ` on `FormalSeriesModule k A`. -/
  op_map_mul_map : ∀ x y : FormalSeriesModule k A,
    formalBracket μ (seriesLinearMap Rseq x) (seriesLinearMap Rseq y) =
      seriesLinearMap Rseq
        (formalBracket μ (seriesLinearMap Rseq x) y +
          formalBracket μ x (seriesLinearMap Rseq y)) +
        (PowerSeries.C κ : k⟦X⟧) • formalBracket μ x y

lemma isFormalMRBADeformation_def (R : ModifiedRotaBaxterOp κ A)
    (μ : ℕ → (A →ₗ[k] A →ₗ[k] A)) (Rseq : ℕ → (A →ₗ[k] A)) :
    IsFormalMRBADeformation R μ Rseq =
      (μ 0 = LinearMap.mul k A ∧ Rseq 0 = R.toLinearMap ∧
        (∀ x y z : FormalSeriesModule k A,
          formalBracket μ (formalBracket μ x y) z = formalBracket μ x (formalBracket μ y z)) ∧
        (∀ x y : FormalSeriesModule k A,
          formalBracket μ (seriesLinearMap Rseq x) (seriesLinearMap Rseq y) =
            seriesLinearMap Rseq
              (formalBracket μ (seriesLinearMap Rseq x) y +
                formalBracket μ x (seriesLinearMap Rseq y)) +
              (PowerSeries.C κ : k⟦X⟧) • formalBracket μ x y)) :=
  propext ⟨fun h ↦ ⟨h.mul_zero, h.op_zero, h.mul_assoc, h.op_map_mul_map⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

@[simp, grind =]
lemma isFormalMRBADeformation_iff (R : ModifiedRotaBaxterOp κ A)
    (μ : ℕ → (A →ₗ[k] A →ₗ[k] A)) (Rseq : ℕ → (A →ₗ[k] A)) :
    IsFormalMRBADeformation R μ Rseq ↔
      μ 0 = LinearMap.mul k A ∧ Rseq 0 = R.toLinearMap ∧
        (∀ x y z : FormalSeriesModule k A,
          formalBracket μ (formalBracket μ x y) z = formalBracket μ x (formalBracket μ y z)) ∧
        (∀ x y : FormalSeriesModule k A,
          formalBracket μ (seriesLinearMap Rseq x) (seriesLinearMap Rseq y) =
            seriesLinearMap Rseq
              (formalBracket μ (seriesLinearMap Rseq x) y +
                formalBracket μ x (seriesLinearMap Rseq y)) +
              (PowerSeries.C κ : k⟦X⟧) • formalBracket μ x y) :=
  ⟨fun h ↦ ⟨h.mul_zero, h.op_zero, h.mul_assoc, h.op_map_mul_map⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Bundled formal one-parameter deformation `(μ_t, R_t)` of `(A, R)` over `k⟦X⟧`. -/
@[ext]
structure FormalMRBADeformation (R : ModifiedRotaBaxterOp κ A) where
  /-- Coefficients `μ_n ∈ Hom_k(A ⊗ A, A)` of the formal multiplication `μ_t`. -/
  μ : ℕ → (A →ₗ[k] A →ₗ[k] A)
  /-- Coefficients `R_n ∈ End_k(A)` of the formal operator `R_t`. -/
  Rseq : ℕ → (A →ₗ[k] A)
  /-- Proof that `(μ, Rseq)` satisfies the formal deformation axioms. -/
  isFormal : IsFormalMRBADeformation R μ Rseq

/-- The deformed modified Rota–Baxter algebra `(A[[t]], μ_t, R_t)` over `k⟦X⟧` attached to a
formal deformation `d : FormalMRBADeformation R`. -/
structure DeformedAlgebra {R : ModifiedRotaBaxterOp κ A} (d : FormalMRBADeformation R) where
  /-- Underlying formal power series in `FormalSeriesModule k A`. -/
  toSeries : FormalSeriesModule k A

namespace DeformedAlgebra

variable {R : ModifiedRotaBaxterOp κ A} {d : FormalMRBADeformation R}

@[ext] theorem ext {x y : DeformedAlgebra d} (h : x.toSeries = y.toSeries) : x = y := by
  cases x; cases y; congr

/-- Constructor `FormalSeriesModule k A → DeformedAlgebra d`. -/
@[expose] def ofSeries (s : FormalSeriesModule k A) : DeformedAlgebra d := ⟨s⟩

@[simp, grind =] lemma toSeries_ofSeries (s : FormalSeriesModule k A) :
    (ofSeries (d := d) s).toSeries = s := by rfl

@[simp, grind =] lemma ofSeries_toSeries (x : DeformedAlgebra d) :
    ofSeries x.toSeries = x := by cases x; rfl

/-- Underlying bijection `DeformedAlgebra d ≃ FormalSeriesModule k A`. -/
@[expose] def toSeriesEquiv (d : FormalMRBADeformation R) :
    DeformedAlgebra d ≃ FormalSeriesModule k A where
  toFun x := x.toSeries
  invFun s := ⟨s⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroup : AddCommGroup (DeformedAlgebra d) := (toSeriesEquiv d).addCommGroup

@[simp] lemma toSeries_zero : (0 : DeformedAlgebra d).toSeries = 0 := by rfl
@[simp] lemma toSeries_add (x y : DeformedAlgebra d) :
    (x + y).toSeries = x.toSeries + y.toSeries := by rfl
@[simp] lemma toSeries_neg (x : DeformedAlgebra d) : (-x).toSeries = -x.toSeries := by rfl
@[simp] lemma toSeries_sub (x y : DeformedAlgebra d) :
    (x - y).toSeries = x.toSeries - y.toSeries := by rfl

noncomputable instance instModulePowerSeries : Module k⟦X⟧ (DeformedAlgebra d) :=
  { toSeriesEquiv d with map_add' _ _ := rfl : DeformedAlgebra d ≃+ FormalSeriesModule k A }.module
    k⟦X⟧

@[simp] lemma toSeries_smul (φ : k⟦X⟧) (x : DeformedAlgebra d) :
    (φ • x).toSeries = φ • x.toSeries := by rfl

noncomputable instance instMul : Mul (DeformedAlgebra d) where
  mul x y := ⟨formalBracket d.μ x.toSeries y.toSeries⟩

@[simp, grind =] lemma toSeries_mul (x y : DeformedAlgebra d) :
    (x * y).toSeries = formalBracket d.μ x.toSeries y.toSeries := by rfl

noncomputable instance instNonUnitalRing : NonUnitalRing (DeformedAlgebra d) where
  __ := instAddCommGroup
  __ := instMul
  left_distrib _ _ _ := ext (by simp [map_add])
  right_distrib _ _ _ := ext (by simp [map_add])
  zero_mul _ := ext (by simp)
  mul_zero _ := ext (by simp)
  mul_assoc x y z := ext (d.isFormal.mul_assoc x.toSeries y.toSeries z.toSeries)

noncomputable instance instIsScalarTowerPowerSeries :
    IsScalarTower k⟦X⟧ (DeformedAlgebra d) (DeformedAlgebra d) where
  smul_assoc _ _ _ := ext (by simp [map_smul])

noncomputable instance instSMulCommClassPowerSeries :
    SMulCommClass k⟦X⟧ (DeformedAlgebra d) (DeformedAlgebra d) where
  smul_comm _ _ _ := ext (by simp [map_smul])

/-- Canonical `k⟦X⟧`-linear equivalence `DeformedAlgebra d ≃ₗ[k⟦X⟧] FormalSeriesModule k A`. -/
noncomputable def linearEquivSeries (d : FormalMRBADeformation R) :
    DeformedAlgebra d ≃ₗ[k⟦X⟧] FormalSeriesModule k A where
  toFun x := x.toSeries
  map_add' := toSeries_add
  map_smul' := toSeries_smul
  invFun s := ⟨s⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma linearEquivSeries_apply (x : DeformedAlgebra d) :
    linearEquivSeries d x = x.toSeries := by rfl

@[simp, grind =] lemma linearEquivSeries_symm_apply (s : FormalSeriesModule k A) :
    (linearEquivSeries d).symm s = ofSeries s := by rfl

/-- The deformed operator `R_t` as a bundled `ModifiedRotaBaxterOp (PowerSeries.C κ)` on
`DeformedAlgebra d`. -/
noncomputable def op (d : FormalMRBADeformation R) :
    ModifiedRotaBaxterOp (PowerSeries.C κ : k⟦X⟧) (DeformedAlgebra d) :=
  ModifiedRotaBaxterOp.ofIsModifiedRotaBaxterOp
    ((linearEquivSeries d).symm.toLinearMap.comp
      ((seriesLinearMap d.Rseq).comp (linearEquivSeries d).toLinearMap))
    (fun x y ↦ ext (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, linearEquivSeries_apply,
        linearEquivSeries_symm_apply, toSeries_ofSeries, toSeries_mul, toSeries_add, toSeries_smul]
      exact d.isFormal.op_map_mul_map x.toSeries y.toSeries))

@[simp, grind =] lemma toSeries_op (d : FormalMRBADeformation R) (x : DeformedAlgebra d) :
    (op d x).toSeries = seriesLinearMap d.Rseq x.toSeries := by rfl

end DeformedAlgebra

/-- A pair `(μ, Rseq)` is a formal one-parameter deformation iff `μ 0 = mul`, `Rseq 0 = R`, and
the associativity and modified Rota–Baxter identities hold on constant series `inl a` for all
`a, b, c : A` (`main.tex`, lines 731–735). -/
theorem isFormalMRBADeformation_iff_inl (R : ModifiedRotaBaxterOp κ A)
    (μ : ℕ → (A →ₗ[k] A →ₗ[k] A)) (Rseq : ℕ → (A →ₗ[k] A)) :
    IsFormalMRBADeformation R μ Rseq ↔
      μ 0 = LinearMap.mul k A ∧ Rseq 0 = R.toLinearMap ∧
        (∀ a b c : A,
          formalBracket μ (formalBracket μ (inl a) (inl b)) (inl c) =
            formalBracket μ (inl a) (formalBracket μ (inl b) (inl c))) ∧
        (∀ a b : A,
          formalBracket μ (seriesLinearMap Rseq (inl a)) (seriesLinearMap Rseq (inl b)) =
            seriesLinearMap Rseq
              (formalBracket μ (seriesLinearMap Rseq (inl a)) (inl b) +
                formalBracket μ (inl a) (seriesLinearMap Rseq (inl b))) +
              (PowerSeries.C κ : k⟦X⟧) • formalBracket μ (inl a) (inl b)) := by
  refine ⟨fun h ↦ ⟨h.mul_zero, h.op_zero, fun a b c ↦ h.mul_assoc _ _ _,
      fun a b ↦ h.op_map_mul_map _ _⟩, fun ⟨h0, hR0, hassoc, hop⟩ ↦ ⟨h0, hR0, ?_, ?_⟩⟩
  · intro x y z
    have hL_bilin (a b : A) (z' : FormalSeriesModule k A) :
        formalBracket μ (formalBracket μ (inl a) (inl b)) z' =
          formalBracket μ (inl a) (formalBracket μ (inl b) z') := by
      refine seriesLinearMap_unary_eq_of_inl (formalBracket μ (formalBracket μ (inl a) (inl b)))
        ((formalBracket μ (inl a)).comp (formalBracket μ (inl b)))
        (fun c ↦ hassoc a b c) (fun w n ↦ ⟨?_, ?_⟩) z'
      · exact coeff_formalBracket_congr_of_le le_rfl (fun _ _ ↦ rfl)
          (fun m hm ↦ (coeff_trunc_of_le hm w).symm)
      · change (formalBracket μ (inl a) (formalBracket μ (inl b) w)).coeff n =
          (formalBracket μ (inl a) (formalBracket μ (inl b) (trunc n w))).coeff n
        exact coeff_formalBracket_congr_of_le le_rfl (fun _ _ ↦ rfl) fun m hm ↦
          coeff_formalBracket_congr_of_le hm (fun _ _ ↦ rfl)
            (fun l hl ↦ (coeff_trunc_of_le hl w).symm)
    refine FormalSeriesModule.ext fun n ↦ ?_
    have h1 : (formalBracket μ (formalBracket μ x y) z).coeff n =
        (formalBracket μ (formalBracket μ (trunc n x) (trunc n y)) z).coeff n :=
      coeff_formalBracket_congr_of_le le_rfl (fun m hm ↦ coeff_formalBracket_congr_of_le hm
        (fun l hl ↦ (coeff_trunc_of_le hl x).symm) (fun l hl ↦ (coeff_trunc_of_le hl y).symm))
        (fun _ _ ↦ rfl)
    have h2 : (formalBracket μ x (formalBracket μ y z)).coeff n =
        (formalBracket μ (trunc n x) (formalBracket μ (trunc n y) z)).coeff n :=
      coeff_formalBracket_congr_of_le le_rfl (fun m hm ↦ (coeff_trunc_of_le hm x).symm)
        fun m hm ↦ coeff_formalBracket_congr_of_le hm (fun l hl ↦ (coeff_trunc_of_le hl y).symm)
          (fun _ _ ↦ rfl)
    have htr : formalBracket μ (formalBracket μ (trunc n x) (trunc n y)) z =
        formalBracket μ (trunc n x) (formalBracket μ (trunc n y) z) := by
      simp only [trunc_def, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, LinearMap.smul_apply, hL_bilin]
    rw [h1, h2, htr]
  · let B₁ : FormalSeriesModule k A →ₗ[k⟦X⟧] FormalSeriesModule k A →ₗ[k⟦X⟧]
        FormalSeriesModule k A :=
      { toFun x :=
          { toFun y := formalBracket μ (seriesLinearMap Rseq x) (seriesLinearMap Rseq y)
            map_add' _ _ := by simp [map_add]
            map_smul' _ _ := by simp [map_smul] }
        map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
        map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [map_smul] }
    let B₂ : FormalSeriesModule k A →ₗ[k⟦X⟧] FormalSeriesModule k A →ₗ[k⟦X⟧]
        FormalSeriesModule k A :=
      { toFun x :=
          { toFun y := seriesLinearMap Rseq
              (formalBracket μ (seriesLinearMap Rseq x) y +
                formalBracket μ x (seriesLinearMap Rseq y)) +
              (PowerSeries.C κ : k⟦X⟧) • formalBracket μ x y
            map_add' _ _ := by simp only [map_add, smul_add]; abel
            map_smul' φ _ := by
              simp only [map_add, map_smul, RingHom.id_apply, smul_add]
              rw [smul_comm (PowerSeries.C κ) φ] }
        map_add' _ _ := LinearMap.ext fun _ ↦ by
          simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, smul_add]; abel
        map_smul' φ _ := LinearMap.ext fun _ ↦ by
          simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
            map_add, map_smul, smul_add]
          rw [smul_comm (PowerSeries.C κ) φ] }
    refine seriesLinearMap_bilinear_eq_of_inl B₁ B₂ hop fun u v n ↦ ⟨?_, ?_⟩
    · dsimp only [B₁, LinearMap.coe_mk, AddHom.coe_mk]
      exact coeff_formalBracket_congr_of_le le_rfl
        (fun m hm ↦ coeff_seriesLinearMap_congr_of_le hm (fun _ _ ↦ rfl)
          (fun l hl ↦ (coeff_trunc_of_le hl u).symm))
        (fun m hm ↦ coeff_seriesLinearMap_congr_of_le hm (fun _ _ ↦ rfl)
          (fun l hl ↦ (coeff_trunc_of_le hl v).symm))
    · dsimp only [B₂, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [coeff_add, coeff_C_smul]
      congr 1
      · refine coeff_seriesLinearMap_congr_of_le le_rfl (fun _ _ ↦ rfl) fun m hm ↦ ?_
        rw [coeff_add, coeff_add]
        congr 1
        · exact coeff_formalBracket_congr_of_le hm
            (fun l hl ↦ coeff_seriesLinearMap_congr_of_le hl (fun _ _ ↦ rfl)
              (fun j hj ↦ (coeff_trunc_of_le hj u).symm))
            (fun l hl ↦ (coeff_trunc_of_le hl v).symm)
        · exact coeff_formalBracket_congr_of_le hm (fun l hl ↦ (coeff_trunc_of_le hl u).symm)
            (fun l hl ↦ coeff_seriesLinearMap_congr_of_le hl (fun _ _ ↦ rfl)
              (fun j hj ↦ (coeff_trunc_of_le hj v).symm))
      · exact congrArg (κ • ·) (coeff_formalBracket_congr_of_le le_rfl
          (fun m hm ↦ (coeff_trunc_of_le hm u).symm) (fun m hm ↦ (coeff_trunc_of_le hm v).symm))

/-- **Coefficientwise characterization** of formal one-parameter deformations (`main.tex`,
lines 736–740): `(μ, Rseq)` is a formal deformation iff `μ 0 = mul`, `Rseq 0 = R`, and the
`t^n` associativity and modified Rota–Baxter identities hold for every `n : ℕ` and `a, b, c : A`. -/
theorem isFormalMRBADeformation_iff_coeff (R : ModifiedRotaBaxterOp κ A)
    (μ : ℕ → (A →ₗ[k] A →ₗ[k] A)) (Rseq : ℕ → (A →ₗ[k] A)) :
    IsFormalMRBADeformation R μ Rseq ↔
      μ 0 = LinearMap.mul k A ∧ Rseq 0 = R.toLinearMap ∧
        (∀ (n : ℕ) (a b c : A),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 (μ ij.2 a b) c =
            ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, μ ij.1 a (μ ij.2 b c)) ∧
        (∀ (n : ℕ) (a b : A),
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, μ p.1 (Rseq q.1 a) (Rseq q.2 b) =
            (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2,
                Rseq p.1 (μ q.1 (Rseq q.2 a) b + μ q.1 a (Rseq q.2 b))) +
            κ • μ n a b) := by
  rw [isFormalMRBADeformation_iff_inl]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · simp_rw [FormalSeriesModule.ext_iff, coeff_formalBracket_assoc_left_inl,
      coeff_formalBracket_assoc_right_inl]
    exact ⟨fun h n a b c ↦ h a b c n, fun h a b c n ↦ h n a b c⟩
  · have hrhs (a b : A) (n : ℕ) :
        (seriesLinearMap Rseq (formalBracket μ (seriesLinearMap Rseq (inl a)) (inl b) +
            formalBracket μ (inl a) (seriesLinearMap Rseq (inl b))) +
          (PowerSeries.C κ : k⟦X⟧) • formalBracket μ (inl a) (inl b)).coeff n =
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2,
              Rseq p.1 (μ q.1 (Rseq q.2 a) b + μ q.1 a (Rseq q.2 b))) +
          κ • μ n a b := by
      rw [coeff_add, coeff_C_smul, coeff_formalBracket_inl, coeff_seriesLinearMap]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [coeff_add, coeff_seriesLinearMap_formalBracket_inl_left,
        coeff_seriesLinearMap_formalBracket_inl_right, ← Finset.sum_add_distrib, map_sum]
    simp_rw [FormalSeriesModule.ext_iff, coeff_formalBracket_three_inl, hrhs]
    exact ⟨fun h n a b ↦ h a b n, fun h a b n ↦ h n a b⟩

end FormalDeformationDef

/-! ### Infinitesimal 2-cocycle and leading cocycle property (`main.tex`, lines 743–756) -/

section Infinitesimal

variable {k : Type u} {A : Type v} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] {κ : k}

private lemma sum_antidiagonal_split_endpoints {M : Type*} [AddCommMonoid M]
    (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℕ → M)
    (hf : ∀ i j, i + j = n → 1 ≤ i → i < n → f i j = 0) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 ij.2 = f 0 n + f n 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
    Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0; rw [Finset.mem_range] at hi; exact hf i (n - i) (by omega) (by omega) hi
  · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim

private lemma sum_triple_antidiagonal_split {M : Type*} [AddCommMonoid M]
    (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℕ → ℕ → M)
    (hf : ∀ i j l, i + j + l = n → i < n → j < n → l < n → f i j l = 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, f p.1 q.1 q.2 =
      f n 0 0 + f 0 n 0 + f 0 0 n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
      Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero]; abel
    · intro j hj hj0; rw [Finset.mem_range] at hj
      exact hf 0 j (n - j) (by omega) (by omega) hj (by omega)
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  · intro i hi hi0; rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    exact hf i q.1 q.2 (by omega) hi (by omega) (by omega)
  · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim

private theorem formalMRBADeformation_leading_mem_cocycles {R : ModifiedRotaBaxterOp κ A}
    (d : FormalMRBADeformation R) {n : ℕ} (hn : 1 ≤ n)
    (hvan : ∀ m, 1 ≤ m → m < n → d.μ m = 0 ∧ d.Rseq m = 0) :
    (((hochschildCochainTwoEquiv k A A).symm (d.μ n),
        (hochschildCochainOneEquiv k A A).symm (d.Rseq n)) :
        MRBACochain R R.adjointBimodule 2) ∈
      mRBACocycles R R.adjointBimodule 2 := by
  rw [mRBATwoCocycle_adjoint_curried_iff]
  obtain ⟨h0, hR0, hassoc, hop⟩ := (isFormalMRBADeformation_iff_coeff R d.μ d.Rseq).mp d.isFormal
  constructor
  · intro a b c
    have ha := hassoc n a b c
    rw [sum_antidiagonal_split_endpoints n hn (fun i j ↦ d.μ i (d.μ j a b) c)
        (fun i _ _ hi1 hin ↦ by rw [(hvan i hi1 hin).1]; rfl),
      sum_antidiagonal_split_endpoints n hn (fun i j ↦ d.μ i a (d.μ j b c))
        (fun i _ _ hi1 hin ↦ by rw [(hvan i hi1 hin).1]; rfl)] at ha
    simp only [h0, LinearMap.mul_apply'] at ha
    have ha' := sub_eq_zero.mpr ha.symm
    convert ha' using 1; abel
  · intro a b
    have ho := hop n a b
    have hL : ∀ i j l, i + j + l = n → i < n → j < n → l < n →
        d.μ i (d.Rseq j a) (d.Rseq l b) = 0 := fun i j l _ hi hj hl ↦ by
      by_cases hi0 : i = 0
      · by_cases hj0 : j = 0
        · rw [(hvan l (by omega) hl).2]; simp
        · rw [(hvan j (by omega) hj).2]; simp
      · rw [(hvan i (by omega) hi).1]; simp
    have hR : ∀ i j l, i + j + l = n → i < n → j < n → l < n →
        d.Rseq i (d.μ j (d.Rseq l a) b + d.μ j a (d.Rseq l b)) = 0 := fun i j l _ hi hj hl ↦ by
      by_cases hi0 : i = 0
      · by_cases hj0 : j = 0
        · rw [(hvan l (by omega) hl).2]; simp
        · rw [(hvan j (by omega) hj).1]; simp
      · rw [(hvan i (by omega) hi).2]; simp
    rw [sum_triple_antidiagonal_split n hn _ hL, sum_triple_antidiagonal_split n hn _ hR] at ho
    simp only [h0, hR0, LinearMap.mul_apply', ModifiedRotaBaxterOp.toLinearMap_apply] at ho
    rw [map_add R (d.Rseq n a * b)] at ho
    have ho' := sub_eq_zero.mpr ho
    convert ho' using 1; abel

/-- The **infinitesimal** `(μ₁, R₁) ∈ C²_mRBA((A, R), (A, R))` of a formal one-parameter
deformation `d = (μ_t, R_t)` (`main.tex`, lines 743–756). -/
def FormalMRBADeformation.infinitesimal {R : ModifiedRotaBaxterOp κ A}
    (d : FormalMRBADeformation R) : MRBACochain R R.adjointBimodule 2 :=
  ((hochschildCochainTwoEquiv k A A).symm (d.μ 1),
    (hochschildCochainOneEquiv k A A).symm (d.Rseq 1))

lemma FormalMRBADeformation.infinitesimal_def {R : ModifiedRotaBaxterOp κ A}
    (d : FormalMRBADeformation R) :
    d.infinitesimal =
      ((hochschildCochainTwoEquiv k A A).symm (d.μ 1),
        (hochschildCochainOneEquiv k A A).symm (d.Rseq 1)) := by rfl

/-- The infinitesimal `(μ₁, R₁)` of any formal deformation is a modified Rota–Baxter `2`-cocycle
(`main.tex`, lines 753–756). -/
theorem FormalMRBADeformation.infinitesimal_mem_cocycles {R : ModifiedRotaBaxterOp κ A}
    (d : FormalMRBADeformation R) :
    d.infinitesimal ∈ mRBACocycles R R.adjointBimodule 2 :=
  formalMRBADeformation_leading_mem_cocycles d le_rfl fun _ hm1 hmlt ↦ by omega

/-- Cohomology class `[μ₁, R₁] ∈ H²_mRBA((A, R), (A, R))` of the infinitesimal of `d`. -/
def FormalMRBADeformation.infinitesimalClass {R : ModifiedRotaBaxterOp κ A}
    (d : FormalMRBADeformation R) : AdjointMRBACohomology R 2 :=
  HmRBA.mk R R.adjointBimodule 2 ⟨d.infinitesimal, d.infinitesimal_mem_cocycles⟩

lemma FormalMRBADeformation.infinitesimalClass_def {R : ModifiedRotaBaxterOp κ A}
    (d : FormalMRBADeformation R) :
    d.infinitesimalClass =
      HmRBA.mk R R.adjointBimodule 2 ⟨d.infinitesimal, d.infinitesimal_mem_cocycles⟩ := by rfl

end Infinitesimal

/-! ### Equivalence of formal deformations (`main.tex`, lines 758–791) -/

section DeformationEquiv

variable {k : Type u} {A : Type v} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] {κ : k}

/-- Predicate asserting that `φ_t = id + ∑_{i ≥ 1} φ_i t^i` defines a formal isomorphism of
modified Rota–Baxter deformations from `d` to `d'` (`main.tex`, lines 758–767). -/
structure IsFormalMRBAEquiv {R : ModifiedRotaBaxterOp κ A}
    (d d' : FormalMRBADeformation R) (φ : ℕ → (A →ₗ[k] A)) : Prop where
  /-- Degree-zero map is the identity on `A`. -/
  zero_eq : φ 0 = LinearMap.id
  /-- Intertwining of deformed multiplications on `FormalSeriesModule k A`. -/
  map_mul : ∀ x y : FormalSeriesModule k A,
    seriesLinearMap φ (formalBracket d.μ x y) =
      formalBracket d'.μ (seriesLinearMap φ x) (seriesLinearMap φ y)
  /-- Intertwining of deformed operators on `FormalSeriesModule k A`. -/
  map_op : ∀ x : FormalSeriesModule k A,
    seriesLinearMap φ (seriesLinearMap d.Rseq x) =
      seriesLinearMap d'.Rseq (seriesLinearMap φ x)

/-- Promote a formal deformation equivalence `h : IsFormalMRBAEquiv d d' φ` to a bundled
`ModifiedRotaBaxterEquiv` between `DeformedAlgebra d` and `DeformedAlgebra d'` over `k⟦X⟧`. -/
noncomputable def IsFormalMRBAEquiv.toModifiedRotaBaxterEquiv {R : ModifiedRotaBaxterOp κ A}
    {d d' : FormalMRBADeformation R} {φ : ℕ → (A →ₗ[k] A)}
    (h : IsFormalMRBAEquiv d d' φ) :
    ModifiedRotaBaxterEquiv (DeformedAlgebra.op d).toLinearMap
      (DeformedAlgebra.op d').toLinearMap where
  __ := (DeformedAlgebra.linearEquivSeries d).trans
    ((seriesLinearEquiv φ h.zero_eq).trans (DeformedAlgebra.linearEquivSeries d').symm)
  map_mul' x y := DeformedAlgebra.ext (by
    simp only [DeformedAlgebra.toSeries_mul]
    exact h.map_mul x.toSeries y.toSeries)
  map_op' x := DeformedAlgebra.ext (h.map_op x.toSeries).symm

/-- Coefficientwise characterization of `IsFormalMRBAEquiv d d' φ` (`main.tex`,
lines 769–773). -/
theorem isFormalMRBAEquiv_iff_coeff {R : ModifiedRotaBaxterOp κ A}
    (d d' : FormalMRBADeformation R) (φ : ℕ → (A →ₗ[k] A)) :
    IsFormalMRBAEquiv d d' φ ↔
      φ 0 = LinearMap.id ∧
        (∀ (n : ℕ) (a b : A),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, φ ij.1 (d.μ ij.2 a b) =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, d'.μ p.1 (φ q.1 a) (φ q.2 b)) ∧
        (∀ (n : ℕ) (a : A),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, φ ij.1 (d.Rseq ij.2 a) =
            ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, d'.Rseq ij.1 (φ ij.2 a)) := by
  constructor
  · intro h
    refine ⟨h.zero_eq, fun n a b ↦ ?_, fun n a ↦ ?_⟩
    · have hm := congrArg (fun s : FormalSeriesModule k A ↦ s.coeff n) (h.map_mul (inl a) (inl b))
      simpa only [coeff_seriesLinearMap_formalBracket_inl, coeff_formalBracket_three_inl] using hm
    · have ho := congrArg (fun s : FormalSeriesModule k A ↦ s.coeff n) (h.map_op (inl a))
      rw [coeff_seriesLinearMap, coeff_seriesLinearMap] at ho
      simp only [coeff_seriesLinearMap_inl] at ho
      exact ho
  · rintro ⟨h0, hmul, hop⟩
    refine ⟨h0, ?_, ?_⟩
    · let B₁ : FormalSeriesModule k A →ₗ[k⟦X⟧] FormalSeriesModule k A →ₗ[k⟦X⟧]
          FormalSeriesModule k A :=
        { toFun x := (seriesLinearMap φ).comp (formalBracket d.μ x)
          map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
          map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [map_smul] }
      let B₂ : FormalSeriesModule k A →ₗ[k⟦X⟧] FormalSeriesModule k A →ₗ[k⟦X⟧]
          FormalSeriesModule k A :=
        { toFun x :=
            { toFun y := formalBracket d'.μ (seriesLinearMap φ x) (seriesLinearMap φ y)
              map_add' _ _ := by simp [map_add]
              map_smul' _ _ := by simp [map_smul] }
          map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
          map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [map_smul] }
      intro x y
      refine seriesLinearMap_bilinear_eq_of_inl B₁ B₂ (fun a b ↦ FormalSeriesModule.ext fun n ↦ by
        dsimp only [B₁, B₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [coeff_seriesLinearMap_formalBracket_inl, coeff_formalBracket_three_inl]
        exact hmul n a b) (fun u v n ↦ ?_) x y
      constructor
      · dsimp only [B₁, LinearMap.comp_apply]
        refine coeff_seriesLinearMap_congr_of_le le_rfl (fun _ _ ↦ rfl) fun k hk ↦ ?_
        exact coeff_formalBracket_congr_of_le hk
          (fun l hl ↦ (coeff_trunc_of_le hl u).symm)
          (fun l hl ↦ (coeff_trunc_of_le hl v).symm)
      · dsimp only [B₂, LinearMap.coe_mk, AddHom.coe_mk]
        exact coeff_formalBracket_congr_of_le le_rfl
          (fun k hk ↦ coeff_seriesLinearMap_congr_of_le hk (fun _ _ ↦ rfl)
            (fun l hl ↦ (coeff_trunc_of_le hl u).symm))
          (fun k hk ↦ coeff_seriesLinearMap_congr_of_le hk (fun _ _ ↦ rfl)
            (fun l hl ↦ (coeff_trunc_of_le hl v).symm))
    · let L₁ : FormalSeriesModule k A →ₗ[k⟦X⟧] FormalSeriesModule k A :=
        (seriesLinearMap φ).comp (seriesLinearMap d.Rseq)
      let L₂ : FormalSeriesModule k A →ₗ[k⟦X⟧] FormalSeriesModule k A :=
        (seriesLinearMap d'.Rseq).comp (seriesLinearMap φ)
      refine seriesLinearMap_unary_eq_of_inl L₁ L₂ (fun a ↦ FormalSeriesModule.ext fun n ↦ by
        dsimp only [L₁, L₂, LinearMap.comp_apply]
        rw [coeff_seriesLinearMap, coeff_seriesLinearMap]
        simp only [coeff_seriesLinearMap_inl]
        exact hop n a) fun u n ↦ ?_
      constructor
      · dsimp only [L₁, LinearMap.comp_apply]
        exact coeff_seriesLinearMap_congr_of_le le_rfl (fun _ _ ↦ rfl)
          (fun k hk ↦ coeff_seriesLinearMap_congr_of_le hk (fun _ _ ↦ rfl)
            (fun l hl ↦ (coeff_trunc_of_le hl u).symm))
      · dsimp only [L₂, LinearMap.comp_apply]
        exact coeff_seriesLinearMap_congr_of_le le_rfl (fun _ _ ↦ rfl)
          (fun k hk ↦ coeff_seriesLinearMap_congr_of_le hk (fun _ _ ↦ rfl)
            (fun l hl ↦ (coeff_trunc_of_le hl u).symm))

/-- Two formal deformations `d` and `d'` of `(A, R)` are **equivalent** if there exists a formal
isomorphism `φ_t = id + ∑_{i ≥ 1} φ_i t^i` between them (`main.tex`, lines 758–767). -/
def FormalMRBADeformation.Equiv {R : ModifiedRotaBaxterOp κ A}
    (d d' : FormalMRBADeformation R) : Prop :=
  ∃ φ : ℕ → (A →ₗ[k] A), IsFormalMRBAEquiv d d' φ

lemma FormalMRBADeformation.equiv_def {R : ModifiedRotaBaxterOp κ A}
    (d d' : FormalMRBADeformation R) :
    d.Equiv d' = ∃ φ : ℕ → (A →ₗ[k] A), IsFormalMRBAEquiv d d' φ := by rfl

/-- Coefficientwise characterization of `FormalMRBADeformation.Equiv` (`main.tex`,
lines 769–773). -/
theorem FormalMRBADeformation.equiv_iff_coeff {R : ModifiedRotaBaxterOp κ A}
    (d d' : FormalMRBADeformation R) :
    d.Equiv d' ↔
      ∃ φ : ℕ → (A →ₗ[k] A), φ 0 = LinearMap.id ∧
        (∀ (n : ℕ) (a b : A),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, φ ij.1 (d.μ ij.2 a b) =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, d'.μ p.1 (φ q.1 a) (φ q.2 b)) ∧
        (∀ (n : ℕ) (a : A),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, φ ij.1 (d.Rseq ij.2 a) =
            ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, d'.Rseq ij.1 (φ ij.2 a)) :=
  exists_congr fun φ ↦ isFormalMRBAEquiv_iff_coeff d d' φ

namespace FormalMRBADeformation.Equiv

variable {R : ModifiedRotaBaxterOp κ A}

theorem refl (d : FormalMRBADeformation R) : d.Equiv d :=
  ⟨seriesId, seriesId_zero, fun x y ↦ by simp, fun x ↦ by simp⟩

theorem symm {d d' : FormalMRBADeformation R} (h : d.Equiv d') : d'.Equiv d := by
  obtain ⟨φ, hφ⟩ := h
  have hcancel : ∀ u : FormalSeriesModule k A,
      seriesLinearMap φ (seriesLinearMap (seriesInv φ) u) = u :=
    (seriesLinearEquiv φ hφ.zero_eq).apply_symm_apply
  have hinv : ∀ u : FormalSeriesModule k A,
      seriesLinearMap (seriesInv φ) (seriesLinearMap φ u) = u :=
    (seriesLinearEquiv φ hφ.zero_eq).symm_apply_apply
  refine ⟨seriesInv φ, seriesInv_zero φ, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [← hinv (formalBracket d.μ (seriesLinearMap (seriesInv φ) x)
        (seriesLinearMap (seriesInv φ) y)), hφ.map_mul, hcancel, hcancel]
  · rw [← hinv (seriesLinearMap d.Rseq (seriesLinearMap (seriesInv φ) x)), hφ.map_op, hcancel]

theorem trans {d₁ d₂ d₃ : FormalMRBADeformation R}
    (h₁₂ : d₁.Equiv d₂) (h₂₃ : d₂.Equiv d₃) : d₁.Equiv d₃ := by
  obtain ⟨φ, hφ⟩ := h₁₂
  obtain ⟨ψ, hψ⟩ := h₂₃
  refine ⟨seriesComp ψ φ, ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [seriesComp_zero, hψ.zero_eq, hφ.zero_eq, LinearMap.id_comp]
  · rw [← seriesLinearMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, hφ.map_mul, hψ.map_mul]
  · rw [← seriesLinearMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      hφ.map_op, hψ.map_op]

theorem equivalence (R : ModifiedRotaBaxterOp κ A) :
    _root_.Equivalence (FormalMRBADeformation.Equiv (R := R)) :=
  ⟨refl, symm, trans⟩

end FormalMRBADeformation.Equiv

/-- **Cohomological invariance of the infinitesimal** (`main.tex`, lines 789–791): equivalent
formal one-parameter deformations determine the same cohomology class in
$H^2_{\mathrm{mRBA}}((A, R), (A, R))$. -/
theorem infinitesimalClass_eq_of_equiv {R : ModifiedRotaBaxterOp κ A}
    {d d' : FormalMRBADeformation R} (h : d.Equiv d') :
    d.infinitesimalClass = d'.infinitesimalClass := by
  obtain ⟨φ, hφ⟩ := h
  rw [FormalMRBADeformation.infinitesimalClass_def, FormalMRBADeformation.infinitesimalClass_def,
    HmRBA.mk_eq_mk_iff, mem_mRBACoboundaries_succ_iff]
  refine ⟨((hochschildCochainOneEquiv k A A).symm (φ 1), 0), ?_⟩
  rw [mRBADiff_succ_mk]
  obtain ⟨h0, hmul, hop⟩ := (isFormalMRBAEquiv_iff_coeff d d' φ).mp hφ
  refine Prod.ext (MultilinearMap.ext fun v ↦ ?_) (MultilinearMap.ext fun v ↦ ?_)
  · have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hv, hochschildDiff_one_apply]
    have h1 := hmul 1 (v 0) (v 1)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
      Finset.sum_range_one,
      sum_triple_antidiagonal_split 1 le_rfl (fun i j l ↦ d'.μ i (φ j (v 0)) (φ l (v 1)))
        (fun i j l hijl hi hj hl ↦ by omega)] at h1
    simp only [h0, LinearMap.id_apply, d.isFormal.mul_zero, d'.isFormal.mul_zero,
      LinearMap.mul_apply', Nat.sub_zero] at h1
    change v 0 * φ 1 (v 1) - φ 1 (v 0 * v 1) + φ 1 (v 0) * v 1 =
      d.μ 1 (v 0) (v 1) - d'.μ 1 (v 0) (v 1)
    rw [← sub_eq_zero]
    have h1' := sub_eq_zero.mpr h1.symm
    convert h1' using 1; abel
  · have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hv]
    change -(inducedHochschildDiff R R.adjointBimodule 0 0 (fun _ ↦ v 0)) -
        psiMap R R.adjointBimodule 1 ((hochschildCochainOneEquiv k A A).symm (φ 1))
          (fun _ ↦ v 0) =
      d.Rseq 1 (v 0) - d'.Rseq 1 (v 0)
    rw [map_zero, zero_apply, neg_zero, zero_sub, psiMap_one_apply]
    have h1 := hop 1 (v 0)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
      Finset.sum_range_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_one] at h1
    simp only [h0, LinearMap.id_apply, d.isFormal.op_zero, d'.isFormal.op_zero,
      ModifiedRotaBaxterOp.toLinearMap_apply, Nat.sub_zero] at h1
    change -(φ 1 (R (v 0)) - R (φ 1 (v 0))) = d.Rseq 1 (v 0) - d'.Rseq 1 (v 0)
    rw [← sub_eq_zero]
    have h1' := sub_eq_zero.mpr h1.symm
    convert h1' using 1; abel

end DeformationEquiv

/-! ### Trivial deformation and formal rigidity (`main.tex`, lines 796–823) -/

section SeriesConj

variable {k : Type u} {A : Type v} [CommRing k] [AddCommGroup A] [Module k A]

private def singleShear (m : ℕ) (f : A →ₗ[k] A) : ℕ → (A →ₗ[k] A) :=
  fun n ↦ if n = 0 then LinearMap.id else if n = m then f else 0

private lemma singleShear_zero (m : ℕ) (f : A →ₗ[k] A) :
    singleShear m f 0 = LinearMap.id := by simp [singleShear]

private lemma singleShear_eq_zero {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n < m) (f : A →ₗ[k] A) :
    singleShear m f n = 0 := by
  simp [singleShear, Nat.ne_of_gt hn1, Nat.ne_of_lt hnm]

private lemma singleShear_self {m : ℕ} (hm : 1 ≤ m) (f : A →ₗ[k] A) :
    singleShear m f m = f := by
  simp [singleShear, Nat.ne_of_gt hm]

private noncomputable def conjMul (μ : ℕ → (A →ₗ[k] A →ₗ[k] A))
    (φ : ℕ → (A →ₗ[k] A)) (hφ0 : φ 0 = LinearMap.id) : ℕ → (A →ₗ[k] A →ₗ[k] A) :=
  fun n ↦
    { toFun a :=
        { toFun b :=
            (seriesLinearMap φ (formalBracket μ
              ((seriesLinearEquiv φ hφ0).symm (inl a))
              ((seriesLinearEquiv φ hφ0).symm (inl b)))).coeff n
          map_add' _ _ := by simp [map_add]
          map_smul' r b := by
            rw [inl_smul_base, map_smul, map_smul, map_smul, ← PowerSeries.algebraMap_eq,
              algebraMap_smul, coeff_smul_base]; rfl }
      map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
      map_smul' r a := LinearMap.ext fun b ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [inl_smul_base, map_smul, map_smul, LinearMap.smul_apply, map_smul,
          ← PowerSeries.algebraMap_eq, algebraMap_smul, coeff_smul_base] }

private lemma conjMul_apply (μ : ℕ → (A →ₗ[k] A →ₗ[k] A)) (φ : ℕ → (A →ₗ[k] A))
    (hφ0 : φ 0 = LinearMap.id) (n : ℕ) (a b : A) :
    conjMul μ φ hφ0 n a b =
      (seriesLinearMap φ (formalBracket μ
        ((seriesLinearEquiv φ hφ0).symm (inl a))
        ((seriesLinearEquiv φ hφ0).symm (inl b)))).coeff n := rfl

private def conjOp (T : ℕ → (A →ₗ[k] A)) (φ : ℕ → (A →ₗ[k] A)) : ℕ → (A →ₗ[k] A) :=
  seriesComp φ (seriesComp T (seriesInv φ))

private lemma formalBracket_conjMul (μ : ℕ → (A →ₗ[k] A →ₗ[k] A))
    (φ : ℕ → (A →ₗ[k] A)) (hφ0 : φ 0 = LinearMap.id) (u v : FormalSeriesModule k A) :
    formalBracket (conjMul μ φ hφ0) u v =
      seriesLinearMap φ (formalBracket μ
        ((seriesLinearEquiv φ hφ0).symm u) ((seriesLinearEquiv φ hφ0).symm v)) := by
  let e := seriesLinearEquiv φ hφ0
  let B₁ : FormalSeriesModule k A →ₗ[k⟦X⟧] FormalSeriesModule k A →ₗ[k⟦X⟧]
      FormalSeriesModule k A := formalBracket (conjMul μ φ hφ0)
  let B₂ : FormalSeriesModule k A →ₗ[k⟦X⟧] FormalSeriesModule k A →ₗ[k⟦X⟧]
      FormalSeriesModule k A :=
    { toFun x := e.toLinearMap.comp ((formalBracket μ (e.symm x)).comp e.symm.toLinearMap)
      map_add' _ _ := LinearMap.ext fun _ ↦ by simp
      map_smul' _ _ := LinearMap.ext fun _ ↦ by simp }
  refine seriesLinearMap_bilinear_eq_of_inl B₁ B₂ (fun a b ↦ FormalSeriesModule.ext fun n ↦ by
    rw [coeff_formalBracket_inl]; exact conjMul_apply μ φ hφ0 n a b) (fun x y n ↦ ?_) u v
  constructor
  · dsimp only [B₁]
    exact coeff_formalBracket_congr_of_le le_rfl
      (fun m hm ↦ (coeff_trunc_of_le hm x).symm) (fun m hm ↦ (coeff_trunc_of_le hm y).symm)
  · dsimp only [B₂, e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_mk, AddHom.coe_mk]
    rw [seriesLinearEquiv_apply, seriesLinearEquiv_symm_apply]
    refine coeff_seriesLinearMap_congr_of_le le_rfl (fun _ _ ↦ rfl) fun m hm ↦ ?_
    exact coeff_formalBracket_congr_of_le hm
      (fun j hj ↦ coeff_seriesLinearMap_congr_of_le hj (fun _ _ ↦ rfl)
        (fun l hl ↦ (coeff_trunc_of_le hl x).symm))
      (fun j hj ↦ coeff_seriesLinearMap_congr_of_le hj (fun _ _ ↦ rfl)
        (fun l hl ↦ (coeff_trunc_of_le hl y).symm))

private lemma seriesLinearMap_conjOp (T : ℕ → (A →ₗ[k] A))
    (φ : ℕ → (A →ₗ[k] A)) (hφ0 : φ 0 = LinearMap.id) (u : FormalSeriesModule k A) :
    seriesLinearMap (conjOp T φ) u =
      seriesLinearMap φ (seriesLinearMap T ((seriesLinearEquiv φ hφ0).symm u)) := by
  change seriesLinearMap (seriesComp φ (seriesComp T (seriesInv φ))) u = _
  rw [← seriesLinearMap_comp, ← seriesLinearMap_comp]
  rfl

private lemma coeff_seriesInv_singleShear_lt {m n : ℕ} (hnm : n < m) (f : A →ₗ[k] A)
    (u : FormalSeriesModule k A) :
    ((seriesLinearEquiv (singleShear m f) (singleShear_zero m f)).symm u).coeff n =
      u.coeff n := by
  have hlt (v : FormalSeriesModule k A) :
      (seriesLinearMap (singleShear m f) v).coeff n = v.coeff n := by
    rw [coeff_seriesLinearMap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single 0]
    · simp [singleShear_zero]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [singleShear_eq_zero (hn1 := by omega) (hnm := by omega) f]; simp
    · simp
  have heq := congrArg (fun s : FormalSeriesModule k A ↦ s.coeff n)
    ((seriesLinearEquiv (singleShear m f) (singleShear_zero m f)).apply_symm_apply u)
  rwa [seriesLinearEquiv_apply, hlt] at heq

private lemma coeff_seriesInv_singleShear_self {m : ℕ} (hm : 1 ≤ m) (f : A →ₗ[k] A)
    (u : FormalSeriesModule k A) :
    ((seriesLinearEquiv (singleShear m f) (singleShear_zero m f)).symm u).coeff m =
      u.coeff m - f (u.coeff 0) := by
  have hself (v : FormalSeriesModule k A) :
      (seriesLinearMap (singleShear m f) v).coeff m = v.coeff m + f (v.coeff 0) := by
    rw [coeff_seriesLinearMap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, singleShear_self hm, Finset.sum_eq_single 0]
    · simp [singleShear_zero]
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      rw [singleShear_eq_zero (hn1 := by omega) (hnm := hj) f]; simp
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
  have heq := congrArg (fun s : FormalSeriesModule k A ↦ s.coeff m)
    ((seriesLinearEquiv (singleShear m f) (singleShear_zero m f)).apply_symm_apply u)
  rw [seriesLinearEquiv_apply, hself, coeff_seriesInv_singleShear_lt (n := 0) hm] at heq
  exact eq_sub_of_add_eq heq

end SeriesConj

section Rigidity

variable {k : Type u} {A : Type v} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] {κ : k}

/-- The trivial (undeformed) formal one-parameter deformation `(μ, R)` with vanishing higher-degree
coefficients (`main.tex`, line 797). -/
def FormalMRBADeformation.trivial (R : ModifiedRotaBaxterOp κ A) : FormalMRBADeformation R where
  μ n := if n = 0 then LinearMap.mul k A else 0
  Rseq n := if n = 0 then R.toLinearMap else 0
  isFormal := by
    rw [isFormalMRBADeformation_iff_coeff]
    refine ⟨rfl, rfl, fun n a b c ↦ ?_, fun n a b ↦ ?_⟩
    · cases n with
      | zero => simp [mul_assoc]
      | succ n =>
        have hz (ij : ℕ × ℕ) (hij : ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 1)) :
            ij.1 ≠ 0 ∨ ij.2 ≠ 0 := by
          have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
        rw [Finset.sum_eq_zero fun ij hij ↦ by rcases hz ij hij with h | h <;> simp [h],
          Finset.sum_eq_zero fun ij hij ↦ by rcases hz ij hij with h | h <;> simp [h]]
    · cases n with
      | zero =>
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ↓reduceIte,
          ModifiedRotaBaxterOp.toLinearMap_apply]
        exact R.map_mul_map a b
      | succ n =>
        have hz (p q : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1))
            (hq : q ∈ Finset.HasAntidiagonal.antidiagonal p.2) :
            p.1 ≠ 0 ∨ q.1 ≠ 0 ∨ q.2 ≠ 0 := by
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq; omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          LinearMap.zero_apply, smul_zero, add_zero]
        rw [Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ by
            rcases hz p q hp hq with h | h | h <;> simp [h],
          Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ by
            rcases hz p q hp hq with h | h | h <;> simp [h]]

@[simp, grind =]
lemma FormalMRBADeformation.trivial_μ_zero (R : ModifiedRotaBaxterOp κ A) :
    (FormalMRBADeformation.trivial R).μ 0 = LinearMap.mul k A := by rfl

@[simp, grind =]
lemma FormalMRBADeformation.trivial_μ_succ (R : ModifiedRotaBaxterOp κ A) (n : ℕ) :
    (FormalMRBADeformation.trivial R).μ (n + 1) = 0 := by rfl

@[simp, grind =]
lemma FormalMRBADeformation.trivial_Rseq_zero (R : ModifiedRotaBaxterOp κ A) :
    (FormalMRBADeformation.trivial R).Rseq 0 = R.toLinearMap := by rfl

@[simp, grind =]
lemma FormalMRBADeformation.trivial_Rseq_succ (R : ModifiedRotaBaxterOp κ A) (n : ℕ) :
    (FormalMRBADeformation.trivial R).Rseq (n + 1) = 0 := by rfl

/-- A modified Rota–Baxter algebra `(A, R)` of weight `κ` is **rigid** if every formal
one-parameter deformation is equivalent to the trivial deformation (`main.tex`, lines 796–798). -/
def IsRigid (R : ModifiedRotaBaxterOp κ A) : Prop :=
  ∀ d : FormalMRBADeformation R, d.Equiv (FormalMRBADeformation.trivial R)

lemma isRigid_def (R : ModifiedRotaBaxterOp κ A) :
    IsRigid R = ∀ d : FormalMRBADeformation R, d.Equiv (FormalMRBADeformation.trivial R) := by rfl

@[simp, grind =]
lemma isRigid_iff (R : ModifiedRotaBaxterOp κ A) :
    IsRigid R ↔ ∀ d : FormalMRBADeformation R, d.Equiv (FormalMRBADeformation.trivial R) :=
  Iff.rfl

private theorem isFormalMRBADeformation_conj {R : ModifiedRotaBaxterOp κ A}
    {ν : ℕ → (A →ₗ[k] A →ₗ[k] A)} {T : ℕ → (A →ₗ[k] A)}
    (hνT : IsFormalMRBADeformation R ν T) (φ : ℕ → (A →ₗ[k] A)) (hφ0 : φ 0 = LinearMap.id) :
    IsFormalMRBADeformation R (conjMul ν φ hφ0) (conjOp T φ) := by
  let e := seriesLinearEquiv φ hφ0
  have hcancel (u : FormalSeriesModule k A) :
      (seriesLinearEquiv φ hφ0).symm (seriesLinearMap φ u) = u := e.symm_apply_apply u
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b
    have h0 (x : A) : ((seriesLinearEquiv φ hφ0).symm (inl x)).coeff 0 = x := by
      rw [seriesLinearEquiv_symm_apply, coeff_seriesLinearMap, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, seriesInv_zero, LinearMap.id_apply, coeff_inl]
      simp
    rw [conjMul_apply, coeff_seriesLinearMap, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hφ0, LinearMap.id_apply, coeff_formalBracket, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      h0 a, h0 b, hνT.mul_zero]
  · ext a
    change seriesComp φ (seriesComp T (seriesInv φ)) 0 a = R a
    rw [seriesComp_zero, seriesComp_zero, LinearMap.comp_apply, LinearMap.comp_apply,
      seriesInv_zero, LinearMap.id_apply, hφ0, LinearMap.id_apply, hνT.op_zero]
    rfl
  · intro x y z
    simp only [formalBracket_conjMul, hcancel, hνT.mul_assoc]
  · intro x y
    simp only [formalBracket_conjMul, seriesLinearMap_conjOp T φ hφ0, hcancel]
    rw [← (seriesLinearMap φ).map_add, hcancel, hνT.op_map_mul_map, map_add, map_smul]

private theorem cancel_step {R : ModifiedRotaBaxterOp κ A}
    {ν : ℕ → (A →ₗ[k] A →ₗ[k] A)} {T : ℕ → (A →ₗ[k] A)}
    (hνT : IsFormalMRBADeformation R ν T) {m : ℕ} (hm : 1 ≤ m)
    (hvan : ∀ n, 1 ≤ n → n < m → ν n = 0 ∧ T n = 0) (f : A →ₗ[k] A)
    (hf : mRBADiff R R.adjointBimodule 1 ((hochschildCochainOneEquiv k A A).symm f, 0) =
      ((hochschildCochainTwoEquiv k A A).symm (ν m),
        (hochschildCochainOneEquiv k A A).symm (T m))) :
    ∀ n, 1 ≤ n → n ≤ m →
      conjMul ν (singleShear m f) (singleShear_zero m f) n = 0 ∧
      conjOp T (singleShear m f) n = 0 := by
  let e := seriesLinearEquiv (singleShear m f) (singleShear_zero m f)
  have hinv0 (a : A) : (e.symm (inl a)).coeff 0 = a := by
    rw [coeff_seriesInv_singleShear_lt (n := 0) hm, coeff_inl]; simp
  have hinv_lt (a : A) {n : ℕ} (hn1 : 1 ≤ n) (hnm : n < m) : (e.symm (inl a)).coeff n = 0 := by
    rw [coeff_seriesInv_singleShear_lt hnm, coeff_inl, ite_eq_right_iff.mpr (by omega)]
  have hinv_m (a : A) : (e.symm (inl a)).coeff m = -f a := by
    rw [coeff_seriesInv_singleShear_self hm, coeff_inl, ite_eq_right_iff.mpr (by omega), coeff_inl]
    simp
  have hbr_zero (a b : A) :
      (formalBracket ν (e.symm (inl a)) (e.symm (inl b))).coeff 0 = a * b := by
    simp [coeff_formalBracket, hinv0, hνT.mul_zero]
  have hbr_lt (a b : A) {n : ℕ} (hn1 : 1 ≤ n) (hnm : n < m) :
      (formalBracket ν (e.symm (inl a)) (e.symm (inl b))).coeff n = 0 := by
    rw [coeff_formalBracket]
    refine Finset.sum_eq_zero fun pb hpb ↦ Finset.sum_eq_zero fun ia hia ↦ ?_
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpb
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hia
    by_cases hi : ia.1 = 0
    · by_cases ha : ia.2 = 0
      · rw [hinv_lt b (by omega) (by omega)]; simp
      · rw [hinv_lt a (by omega) (by omega)]; simp
    · rw [(hvan ia.1 (by omega) (by omega)).1]; simp
  have hbr_m (a b : A) :
      (formalBracket ν (e.symm (inl a)) (e.symm (inl b))).coeff m =
        ν m a b - f a * b - a * f b := by
    rw [coeff_formalBracket,
      sum_antidiagonal_split_endpoints m hm (fun p1 p2 ↦
        ∑ ia ∈ Finset.HasAntidiagonal.antidiagonal p1,
          ν ia.1 ((e.symm (inl a)).coeff ia.2) ((e.symm (inl b)).coeff p2))
      (fun p1 p2 _ hp1 hpm ↦ Finset.sum_eq_zero fun ia hia ↦ by
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hia
        rw [hinv_lt b (by omega) (by omega)]; simp)]
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hinv_m]
    simp_rw [hinv0]
    rw [sum_antidiagonal_split_endpoints m hm
        (fun i1 i2 ↦ ν i1 ((e.symm (inl a)).coeff i2) b)
        (fun i1 i2 _ hi1 him ↦ by rw [(hvan i1 hi1 him).1]; simp),
      hinv0, hinv_m, hνT.mul_zero]
    simp only [LinearMap.mul_apply', map_neg, LinearMap.neg_apply]; abel
  have hT_zero (a : A) : (seriesLinearMap T (e.symm (inl a))).coeff 0 = R a := by
    simp [coeff_seriesLinearMap, hinv0, hνT.op_zero]
  have hT_lt (a : A) {n : ℕ} (hn1 : 1 ≤ n) (hnm : n < m) :
      (seriesLinearMap T (e.symm (inl a))).coeff n = 0 := by
    rw [coeff_seriesLinearMap]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : ij.1 = 0
    · rw [hinv_lt a (by omega) (by omega)]; simp
    · rw [(hvan ij.1 (by omega) (by omega)).2]; simp
  have hT_m (a : A) : (seriesLinearMap T (e.symm (inl a))).coeff m = T m a - R (f a) := by
    rw [coeff_seriesLinearMap,
      sum_antidiagonal_split_endpoints m hm (fun i1 i2 ↦ T i1 ((e.symm (inl a)).coeff i2))
        (fun i1 i2 _ hi1 him ↦ by rw [(hvan i1 hi1 him).2]; simp),
      hinv0, hinv_m, hνT.op_zero]
    simp only [ModifiedRotaBaxterOp.toLinearMap_apply, map_neg]; abel
  have hf_mul (a b : A) : a * f b - f (a * b) + f a * b = ν m a b := by
    have h1 := congrArg (fun x : MRBACochain R R.adjointBimodule 2 ↦ x.1 ![a, b]) hf
    rwa [mRBADiff_succ_mk, hochschildDiff_one_apply] at h1
  have hf_op (a : A) : R (f a) - f (R a) = T m a := by
    have h2 := congrArg (fun x : MRBACochain R R.adjointBimodule 2 ↦ x.2 (fun _ ↦ a)) hf
    rw [mRBADiff_succ_mk] at h2
    change -inducedHochschildDiff R R.adjointBimodule 0 0 (fun _ ↦ a) -
      psiMap R R.adjointBimodule 1 ((hochschildCochainOneEquiv k A A).symm f)
        (fun _ ↦ a) = T m a at h2
    simp only [map_zero, zero_apply, neg_zero, zero_sub, psiMap_one_apply, neg_sub] at h2
    exact h2
  intro n hn1 hnm
  constructor
  · ext a b
    rw [conjMul_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rw [coeff_seriesLinearMap, sum_antidiagonal_split_endpoints n hm
          (fun i1 i2 ↦ singleShear n f i1
            ((formalBracket ν (e.symm (inl a)) (e.symm (inl b))).coeff i2))
          (fun i1 i2 _ hi1 hin ↦ by rw [singleShear_eq_zero hi1 hin]; simp),
        singleShear_zero, singleShear_self hm, LinearMap.id_apply, hbr_m, hbr_zero,
        ← hf_mul a b]; abel
    · rw [coeff_seriesLinearMap]; refine Finset.sum_eq_zero fun ij hij ↦ by
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        by_cases hi : ij.1 = 0
        · rw [hbr_lt a b (by omega) (by omega)]; simp
        · rw [singleShear_eq_zero (by omega) (by omega)]; simp
  · ext a
    have heval : (conjOp T (singleShear m f) n) a =
        (seriesLinearMap (singleShear m f) (seriesLinearMap T (e.symm (inl a)))).coeff n := by
      have h' := congrArg (fun s : FormalSeriesModule k A ↦ s.coeff n)
        (seriesLinearMap_conjOp T (singleShear m f) (singleShear_zero m f) (inl a))
      rwa [coeff_seriesLinearMap_inl] at h'
    rw [heval, LinearMap.zero_apply]
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rw [coeff_seriesLinearMap, sum_antidiagonal_split_endpoints n hm
          (fun i1 i2 ↦ singleShear n f i1 ((seriesLinearMap T (e.symm (inl a))).coeff i2))
          (fun i1 i2 _ hi1 hin ↦ by rw [singleShear_eq_zero hi1 hin]; simp),
        singleShear_zero, singleShear_self hm, LinearMap.id_apply, hT_m, hT_zero, ← hf_op]; abel
    · rw [coeff_seriesLinearMap]; refine Finset.sum_eq_zero fun ij hij ↦ by
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        by_cases hi : ij.1 = 0
        · rw [hT_lt a (by omega) (by omega)]; simp
        · rw [singleShear_eq_zero (by omega) (by omega)]; simp

private structure RigidityStep {R : ModifiedRotaBaxterOp κ A}
    (d : FormalMRBADeformation R) (m : ℕ) where
  ν : ℕ → (A →ₗ[k] A →ₗ[k] A)
  T : ℕ → (A →ₗ[k] A)
  hνT : IsFormalMRBADeformation R ν T
  hvan : ∀ n, 1 ≤ n → n ≤ m → ν n = 0 ∧ T n = 0
  φ : ℕ → (A →ₗ[k] A)
  hφ0 : φ 0 = LinearMap.id
  hmul : ∀ u v : FormalSeriesModule k A,
    formalBracket ν (seriesLinearMap φ u) (seriesLinearMap φ v) =
      seriesLinearMap φ (formalBracket d.μ u v)
  hop : ∀ u : FormalSeriesModule k A,
    seriesLinearMap T (seriesLinearMap φ u) =
      seriesLinearMap φ (seriesLinearMap d.Rseq u)

/-- **Coarse cohomological rigidity theorem** (`main.tex`, lines 800–823): if
$H^2_{\mathrm{mRBA}}((A, R), (A, R)) = 0$, then the modified Rota–Baxter algebra $(A, R)$ is
rigid. -/
theorem isRigid_of_subsingleton_adjointMRBACohomology_two (R : ModifiedRotaBaxterOp κ A)
    (hH2 : Subsingleton (AdjointMRBACohomology R 2)) : IsRigid R := by
  intro d
  have hstep_fn : ∀ (m : ℕ) (s : RigidityStep d m),
      { s' : RigidityStep d (m + 1) // ∀ n ≤ m, s'.φ n = s.φ n } := fun m s ↦ by
    let dm : FormalMRBADeformation R := ⟨s.ν, s.T, s.hνT⟩
    have hcoc := formalMRBADeformation_leading_mem_cocycles dm (Nat.succ_pos m)
      (fun n hn1 hnm ↦ s.hvan n hn1 (Nat.lt_succ_iff.mp hnm))
    have hzero : HmRBA.mk R R.adjointBimodule 2 ⟨_, hcoc⟩ = 0 := Subsingleton.elim _ _
    rw [HmRBA.mk_eq_zero_iff, mRBATwoCoboundary_iff_exists_snd_zero] at hzero
    let φ₁ : A →ₗ[k] A := hochschildCochainOneEquiv k A A (Classical.choose hzero)
    have hφ₁ : mRBADiff R R.adjointBimodule 1
        ((hochschildCochainOneEquiv k A A).symm φ₁, 0) =
        ((hochschildCochainTwoEquiv k A A).symm (s.ν (m + 1)),
          (hochschildCochainOneEquiv k A A).symm (s.T (m + 1))) := by
      simpa [φ₁] using Classical.choose_spec hzero
    let ψ := singleShear (m + 1) φ₁
    have hψ0 : ψ 0 = LinearMap.id := singleShear_zero (m + 1) φ₁
    have hconj := isFormalMRBADeformation_conj s.hνT ψ hψ0
    have hcancel := cancel_step s.hνT (Nat.succ_pos m)
      (fun n hn1 hnm ↦ s.hvan n hn1 (Nat.lt_succ_iff.mp hnm)) φ₁ hφ₁
    refine ⟨⟨conjMul s.ν ψ hψ0, conjOp s.T ψ, hconj, hcancel, seriesComp ψ s.φ,
      by rw [seriesComp_zero, hψ0, s.hφ0, LinearMap.id_comp], fun u v ↦ ?_, fun u ↦ ?_⟩,
      fun n hn ↦ ?_⟩
    · rw [← seriesLinearMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, formalBracket_conjMul]
      simp only [← seriesLinearEquiv_apply ψ hψ0, LinearEquiv.symm_apply_apply, s.hmul]
    · rw [← seriesLinearMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        seriesLinearMap_conjOp s.T ψ hψ0]
      simp only [← seriesLinearEquiv_apply ψ hψ0, LinearEquiv.symm_apply_apply, s.hop]
    · exact seriesComp_eq_of_fst_vanish hψ0 fun i hi1 hin ↦
        singleShear_eq_zero hi1 (by omega) φ₁
  let seq : ∀ m : ℕ, RigidityStep d m :=
    Nat.rec
      ⟨d.μ, d.Rseq, d.isFormal, fun n hn1 hn0 ↦ (Nat.not_succ_le_zero _ (hn1.trans hn0)).elim,
        seriesId, rfl, fun u v ↦ by simp, fun u ↦ by simp⟩
      fun m s ↦ (hstep_fn m s).1
  have hstab (n m : ℕ) (hnm : n ≤ m) : (seq m).φ n = (seq n).φ n := by
    induction m with
    | zero => obtain rfl := Nat.le_zero.mp hnm; rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · rfl
      · rw [(hstep_fn m (seq m)).2 n (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]
  let φ_lim : ℕ → (A →ₗ[k] A) := fun n ↦ (seq n).φ n
  refine ⟨φ_lim, (seq 0).hφ0, fun u v ↦ FormalSeriesModule.ext fun n ↦ ?_,
      fun u ↦ FormalSeriesModule.ext fun n ↦ ?_⟩
  · have hφ_eq (m : ℕ) (hm : m ≤ n) : φ_lim m = (seq n).φ m := (hstab m n hm).symm
    rw [coeff_seriesLinearMap_congr_series le_rfl hφ_eq,
      ← congrArg (fun s : FormalSeriesModule k A ↦ s.coeff n) ((seq n).hmul u v),
      coeff_formalBracket_congr_series (ν := (FormalMRBADeformation.trivial R).μ) le_rfl
        fun m hm ↦ by
          cases m <;> [exact (seq n).hνT.mul_zero; exact ((seq n).hvan _ (Nat.succ_pos _) hm).1]]
    exact coeff_formalBracket_congr_of_le le_rfl
      (fun m hm ↦ coeff_seriesLinearMap_congr_series hm fun l hl ↦ (hφ_eq l hl).symm)
      (fun m hm ↦ coeff_seriesLinearMap_congr_series hm fun l hl ↦ (hφ_eq l hl).symm)
  · have hφ_eq (m : ℕ) (hm : m ≤ n) : φ_lim m = (seq n).φ m := (hstab m n hm).symm
    rw [coeff_seriesLinearMap_congr_series le_rfl hφ_eq,
      ← congrArg (fun s : FormalSeriesModule k A ↦ s.coeff n) ((seq n).hop u),
      coeff_seriesLinearMap_congr_series (ψ := (FormalMRBADeformation.trivial R).Rseq) le_rfl
        fun m hm ↦ by
          cases m <;> [exact (seq n).hνT.op_zero; exact ((seq n).hvan _ (Nat.succ_pos _) hm).2]]
    exact coeff_seriesLinearMap_congr_of_le le_rfl (fun _ _ ↦ rfl)
      fun m hm ↦ coeff_seriesLinearMap_congr_series hm fun l hl ↦ (hφ_eq l hl).symm

end Rigidity

/-! ### Non-vacuity and concrete rigidity benchmarks -/

section ConcreteBenchmarks

/-- Over any characteristic-zero field `k`, the second adjoint modified Rota–Baxter cohomology
$H^2_{\mathrm{mRBA}}((k \times k, R), (k \times k, R))$ vanishes for the weight-$-1$ sign-flip
operator `prodSignModifiedOp k`. -/
theorem adjointMRBACohomology_two_prodSign_subsingleton (k : Type*) [Field k] [CharZero k] :
    Subsingleton (AdjointMRBACohomology (prodSignModifiedOp k) 2) := by
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  suffices hzero : ∀ z : mRBACocycles (prodSignModifiedOp k)
      (prodSignModifiedOp k).adjointBimodule 2,
      HmRBA.mk (prodSignModifiedOp k) (prodSignModifiedOp k).adjointBimodule 2 z = 0 by
    obtain ⟨z₁', rfl⟩ := HmRBA.mk_surjective _ _ 2 z₁
    obtain ⟨z₂', rfl⟩ := HmRBA.mk_surjective _ _ 2 z₂
    rw [hzero z₁', hzero z₂']
  intro z
  rw [HmRBA.mk_eq_zero_iff]
  let R := prodSignModifiedOp k
  let χ : k × k →ₗ[k] k × k →ₗ[k] k × k := hochschildCochainTwoEquiv k (k × k) (k × k) z.1.1
  let Φ : k × k →ₗ[k] k × k := hochschildCochainOneEquiv k (k × k) (k × k) z.1.2
  have hz : (((hochschildCochainTwoEquiv k (k × k) (k × k)).symm χ,
      (hochschildCochainOneEquiv k (k × k) (k × k)).symm Φ) :
      MRBACochain R R.adjointBimodule 2) ∈ mRBACocycles R R.adjointBimodule 2 := by
    simpa only [χ, Φ, LinearEquiv.symm_apply_apply] using z.2
  rw [mRBATwoCocycle_adjoint_curried_iff] at hz
  obtain ⟨hχ, hΦ⟩ := hz
  let e₁ : k × k := (1, 0)
  let e₂ : k × k := (0, 1)
  let φ₁ : k × k →ₗ[k] k × k :=
    { toFun p := (p.1 * (χ e₁ e₁).1 - p.2 * (χ e₂ e₂).1,
        -p.1 * (χ e₁ e₁).2 + p.2 * (χ e₂ e₂).2)
      map_add' _ _ := Prod.ext (by dsimp; ring) (by dsimp; ring)
      map_smul' _ _ := Prod.ext (by simp [smul_eq_mul]; ring) (by simp [smul_eq_mul]; ring) }
  have he₁₁ : e₁ * e₁ = e₁ := Prod.ext (mul_one 1) (mul_zero 0)
  have he₂₂ : e₂ * e₂ = e₂ := Prod.ext (mul_zero 0) (mul_one 1)
  have he₁₂ : e₁ * e₂ = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
  have he₂₁ : e₂ * e₁ = 0 := Prod.ext (zero_mul 1) (mul_zero 1)
  have h12 : χ e₁ e₂ = (-(χ e₂ e₂).1, -(χ e₁ e₁).2) := by
    have ha := congrArg Prod.fst (hχ e₁ e₂ e₂)
    have hb := congrArg Prod.snd (hχ e₁ e₁ e₂)
    simp only [he₁₁, he₂₂, he₁₂, map_zero, LinearMap.zero_apply, Prod.fst_sub, Prod.fst_add,
      Prod.fst_mul, Prod.snd_sub, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero,
      e₁, e₂, one_mul, mul_one, zero_mul, mul_zero, sub_zero, add_zero] at ha hb
    dsimp only [e₁, e₂]
    exact Prod.ext (by linear_combination ha) (by linear_combination -hb)
  have h21 : χ e₂ e₁ = (-(χ e₂ e₂).1, -(χ e₁ e₁).2) := by
    have ha := congrArg Prod.fst (hχ e₂ e₂ e₁)
    have hb := congrArg Prod.snd (hχ e₂ e₁ e₁)
    simp only [he₁₁, he₂₂, he₂₁, map_zero, LinearMap.zero_apply, Prod.fst_sub,
      Prod.fst_mul, Prod.snd_sub, Prod.snd_add, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero,
      e₁, e₂, one_mul, mul_one, zero_mul, mul_zero, sub_zero, add_zero] at ha hb
    dsimp only [e₁, e₂]
    exact Prod.ext (by linear_combination -ha) (by linear_combination hb)
  let δφ := hochschildCochainTwoEquiv k (k × k) (k × k)
    (hochschildDiff R.adjointBimodule.toBimodule 1
      ((hochschildCochainOneEquiv k (k × k) (k × k)).symm φ₁))
  have hδ (u v : k × k) : δφ u v = u * φ₁ v - φ₁ (u * v) + φ₁ u * v := by
    dsimp only [δφ]; rw [hochschildCochainTwoEquiv_apply, hochschildDiff_one_apply]; rfl
  have h11 : χ e₁ e₁ = δφ e₁ e₁ := by rw [hδ]; ext <;> simp [φ₁, e₁]
  have h22 : χ e₂ e₂ = δφ e₂ e₂ := by rw [hδ]; ext <;> simp [φ₁, e₂]
  have h12' : χ e₁ e₂ = δφ e₁ e₂ := by rw [hδ, h12]; ext <;> simp [φ₁, e₁, e₂]
  have h21' : χ e₂ e₁ = δφ e₂ e₁ := by rw [hδ, h21]; ext <;> simp [φ₁, e₁, e₂]
  have hχ_eq : χ = δφ := LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
    have ha : a = a.1 • e₁ + a.2 • e₂ := by ext <;> simp [e₁, e₂]
    have hb : b = b.1 • e₁ + b.2 • e₂ := by ext <;> simp [e₁, e₂]
    conv_lhs => rw [ha, hb]
    conv_rhs => rw [ha, hb]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h11, h12', h21', h22]
  let Φ' : k × k →ₗ[k] k × k := Φ + φ₁.comp R.toLinearMap - R.toLinearMap.comp φ₁
  let c1 : MRBACochain R R.adjointBimodule 1 :=
    ((hochschildCochainOneEquiv k (k × k) (k × k)).symm φ₁, 0)
  have hdiff_mem : (z.1 - mRBADiff R R.adjointBimodule 1 c1 :
      MRBACochain R R.adjointBimodule 2) ∈ mRBACocycles R R.adjointBimodule 2 :=
    (mRBACocycles R R.adjointBimodule 2).sub_mem z.2
      (mRBACoboundaries_le_cocycles R R.adjointBimodule 2
        ((mem_mRBACoboundaries_succ_iff R R.adjointBimodule).mpr ⟨c1, rfl⟩))
  have hdiff_eq : (z.1 - mRBADiff R R.adjointBimodule 1 c1 : MRBACochain R R.adjointBimodule 2) =
      ((hochschildCochainTwoEquiv k (k × k) (k × k)).symm 0,
        (hochschildCochainOneEquiv k (k × k) (k × k)).symm Φ') := by
    refine Prod.ext (MultilinearMap.ext fun v ↦ ?_) (MultilinearMap.ext fun v ↦ ?_)
    · have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hv, Prod.fst_sub, sub_apply, mRBADiff_succ_mk]
      have hz11 : z.1.1 ![v 0, v 1] = χ (v 0) (v 1) := rfl
      rw [hz11, hχ_eq, hochschildCochainTwoEquiv_apply, sub_self, map_zero, zero_apply]
    · have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hv, Prod.snd_sub, sub_apply, mRBADiff_succ_mk, map_zero,
        neg_zero, zero_sub, neg_apply, sub_neg_eq_add, psiMap_one_apply]
      simp [Φ', Φ, R]; abel
  rw [hdiff_eq, mRBATwoCocycle_adjoint_curried_iff] at hdiff_mem
  have hΦ' := hdiff_mem.2
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have hΦ'e1 : Φ' e₁ = 0 := by
    have h := hΦ' e₁ e₁
    rw [show R e₁ * e₁ + e₁ * R e₁ = (2 : k) • e₁ by ext <;> simp [R, e₁, one_add_one_eq_two],
      map_smul] at h
    have h1 := congrArg Prod.fst h
    have h2f := congrArg Prod.snd h
    simp only [R, prodSignModifiedOp_apply, Prod.fst_sub, Prod.fst_add, Prod.fst_mul,
      Prod.snd_sub, Prod.snd_add, Prod.snd_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, LinearMap.zero_apply, e₁] at h1 h2f
    dsimp only [e₁]
    rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    exact ⟨mul_left_cancel₀ h2 (by linear_combination -h1),
      mul_left_cancel₀ h2 (by linear_combination -h2f)⟩
  have hΦ'e2 : Φ' e₂ = 0 := by
    have h := hΦ' e₂ e₂
    rw [show R e₂ * e₂ + e₂ * R e₂ = (-2 : k) • e₂ by ext <;> simp [R, e₂]; ring,
      map_smul] at h
    have h1 := congrArg Prod.fst h
    have h2f := congrArg Prod.snd h
    simp only [R, prodSignModifiedOp_apply, Prod.fst_sub, Prod.fst_add, Prod.fst_mul,
      Prod.snd_sub, Prod.snd_add, Prod.snd_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero, LinearMap.zero_apply, e₂] at h1 h2f
    dsimp only [e₂]
    rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    exact ⟨mul_left_cancel₀ h2 (by linear_combination h1),
      mul_left_cancel₀ h2 (by linear_combination h2f)⟩
  have hΦ'_zero : Φ' = 0 := by
    refine LinearMap.ext fun a ↦ ?_
    have ha : a = a.1 • e₁ + a.2 • e₂ := by ext <;> simp [e₁, e₂]
    rw [ha, map_add, map_smul, map_smul, hΦ'e1, hΦ'e2, smul_zero, smul_zero, add_zero]; rfl
  have hz_eq : z.1 = mRBADiff R R.adjointBimodule 1 c1 := by
    rw [← sub_eq_zero, hdiff_eq, hΦ'_zero, map_zero, map_zero]; rfl
  exact (mem_mRBACoboundaries_succ_iff R R.adjointBimodule).mpr ⟨c1, hz_eq.symm⟩

/-- Over any characteristic-zero field `k`, the modified Rota–Baxter algebra
`(k × k, prodSignModifiedOp k)` of weight `-1` is formally rigid. -/
theorem isRigid_prodSignModifiedOp (k : Type*) [Field k] [CharZero k] :
    IsRigid (prodSignModifiedOp k) :=
  isRigid_of_subsingleton_adjointMRBACohomology_two (prodSignModifiedOp k)
    (adjointMRBACohomology_two_prodSign_subsingleton k)

private def swapUpperShear : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun x := (x.2, 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' c _ := Prod.ext rfl (smul_zero c).symm

private def ratProdGauge : ℕ → (ℚ × ℚ →ₗ[ℚ] ℚ × ℚ)
  | 0 => LinearMap.id
  | 1 => swapUpperShear
  | _ + 2 => 0

private lemma ratProdGauge_zero : ratProdGauge 0 = LinearMap.id := rfl

/-- Concrete formal deformation of `prodSignModifiedOp ℚ` with nontrivial degree-`1`
coefficients, obtained by conjugating the trivial deformation with `id + t · ((x, y) ↦ (y, 0))`. -/
noncomputable def prodSignRatDeformation : FormalMRBADeformation (prodSignModifiedOp ℚ) where
  μ := conjMul (FormalMRBADeformation.trivial (prodSignModifiedOp ℚ)).μ
    ratProdGauge ratProdGauge_zero
  Rseq := conjOp (FormalMRBADeformation.trivial (prodSignModifiedOp ℚ)).Rseq ratProdGauge
  isFormal :=
    isFormalMRBADeformation_conj (FormalMRBADeformation.trivial (prodSignModifiedOp ℚ)).isFormal
      ratProdGauge ratProdGauge_zero

/-- `prodSignRatDeformation` has nontrivial first-order coefficients `μ 1 ≠ 0` and
`Rseq 1 ≠ 0`, and is equivalent to the trivial deformation. -/
theorem prodSignRatDeformation_nontrivial_and_equiv :
    prodSignRatDeformation.μ 1 ≠ 0 ∧
    prodSignRatDeformation.Rseq 1 ≠ 0 ∧
    prodSignRatDeformation.Equiv (FormalMRBADeformation.trivial (prodSignModifiedOp ℚ)) := by
  let e := seriesLinearEquiv ratProdGauge ratProdGauge_zero
  have hinv0 (a : ℚ × ℚ) : (e.symm (inl a)).coeff 0 = a := by
    rw [seriesLinearEquiv_symm_apply, coeff_seriesLinearMap, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]; simp [seriesInv_zero]
  have hinv1 (a : ℚ × ℚ) : (e.symm (inl a)).coeff 1 = -swapUpperShear a := by
    have h := congrArg (fun s : FormalSeriesModule ℚ (ℚ × ℚ) ↦ s.coeff 1)
      (e.apply_symm_apply (inl a))
    rw [seriesLinearEquiv_apply, coeff_seriesLinearMap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
      Finset.sum_range_one] at h
    simp only [ratProdGauge, LinearMap.id_apply, Nat.sub_zero, hinv0, coeff_inl,
      Nat.one_ne_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨?_, ?_, isRigid_prodSignModifiedOp ℚ prodSignRatDeformation⟩
  · intro h0
    have hval := congrArg (fun B : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ × ℚ ↦ B (1, 0) (0, 1)) h0
    have hlhs : prodSignRatDeformation.μ 1 (1, 0) (0, 1) = (-1, 0) := by
      change (seriesLinearMap ratProdGauge (formalBracket
        (FormalMRBADeformation.trivial (prodSignModifiedOp ℚ)).μ
        (e.symm (inl (1, 0))) (e.symm (inl (0, 1))))).coeff 1 = (-1, 0)
      simp only [coeff_seriesLinearMap, coeff_formalBracket,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_zero, Nat.sub_self, Nat.sub_zero, Nat.zero_sub, zero_add, add_zero,
        ratProdGauge, LinearMap.id_apply, FormalMRBADeformation.trivial_μ_zero,
        FormalMRBADeformation.trivial_μ_succ, LinearMap.zero_apply, LinearMap.mul_apply',
        hinv0, hinv1, swapUpperShear]
      norm_num
    rw [hlhs] at hval
    have hfst := congrArg Prod.fst hval; norm_num at hfst
  · intro h0
    have hval := congrArg (fun f : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ ↦ f (0, 1)) h0
    have h1 : prodSignRatDeformation.Rseq 1 (0, 1) = (-2, 0) := by
      rw [← coeff_seriesLinearMap_inl (R := ℚ) prodSignRatDeformation.Rseq (0, 1) 1]
      change (seriesLinearMap
        (conjOp (FormalMRBADeformation.trivial (prodSignModifiedOp ℚ)).Rseq ratProdGauge)
        (inl (0, 1))).coeff 1 = (-2, 0)
      rw [seriesLinearMap_conjOp _ _ ratProdGauge_zero]
      change (seriesLinearMap ratProdGauge
        (seriesLinearMap (FormalMRBADeformation.trivial (prodSignModifiedOp ℚ)).Rseq
          (e.symm (inl (0, 1))))).coeff 1 = (-2, 0)
      simp only [coeff_seriesLinearMap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, Nat.sub_zero, Nat.zero_sub,
        zero_add, add_zero, ratProdGauge, LinearMap.id_apply,
        FormalMRBADeformation.trivial_Rseq_zero, FormalMRBADeformation.trivial_Rseq_succ,
        LinearMap.zero_apply, hinv0, hinv1, swapUpperShear, ModifiedRotaBaxterOp.toLinearMap_apply]
      norm_num
    rw [h1] at hval
    have hfst := congrArg Prod.fst hval; norm_num at hfst

end ConcreteBenchmarks

end Papers.arxiv_2207_02273
