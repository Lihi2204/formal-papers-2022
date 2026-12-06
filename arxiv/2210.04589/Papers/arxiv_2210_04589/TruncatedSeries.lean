module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_04589.FormalSeries
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.QuotSMulTop

/-!
# Order-`n` Truncated Quotient Carriers for Leibniz Triple Systems

Order-`n` truncated formal power series ring `R[[t]] / (t^{n+1})` and truncated module carriers
`V[[t]] / (t^{n+1})` for Section 5.2 of *Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems* (`arXiv:2210.04589v1`), realized canonically via `Ideal.Quotient` and
`QuotSMulTop`:

- **Truncated ring and module carriers**: `TruncSeriesRing`, `truncRingMk`,
  `TruncSeriesModule`, `truncMk`, `instIsScalarTowerTruncSeries`, and quotient kernel/equality
  characterizations (`mem_X_pow_smul_top_iff`, `truncMk_eq_zero_iff`, `truncMk_eq_iff`,
  `truncMk_add`, `truncMk_sub`, `truncMk_smul`).
- **Descended Leibniz triple structures and linear extensions**: `truncLiftTri`, `truncLTS`,
  `truncRep`, and `truncExtend`, together with projection lemmas (`truncLiftTri_mk`,
  `truncLTS_triple_mk`, `truncRep_l_mk`, `truncRep_m_mk`, `truncRep_r_mk`, `truncExtend_mk`).

## Main declarations

- `Papers.arxiv_2210_04589.TruncSeriesRing`, `Papers.arxiv_2210_04589.truncRingMk`,
  `Papers.arxiv_2210_04589.TruncSeriesModule`, `Papers.arxiv_2210_04589.truncMk`.
- `Papers.arxiv_2210_04589.truncMk_eq_zero_iff`, `Papers.arxiv_2210_04589.truncMk_eq_iff`,
  `Papers.arxiv_2210_04589.truncMk_add`, `Papers.arxiv_2210_04589.truncMk_sub`,
  `Papers.arxiv_2210_04589.truncMk_smul`.
- `Papers.arxiv_2210_04589.truncLiftTri`, `Papers.arxiv_2210_04589.truncLTS`,
  `Papers.arxiv_2210_04589.truncRep`, `Papers.arxiv_2210_04589.truncExtend`.

## Source correspondence

- `main.tex`, Section 5.2, Definition 5.11 and Remark 5.12 on
  `R[[t]] / (t^{n+1})` modules: `TruncSeriesRing`, `TruncSeriesModule`, `truncLTS`,
  `truncRep`, `truncExtend`.

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2210_04589

open LeibnizTriple hiding Algebra
open LeibnizTriple.Algebra Finset
open scoped PowerSeries Pointwise

/-! ### Order-`n` quotient carriers `R[[t]] / (t^{n+1})` and `V[[t]] / (t^{n+1})` -/

section TruncatedQuotients

/-- The truncated formal power series ring `R[[t]] / (t^{n+1})` of order `n`. -/
@[expose]
noncomputable def TruncSeriesRing (R : Type u) [CommRing R] (n : ℕ) : Type u :=
  R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (n + 1)}

/-- Commutative ring structure on `TruncSeriesRing R n`. -/
noncomputable instance instCommRingTruncSeriesRing (R : Type u) [CommRing R] (n : ℕ) :
    CommRing (TruncSeriesRing R n) :=
  inferInstanceAs (CommRing (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (n + 1)}))

/-- `R⟦X⟧`-algebra structure on `TruncSeriesRing R n`. -/
noncomputable instance instAlgebraTruncSeriesRing (R : Type u) [CommRing R] (n : ℕ) :
    Algebra R⟦X⟧ (TruncSeriesRing R n) :=
  inferInstanceAs (Algebra R⟦X⟧ (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (n + 1)}))

/-- Canonical quotient ring homomorphism `R⟦X⟧ →+* TruncSeriesRing R n`. -/
noncomputable def truncRingMk {R : Type u} [CommRing R] (n : ℕ) :
    R⟦X⟧ →+* TruncSeriesRing R n :=
  Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (n + 1)})

/-- Definitional unfolding of `truncRingMk`. -/
theorem truncRingMk_def {R : Type u} [CommRing R] (n : ℕ) :
    truncRingMk (R := R) n = Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (n + 1)}) := by
  rfl

/-- Surjectivity of `truncRingMk n`. -/
theorem truncRingMk_surjective {R : Type u} [CommRing R] (n : ℕ) :
    Function.Surjective (truncRingMk (R := R) n) :=
  Ideal.Quotient.mk_surjective

/-- The algebra map `R⟦X⟧ →+* TruncSeriesRing R n` agrees with `truncRingMk n`. -/
theorem algebraMap_truncSeriesRing {R : Type u} [CommRing R] (n : ℕ) (p : R⟦X⟧) :
    algebraMap R⟦X⟧ (TruncSeriesRing R n) p = truncRingMk n p := by
  rfl

/-- Surjectivity of `algebraMap R⟦X⟧ (TruncSeriesRing R n)`. -/
theorem algebraMap_truncSeriesRing_surjective {R : Type u} [CommRing R] (n : ℕ) :
    Function.Surjective (algebraMap R⟦X⟧ (TruncSeriesRing R n)) := fun x ↦
  let ⟨p, hp⟩ := truncRingMk_surjective (R := R) n x
  ⟨p, (algebraMap_truncSeriesRing n p).trans hp⟩

/-- `X ^ (n + 1)` vanishes in `TruncSeriesRing R n`. -/
@[simp]
theorem truncRingMk_X_pow {R : Type u} [CommRing R] (n : ℕ) :
    truncRingMk (R := R) n ((PowerSeries.X : R⟦X⟧) ^ (n + 1)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- The order-`n` truncated formal series module `V[[t]] / (t^{n+1})` realized canonically via
`QuotSMulTop ((PowerSeries.X : R⟦X⟧) ^ (n + 1)) (FormalSeriesModule R V)`. -/
@[expose]
noncomputable def TruncSeriesModule (R : Type u) (V : Type w) [CommRing R] [AddCommGroup V]
    [Module R V] (n : ℕ) : Type w :=
  QuotSMulTop ((PowerSeries.X : R⟦X⟧) ^ (n + 1)) (FormalSeriesModule R V)

/-- Additive commutative group structure on `TruncSeriesModule R V n`. -/
noncomputable instance instAddCommGroupTruncSeriesModule (R : Type u) (V : Type w)
    [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) :
    AddCommGroup (TruncSeriesModule R V n) :=
  inferInstanceAs (AddCommGroup
    (QuotSMulTop ((PowerSeries.X : R⟦X⟧) ^ (n + 1)) (FormalSeriesModule R V)))

/-- `R⟦X⟧`-module structure on `TruncSeriesModule R V n`. -/
noncomputable instance instModulePowerSeriesTruncSeriesModule (R : Type u) (V : Type w)
    [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) :
    Module R⟦X⟧ (TruncSeriesModule R V n) :=
  inferInstanceAs (Module R⟦X⟧
    (QuotSMulTop ((PowerSeries.X : R⟦X⟧) ^ (n + 1)) (FormalSeriesModule R V)))

/-- `TruncSeriesRing R n`-module structure on `TruncSeriesModule R V n`. -/
noncomputable instance instModuleTruncSeriesRing (R : Type u) (V : Type w)
    [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) :
    Module (TruncSeriesRing R n) (TruncSeriesModule R V n) :=
  inferInstanceAs (Module (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (n + 1)})
    (QuotSMulTop ((PowerSeries.X : R⟦X⟧) ^ (n + 1)) (FormalSeriesModule R V)))

/-- Canonical quotient `R⟦X⟧`-linear projection `FormalSeriesModule R V →ₗ[R⟦X⟧]
TruncSeriesModule R V n`. -/
noncomputable def truncMk {R : Type u} {V : Type w} [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) : FormalSeriesModule R V →ₗ[R⟦X⟧] TruncSeriesModule R V n :=
  Submodule.mkQ (((PowerSeries.X : R⟦X⟧) ^ (n + 1)) • (⊤ : Submodule R⟦X⟧ _))

/-- Definitional unfolding of `truncMk`. -/
theorem truncMk_def {R : Type u} {V : Type w} [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) :
    truncMk (R := R) (V := V) n =
      Submodule.mkQ (((PowerSeries.X : R⟦X⟧) ^ (n + 1)) • (⊤ : Submodule R⟦X⟧ _)) := by
  rfl

/-- Surjectivity of `truncMk n`. -/
theorem truncMk_surjective {R : Type u} {V : Type w} [CommRing R] [AddCommGroup V] [Module R V]
    (n : ℕ) : Function.Surjective (truncMk (R := R) (V := V) n) :=
  Submodule.mkQ_surjective _

@[simp]
theorem truncRingMk_smul_truncMk {R : Type u} {V : Type w} [CommRing R] [AddCommGroup V]
    [Module R V] (n : ℕ) (p : R⟦X⟧) (a : FormalSeriesModule R V) :
    truncRingMk n p • truncMk n a = truncMk n (p • a) := by
  rfl

/-- Scalar tower compatibility between `R⟦X⟧`, `TruncSeriesRing R n`, and
`TruncSeriesModule R V n`. -/
instance instIsScalarTowerTruncSeries (R : Type u) (V : Type w)
    [CommRing R] [AddCommGroup V] [Module R V] (n : ℕ) :
    IsScalarTower R⟦X⟧ (TruncSeriesRing R n) (TruncSeriesModule R V n) :=
  ⟨fun p q m ↦ by
    rcases Ideal.Quotient.mk_surjective q with ⟨q', rfl⟩
    rcases Submodule.Quotient.mk_surjective _ m with ⟨m', rfl⟩
    change truncRingMk n (p * q') • truncMk n m' = p • (truncRingMk n q' • truncMk n m')
    rw [truncRingMk_smul_truncMk, truncRingMk_smul_truncMk, map_smul, map_smul, mul_smul]⟩

section TruncSeriesLemmas

variable {R : Type u} [CommRing R]

/-- Membership in `((PowerSeries.X : R⟦X⟧) ^ (n + 1)) • ⊤` holds if and only if all coefficients
of degree `≤ n` vanish. -/
theorem mem_X_pow_smul_top_iff {V : Type w} [AddCommGroup V] [Module R V]
    (n : ℕ) (a : FormalSeriesModule R V) :
    a ∈ ((PowerSeries.X : R⟦X⟧) ^ (n + 1)) •
        (⊤ : Submodule R⟦X⟧ (FormalSeriesModule R V)) ↔
      ∀ k ≤ n, a.coeff k = 0 := by
  constructor
  · intro ha k hk
    rw [Submodule.mem_smul_pointwise_iff_exists] at ha
    rcases ha with ⟨b, _, rfl⟩
    rw [coeff_X_pow_smul, ite_eq_right_iff.mpr (by omega)]
  · intro ha
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨⟨fun m ↦ a.coeff (m + (n + 1))⟩, trivial, ?_⟩
    ext k
    rw [coeff_X_pow_smul]
    split_ifs with hk
    · exact congrArg a.coeff (Nat.sub_add_cancel hk)
    · exact (ha k (by omega)).symm

/-- An element of `FormalSeriesModule R V` maps to `0` in `TruncSeriesModule R V n` if and only
if all its coefficients of degree `≤ n` vanish. -/
theorem truncMk_eq_zero_iff {V : Type w} [AddCommGroup V] [Module R V]
    (n : ℕ) (a : FormalSeriesModule R V) :
    truncMk (R := R) n a = 0 ↔ ∀ k ≤ n, a.coeff k = 0 := by
  change (Submodule.Quotient.mk a : TruncSeriesModule R V n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_X_pow_smul_top_iff]

/-- Two formal series have the same image in `TruncSeriesModule R V n` if and only if their
coefficients agree in all degrees `≤ n`. -/
theorem truncMk_eq_iff {V : Type w} [AddCommGroup V] [Module R V]
    (n : ℕ) (a b : FormalSeriesModule R V) :
    truncMk (R := R) n a = truncMk n b ↔ ∀ k ≤ n, a.coeff k = b.coeff k := by
  change (Submodule.Quotient.mk a : TruncSeriesModule R V n) = Submodule.Quotient.mk b ↔ _
  rw [Submodule.Quotient.eq, mem_X_pow_smul_top_iff]
  simp only [FormalSeriesModule.coeff_sub, sub_eq_zero]

/-- Additivity of `truncMk n`. -/
theorem truncMk_add {V : Type w} [AddCommGroup V] [Module R V]
    (n : ℕ) (a b : FormalSeriesModule R V) :
    truncMk (R := R) n (a + b) = truncMk n a + truncMk n b :=
  map_add (truncMk n) a b

/-- Subtraction compatibility of `truncMk n`. -/
theorem truncMk_sub {V : Type w} [AddCommGroup V] [Module R V]
    (n : ℕ) (a b : FormalSeriesModule R V) :
    truncMk (R := R) n (a - b) = truncMk n a - truncMk n b :=
  map_sub (truncMk n) a b

/-- `R⟦X⟧`-scalar compatibility of `truncMk n`. -/
theorem truncMk_smul {V : Type w} [AddCommGroup V] [Module R V]
    (n : ℕ) (p : R⟦X⟧) (a : FormalSeriesModule R V) :
    truncMk (R := R) n (p • a) = p • truncMk n a :=
  map_smul (truncMk n) p a

private noncomputable def liftTruncBase {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R⟦X⟧ B] (n : ℕ) [Module (TruncSeriesRing R n) B]
    [IsScalarTower R⟦X⟧ (TruncSeriesRing R n) B]
    (f : FormalSeriesModule R A →ₗ[R⟦X⟧] B) :
    TruncSeriesModule R A n →ₗ[R⟦X⟧] B :=
  Submodule.liftQ (((PowerSeries.X : R⟦X⟧) ^ (n + 1)) • (⊤ : Submodule R⟦X⟧ _))
    f (fun y hy ↦ by
      rw [Submodule.mem_smul_pointwise_iff_exists] at hy
      rcases hy with ⟨a, _, rfl⟩
      rw [LinearMap.mem_ker, map_smul, ← algebraMap_smul (TruncSeriesRing R n),
        algebraMap_truncSeriesRing, truncRingMk_X_pow, zero_smul])

private noncomputable def liftTrunc {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R⟦X⟧ B] (n : ℕ) [Module (TruncSeriesRing R n) B]
    [IsScalarTower R⟦X⟧ (TruncSeriesRing R n) B]
    (f : FormalSeriesModule R A →ₗ[R⟦X⟧] B) :
    TruncSeriesModule R A n →ₗ[TruncSeriesRing R n] B :=
  LinearMap.extendScalarsOfSurjective (algebraMap_truncSeriesRing_surjective (R := R) n)
    (liftTruncBase n f)

private theorem liftTrunc_mk {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R⟦X⟧ B] (n : ℕ) [Module (TruncSeriesRing R n) B]
    [IsScalarTower R⟦X⟧ (TruncSeriesRing R n) B]
    (f : FormalSeriesModule R A →ₗ[R⟦X⟧] B) (a : FormalSeriesModule R A) :
    liftTrunc n f (truncMk n a) = f a := by
  rw [liftTrunc, LinearMap.extendScalarsOfSurjective_apply]
  exact Submodule.liftQ_apply _ f a

private theorem liftTrunc_add {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R⟦X⟧ B] (n : ℕ) [Module (TruncSeriesRing R n) B]
    [IsScalarTower R⟦X⟧ (TruncSeriesRing R n) B]
    (f g : FormalSeriesModule R A →ₗ[R⟦X⟧] B) :
    liftTrunc n (f + g) = liftTrunc n f + liftTrunc n g := by
  ext x
  rcases truncMk_surjective (R := R) n x with ⟨a, rfl⟩
  simp [liftTrunc_mk]

private theorem liftTrunc_smul {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R⟦X⟧ B] (n : ℕ) [Module (TruncSeriesRing R n) B]
    [IsScalarTower R⟦X⟧ (TruncSeriesRing R n) B]
    (p : R⟦X⟧) (f : FormalSeriesModule R A →ₗ[R⟦X⟧] B) :
    liftTrunc n (p • f) = p • liftTrunc n f := by
  ext x
  rcases truncMk_surjective (R := R) n x with ⟨a, rfl⟩
  simp [liftTrunc_mk]

private noncomputable def truncLiftTriStep0 {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) :
    TruncSeriesModule R C n →ₗ[TruncSeriesRing R n] TruncSeriesModule R D n :=
  liftTrunc n ((truncMk n).comp (liftTri F a b))

private theorem truncLiftTriStep0_mk {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) (c : FormalSeriesModule R C) :
    truncLiftTriStep0 F n a b (truncMk n c) = truncMk n (liftTri F a b c) := by
  rw [truncLiftTriStep0, liftTrunc_mk, LinearMap.comp_apply]

private noncomputable def truncLiftTriStep1 {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ) (a : FormalSeriesModule R A) :
    FormalSeriesModule R B →ₗ[R⟦X⟧]
      (TruncSeriesModule R C n →ₗ[TruncSeriesRing R n] TruncSeriesModule R D n) where
  toFun b := truncLiftTriStep0 F n a b
  map_add' b₁ b₂ := by
    have h : (truncMk n).comp (liftTri F a (b₁ + b₂)) =
        (truncMk n).comp (liftTri F a b₁) + (truncMk n).comp (liftTri F a b₂) := by
      ext c; simp
    exact (congrArg (liftTrunc n) h).trans (liftTrunc_add n _ _)
  map_smul' p b := by
    have h : (truncMk n).comp (liftTri F a (p • b)) =
        p • (truncMk n).comp (liftTri F a b) := by
      ext c; simp
    exact (congrArg (liftTrunc n) h).trans (liftTrunc_smul n _ _)

private theorem truncLiftTriStep1_apply {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) :
    truncLiftTriStep1 F n a b = truncLiftTriStep0 F n a b := by
  rfl

private noncomputable def truncLiftTriStep2 {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ) :
    FormalSeriesModule R A →ₗ[R⟦X⟧]
      (TruncSeriesModule R B n →ₗ[TruncSeriesRing R n]
        TruncSeriesModule R C n →ₗ[TruncSeriesRing R n] TruncSeriesModule R D n) where
  toFun a := liftTrunc n (truncLiftTriStep1 F n a)
  map_add' a₁ a₂ := by
    have h : truncLiftTriStep1 F n (a₁ + a₂) =
        truncLiftTriStep1 F n a₁ + truncLiftTriStep1 F n a₂ := by
      ext b c
      rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
      simp [truncLiftTriStep1_apply, truncLiftTriStep0_mk]
    exact (congrArg (liftTrunc n) h).trans (liftTrunc_add n _ _)
  map_smul' p a := by
    have h : truncLiftTriStep1 F n (p • a) = p • truncLiftTriStep1 F n a := by
      ext b c
      rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
      simp [truncLiftTriStep1_apply, truncLiftTriStep0_mk]
    exact (congrArg (liftTrunc n) h).trans (liftTrunc_smul n _ _)

private theorem truncLiftTriStep2_apply {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ) (a : FormalSeriesModule R A) :
    truncLiftTriStep2 F n a = liftTrunc n (truncLiftTriStep1 F n a) := by
  rfl

/-- Descend an `R`-trilinear map `F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D` to a
`(TruncSeriesRing R n)`-trilinear map on `TruncSeriesModule`. -/
noncomputable def truncLiftTri {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ) :
    TruncSeriesModule R A n →ₗ[TruncSeriesRing R n]
      TruncSeriesModule R B n →ₗ[TruncSeriesRing R n]
      TruncSeriesModule R C n →ₗ[TruncSeriesRing R n] TruncSeriesModule R D n :=
  liftTrunc n (truncLiftTriStep2 F n)

@[simp]
theorem truncLiftTri_mk {A B C D : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (F : A →ₗ[R] B →ₗ[R] C →ₗ[R] D) (n : ℕ)
    (a : FormalSeriesModule R A) (b : FormalSeriesModule R B) (c : FormalSeriesModule R C) :
    truncLiftTri F n (truncMk n a) (truncMk n b) (truncMk n c) =
      truncMk n (liftTri F a b c) := by
  rw [truncLiftTri, liftTrunc_mk, truncLiftTriStep2_apply, liftTrunc_mk,
    truncLiftTriStep1_apply, truncLiftTriStep0_mk]

/-- Order-`n` truncated Leibniz triple system structure on `TruncSeriesModule R L n` over
`TruncSeriesRing R n`. -/
noncomputable def truncLTS {L : Type v} [AddCommGroup L] [Module R L]
    (𝒯 : LeibnizTriple.Algebra R L) (n : ℕ) :
    LeibnizTriple.Algebra (TruncSeriesRing R n) (TruncSeriesModule R L n) where
  triple := truncLiftTri 𝒯.triple n
  triple_right a b c d e := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n e with ⟨e, rfl⟩
    simp only [truncLiftTri_mk, ← formalLTS_triple_def, ← map_sub, ← map_add]
    exact congrArg (truncMk n) ((formalLTS 𝒯).triple_right a b c d e)
  triple_mid a b c d e := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n e with ⟨e, rfl⟩
    simp only [truncLiftTri_mk, ← formalLTS_triple_def, ← map_sub, ← map_add]
    exact congrArg (truncMk n) ((formalLTS 𝒯).triple_mid a b c d e)

/-- Definitional equality `(truncLTS 𝒯 n).triple = truncLiftTri 𝒯.triple n`. -/
theorem truncLTS_triple_def {L : Type v} [AddCommGroup L] [Module R L]
    (𝒯 : LeibnizTriple.Algebra R L) (n : ℕ) :
    (truncLTS 𝒯 n).triple = truncLiftTri 𝒯.triple n := by
  rfl

@[simp]
theorem truncLTS_triple_mk {L : Type v} [AddCommGroup L] [Module R L]
    (𝒯 : LeibnizTriple.Algebra R L) (n : ℕ) (a b c : FormalSeriesModule R L) :
    (truncLTS 𝒯 n).triple (truncMk n a) (truncMk n b) (truncMk n c) =
      truncMk n ((formalLTS 𝒯).triple a b c) := by
  rw [truncLTS_triple_def, truncLiftTri_mk, formalLTS_triple_def]

/-- Order-`n` truncated representation of `truncLTS 𝒯 n` on `TruncSeriesModule R V n` over
`TruncSeriesRing R n`. -/
noncomputable def truncRep {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (n : ℕ) :
    (truncLTS 𝒯 n).Rep (TruncSeriesModule R V n) where
  l := truncLiftTri ρ.l n
  m := truncLiftTri ρ.m n
  r := truncLiftTri ρ.r n
  ax1 a b c d v := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n v with ⟨v, rfl⟩
    simp only [truncLTS_triple_mk, truncLiftTri_mk, ← formalRep_l_eq_liftTri,
      ← map_sub, ← map_add]
    exact congrArg (truncMk n) ((formalRep ρ).ax1 a b c d v)
  ax2 a b c d v := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n v with ⟨v, rfl⟩
    simp only [truncLTS_triple_mk, truncLiftTri_mk, ← formalRep_l_eq_liftTri,
      ← formalRep_m_eq_liftTri, ← formalRep_r_eq_liftTri, ← map_sub, ← map_add]
    exact congrArg (truncMk n) ((formalRep ρ).ax2 a b c d v)
  ax3 a b c d v := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n v with ⟨v, rfl⟩
    simp only [truncLTS_triple_mk, truncLiftTri_mk, ← formalRep_l_eq_liftTri,
      ← formalRep_m_eq_liftTri, ← formalRep_r_eq_liftTri,
      ← map_sub (truncMk n), ← map_add (truncMk n)]
    exact congrArg (truncMk n) ((formalRep ρ).ax3 a b c d v)
  ax4 a b c d v := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n v with ⟨v, rfl⟩
    simp only [truncLTS_triple_mk, truncLiftTri_mk, ← formalRep_l_eq_liftTri,
      ← formalRep_m_eq_liftTri, ← formalRep_r_eq_liftTri,
      ← map_sub (truncMk n), ← map_add (truncMk n)]
    exact congrArg (truncMk n) ((formalRep ρ).ax4 a b c d v)
  ax5 a b c d v := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n v with ⟨v, rfl⟩
    simp only [truncLTS_triple_mk, truncLiftTri_mk, ← formalRep_r_eq_liftTri,
      ← map_sub (truncMk n), ← map_add (truncMk n)]
    exact congrArg (truncMk n) ((formalRep ρ).ax5 a b c d v)
  ax6 a b c d v := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n v with ⟨v, rfl⟩
    simp only [truncLTS_triple_mk, truncLiftTri_mk, ← formalRep_l_eq_liftTri,
      ← formalRep_r_eq_liftTri, ← map_sub (truncMk n), ← map_add (truncMk n)]
    exact congrArg (truncMk n) ((formalRep ρ).ax6 a b c d v)
  ax7 a b c d v := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n v with ⟨v, rfl⟩
    simp only [truncLTS_triple_mk, truncLiftTri_mk, ← formalRep_l_eq_liftTri,
      ← formalRep_m_eq_liftTri, ← formalRep_r_eq_liftTri,
      ← map_sub (truncMk n), ← map_add (truncMk n)]
    exact congrArg (truncMk n) ((formalRep ρ).ax7 a b c d v)
  ax8 a b c d v := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n v with ⟨v, rfl⟩
    simp only [truncLTS_triple_mk, truncLiftTri_mk, ← formalRep_l_eq_liftTri,
      ← formalRep_m_eq_liftTri, ← formalRep_r_eq_liftTri,
      ← map_sub (truncMk n), ← map_add (truncMk n)]
    exact congrArg (truncMk n) ((formalRep ρ).ax8 a b c d v)
  ax9 a b c d v := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n v with ⟨v, rfl⟩
    simp only [truncLTS_triple_mk, truncLiftTri_mk, ← formalRep_m_eq_liftTri,
      ← formalRep_r_eq_liftTri, ← map_sub (truncMk n), ← map_add (truncMk n)]
    exact congrArg (truncMk n) ((formalRep ρ).ax9 a b c d v)
  ax10 a b c d v := by
    rcases truncMk_surjective (R := R) n a with ⟨a, rfl⟩
    rcases truncMk_surjective (R := R) n b with ⟨b, rfl⟩
    rcases truncMk_surjective (R := R) n c with ⟨c, rfl⟩
    rcases truncMk_surjective (R := R) n d with ⟨d, rfl⟩
    rcases truncMk_surjective (R := R) n v with ⟨v, rfl⟩
    simp only [truncLTS_triple_mk, truncLiftTri_mk, ← formalRep_r_eq_liftTri,
      ← map_sub (truncMk n), ← map_add (truncMk n)]
    exact congrArg (truncMk n) ((formalRep ρ).ax10 a b c d v)

/-- Definitional equality `(truncRep ρ n).l = truncLiftTri ρ.l n`. -/
theorem truncRep_l_def {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (n : ℕ) :
    (truncRep ρ n).l = truncLiftTri ρ.l n := by
  rfl

/-- Definitional equality `(truncRep ρ n).m = truncLiftTri ρ.m n`. -/
theorem truncRep_m_def {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (n : ℕ) :
    (truncRep ρ n).m = truncLiftTri ρ.m n := by
  rfl

/-- Definitional equality `(truncRep ρ n).r = truncLiftTri ρ.r n`. -/
theorem truncRep_r_def {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (n : ℕ) :
    (truncRep ρ n).r = truncLiftTri ρ.r n := by
  rfl

@[simp]
theorem truncRep_l_mk {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (n : ℕ)
    (a b : FormalSeriesModule R L) (v : FormalSeriesModule R V) :
    (truncRep ρ n).l (truncMk n a) (truncMk n b) (truncMk n v) =
      truncMk n ((formalRep ρ).l a b v) := by
  rw [truncRep_l_def, truncLiftTri_mk, formalRep_l_eq_liftTri]

@[simp]
theorem truncRep_m_mk {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (n : ℕ)
    (a b : FormalSeriesModule R L) (v : FormalSeriesModule R V) :
    (truncRep ρ n).m (truncMk n a) (truncMk n b) (truncMk n v) =
      truncMk n ((formalRep ρ).m a b v) := by
  rw [truncRep_m_def, truncLiftTri_mk, formalRep_m_eq_liftTri]

@[simp]
theorem truncRep_r_mk {L : Type v} {V : Type w}
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (n : ℕ)
    (a b : FormalSeriesModule R L) (v : FormalSeriesModule R V) :
    (truncRep ρ n).r (truncMk n a) (truncMk n b) (truncMk n v) =
      truncMk n ((formalRep ρ).r a b v) := by
  rw [truncRep_r_def, truncLiftTri_mk, formalRep_r_eq_liftTri]

private noncomputable def truncExtendBase {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (n : ℕ) (Tseq : ℕ → (A →ₗ[R] B)) :
    TruncSeriesModule R A n →ₗ[R⟦X⟧] TruncSeriesModule R B n :=
  QuotSMulTop.map ((PowerSeries.X : R⟦X⟧) ^ (n + 1))
    (FormalSeriesModule.seriesLinearMap Tseq)

/-- Descend `extendFormal Tseq` to a `(TruncSeriesRing R n)`-linear map between order-`n`
truncated series modules via `QuotSMulTop.map` and `LinearMap.extendScalarsOfSurjective`. -/
noncomputable def truncExtend {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (n : ℕ) (Tseq : ℕ → (A →ₗ[R] B)) :
    TruncSeriesModule R A n →ₗ[TruncSeriesRing R n] TruncSeriesModule R B n :=
  LinearMap.extendScalarsOfSurjective (algebraMap_truncSeriesRing_surjective (R := R) n)
    (truncExtendBase n Tseq)

@[simp]
theorem truncExtend_mk {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (n : ℕ) (Tseq : ℕ → (A →ₗ[R] B)) (a : FormalSeriesModule R A) :
    truncExtend n Tseq (truncMk n a) = truncMk n (extendFormal Tseq a) := by
  rw [truncExtend, LinearMap.extendScalarsOfSurjective_apply]
  exact QuotSMulTop.map_apply_mk _ _ a

end TruncSeriesLemmas

attribute [nolint defsWithUnderscore]
  TruncSeriesRing instCommRingTruncSeriesRing instAlgebraTruncSeriesRing truncRingMk
  TruncSeriesModule instAddCommGroupTruncSeriesModule instModulePowerSeriesTruncSeriesModule
  instModuleTruncSeriesRing truncMk truncLiftTri truncLTS truncRep truncExtend

end TruncatedQuotients

end Papers.arxiv_2210_04589
