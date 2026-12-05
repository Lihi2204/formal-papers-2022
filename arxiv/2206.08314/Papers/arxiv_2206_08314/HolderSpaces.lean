module

public import Papers.arxiv_2206_08314.Defs
public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder Spaces and Wirtinger Taylor Estimates (`arXiv:2206.08314v1`)

This module formalizes Lemmas 2.1–2.2 of Yifei Pan's paper *On local existence of solutions for
nonlinear systems of Cauchy-Riemann operator of any order in the plane* (`arXiv:2206.08314v1`):

- **Lemma 2.1**: The Banach algebra `DiskHolderSpace α R` carrying the weighted norm
  `‖f‖ = |f|_D + (2R)^α H_α[f]` and function-level `diskHolderNorm` estimates (`‖fg‖ ≤ ‖f‖ ‖g‖`,
  `‖z‖ = 3R`, `‖z^i z̄^j‖ ≤ (3R)^{i+j}`).
- **Lemma 2.2**: The iterated Wirtinger chain rule along segments, the Wirtinger Taylor remainder
  estimate `wirtingerTaylor_remainder_le` (and sharp form `wirtingerTaylor_remainder_sharp_le`),
  and `wirtingerTaylor_omitted_choose_counterexample` for the omitted binomial factor.

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Section 2 (lines 148–190).

## Formalization notes

- Lemma 2.2 in the compiled source omits `\binom{l}{i}` inside the Taylor sum;
  `wirtingerTaylor_omitted_choose_counterexample` disproves the omitted-binomial inequality for
  `f(z) = z * conj z` at `k = 2`.
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate BoundedContinuousFunction

/-! ### 1. Banach Algebra `DiskHolderSpace` and Function-Level Estimates (Lemma 2.1) -/

section DiskHolderSpaceSection

/-- The Banach algebra `C^α(D_R)` on `D_R = closedBall (0 : ℂ) R`, backed by
`TauCeti.HolderSpace α (closedBall (0 : ℂ) R) ℂ` with weighted norm
`‖f‖ = |f|_D + (2R)^α H_α[f]` (Section 2.1). -/
structure DiskHolderSpace (α : ℝ≥0) (R : ℝ) where
  /-- Underlying `TauCeti.HolderSpace` element on `closedBall (0 : ℂ) R`. -/
  toHolder : TauCeti.HolderSpace α (closedBall (0 : ℂ) R) ℂ

namespace DiskHolderSpace

variable {α : ℝ≥0} {R : ℝ}

instance : CoeFun (DiskHolderSpace α R) (fun _ ↦ closedBall (0 : ℂ) R → ℂ) := ⟨fun f ↦ f.toHolder⟩

/-- Extensionality for `DiskHolderSpace`. -/
@[ext] theorem ext {f g : DiskHolderSpace α R} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr 1; exact TauCeti.HolderSpace.ext h

/-- `toHolder` is injective. -/
theorem toHolder_injective :
    Function.Injective (toHolder : DiskHolderSpace α R →
      TauCeti.HolderSpace α (closedBall (0 : ℂ) R) ℂ) :=
  fun _ _ h ↦ ext fun x ↦ congr_arg (fun u ↦ u x) h

/-- Construct a `DiskHolderSpace` element from a continuous `α`-Hölder function on `D_R`. -/
noncomputable def ofFun (f : ℂ → ℂ) (hfc : ContinuousOn f (closedBall (0 : ℂ) R))
    (hf : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f)) : DiskHolderSpace α R :=
  ⟨TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact
      ⟨(closedBall (0 : ℂ) R).domRestrict f, hfc.domRestrict⟩) hf⟩

/-- Pointwise evaluation of `DiskHolderSpace.ofFun`. -/
@[simp] theorem ofFun_apply (f : ℂ → ℂ) (hfc : ContinuousOn f (closedBall (0 : ℂ) R))
    (hf : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f)) (x : closedBall (0 : ℂ) R) :
    ofFun f hfc hf x = f x.1 := TauCeti.HolderSpace.ofBoundedContinuousFunction_apply _ hf x

noncomputable instance : Zero (DiskHolderSpace α R) := ⟨⟨0⟩⟩
noncomputable instance : One (DiskHolderSpace α R) := ⟨⟨1⟩⟩
noncomputable instance : Add (DiskHolderSpace α R) := ⟨fun f g ↦ ⟨f.toHolder + g.toHolder⟩⟩
noncomputable instance : Neg (DiskHolderSpace α R) := ⟨fun f ↦ ⟨-f.toHolder⟩⟩
noncomputable instance : Sub (DiskHolderSpace α R) := ⟨fun f g ↦ ⟨f.toHolder - g.toHolder⟩⟩
noncomputable instance : Mul (DiskHolderSpace α R) := ⟨fun f g ↦ ⟨f.toHolder * g.toHolder⟩⟩
noncomputable instance : NatCast (DiskHolderSpace α R) := ⟨fun n ↦ ⟨n⟩⟩
noncomputable instance : IntCast (DiskHolderSpace α R) := ⟨fun n ↦ ⟨n⟩⟩
noncomputable instance : Pow (DiskHolderSpace α R) ℕ := ⟨fun f n ↦ ⟨f.toHolder ^ n⟩⟩
noncomputable instance : SMul ℕ (DiskHolderSpace α R) := ⟨fun n f ↦ ⟨n • f.toHolder⟩⟩
noncomputable instance : SMul ℤ (DiskHolderSpace α R) := ⟨fun n f ↦ ⟨n • f.toHolder⟩⟩
noncomputable instance : SMul ℝ (DiskHolderSpace α R) := ⟨fun c f ↦ ⟨c • f.toHolder⟩⟩
noncomputable instance : SMul ℂ (DiskHolderSpace α R) :=
  ⟨fun c f ↦ ⟨TauCeti.HolderSpace.const c * f.toHolder⟩⟩

/-- Underlying `HolderSpace` of a sum. -/
theorem toHolder_add (f g : DiskHolderSpace α R) : (f + g).toHolder = f.toHolder + g.toHolder :=
  rfl

/-- Underlying `HolderSpace` of a product. -/
theorem toHolder_mul (f g : DiskHolderSpace α R) : (f * g).toHolder = f.toHolder * g.toHolder :=
  rfl

/-- Pointwise evaluation of `0` in `DiskHolderSpace`. -/
@[simp] theorem zero_apply (x : closedBall (0 : ℂ) R) : (0 : DiskHolderSpace α R) x = 0 := rfl
/-- Pointwise evaluation of `1` in `DiskHolderSpace`. -/
@[simp] theorem one_apply (x : closedBall (0 : ℂ) R) : (1 : DiskHolderSpace α R) x = 1 :=
  TauCeti.HolderSpace.one_apply x
/-- Pointwise evaluation of `f + g` in `DiskHolderSpace`. -/
@[simp] theorem add_apply (f g : DiskHolderSpace α R) (x : closedBall (0 : ℂ) R) :
    (f + g) x = f x + g x := rfl
/-- Pointwise evaluation of `-f` in `DiskHolderSpace`. -/
@[simp] theorem neg_apply (f : DiskHolderSpace α R) (x : closedBall (0 : ℂ) R) :
    (-f) x = -f x := rfl
/-- Pointwise evaluation of `f - g` in `DiskHolderSpace`. -/
@[simp] theorem sub_apply (f g : DiskHolderSpace α R) (x : closedBall (0 : ℂ) R) :
    (f - g) x = f x - g x := rfl
/-- Pointwise evaluation of `f * g` in `DiskHolderSpace`. -/
@[simp] theorem mul_apply (f g : DiskHolderSpace α R) (x : closedBall (0 : ℂ) R) :
    (f * g) x = f x * g x := TauCeti.HolderSpace.mul_apply f.toHolder g.toHolder x
/-- Pointwise evaluation of `f ^ n` in `DiskHolderSpace`. -/
@[simp] theorem pow_apply (f : DiskHolderSpace α R) (n : ℕ) (x : closedBall (0 : ℂ) R) :
    (f ^ n) x = f x ^ n := TauCeti.HolderSpace.pow_apply f.toHolder n x
/-- Pointwise evaluation of `ℝ`-scalar multiplication in `DiskHolderSpace`. -/
@[simp] theorem smul_real_apply (c : ℝ) (f : DiskHolderSpace α R) (x : closedBall (0 : ℂ) R) :
    (c • f) x = c • f x := rfl
/-- Pointwise evaluation of `ℂ`-scalar multiplication in `DiskHolderSpace`. -/
@[simp] theorem smul_complex_apply (c : ℂ) (f : DiskHolderSpace α R) (x : closedBall (0 : ℂ) R) :
    (c • f) x = c * f x :=
  (TauCeti.HolderSpace.mul_apply (TauCeti.HolderSpace.const c) f.toHolder x).trans
    (by rw [TauCeti.HolderSpace.const_apply])

noncomputable instance : AddCommGroup (DiskHolderSpace α R) :=
  toHolder_injective.addCommGroup toHolder rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : Module ℝ (DiskHolderSpace α R) :=
  toHolder_injective.module ℝ
    { toFun := toHolder, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

noncomputable instance : Module ℂ (DiskHolderSpace α R) where
  one_smul f := ext fun x ↦ by simp
  mul_smul a b f := ext fun x ↦ by simp [mul_assoc]
  smul_zero a := ext fun x ↦ by simp
  smul_add a f g := ext fun x ↦ by simp [mul_add]
  add_smul a b f := ext fun x ↦ by simp [add_mul]
  zero_smul f := ext fun x ↦ by simp

noncomputable instance : IsScalarTower ℝ ℂ (DiskHolderSpace α R) where
  smul_assoc r c f := ext fun x ↦ by simp [Complex.real_smul, mul_assoc]

/-- The paper's weighted Hölder norm `‖f‖ = |f|_D + (2R)^α H_α[f]` on `DiskHolderSpace α R`. -/
noncomputable instance instNorm : Norm (DiskHolderSpace α R) where
  norm f := ‖f.toHolder.toBoundedContinuousFunction‖ + (2 * R) ^ (α : ℝ) *
    (nnHolderNorm α (f.toHolder.toBoundedContinuousFunction : closedBall (0 : ℂ) R → ℂ) : ℝ)

/-- Defining formula for the norm on `DiskHolderSpace α R`. -/
theorem norm_def (f : DiskHolderSpace α R) :
    ‖f‖ = ‖f.toHolder.toBoundedContinuousFunction‖ + (2 * R) ^ (α : ℝ) *
      (nnHolderNorm α (f.toHolder.toBoundedContinuousFunction : closedBall (0 : ℂ) R → ℂ) : ℝ) :=
  rfl

private lemma nnHolderNorm_eq_zero_of_le_zero (hR : R ≤ 0) (f : DiskHolderSpace α R) :
    nnHolderNorm α (f.toHolder.toBoundedContinuousFunction : closedBall (0 : ℂ) R → ℂ) = 0 := by
  have hsub : Subsingleton (closedBall (0 : ℂ) R) := ⟨fun x y ↦ Subtype.ext <| by
    rw [norm_eq_zero.mp (le_antisymm ((mem_closedBall_zero_iff.mp x.2).trans hR) (norm_nonneg _)),
      norm_eq_zero.mp (le_antisymm ((mem_closedBall_zero_iff.mp y.2).trans hR) (norm_nonneg _))]⟩
  exact f.toHolder.memHolder.nnHolderNorm_eq_zero.mpr fun x y ↦ by rw [Subsingleton.elim x y]

private lemma norm_eq_bcf_of_le_zero (hR : R ≤ 0) (f : DiskHolderSpace α R) :
    ‖f‖ = ‖f.toHolder.toBoundedContinuousFunction‖ := by
  rw [norm_def, nnHolderNorm_eq_zero_of_le_zero hR f]; simp

/-- `ℂ`-scalar homogeneity of the norm on `DiskHolderSpace α R`. -/
theorem norm_smul_complex (c : ℂ) (f : DiskHolderSpace α R) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  have hbcf : (c • f).toHolder.toBoundedContinuousFunction =
      c • f.toHolder.toBoundedContinuousFunction := by
    ext x
    rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply,
      FunLike.coe_smul, Pi.smul_apply,
      TauCeti.HolderSpace.toBoundedContinuousFunction_apply, smul_eq_mul]
    exact smul_complex_apply c f x
  rw [norm_def, norm_def, hbcf, norm_smul,
    show ((c • f.toHolder.toBoundedContinuousFunction : closedBall (0 : ℂ) R →ᵇ ℂ) :
      closedBall (0 : ℂ) R → ℂ) =
      c • (f.toHolder.toBoundedContinuousFunction : closedBall (0 : ℂ) R → ℂ) from rfl,
    f.toHolder.memHolder.nnHolderNorm_smul c]
  simp only [NNReal.coe_mul, coe_nnNorm]; ring

/-- `ℝ`-scalar homogeneity of the norm on `DiskHolderSpace α R`. -/
theorem norm_smul_real (c : ℝ) (f : DiskHolderSpace α R) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  rw [show c • f = (c : ℂ) • f from ext fun x ↦ by
    rw [smul_real_apply, smul_complex_apply, Complex.real_smul],
    norm_smul_complex, Complex.norm_real]

/-- `DiskHolderSpace α R` is a normed additive commutative group. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (DiskHolderSpace α R) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun f ↦ by
        by_cases hR : R ≤ 0
        · rw [norm_eq_bcf_of_le_zero hR]; exact norm_nonneg _
        · push Not at hR; rw [norm_def]
          exact add_nonneg (norm_nonneg _)
            (mul_nonneg (Real.rpow_nonneg (by linarith) _) (NNReal.coe_nonneg _))
      norm_smul := norm_smul_real
      norm_triangle := fun f g ↦ by
        have hadd := TauCeti.HolderSpace.toBoundedContinuousFunction_add f.toHolder g.toHolder
        by_cases hR : R ≤ 0
        · simp only [norm_eq_bcf_of_le_zero hR, toHolder_add]; exact hadd ▸ norm_add_le _ _
        · push Not at hR; simp only [norm_def, toHolder_add, hadd]
          have hhol : (nnHolderNorm α ((f.toHolder.toBoundedContinuousFunction +
                g.toHolder.toBoundedContinuousFunction : closedBall (0 : ℂ) R →ᵇ ℂ) :
                closedBall (0 : ℂ) R → ℂ) : ℝ) ≤
              nnHolderNorm α (f.toHolder.toBoundedContinuousFunction : closedBall (0 : ℂ) R → ℂ) +
                nnHolderNorm α (g.toHolder.toBoundedContinuousFunction :
                  closedBall (0 : ℂ) R → ℂ) := by
            exact_mod_cast f.toHolder.memHolder.nnHolderNorm_add_le g.toHolder.memHolder
          have hsup := norm_add_le f.toHolder.toBoundedContinuousFunction
            g.toHolder.toBoundedContinuousFunction
          have hpow : 0 ≤ (2 * R) ^ (α : ℝ) := Real.rpow_nonneg (by linarith) _
          nlinarith
      norm_eq_zero_iff := fun f ↦ ⟨fun hf ↦ by
          have hbcf0 : ‖f.toHolder.toBoundedContinuousFunction‖ = 0 := by
            by_cases hR : R ≤ 0
            · rwa [norm_eq_bcf_of_le_zero hR] at hf
            · push Not at hR; rw [norm_def] at hf
              have h1 := norm_nonneg f.toHolder.toBoundedContinuousFunction
              have h2 := mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 2 * R) (α : ℝ))
                (NNReal.coe_nonneg (nnHolderNorm α (f.toHolder.toBoundedContinuousFunction :
                  closedBall (0 : ℂ) R → ℂ)))
              linarith
          exact ext fun x ↦ by
            simpa using congr_arg (fun u : closedBall (0 : ℂ) R →ᵇ ℂ ↦ u x)
              (norm_eq_zero.mp hbcf0),
        by rintro rfl; rw [norm_def, show (0 : DiskHolderSpace α R).toHolder = 0 from rfl,
             TauCeti.HolderSpace.toBoundedContinuousFunction_zero, norm_zero,
             show ((0 : closedBall (0 : ℂ) R →ᵇ ℂ) : closedBall (0 : ℂ) R → ℂ) = 0 from rfl,
             nnHolderNorm_zero]; simp⟩ }

noncomputable instance : Ring (DiskHolderSpace α R) :=
  toHolder_injective.ring toHolder rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `DiskHolderSpace α R` is a normed commutative ring: `‖f * g‖ ≤ ‖f‖ * ‖g‖` (Lemma 2.1). -/
noncomputable instance instNormedCommRing : NormedCommRing (DiskHolderSpace α R) where
  __ := (inferInstance : Ring (DiskHolderSpace α R))
  __ := (inferInstance : NormedAddCommGroup (DiskHolderSpace α R))
  mul_comm f g := ext fun x ↦ by simp [mul_comm]
  norm_mul_le f g := by
    have hmul := TauCeti.HolderSpace.toBoundedContinuousFunction_mul f.toHolder g.toHolder
    by_cases hR : R ≤ 0
    · simp only [norm_eq_bcf_of_le_zero hR, toHolder_mul]; exact hmul ▸ norm_mul_le _ _
    · push Not at hR
      set F := f.toHolder.toBoundedContinuousFunction
      set G := g.toHolder.toBoundedContinuousFunction
      set C : ℝ≥0 := ‖F‖₊ * nnHolderNorm α (G : closedBall (0 : ℂ) R → ℂ) +
        ‖G‖₊ * nnHolderNorm α (F : closedBall (0 : ℂ) R → ℂ)
      have hhw : HolderOnWith C α ((F * G : closedBall (0 : ℂ) R →ᵇ ℂ) :
          closedBall (0 : ℂ) R → ℂ) univ := HolderOnWith.of_dist_le fun x _ y _ ↦ by
        simp only [FunLike.coe_mul, Pi.mul_apply, dist_eq_norm]
        have hgx := g.toHolder.memHolder.holderWith.dist_le x y
        have hfy := f.toHolder.memHolder.holderWith.dist_le x y
        rw [dist_eq_norm] at hgx hfy
        rw [show F x * G x - F y * G y = F x * (G x - G y) + (F x - F y) * G y by ring]
        calc ‖F x * (G x - G y) + (F x - F y) * G y‖
            ≤ ‖F x‖ * ‖G x - G y‖ + ‖F x - F y‖ * ‖G y‖ := by
              simpa [norm_mul] using norm_add_le (F x * (G x - G y)) ((F x - F y) * G y)
          _ ≤ ‖F‖ * ((nnHolderNorm α (G : closedBall (0 : ℂ) R → ℂ) : ℝ) * dist x y ^ (α : ℝ)) +
              ((nnHolderNorm α (F : closedBall (0 : ℂ) R → ℂ) : ℝ) * dist x y ^ (α : ℝ)) *
                ‖G‖ := by
              have hfx := F.norm_coe_le_norm x; have hgy := G.norm_coe_le_norm y; gcongr
          _ = (C : ℝ) * dist x y ^ (α : ℝ) := by simp [C]; ring
      have hhol : (nnHolderNorm α ((F * G : closedBall (0 : ℂ) R →ᵇ ℂ) :
            closedBall (0 : ℂ) R → ℂ) : ℝ) ≤
          ‖F‖ * (nnHolderNorm α (G : closedBall (0 : ℂ) R → ℂ) : ℝ) +
            ‖G‖ * (nnHolderNorm α (F : closedBall (0 : ℂ) R → ℂ) : ℝ) := by
        simpa [C] using show (nnHolderNorm α ((F * G : closedBall (0 : ℂ) R →ᵇ ℂ) :
          closedBall (0 : ℂ) R → ℂ) : ℝ) ≤ C from
          by exact_mod_cast (holderOnWith_univ.mp hhw).nnholderNorm_le
      have hsup := norm_mul_le F G
      have hpow : 0 ≤ (2 * R) ^ (α : ℝ) := Real.rpow_nonneg (by linarith) _
      have hnn := mul_nonneg (mul_nonneg hpow (NNReal.coe_nonneg
        (nnHolderNorm α (F : closedBall (0 : ℂ) R → ℂ))))
        (mul_nonneg hpow (NNReal.coe_nonneg (nnHolderNorm α (G : closedBall (0 : ℂ) R → ℂ))))
      rw [norm_def, norm_def, norm_def, toHolder_mul, hmul]; nlinarith

noncomputable instance : Algebra ℂ (DiskHolderSpace α R) :=
  Algebra.ofModule (fun c f g ↦ ext fun x ↦ by simp [mul_assoc])
    (fun c f g ↦ ext fun x ↦ by simp [mul_left_comm])

noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (DiskHolderSpace α R) :=
  { toModule := inferInstance, norm_smul_le := fun c f ↦ (norm_smul_complex c f).le }

noncomputable instance instNormedSpaceReal : NormedSpace ℝ (DiskHolderSpace α R) :=
  { toModule := inferInstance, norm_smul_le := fun c f ↦ (norm_smul_real c f).le }

noncomputable instance instNormedAlgebraComplex : NormedAlgebra ℂ (DiskHolderSpace α R) :=
  { toAlgebra := inferInstance, norm_smul_le := fun c f ↦ (norm_smul_complex c f).le }

/-- For `0 ≤ R`, the norm of `DiskHolderSpace.ofFun` matches `diskHolderNorm α R f`. -/
theorem norm_ofFun_eq (hR : 0 ≤ R) (f : ℂ → ℂ) (hfc : ContinuousOn f (closedBall (0 : ℂ) R))
    (hf : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f)) :
    ‖ofFun f hfc hf‖ = diskHolderNorm α R f := by
  have hbcf := TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact
      ⟨(closedBall (0 : ℂ) R).domRestrict f, hfc.domRestrict⟩) hf
  rw [norm_def, diskHolderNorm_def, show (ofFun f hfc hf).toHolder.toBoundedContinuousFunction =
    BoundedContinuousFunction.mkOfCompact ⟨(closedBall (0 : ℂ) R).domRestrict f, hfc.domRestrict⟩
    from hbcf, holderSeminorm_def]
  congr 1
  exact le_antisymm
    ((BoundedContinuousFunction.norm_le (diskSupNorm_nonneg hR hfc)).mpr fun x ↦
      norm_le_diskSupNorm hfc x.2)
    (diskSupNorm_le hR fun z hz ↦ (BoundedContinuousFunction.mkOfCompact
      ⟨(closedBall (0 : ℂ) R).domRestrict f, hfc.domRestrict⟩).norm_coe_le_norm ⟨z, hz⟩)

/-- `DiskHolderSpace α R` is complete, hence a Banach algebra (Lemma 2.1). -/
instance instCompleteSpace : CompleteSpace (DiskHolderSpace α R) := by
  have hequiv : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f : DiskHolderSpace α R,
      c * ‖f.toHolder‖ ≤ ‖f‖ ∧ ‖f‖ ≤ C * ‖f.toHolder‖ := by
    by_cases hR : R ≤ 0
    · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun f ↦ ?_⟩
      have heq : ‖f‖ = ‖f.toHolder‖ := by
        rw [norm_eq_bcf_of_le_zero hR, TauCeti.HolderSpace.norm_def,
          nnHolderNorm_eq_zero_of_le_zero hR]; simp
      simp [heq]
    · push Not at hR
      set w : ℝ := (2 * R) ^ (α : ℝ)
      have hw : 0 < w := Real.rpow_pos_of_pos (by linarith) _
      refine ⟨min 1 w, max 1 w, lt_min zero_lt_one hw,
        lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun f ↦ ⟨?_, ?_⟩⟩
      · rw [TauCeti.HolderSpace.norm_def, norm_def, mul_add]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (NNReal.coe_nonneg _))
      · rw [TauCeti.HolderSpace.norm_def, norm_def, mul_add]
        exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (NNReal.coe_nonneg _))
  obtain ⟨c, C, hc, hC, hbd⟩ := hequiv
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcu : CauchySeq (fun n ↦ (u n).toHolder) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (c * ε) (mul_pos hc hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := (hbd (u m - u n)).1; have h2 : dist (u m) (u n) < c * ε := hN m hm n hn
    rw [dist_eq_norm] at h2 ⊢; change ‖(u m - u n).toHolder‖ < ε; nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨⟨L⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε / C) (div_pos hε hC)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := (hbd (u n - ⟨L⟩)).2; have h2 : dist (u n).toHolder L < ε / C := hN n hn
  rw [dist_eq_norm] at h2 ⊢
  have h3 : C * ‖(u n - ⟨L⟩).toHolder‖ < ε := (lt_div_iff₀' hC).mp h2
  linarith

end DiskHolderSpace

/-! #### Function-Level `diskHolderNorm` Corollaries (Lemma 2.1) -/

/-- `diskSupNorm` depends only on values on `closedBall 0 R`. -/
theorem diskSupNorm_congr {E : Type*} [SeminormedAddCommGroup E] {R : ℝ} {f g : ℂ → E}
    (hfg : EqOn f g (closedBall (0 : ℂ) R)) : diskSupNorm R f = diskSupNorm R g := by
  simp only [diskSupNorm_def]; congr 1; ext y
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by dsimp only at h ⊢; rw [← h, hfg hz]⟩,
    fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by dsimp only at h ⊢; rw [← h, hfg hz]⟩⟩

/-- `holderSeminorm` depends only on values on `closedBall 0 R`. -/
theorem holderSeminorm_congr {E : Type*} [MetricSpace E] {α : ℝ≥0} {R : ℝ} {f g : ℂ → E}
    (hfg : EqOn f g (closedBall (0 : ℂ) R)) : holderSeminorm α R f = holderSeminorm α R g := by
  have hdom : (closedBall (0 : ℂ) R).domRestrict f = (closedBall (0 : ℂ) R).domRestrict g := by
    ext ⟨z, hz⟩; exact hfg hz
  simp only [holderSeminorm_def, hdom]

/-- `diskHolderNorm` depends only on values on `closedBall 0 R`. -/
theorem diskHolderNorm_congr {E : Type*} [NormedAddCommGroup E] {α : ℝ≥0} {R : ℝ} {f g : ℂ → E}
    (hfg : EqOn f g (closedBall (0 : ℂ) R)) : diskHolderNorm α R f = diskHolderNorm α R g := by
  rw [diskHolderNorm_def, diskHolderNorm_def, diskSupNorm_congr hfg, holderSeminorm_congr hfg]

/-- `MemHolder` on `closedBall 0 R` depends only on values on `closedBall 0 R`. -/
theorem memHolder_domRestrict_congr {E : Type*} [MetricSpace E] {α : ℝ≥0} {R : ℝ} {f g : ℂ → E}
    (hfg : EqOn f g (closedBall (0 : ℂ) R)) :
    MemHolder α ((closedBall (0 : ℂ) R).domRestrict f) ↔
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict g) := by
  have hdom : (closedBall (0 : ℂ) R).domRestrict f = (closedBall (0 : ℂ) R).domRestrict g := by
    ext ⟨z, hz⟩; exact hfg hz
  rw [hdom]

/-- `diskSupNorm R 0 = 0`. -/
@[simp] theorem diskSupNorm_zero {E : Type*} [SeminormedAddCommGroup E] (R : ℝ) :
    diskSupNorm R (0 : ℂ → E) = 0 := by
  rw [diskSupNorm_def]
  by_cases hR : 0 ≤ R
  · refine le_antisymm
      (csSup_le ⟨0, 0, mem_closedBall_self hR, by simp⟩ (by rintro _ ⟨_, _, rfl⟩; simp))
      (le_csSup (bddAbove_def.mpr ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
        ⟨0, mem_closedBall_self hR, by simp⟩)
  · simp [closedBall_eq_empty.mpr (not_le.mp hR)]

/-- `holderSeminorm α R 0 = 0`. -/
@[simp] theorem holderSeminorm_zero {E : Type*} [MetricSpace E] [Zero E] (α : ℝ≥0) (R : ℝ) :
    holderSeminorm α R (0 : ℂ → E) = 0 := by
  rw [holderSeminorm_def, show (closedBall (0 : ℂ) R).domRestrict (0 : ℂ → E) = 0 from rfl,
    nnHolderNorm_zero]; rfl

/-- `holderSeminorm` vanishes on constants. -/
@[simp] theorem holderSeminorm_const {E : Type*} [MetricSpace E] (α : ℝ≥0) (R : ℝ) (c : E) :
    holderSeminorm α R (fun _ : ℂ ↦ c) = 0 := by
  rw [holderSeminorm_def, show (closedBall (0 : ℂ) R).domRestrict (fun _ : ℂ ↦ c) =
    Function.const _ c from rfl, nnHolderNorm_const]; rfl

/-- `diskHolderNorm α R 0 = 0`. -/
@[simp] theorem diskHolderNorm_zero {E : Type*} [NormedAddCommGroup E] (α : ℝ≥0) (R : ℝ) :
    diskHolderNorm α R (0 : ℂ → E) = 0 := by simp [diskHolderNorm_def]

/-- `diskHolderNorm` of a constant `c` on `closedBall 0 R` (`0 ≤ R`) equals `‖c‖`. -/
theorem diskHolderNorm_const {E : Type*} [NormedAddCommGroup E] {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (c : E) : diskHolderNorm α R (fun _ : ℂ ↦ c) = ‖c‖ := by
  have hsup : diskSupNorm R (fun _ : ℂ ↦ c) = ‖c‖ :=
    le_antisymm (diskSupNorm_le hR fun _ _ ↦ le_rfl)
      (norm_le_diskSupNorm continuousOn_const (mem_closedBall_self hR))
  simp [diskHolderNorm_def, hsup]

/-- Nonnegativity of `diskHolderNorm`. -/
theorem diskHolderNorm_nonneg {E : Type*} [NormedAddCommGroup E] {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    {f : ℂ → E} (hf : ContinuousOn f (closedBall (0 : ℂ) R)) : 0 ≤ diskHolderNorm α R f := by
  rw [diskHolderNorm_def]
  exact add_nonneg (diskSupNorm_nonneg hR hf)
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) (holderSeminorm_nonneg α R f))

/-- Supremum norm is bounded by `diskHolderNorm`. -/
theorem diskSupNorm_le_diskHolderNorm {E : Type*} [NormedAddCommGroup E] {α : ℝ≥0} {R : ℝ}
    (hR : 0 ≤ R) (f : ℂ → E) : diskSupNorm R f ≤ diskHolderNorm α R f := by
  rw [diskHolderNorm_def]
  exact le_add_of_nonneg_right
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) (holderSeminorm_nonneg α R f))

/-- Triangle inequality for `diskHolderNorm`. -/
theorem diskHolderNorm_add_le {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R) {f g : ℂ → ℂ}
    (hfc : ContinuousOn f (closedBall (0 : ℂ) R)) (hgc : ContinuousOn g (closedBall (0 : ℂ) R))
    (hf : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f))
    (hg : MemHolder α ((closedBall (0 : ℂ) R).domRestrict g)) :
    diskHolderNorm α R (f + g) ≤ diskHolderNorm α R f + diskHolderNorm α R g := by
  have hadd : MemHolder α ((closedBall (0 : ℂ) R).domRestrict (f + g)) := hf.add hg
  have heq : DiskHolderSpace.ofFun (f + g) (hfc.add hgc) hadd =
      DiskHolderSpace.ofFun f hfc hf + DiskHolderSpace.ofFun g hgc hg :=
    DiskHolderSpace.ext fun x ↦ by simp [DiskHolderSpace.ofFun_apply]
  rw [← DiskHolderSpace.norm_ofFun_eq hR (f + g) (hfc.add hgc) hadd,
    ← DiskHolderSpace.norm_ofFun_eq hR f hfc hf, ← DiskHolderSpace.norm_ofFun_eq hR g hgc hg, heq]
  exact norm_add_le _ _

/-- `ℂ`-scalar homogeneity for `diskHolderNorm`. -/
theorem diskHolderNorm_smul {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R) (c : ℂ) {f : ℂ → ℂ}
    (hfc : ContinuousOn f (closedBall (0 : ℂ) R))
    (hf : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f)) :
    diskHolderNorm α R (c • f) = ‖c‖ * diskHolderNorm α R f := by
  have hsm : MemHolder α ((closedBall (0 : ℂ) R).domRestrict (c • f)) := hf.smul
  have heq : DiskHolderSpace.ofFun (c • f) (hfc.const_smul c) hsm =
      c • DiskHolderSpace.ofFun f hfc hf :=
    DiskHolderSpace.ext fun x ↦ by simp [DiskHolderSpace.ofFun_apply]
  rw [← DiskHolderSpace.norm_ofFun_eq hR (c • f) (hfc.const_smul c) hsm,
    ← DiskHolderSpace.norm_ofFun_eq hR f hfc hf, heq, DiskHolderSpace.norm_smul_complex]

/-- Symmetry of `diskHolderNorm (f - g)`. -/
theorem diskHolderNorm_sub_comm {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R) {f g : ℂ → ℂ}
    (hfc : ContinuousOn f (closedBall (0 : ℂ) R)) (hgc : ContinuousOn g (closedBall (0 : ℂ) R))
    (hf : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f))
    (hg : MemHolder α ((closedBall (0 : ℂ) R).domRestrict g)) :
    diskHolderNorm α R (f - g) = diskHolderNorm α R (g - f) := by
  have hsub : ∀ {u v : ℂ → ℂ}, MemHolder α ((closedBall (0 : ℂ) R).domRestrict u) →
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict v) →
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (u - v)) := fun {u v} hu hv ↦ by
    have : (closedBall (0 : ℂ) R).domRestrict (u - v) =
        (closedBall (0 : ℂ) R).domRestrict u +
          (-1 : ℂ) • (closedBall (0 : ℂ) R).domRestrict v := by ext x; simp [sub_eq_add_neg]
    rw [this]; exact hu.add hv.smul
  rw [← DiskHolderSpace.norm_ofFun_eq hR (f - g) (hfc.sub hgc) (hsub hf hg),
    ← DiskHolderSpace.norm_ofFun_eq hR (g - f) (hgc.sub hfc) (hsub hg hf),
    show DiskHolderSpace.ofFun (f - g) (hfc.sub hgc) (hsub hf hg) =
      DiskHolderSpace.ofFun f hfc hf - DiskHolderSpace.ofFun g hgc hg from
        DiskHolderSpace.ext fun x ↦ by simp,
    show DiskHolderSpace.ofFun (g - f) (hgc.sub hfc) (hsub hg hf) =
      DiskHolderSpace.ofFun g hgc hg - DiskHolderSpace.ofFun f hfc hf from
        DiskHolderSpace.ext fun x ↦ by simp,
    norm_sub_rev]

/-- Product of two continuous `α`-Hölder functions on `closedBall 0 R` is `α`-Hölder. -/
theorem memHolder_mul_closedBall {α : ℝ≥0} {R : ℝ} {f g : ℂ → ℂ}
    (hfc : ContinuousOn f (closedBall (0 : ℂ) R)) (hgc : ContinuousOn g (closedBall (0 : ℂ) R))
    (hf : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f))
    (hg : MemHolder α ((closedBall (0 : ℂ) R).domRestrict g)) :
    MemHolder α ((closedBall (0 : ℂ) R).domRestrict (f * g)) := by
  have hm := (DiskHolderSpace.ofFun f hfc hf * DiskHolderSpace.ofFun g hgc hg).toHolder.memHolder
  have heq : (((DiskHolderSpace.ofFun f hfc hf *
      DiskHolderSpace.ofFun g hgc hg).toHolder.toBoundedContinuousFunction) :
      closedBall (0 : ℂ) R → ℂ) = (closedBall (0 : ℂ) R).domRestrict (f * g) := by
    ext x
    rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
    exact (DiskHolderSpace.mul_apply _ _ x).trans (by simp [DiskHolderSpace.ofFun_apply])
  rwa [heq] at hm

/-- Submultiplicativity of `diskHolderNorm` (function-level Lemma 2.1): `‖fg‖ ≤ ‖f‖ ‖g‖`. -/
theorem diskHolderNorm_mul_le {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R) {f g : ℂ → ℂ}
    (hfc : ContinuousOn f (closedBall (0 : ℂ) R)) (hgc : ContinuousOn g (closedBall (0 : ℂ) R))
    (hf : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f))
    (hg : MemHolder α ((closedBall (0 : ℂ) R).domRestrict g)) :
    diskHolderNorm α R (f * g) ≤ diskHolderNorm α R f * diskHolderNorm α R g := by
  have hmul := memHolder_mul_closedBall hfc hgc hf hg
  have heq : DiskHolderSpace.ofFun (f * g) (hfc.mul hgc) hmul =
      DiskHolderSpace.ofFun f hfc hf * DiskHolderSpace.ofFun g hgc hg :=
    DiskHolderSpace.ext fun x ↦ by simp [DiskHolderSpace.ofFun_apply]
  rw [← DiskHolderSpace.norm_ofFun_eq hR (f * g) (hfc.mul hgc) hmul,
    ← DiskHolderSpace.norm_ofFun_eq hR f hfc hf, ← DiskHolderSpace.norm_ofFun_eq hR g hgc hg, heq]
  exact norm_mul_le _ _

/-- Finite-sum triangle inequality for `diskHolderNorm`. -/
theorem diskHolderNorm_sum_le {ι : Type*} {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R) (s : Finset ι)
    (f : ι → ℂ → ℂ) (hfc : ∀ i ∈ s, ContinuousOn (f i) (closedBall (0 : ℂ) R))
    (hf : ∀ i ∈ s, MemHolder α ((closedBall (0 : ℂ) R).domRestrict (f i))) :
    diskHolderNorm α R (∑ i ∈ s, f i) ≤ ∑ i ∈ s, diskHolderNorm α R (f i) := by
  classical
  have hcont_sum : ∀ t : Finset ι, (∀ i ∈ t, ContinuousOn (f i) (closedBall (0 : ℂ) R)) →
      ContinuousOn (∑ i ∈ t, f i) (closedBall (0 : ℂ) R) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty]; exact continuousOn_const
    | insert a t ha ih =>
      intro ht; rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  have hmem_sum : ∀ t : Finset ι,
      (∀ i ∈ t, MemHolder α ((closedBall (0 : ℂ) R).domRestrict (f i))) →
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (∑ i ∈ t, f i)) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      intro _; rw [Finset.sum_empty]
      exact (memHolder_zero : MemHolder α (0 : closedBall (0 : ℂ) R → ℂ))
    | insert a t ha ih =>
      intro ht; rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := diskHolderNorm_add_le hR (hfc a (Finset.mem_insert_self a t))
      (hcont_sum t fun i hi ↦ hfc i (Finset.mem_insert_of_mem hi))
      (hf a (Finset.mem_insert_self a t))
      (hmem_sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have h2 := ih (fun i hi ↦ hfc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    linarith

/-- Complex conjugation preserves `diskHolderNorm`. -/
theorem diskHolderNorm_conj (α : ℝ≥0) (R : ℝ) (f : ℂ → ℂ) :
    diskHolderNorm α R (fun z ↦ conj (f z)) = diskHolderNorm α R f := by
  rw [diskHolderNorm_def, diskHolderNorm_def]
  have hsup : diskSupNorm R (fun z ↦ conj (f z)) = diskSupNorm R f := by simp [diskSupNorm_def]
  have hed : ∀ u v : ℂ, edist (conj u) (conj v) = edist u v := fun u v ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj]
  have hiff : ∀ C : ℝ≥0,
      HolderWith C α ((closedBall (0 : ℂ) R).domRestrict (fun z ↦ conj (f z))) ↔
        HolderWith C α ((closedBall (0 : ℂ) R).domRestrict f) := fun C ↦
    ⟨fun h x y ↦ by simpa only [domRestrict_apply, hed] using h x y,
     fun h x y ↦ by simpa only [domRestrict_apply, hed] using h x y⟩
  have he : eHolderNorm α ((closedBall (0 : ℂ) R).domRestrict (fun z ↦ conj (f z))) =
      eHolderNorm α ((closedBall (0 : ℂ) R).domRestrict f) := by simp only [eHolderNorm, hiff]
  rw [hsup, holderSeminorm_def, holderSeminorm_def]; simp only [nnHolderNorm, he]

/-- Complex conjugation preserves `MemHolder` on `closedBall 0 R`. -/
theorem memHolder_conj_closedBall {α : ℝ≥0} {R : ℝ} {f : ℂ → ℂ}
    (hf : MemHolder α ((closedBall (0 : ℂ) R).domRestrict f)) :
    MemHolder α ((closedBall (0 : ℂ) R).domRestrict (fun z ↦ conj (f z))) :=
  (show HolderWith (nnHolderNorm α ((closedBall (0 : ℂ) R).domRestrict f)) α
    ((closedBall (0 : ℂ) R).domRestrict (fun z ↦ conj (f z))) from fun x y ↦ by
    have hed : edist (conj (f x.1)) (conj (f y.1)) = edist (f x.1) (f y.1) := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj]
    simpa only [domRestrict_apply, hed] using hf.holderWith x y).memHolder

/-- `z ↦ z` is `α`-Hölder on `closedBall 0 R` with constant `(2R)^{1-α}` for `α ≤ 1`. -/
theorem holderOnWith_id_closedBall {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R) (hα : (α : ℝ) ≤ 1) :
    HolderOnWith (NNReal.mk ((2 * R) ^ (1 - (α : ℝ))) (Real.rpow_nonneg (by linarith) _)) α
      (fun z : ℂ ↦ z) (closedBall (0 : ℂ) R) := by
  refine HolderOnWith.of_dist_le fun z hz z' hz' ↦ ?_
  change dist z z' ≤ (2 * R) ^ (1 - (α : ℝ)) * dist z z' ^ (α : ℝ)
  by_cases hzz' : z = z'
  · subst hzz'; simp only [dist_self]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg le_rfl _)
  · have h2R : dist z z' ≤ 2 * R := by
      calc dist z z' ≤ dist z 0 + dist 0 z' := dist_triangle z 0 z'
        _ = ‖z‖ + ‖z'‖ := by simp [dist_eq_norm]
        _ ≤ R + R := add_le_add (mem_closedBall_zero_iff.mp hz) (mem_closedBall_zero_iff.mp hz')
        _ = 2 * R := by ring
    calc dist z z' = dist z z' ^ ((1 - (α : ℝ)) + (α : ℝ)) := by simp
      _ = dist z z' ^ (1 - (α : ℝ)) * dist z z' ^ (α : ℝ) := Real.rpow_add (dist_pos.mpr hzz') _ _
      _ ≤ (2 * R) ^ (1 - (α : ℝ)) * dist z z' ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg h2R (by linarith))
            (Real.rpow_nonneg dist_nonneg _)

/-- Exact algebra norm of `z ↦ z` on `D_R`: `‖z‖ = 3R` (Section 2.2). -/
theorem diskHolderNorm_id_eq {α : ℝ≥0} {R : ℝ} (hR : 0 < R) (hα : (α : ℝ) ≤ 1) :
    diskHolderNorm α R (fun z : ℂ ↦ z) = 3 * R := by
  have hRmem : (R : ℂ) ∈ closedBall (0 : ℂ) R := by simp [abs_of_pos hR]
  have hsup : diskSupNorm R (fun z : ℂ ↦ z) = R :=
    le_antisymm (diskSupNorm_le hR.le fun _ hz ↦ mem_closedBall_zero_iff.mp hz)
      (by simpa [abs_of_pos hR] using
        norm_le_diskSupNorm (f := fun z : ℂ ↦ z) continuousOn_id hRmem)
  have hmem : MemHolder α ((closedBall (0 : ℂ) R).domRestrict (fun z : ℂ ↦ z)) :=
    (HolderWith.restrict_iff.mpr (holderOnWith_id_closedBall hR.le hα)).memHolder
  have hhol_le : (2 * R) ^ (α : ℝ) * holderSeminorm α R (fun z : ℂ ↦ z) ≤ 2 * R := by
    have h1 := holderSeminorm_le_of_holderOnWith (holderOnWith_id_closedBall hR.le hα)
    calc (2 * R) ^ (α : ℝ) * holderSeminorm α R (fun z : ℂ ↦ z)
        ≤ (2 * R) ^ (α : ℝ) * (2 * R) ^ (1 - (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)
      _ = 2 * R := by rw [← Real.rpow_add (by linarith)]; simp
  have hhol_ge : 2 * R ≤ (2 * R) ^ (α : ℝ) * holderSeminorm α R (fun z : ℂ ↦ z) := by
    have hbd := norm_sub_le_holderSeminorm hmem hRmem (show (-(R : ℂ)) ∈ closedBall (0 : ℂ) R by
      simp [abs_of_pos hR])
    have hdiff : ‖(R : ℂ) - -(R : ℂ)‖ = 2 * R := by
      rw [sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
    rw [hdiff] at hbd; linarith
  rw [diskHolderNorm_def, hsup, le_antisymm hhol_le hhol_ge]; ring

/-- Monomials `z^i z̄^j` are `α`-Hölder on `closedBall 0 R` for `α ≤ 1`. -/
theorem memHolder_pow_mul_conj_pow {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R) (hα : (α : ℝ) ≤ 1) (i j : ℕ) :
    MemHolder α ((closedBall (0 : ℂ) R).domRestrict (fun z : ℂ ↦ z ^ i * conj z ^ j)) := by
  have hid : MemHolder α ((closedBall (0 : ℂ) R).domRestrict (fun z : ℂ ↦ z)) :=
    (HolderWith.restrict_iff.mpr (holderOnWith_id_closedBall hR hα)).memHolder
  have hpow : ∀ n : ℕ, MemHolder α ((closedBall (0 : ℂ) R).domRestrict (fun z : ℂ ↦ z ^ n)) := by
    intro n; induction n with
    | zero => exact (memHolder_const' : MemHolder α (fun _ : closedBall (0 : ℂ) R ↦ (1 : ℂ)))
    | succ n ih =>
      rw [show (fun z : ℂ ↦ z ^ (n + 1)) = (fun z : ℂ ↦ z ^ n) * (fun z : ℂ ↦ z) from by
        ext z; simp [pow_succ]]
      exact memHolder_mul_closedBall (continuousOn_id.pow n) continuousOn_id ih hid
  have hconj : MemHolder α ((closedBall (0 : ℂ) R).domRestrict (fun z : ℂ ↦ conj z ^ j)) := by
    rw [show (fun z : ℂ ↦ conj z ^ j) = (fun z : ℂ ↦ conj (z ^ j)) from by ext z; simp]
    exact memHolder_conj_closedBall (hpow j)
  exact memHolder_mul_closedBall (continuousOn_id.pow i)
    ((Complex.continuous_conj.continuousOn).pow j) (hpow i) hconj

/-- Monomial algebra norm estimate `‖z^i z̄^j‖ ≤ (3R)^{i+j}`. -/
theorem diskHolderNorm_pow_mul_conj_pow {α : ℝ≥0} {R : ℝ} (hR : 0 < R) (hα : (α : ℝ) ≤ 1)
    (i j : ℕ) :
    diskHolderNorm α R (fun z : ℂ ↦ z ^ i * conj z ^ j) ≤ (3 * R) ^ (i + j) := by
  have hid : MemHolder α ((closedBall (0 : ℂ) R).domRestrict (fun z : ℂ ↦ z)) :=
    (HolderWith.restrict_iff.mpr (holderOnWith_id_closedBall hR.le hα)).memHolder
  set zEl := DiskHolderSpace.ofFun (fun z : ℂ ↦ z) continuousOn_id hid
  set zbEl := DiskHolderSpace.ofFun (fun z : ℂ ↦ conj z)
    Complex.continuous_conj.continuousOn (memHolder_conj_closedBall hid)
  have hmc : ContinuousOn (fun z : ℂ ↦ z ^ i * conj z ^ j) (closedBall (0 : ℂ) R) :=
    (continuousOn_id.pow i).mul ((Complex.continuous_conj.continuousOn).pow j)
  have hmon : DiskHolderSpace.ofFun (fun z : ℂ ↦ z ^ i * conj z ^ j) hmc
      (memHolder_pow_mul_conj_pow hR.le hα i j) = zEl ^ i * zbEl ^ j := by
    ext x; rw [DiskHolderSpace.ofFun_apply, DiskHolderSpace.mul_apply, DiskHolderSpace.pow_apply,
      DiskHolderSpace.pow_apply, DiskHolderSpace.ofFun_apply, DiskHolderSpace.ofFun_apply]
  have h1norm : ‖(1 : DiskHolderSpace α R)‖ = 1 := by
    have h1m : MemHolder α ((closedBall (0 : ℂ) R).domRestrict (fun _ : ℂ ↦ (1 : ℂ))) :=
      memHolder_const' (r := α) (c := (1 : ℂ))
    rw [show (1 : DiskHolderSpace α R) =
        DiskHolderSpace.ofFun (fun _ ↦ (1 : ℂ)) continuousOn_const h1m from
        DiskHolderSpace.ext fun x ↦ by simp,
      DiskHolderSpace.norm_ofFun_eq hR.le _ continuousOn_const h1m,
      diskHolderNorm_const hR.le]; simp
  have hpow_le : ∀ (u : DiskHolderSpace α R) (n : ℕ), ‖u‖ = 3 * R → ‖u ^ n‖ ≤ (3 * R) ^ n := by
    intro u n hu; induction n with
    | zero => rw [pow_zero, pow_zero, h1norm]
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (by rw [hu]; exact mul_le_mul_of_nonneg_right ih (by linarith))
  have hz_norm : ‖zEl‖ = 3 * R := by
    rw [DiskHolderSpace.norm_ofFun_eq hR.le, diskHolderNorm_id_eq hR hα]
  have hzb_norm : ‖zbEl‖ = 3 * R := by
    rw [DiskHolderSpace.norm_ofFun_eq hR.le, diskHolderNorm_conj, diskHolderNorm_id_eq hR hα]
  rw [← DiskHolderSpace.norm_ofFun_eq hR.le _ hmc (memHolder_pow_mul_conj_pow hR.le hα i j), hmon,
    pow_add]
  exact (norm_mul_le _ _).trans (mul_le_mul (hpow_le zEl i hz_norm) (hpow_le zbEl j hzb_norm)
    (norm_nonneg _) (pow_nonneg (by linarith) i))

end DiskHolderSpaceSection

/-! ### 2. Wirtinger Commutativity, Segment Chain Rule, and Lemma 2.2 -/

section WirtingerTaylorSection

/-- `wirtingerDerivOn s 0 = 0`. -/
@[simp] theorem wirtingerDerivOn_zero (s : Set ℂ) : wirtingerDerivOn s 0 = 0 := by
  ext z; simp [wirtingerDerivOn_apply, fderivWithin_zero]

/-- `conjWirtingerDerivOn s 0 = 0`. -/
@[simp] theorem conjWirtingerDerivOn_zero (s : Set ℂ) : conjWirtingerDerivOn s 0 = 0 := by
  ext z; simp [conjWirtingerDerivOn_apply, fderivWithin_zero]

/-- `wirtingerIter s i j 0 = 0`. -/
@[simp] theorem wirtingerIter_zero (s : Set ℂ) (i j : ℕ) : wirtingerIter s i j 0 = 0 := by
  induction i with
  | zero => induction j with
    | zero => simp [wirtingerIter_zero_zero]
    | succ j ih => simp [wirtingerIter_zero_succ, ih]
  | succ i ih => simp [wirtingerIter_succ_left, ih]

/-- Additivity of `wirtingerDerivOn` on `UniqueDiffOn` sets. -/
theorem wirtingerDerivOn_add {s : Set ℂ} (hs : UniqueDiffOn ℝ s) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℝ f s) (hg : DifferentiableOn ℝ g s) :
    EqOn (wirtingerDerivOn s (f + g)) (wirtingerDerivOn s f + wirtingerDerivOn s g) s :=
  fun z hz ↦ by
    simp only [wirtingerDerivOn_apply, Pi.add_apply,
      fderivWithin_add (hs z hz) (hf z hz) (hg z hz), add_apply]; ring

/-- Additivity of `conjWirtingerDerivOn` on `UniqueDiffOn` sets. -/
theorem conjWirtingerDerivOn_add {s : Set ℂ} (hs : UniqueDiffOn ℝ s) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℝ f s) (hg : DifferentiableOn ℝ g s) :
    EqOn (conjWirtingerDerivOn s (f + g))
      (conjWirtingerDerivOn s f + conjWirtingerDerivOn s g) s :=
  fun z hz ↦ by
    simp only [conjWirtingerDerivOn_apply, Pi.add_apply,
      fderivWithin_add (hs z hz) (hf z hz) (hg z hz), add_apply]; ring

/-- Scalar multiplication by `c : ℂ` commutes with `wirtingerDerivOn` on `UniqueDiffOn` sets. -/
theorem wirtingerDerivOn_smul_complex {s : Set ℂ} (hs : UniqueDiffOn ℝ s) (c : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℝ f s) :
    EqOn (wirtingerDerivOn s (c • f)) (c • wirtingerDerivOn s f) s := fun z hz ↦ by
  have h1 : fderivWithin ℝ (c • f) s z = c • fderivWithin ℝ f s z :=
    fderivWithin_const_smul (hs z hz) (hf z hz) c
  simp only [wirtingerDerivOn_apply, Pi.smul_apply, h1, smul_apply, smul_eq_mul]; ring

/-- Scalar multiplication by `c : ℂ` commutes with `conjWirtingerDerivOn`. -/
theorem conjWirtingerDerivOn_smul_complex {s : Set ℂ} (hs : UniqueDiffOn ℝ s) (c : ℂ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℝ f s) :
    EqOn (conjWirtingerDerivOn s (c • f)) (c • conjWirtingerDerivOn s f) s := fun z hz ↦ by
  have h1 : fderivWithin ℝ (c • f) s z = c • fderivWithin ℝ f s z :=
    fderivWithin_const_smul (hs z hz) (hf z hz) c
  simp only [conjWirtingerDerivOn_apply, Pi.smul_apply, h1, smul_apply, smul_eq_mul]; ring

/-- If `f` is `C^m` on `s` and `i + j + 1 ≤ m`, then `wirtingerIter s i j f` is `ℝ`-differentiable
on `s`. -/
theorem differentiableOn_wirtingerIter_of_succ {s : Set ℂ} (hs : UniqueDiffOn ℝ s)
    {m i j : ℕ} {f : ℂ → ℂ} (hf : ContDiffOn ℝ m f s) (hij : i + j + 1 ≤ m) :
    DifferentiableOn ℝ (wirtingerIter s i j f) s :=
  ((contDiffOn_wirtingerIter hs (m := m) (i := i) (j := j) hf (by omega)).of_le
    (by norm_cast; omega)).differentiableOn one_ne_zero

/-- Additivity of iterated Wirtinger derivatives `wirtingerIter`. -/
theorem wirtingerIter_add {s : Set ℂ} (hs : UniqueDiffOn ℝ s) {i j : ℕ} {f g : ℂ → ℂ}
    (hf : ContDiffOn ℝ (i + j : ℕ) f s) (hg : ContDiffOn ℝ (i + j : ℕ) g s) :
    EqOn (wirtingerIter s i j (f + g)) (wirtingerIter s i j f + wirtingerIter s i j g) s := by
  induction i with
  | zero => induction j with
    | zero => intro z _; simp [wirtingerIter_zero_zero]
    | succ j ih =>
      have hih := ih (hf.of_le (by norm_cast; omega)) (hg.of_le (by norm_cast; omega))
      intro z hz; simp only [wirtingerIter_zero_succ]; rw [conjWirtingerDerivOn_congr hih hz]
      exact conjWirtingerDerivOn_add hs (differentiableOn_wirtingerIter_of_succ hs hf (by omega))
        (differentiableOn_wirtingerIter_of_succ hs hg (by omega)) hz
  | succ i ih =>
    have hih := ih (hf.of_le (by norm_cast; omega)) (hg.of_le (by norm_cast; omega))
    intro z hz; simp only [wirtingerIter_succ_left]; rw [wirtingerDerivOn_congr hih hz]
    exact wirtingerDerivOn_add hs (differentiableOn_wirtingerIter_of_succ hs hf (by omega))
      (differentiableOn_wirtingerIter_of_succ hs hg (by omega)) hz

/-- `ℂ`-linearity of iterated Wirtinger derivatives `wirtingerIter`. -/
theorem wirtingerIter_smul_complex {s : Set ℂ} (hs : UniqueDiffOn ℝ s) (c : ℂ) {i j : ℕ}
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ (i + j : ℕ) f s) :
    EqOn (wirtingerIter s i j (c • f)) (c • wirtingerIter s i j f) s := by
  induction i with
  | zero => induction j with
    | zero => intro z _; simp [wirtingerIter_zero_zero]
    | succ j ih =>
      have hih := ih (hf.of_le (by norm_cast; omega))
      intro z hz; simp only [wirtingerIter_zero_succ]; rw [conjWirtingerDerivOn_congr hih hz]
      exact conjWirtingerDerivOn_smul_complex hs c
        (differentiableOn_wirtingerIter_of_succ hs hf (by omega)) hz
  | succ i ih =>
    have hih := ih (hf.of_le (by norm_cast; omega))
    intro z hz; simp only [wirtingerIter_succ_left]; rw [wirtingerDerivOn_congr hih hz]
    exact wirtingerDerivOn_smul_complex hs c
      (differentiableOn_wirtingerIter_of_succ hs hf (by omega)) hz

/-- On `closedBall 0 R` (`0 < R`), `∂̄(∂^i ∂̄^j f) = ∂^i ∂̄^{j+1} f` for `C^{i+j+1}` maps. -/
theorem conjWirtingerDerivOn_wirtingerIter_eq {R : ℝ} (hR : 0 < R) {i j : ℕ} {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ (i + j + 1 : ℕ) f (closedBall (0 : ℂ) R)) :
    EqOn (conjWirtingerDerivOn (closedBall (0 : ℂ) R)
        (wirtingerIter (closedBall (0 : ℂ) R) i j f))
      (wirtingerIter (closedBall (0 : ℂ) R) i (j + 1) f) (closedBall (0 : ℂ) R) := by
  induction i with
  | zero => intro z _; simp [wirtingerIter_zero_succ]
  | succ i ih =>
    have h2 : ContDiffOn ℝ 2 (wirtingerIter (closedBall (0 : ℂ) R) i j f)
        (closedBall (0 : ℂ) R) := by
      simpa [show i + 1 + j + 1 - (i + j) = 2 by omega] using
        contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR)
          (m := i + 1 + j + 1) (i := i) (j := j) hf (by omega)
    have hcomm := wirtingerDerivOn_conjWirtingerDerivOn_comm_closedBall hR h2
    have hih := ih (hf.of_le (by norm_cast; omega))
    intro z hz; simp only [wirtingerIter_succ_left]
    rw [← hcomm hz]; exact wirtingerDerivOn_congr hih hz

/-- Composition of iterated Wirtinger operators on `closedBall 0 R`:
`∂^{i₁} ∂̄^{j₁} (∂^{i₂} ∂̄^{j₂} f) = ∂^{i₁+i₂} ∂̄^{j₁+j₂} f`. -/
theorem wirtingerIter_wirtingerIter {R : ℝ} (hR : 0 < R) {i₁ j₁ i₂ j₂ : ℕ} {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ (i₁ + j₁ + i₂ + j₂ : ℕ) f (closedBall (0 : ℂ) R)) :
    EqOn (wirtingerIter (closedBall (0 : ℂ) R) i₁ j₁
        (wirtingerIter (closedBall (0 : ℂ) R) i₂ j₂ f))
      (wirtingerIter (closedBall (0 : ℂ) R) (i₁ + i₂) (j₁ + j₂) f)
      (closedBall (0 : ℂ) R) := by
  induction i₁ with
  | zero => induction j₁ with
    | zero => intro z _; simp [wirtingerIter_zero_zero]
    | succ j₁ ihj =>
      have hih := ihj (hf.of_le (by norm_cast; omega))
      intro z hz; simp only [wirtingerIter_zero_succ, zero_add] at hih ⊢
      rw [conjWirtingerDerivOn_congr hih hz]
      simpa [Nat.succ_add] using conjWirtingerDerivOn_wirtingerIter_eq hR
        (hf.of_le (m := ((i₂ + (j₁ + j₂) + 1 : ℕ) : WithTop ℕ∞)) (by norm_cast; omega)) hz
  | succ i₁ ihi =>
    have hih := ihi (hf.of_le (by norm_cast; omega))
    intro z hz; simp only [wirtingerIter_succ_left, Nat.succ_add]
    exact wirtingerDerivOn_congr hih hz

/-- The line segment `t ↦ z + t (z' - z)` for `t ∈ [0, 1]` stays inside `closedBall 0 R`. -/
theorem segment_mapsTo_closedBall {R : ℝ} {z z' : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) (hz' : z' ∈ closedBall (0 : ℂ) R) :
    MapsTo (fun t : ℝ ↦ z + (t : ℂ) * (z' - z)) (Icc (0 : ℝ) 1) (closedBall (0 : ℂ) R) := by
  intro t ht; dsimp only
  rw [show z + (t : ℂ) * (z' - z) = (1 - t) • z + t • z' by
    simp only [Complex.real_smul]; push_cast; ring]
  exact (convex_closedBall (0 : ℂ) R) hz hz' (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- First derivative along a segment `t ↦ f (z + t * (z' - z))` in Wirtinger form. -/
theorem hasDerivWithinAt_comp_segment {R : ℝ} {z z' : ℂ} {f : ℂ → ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) (hz' : z' ∈ closedBall (0 : ℂ) R)
    (hf : DifferentiableOn ℝ f (closedBall (0 : ℂ) R)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ ↦ f (z + (s : ℂ) * (z' - z)))
      ((z' - z) * wirtingerDerivOn (closedBall (0 : ℂ) R) f (z + (t : ℂ) * (z' - z)) +
        conj (z' - z) * conjWirtingerDerivOn (closedBall (0 : ℂ) R) f
          (z + (t : ℂ) * (z' - z)))
      (Icc (0 : ℝ) 1) t := by
  have hseg : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) * (z' - z)) (z' - z) t := by
    simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt.mul_const (z' - z)).const_add z
  have hmaps := segment_mapsTo_closedBall hz hz'
  have hcomp := (hf _ (hmaps ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
    hseg.hasDerivWithinAt hmaps
  rwa [fderivWithin_apply_eq_wirtinger] at hcomp

/-- Iterated Wirtinger chain rule along a segment `γ(t) = z + t * (z' - z)` in `D_R`. -/
theorem iteratedDerivWithin_comp_segment {R : ℝ} (hR : 0 < R) {k : ℕ} {z z' : ℂ} {f : ℂ → ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) (hz' : z' ∈ closedBall (0 : ℂ) R)
    (hf : ContDiffOn ℝ k f (closedBall (0 : ℂ) R)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun s : ℝ ↦ f (z + (s : ℂ) * (z' - z))) (Icc (0 : ℝ) 1) t =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℂ) *
        wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f (z + (t : ℂ) * (z' - z)) *
        (z' - z) ^ i * (conj (z' - z)) ^ (k - i) := by
  have huI := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have huD := uniqueDiffOn_closedBall_zero hR
  induction k generalizing t with
  | zero => simp [iteratedDerivWithin_zero]
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    have hEq : EqOn (iteratedDerivWithin k (fun s : ℝ ↦ f (z + (s : ℂ) * (z' - z))) (Icc 0 1))
        (fun s : ℝ ↦ ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℂ) *
          wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f (z + (s : ℂ) * (z' - z)) *
          (z' - z) ^ i * (conj (z' - z)) ^ (k - i)) (Icc (0 : ℝ) 1) :=
      fun s hs ↦ ih (hf.of_le (by norm_cast; omega)) hs
    rw [derivWithin_congr hEq (hEq ht)]
    set w := z' - z; set D := closedBall (0 : ℂ) R
    have hterm : ∀ i ∈ Finset.range (k + 1), HasDerivWithinAt
        (fun s : ℝ ↦ (Nat.choose k i : ℂ) * wirtingerIter D i (k - i) f (z + (s : ℂ) * w) *
          w ^ i * (conj w) ^ (k - i))
        ((Nat.choose k i : ℂ) * wirtingerIter D (i + 1) (k - i) f (z + (t : ℂ) * w) *
          w ^ (i + 1) * (conj w) ^ (k - i) +
         (Nat.choose k i : ℂ) * wirtingerIter D i (k + 1 - i) f (z + (t : ℂ) * w) *
          w ^ i * (conj w) ^ (k + 1 - i)) (Icc (0 : ℝ) 1) t := fun i hi ↦ by
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hhd := hasDerivWithinAt_comp_segment hz hz'
        (differentiableOn_wirtingerIter_of_succ huD (m := k + 1) (i := i) (j := k - i)
          hf (by omega)) ht
      have hconj_eq : conjWirtingerDerivOn D (wirtingerIter D i (k - i) f) (z + (t : ℂ) * w) =
          wirtingerIter D i (k + 1 - i) f (z + (t : ℂ) * w) := by
        have hf' : ContDiffOn ℝ (i + (k - i) + 1 : ℕ) f D := by
          rwa [show i + (k - i) + 1 = k + 1 by omega]
        simpa [show k - i + 1 = k + 1 - i by omega] using
          conjWirtingerDerivOn_wirtingerIter_eq hR hf' (segment_mapsTo_closedBall hz hz' ht)
      rw [show (fun s : ℝ ↦ (Nat.choose k i : ℂ) * wirtingerIter D i (k - i) f (z + (s : ℂ) * w) *
            w ^ i * (conj w) ^ (k - i)) = (fun s : ℝ ↦ ((Nat.choose k i : ℂ) * w ^ i *
            (conj w) ^ (k - i)) * wirtingerIter D i (k - i) f (z + (s : ℂ) * w)) from
          by ext s; ring]
      convert hhd.const_mul ((Nat.choose k i : ℂ) * w ^ i * (conj w) ^ (k - i)) using 1
      rw [← wirtingerIter_succ_left, hconj_eq, show k + 1 - i = (k - i) + 1 by omega,
        pow_succ, pow_succ]; ring
    rw [(HasDerivWithinAt.fun_sum hterm).derivWithin (huI t ht), Finset.sum_add_distrib]
    set F : ℕ → ℂ := fun j ↦ wirtingerIter D j (k + 1 - j) f (z + (t : ℂ) * w) *
      w ^ j * (conj w) ^ (k + 1 - j)
    have hS1 : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℂ) *
        wirtingerIter D (i + 1) (k - i) f (z + (t : ℂ) * w) * w ^ (i + 1) * (conj w) ^ (k - i) =
        ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℂ) * F (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [F, Nat.succ_sub_succ_eq_sub]; ring
    have hS2 : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℂ) *
        wirtingerIter D i (k + 1 - i) f (z + (t : ℂ) * w) * w ^ i * (conj w) ^ (k + 1 - i) =
        ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℂ) * F i :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [F]; ring
    have hRHS : ∑ j ∈ Finset.range (k + 2), (Nat.choose (k + 1) j : ℂ) *
        wirtingerIter D j (k + 1 - j) f (z + (t : ℂ) * w) * w ^ j * (conj w) ^ (k + 1 - j) =
        ∑ j ∈ Finset.range (k + 2), (Nat.choose (k + 1) j : ℂ) * F j :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [F]; ring
    rw [hS1, hS2, hRHS,
      Finset.sum_range_succ (fun i ↦ (Nat.choose k i : ℂ) * F (i + 1)) k,
      Finset.sum_range_succ' (fun i ↦ (Nat.choose k i : ℂ) * F i) k,
      Finset.sum_range_succ (fun j ↦ (Nat.choose (k + 1) j : ℂ) * F j) (k + 1),
      Finset.sum_range_succ' (fun j ↦ (Nat.choose (k + 1) j : ℂ) * F j) k]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring

private lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Integral of `(1 - t)^n / n!` on `[0, 1]` equals `1 / (n + 1)!`. -/
theorem integral_one_sub_pow_div_factorial (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ n / (Nat.factorial n : ℝ) =
      1 / (Nat.factorial (n + 1) : ℝ) := by
  have h1 : ∫ t in (0 : ℝ)..1, (1 - t) ^ n = 1 / ((n : ℝ) + 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ n) (1 : ℝ)
      (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [sub_zero, sub_self] at hcomp; rw [hcomp, integral_pow]; norm_num
  rw [intervalIntegral.integral_div, h1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]; field_simp

/-- Integral form of the Wirtinger Taylor remainder on `closedBall 0 R`. -/
theorem wirtingerTaylor_integral_remainder {R : ℝ} (hR : 0 < R) {n : ℕ} {z z' : ℂ}
    {f : ℂ → ℂ} (hz : z ∈ closedBall (0 : ℂ) R) (hz' : z' ∈ closedBall (0 : ℂ) R)
    (hcd : ContDiffOn ℝ (n + 1 : ℕ) f (closedBall (0 : ℂ) R)) :
    f z' - wirtingerTaylor (closedBall (0 : ℂ) R) n f z' z =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) •
        ∑ i ∈ Finset.range (n + 2), (Nat.choose (n + 1) i : ℂ) *
          wirtingerIter (closedBall (0 : ℂ) R) i (n + 1 - i) f (z + (t : ℂ) * (z' - z)) *
          (z' - z) ^ i * (conj (z' - z)) ^ (n + 1 - i) := by
  set g : ℝ → ℂ := f ∘ fun s : ℝ ↦ z + (s : ℂ) * (z' - z)
  have hseg_cd : ContDiffOn ℝ (n + 1 : ℕ) (fun s : ℝ ↦ z + (s : ℂ) * (z' - z)) (Icc 0 1) :=
    (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffOn.of_le le_top
  have htay := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := (1 : ℝ)) (n := n)
    (by
      simpa [uIcc_of_le (zero_le_one' ℝ)] using
        hcd.comp hseg_cd (segment_mapsTo_closedBall hz hz'))
  simp only [uIcc_of_le (zero_le_one' ℝ)] at htay
  have htw : taylorWithinEval g n (Icc (0 : ℝ) 1) 0 1 =
      wirtingerTaylor (closedBall (0 : ℂ) R) n f z' z := by
    rw [taylor_within_apply, wirtingerTaylor_apply]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [show iteratedDerivWithin l g (Icc (0 : ℝ) 1) 0 =
        iteratedDerivWithin l (fun s : ℝ ↦ f (z + (s : ℂ) * (z' - z)))
          (Icc (0 : ℝ) 1) 0 from rfl,
      iteratedDerivWithin_comp_segment hR hz hz' (hcd.of_le (by norm_cast; omega))
      (left_mem_Icc.mpr zero_le_one)]
    simp only [sub_zero, one_pow, mul_one, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inv_factorial_mul_factorial_eq_choose l i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
      div_eq_mul_inv]; ring
  rw [← show g 1 = f z' by simp [g], ← htw, htay]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [show iteratedDerivWithin (n + 1) (f ∘ fun s : ℝ ↦ z + (s : ℂ) * (z' - z)) (Icc (0 : ℝ) 1) t =
      iteratedDerivWithin (n + 1) (fun s : ℝ ↦ f (z + (s : ℂ) * (z' - z))) (Icc (0 : ℝ) 1) t from
        rfl,
    iteratedDerivWithin_comp_segment hR hz hz' hcd ht]

/-- Sharp Wirtinger Taylor remainder estimate (with explicit `1 / (i! (k-i)!)` weights). -/
theorem wirtingerTaylor_remainder_sharp_le {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {k : ℕ} {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha k α R f) {z z' : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) (hz' : z' ∈ closedBall (0 : ℂ) R) :
    ‖f z' - wirtingerTaylor (closedBall (0 : ℂ) R) k f z' z‖ ≤
      (∑ i ∈ Finset.range (k + 1),
        (((Nat.factorial i * Nat.factorial (k - i) : ℕ) : ℝ)⁻¹) *
          holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f)) *
        ‖z' - z‖ ^ ((k : ℝ) + (α : ℝ)) := by
  set D := closedBall (0 : ℂ) R
  rcases isDiskCkAlpha_iff.mp hf with ⟨hcd, hhol⟩
  by_cases hzz' : z' = z
  · subst hzz'
    have htaylor : wirtingerTaylor D k f z' z' = f z' := by
      rw [wirtingerTaylor_apply, Finset.sum_eq_single 0 (fun l _ hl ↦ Finset.sum_eq_zero fun i _ ↦
        by by_cases hi0 : i = 0 <;> simp [hi0, zero_pow hl]) (by simp)]; simp
    rw [htaylor, sub_self, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (holderSeminorm_nonneg α R _)) (Real.rpow_nonneg (norm_nonneg _) _)
  · cases k with
    | zero =>
      simpa only [wirtingerTaylor_zero, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
        mul_one, Nat.cast_one, inv_one, one_mul, Nat.sub_self, wirtingerIter_zero_zero,
        Nat.cast_zero, zero_add] using norm_sub_le_holderSeminorm (hhol 0 0 rfl) hz' hz
    | succ n =>
      set Φ : ℝ → ℂ := fun t ↦ ∑ i ∈ Finset.range (n + 2), (Nat.choose (n + 1) i : ℂ) *
        wirtingerIter D i (n + 1 - i) f (z + (t : ℂ) * (z' - z)) *
        (z' - z) ^ i * (conj (z' - z)) ^ (n + 1 - i)
      have hseg_c : ContinuousOn (fun s : ℝ ↦ z + (s : ℂ) * (z' - z)) (Icc 0 1) :=
        continuousOn_const.add (Complex.ofRealCLM.continuous.continuousOn.mul continuousOn_const)
      have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) 1) :=
        continuousOn_finset_sum _ fun i hi ↦ by
          have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hc := (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := n + 1)
            (i := i) (j := n + 1 - i) hcd (by omega)).continuousOn
          exact ((continuousOn_const.mul (hc.comp hseg_c
            (segment_mapsTo_closedBall hz hz'))).mul continuousOn_const).mul continuousOn_const
      have hw_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ n / (Nat.factorial n : ℝ))
          (Icc (0 : ℝ) 1) := ((continuousOn_const.sub continuousOn_id).pow n).div_const _
      have hconst_int : ∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) • Φ 0 =
          ∑ i ∈ Finset.range (n + 2),
            (((Nat.factorial i * Nat.factorial (n + 1 - i) : ℕ) : ℂ)⁻¹) *
            wirtingerIter D i (n + 1 - i) f z * (z' - z) ^ i * (conj (z' - z)) ^ (n + 1 - i) := by
        rw [intervalIntegral.integral_smul_const, integral_one_sub_pow_div_factorial n]
        simp only [Φ, Complex.ofReal_zero, zero_mul, add_zero, Complex.real_smul,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [inv_factorial_mul_factorial_eq_choose (n + 1) i
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring
      have hrem : f z' - wirtingerTaylor D (n + 1) f z' z =
          ∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) • (Φ t - Φ 0) := by
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ ((1 - t) ^ n / (Nat.factorial n : ℝ)) • Φ t)
            volume 0 1 := ContinuousOn.intervalIntegrable
          (by rw [uIcc_of_le zero_le_one]; exact hw_cont.smul hΦ_cont)
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ ((1 - t) ^ n / (Nat.factorial n : ℝ)) • Φ 0)
            volume 0 1 := ContinuousOn.intervalIntegrable
          (by rw [uIcc_of_le zero_le_one]; exact hw_cont.smul continuousOn_const)
        simp_rw [smul_sub]
        rw [intervalIntegral.integral_sub hi1 hi2,
          ← wirtingerTaylor_integral_remainder hR hz hz' hcd, hconst_int, wirtingerTaylor_succ]
        ring
      rw [hrem]
      set M : ℝ := (∑ i ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) i : ℝ) * holderSeminorm α R (wirtingerIter D i (n + 1 - i) f)) *
        ‖z' - z‖ ^ (((n + 1 : ℕ) : ℝ) + (α : ℝ))
      have hnorm_diff : ∀ t ∈ Icc (0 : ℝ) 1, ‖Φ t - Φ 0‖ ≤ M := fun t ht ↦ by
        simp only [Φ, ← Finset.sum_sub_distrib]
        have hrpow : ‖z' - z‖ ^ (α : ℝ) * ‖z' - z‖ ^ (n + 1) =
            ‖z' - z‖ ^ (((n + 1 : ℕ) : ℝ) + (α : ℝ)) := by
          rw [Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hzz')), Real.rpow_natCast, mul_comm]
        have hstep_le : ‖z + (t : ℂ) * (z' - z) - z‖ ^ (α : ℝ) ≤ ‖z' - z‖ ^ (α : ℝ) := by
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact Real.rpow_le_rpow (mul_nonneg ht.1 (norm_nonneg _))
            (mul_le_of_le_one_left (norm_nonneg _) ht.2) (NNReal.coe_nonneg α)
        rw [show M = ∑ i ∈ Finset.range (n + 2), (Nat.choose (n + 1) i : ℝ) *
            holderSeminorm α R (wirtingerIter D i (n + 1 - i) f) *
            ‖z' - z‖ ^ (((n + 1 : ℕ) : ℝ) + (α : ℝ)) by simp only [M, Finset.sum_mul]]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        have hil : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show (Nat.choose (n + 1) i : ℂ) * wirtingerIter D i (n + 1 - i) f
              (z + (t : ℂ) * (z' - z)) * (z' - z) ^ i * (conj (z' - z)) ^ (n + 1 - i) -
            (Nat.choose (n + 1) i : ℂ) * wirtingerIter D i (n + 1 - i) f
              (z + ((0 : ℝ) : ℂ) * (z' - z)) * (z' - z) ^ i * (conj (z' - z)) ^ (n + 1 - i) =
            (Nat.choose (n + 1) i : ℂ) * (wirtingerIter D i (n + 1 - i) f
              (z + (t : ℂ) * (z' - z)) - wirtingerIter D i (n + 1 - i) f z) *
              (z' - z) ^ i * (conj (z' - z)) ^ (n + 1 - i) by simp; ring,
          norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
          Complex.norm_conj, mul_assoc ((Nat.choose (n + 1) i : ℝ) * _), ← pow_add,
          show i + (n + 1 - i) = n + 1 by omega]
        have hdiff := (norm_sub_le_holderSeminorm (hhol i (n + 1 - i) (by omega))
          (segment_mapsTo_closedBall hz hz' ht) hz).trans
          (mul_le_mul_of_nonneg_left hstep_le (holderSeminorm_nonneg α R _))
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _))
          (pow_nonneg (norm_nonneg _) _)).trans_eq (by rw [mul_assoc, mul_assoc, hrpow]; ring)
      have hbd : ‖∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) • (Φ t - Φ 0)‖ ≤
          ∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) * M :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall fun t ht ↦ by
            have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
            have hw : 0 ≤ (1 - t) ^ n / (Nat.factorial n : ℝ) :=
              div_nonneg (pow_nonneg (sub_nonneg.mpr ht'.2) n) (Nat.cast_nonneg _)
            rw [norm_smul, Real.norm_of_nonneg hw]
            exact mul_le_mul_of_nonneg_left (hnorm_diff t ht') hw)
          (ContinuousOn.intervalIntegrable (μ := volume)
            (by rw [uIcc_of_le zero_le_one]; exact hw_cont.mul continuousOn_const))
      refine hbd.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_div_factorial n]
      simp only [M, ← mul_assoc, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmul : (Nat.choose (n + 1) i : ℝ) * (Nat.factorial i : ℝ) *
          (Nat.factorial (n + 1 - i) : ℝ) = (Nat.factorial (n + 1) : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
      rw [show 1 / (Nat.factorial (n + 1) : ℝ) * (Nat.choose (n + 1) i : ℝ) =
          (((Nat.factorial i * Nat.factorial (n + 1 - i) : ℕ) : ℝ)⁻¹) by
        rw [Nat.cast_mul]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; linarith]

/-- **Lemma 2.2** (`main.tex:167-169`): Wirtinger Taylor remainder estimate on `D_R`:
`|f(z') - P_k(z', z)| ≤ (∑_{i+j=k} H_α[∂^i ∂̄^j f]) |z' - z|^{k+α}`. -/
theorem wirtingerTaylor_remainder_le {α : ℝ≥0} {R : ℝ} (hR : 0 < R) {k : ℕ} {f : ℂ → ℂ}
    (hf : IsDiskCkAlpha k α R f) {z z' : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) R) (hz' : z' ∈ closedBall (0 : ℂ) R) :
    ‖f z' - wirtingerTaylor (closedBall (0 : ℂ) R) k f z' z‖ ≤
      (∑ i ∈ Finset.range (k + 1),
        holderSeminorm α R (wirtingerIter (closedBall (0 : ℂ) R) i (k - i) f)) *
        ‖z' - z‖ ^ ((k : ℝ) + (α : ℝ)) := by
  refine (wirtingerTaylor_remainder_sharp_le hR hf hz hz').trans
    (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hge1 : (1 : ℝ) ≤ ((Nat.factorial i * Nat.factorial (k - i) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (k - i))
  exact mul_le_of_le_one_left (holderSeminorm_nonneg α R _) (inv_le_one_of_one_le₀ hge1)

/-- Counterexample showing that omitting `\binom{l}{i}` in the degree-2 Wirtinger Taylor sum
(`main.tex:168`) fails for `f(z) = z * conj z` on any disk `D_R` (`R > 0`) and any `α`:
all second derivatives are constant (RHS `= 0`), while the omitted-binomial residual at
`z = 0, z' = R` is `R^2 / 2 > 0`. -/
theorem wirtingerTaylor_omitted_choose_counterexample {α : ℝ≥0} {R : ℝ} (hR : 0 < R) :
    let f : ℂ → ℂ := fun w ↦ w * conj w
    let D : Set ℂ := closedBall (0 : ℂ) R
    let z : ℂ := 0
    let z' : ℂ := (R : ℂ)
    let omittedTaylor : ℂ :=
      ∑ l ∈ Finset.range 3, ((Nat.factorial l : ℂ)⁻¹) *
        ∑ i ∈ Finset.range (l + 1),
          wirtingerIter D i (l - i) f z * (z' - z) ^ i * (conj (z' - z)) ^ (l - i)
    IsDiskCkAlpha 2 α R f ∧ z ∈ D ∧ z' ∈ D ∧
      (∑ i ∈ Finset.range 3, holderSeminorm α R (wirtingerIter D i (2 - i) f)) *
          ‖z' - z‖ ^ ((2 : ℝ) + (α : ℝ)) <
        ‖f z' - omittedTaylor‖ := by
  intro f D z z' omittedTaylor
  have huD := uniqueDiffOn_closedBall_zero hR
  have hf_cd : ContDiffOn ℝ 2 f D :=
    (contDiff_id.mul Complex.conjCLE.contDiff).contDiffOn.of_le le_top
  have hfd_f : ∀ w ∈ D, ∀ v : ℂ, fderivWithin ℝ f D w v = w * conj v + conj w * v := fun w hw v ↦ by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) w).fun_mul Complex.conjCLE.hasFDerivAt
    rw [show f = (fun i : ℂ ↦ id i * Complex.conjCLE i) from rfl,
      h1.hasFDerivWithinAt.fderivWithin (huD w hw)]
    simp [smul_eq_mul]
  have hwf : EqOn (wirtingerDerivOn D f) (fun w ↦ conj w) D := fun w hw ↦ by
    rw [wirtingerDerivOn_apply, hfd_f w hw 1, hfd_f w hw Complex.I]
    simp only [map_one, mul_one, Complex.conj_I]
    linear_combination ((2 : ℂ)⁻¹ * w - (2 : ℂ)⁻¹ * conj w) * Complex.I_sq
  have hcf : EqOn (conjWirtingerDerivOn D f) (fun w ↦ w) D := fun w hw ↦ by
    rw [conjWirtingerDerivOn_apply, hfd_f w hw 1, hfd_f w hw Complex.I]
    simp only [map_one, mul_one, Complex.conj_I]
    linear_combination ((2 : ℂ)⁻¹ * conj w - (2 : ℂ)⁻¹ * w) * Complex.I_sq
  have hw_id : EqOn (wirtingerDerivOn D (fun w ↦ w)) (fun _ ↦ (1 : ℂ)) D := fun w hw ↦ by
    rw [wirtingerDerivOn_apply, show (fun w : ℂ ↦ w) = id from rfl,
      (hasFDerivAt_id w).hasFDerivWithinAt.fderivWithin (huD w hw)]
    simp only [ContinuousLinearMap.id_apply]; linear_combination -(2 : ℂ)⁻¹ * Complex.I_sq
  have hc_id : EqOn (conjWirtingerDerivOn D (fun w ↦ w)) (fun _ ↦ (0 : ℂ)) D := fun w hw ↦ by
    rw [conjWirtingerDerivOn_apply, show (fun w : ℂ ↦ w) = id from rfl,
      (hasFDerivAt_id w).hasFDerivWithinAt.fderivWithin (huD w hw)]
    simp only [ContinuousLinearMap.id_apply]; linear_combination (2 : ℂ)⁻¹ * Complex.I_sq
  have hw_conj : EqOn (wirtingerDerivOn D (fun w ↦ conj w)) (fun _ ↦ (0 : ℂ)) D := fun w hw ↦ by
    rw [wirtingerDerivOn_apply, show (fun w : ℂ ↦ conj w) = Complex.conjCLE from rfl,
      Complex.conjCLE.hasFDerivAt.hasFDerivWithinAt.fderivWithin (huD w hw)]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I]
    linear_combination (2 : ℂ)⁻¹ * Complex.I_sq
  have h20 : EqOn (wirtingerIter D 2 0 f) (fun _ ↦ (0 : ℂ)) D := fun w hw ↦ by
    simp only [wirtingerIter_succ_left, wirtingerIter_zero_zero]
    rw [wirtingerDerivOn_congr hwf hw]; exact hw_conj hw
  have h11 : EqOn (wirtingerIter D 1 1 f) (fun _ ↦ (1 : ℂ)) D := fun w hw ↦ by
    simp only [wirtingerIter_succ_left, wirtingerIter_zero_one]
    rw [wirtingerDerivOn_congr hcf hw]; exact hw_id hw
  have h02 : EqOn (wirtingerIter D 0 2 f) (fun _ ↦ (0 : ℂ)) D := fun w hw ↦ by
    simp only [wirtingerIter_zero_succ, wirtingerIter_zero_zero]
    rw [conjWirtingerDerivOn_congr hcf hw]; exact hc_id hw
  have hzD : z ∈ D := mem_closedBall_self hR.le
  have hz'D : z' ∈ D := by simp [D, z', abs_of_pos hR]
  refine ⟨isDiskCkAlpha_iff.mpr ⟨hf_cd, fun i j hij ↦ ?_⟩, hzD, hz'D, ?_⟩
  · have : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (memHolder_domRestrict_congr h02).mpr (memHolder_const' (r := α))
    · exact (memHolder_domRestrict_congr h11).mpr (memHolder_const' (r := α))
    · exact (memHolder_domRestrict_congr h20).mpr (memHolder_const' (r := α))
  · have hrhs0 : ∑ i ∈ Finset.range 3, holderSeminorm α R (wirtingerIter D i (2 - i) f) = 0 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [holderSeminorm_congr h02, holderSeminorm_congr h11, holderSeminorm_congr h20]; simp
    have hom : omittedTaylor = ((R : ℂ) ^ 2) / 2 := by
      simp only [omittedTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, wirtingerIter_zero_zero,
        wirtingerIter_one_zero, wirtingerIter_zero_one, Nat.factorial_zero, Nat.factorial_one,
        Nat.factorial_two, z', pow_zero, pow_one, mul_one]
      rw [hwf hzD, hcf hzD, h02 hzD, h11 hzD, h20 hzD]
      simp only [f, z, map_zero, zero_mul, sub_zero, add_zero, zero_add, Nat.cast_one, inv_one,
        Nat.cast_ofNat, Complex.conj_ofReal]; ring
    have hval : f z' - omittedTaylor = ((R ^ 2 / 2 : ℝ) : ℂ) := by
      rw [show f z' = (R : ℂ) ^ 2 by simp [f, z', sq], hom]; push_cast; ring
    rw [hrhs0, zero_mul, hval, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity

end WirtingerTaylorSection

end Papers.arxiv_2206_08314
