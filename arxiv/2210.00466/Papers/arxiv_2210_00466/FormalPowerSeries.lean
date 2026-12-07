module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Bo Hou, "The cohomology of
   left-symmetric conformal algebra and its applications", arXiv:2210.00466,
   https://arxiv.org/abs/2210.00466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00466.NijenhuisOperators
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Formal Power Series Conformal Deformation Infrastructure

This module develops the formal power series infrastructure over $K[[t]]$ (`PowerSeries K`) used
in Section 5 of Zhao and Hou (*The cohomology of left-symmetric conformal algebra and its
applications*, `arXiv:2210.00466`, lines 586–665):

1. **Formal power series space $A[[t]]$**: `FormalDeformSpace K A` (wrapping Mathlib's
   `PowerSeries A`), its $K[[t]]$-module structure via Cauchy convolution, and its coefficientwise
   $K[[t]][\partial]$-action (`FormalDeformSpace.deformPartialEnd`).
2. **Formal series of linear and bilinear maps**: `constSeriesMap`, `formalSeriesMap`,
   `seriesCompLin`, `formalSeriesMap_comp`, and `formalSeriesBilin`.
3. **Formal series of $K[\partial]$-endomorphisms**: `formalEndId`, `formalEndComp`,
   `formalEndInv`, `formalEndComp_formalEndInv_right`, `formalEndComp_formalEndInv_left`,
   `formalEndSeries`, and `formalEndSeriesEquiv`.
4. **Formal associator and Jacobi cross-expressions**: `formalEvalLeft`, `formalEvalFlip`,
   `formalAssocCross`, `coeffSeries_formalAssocCross`, `lieJacobiCross`, `formalJacobiCross`,
   and `coeffSeries_formalJacobiCross`.
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section AntidiagHelpers

private lemma sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2 =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, F p.1 q.1 q.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y ↦ ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨⟨ij, k⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨i, jk⟩, ⟨j, k⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨ij, k⟩, ⟨i, j⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
    exact Sigma.ext (Prod.ext hx.2 rfl) (heq_of_eq rfl)
  · rintro ⟨⟨i, jk⟩, ⟨j, k⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    exact Sigma.ext (Prod.ext rfl hy.2) (heq_of_eq rfl)

private lemma sum_antidiagonal_swap {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, F p.1 p.2 = ∑ p ∈ Finset.antidiagonal n, F p.2 p.1 :=
  Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    (fun p ↦ by simp [Finset.mem_antidiagonal, add_comm]) (fun _ _ ↦ rfl)

private lemma sum_antidiagonal_2_2 {M : Type*} [AddCommMonoid M]
    (F : ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
        ∑ a ∈ Finset.antidiagonal p.1, ∑ b ∈ Finset.antidiagonal p.2, F a.1 a.2 b.1 b.2 =
      ∑ u ∈ Finset.antidiagonal n,
        ∑ v ∈ Finset.antidiagonal u.1, ∑ w ∈ Finset.antidiagonal u.2, F v.1 w.1 v.2 w.2 := by
  rw [sum_antidiagonal_assoc (fun i j z ↦ ∑ b ∈ Finset.antidiagonal z, F i j b.1 b.2)]
  have hmid : ∀ (i s : ℕ),
      ∑ q ∈ Finset.antidiagonal s, ∑ b ∈ Finset.antidiagonal q.2, F i q.1 b.1 b.2 =
        ∑ q ∈ Finset.antidiagonal s, ∑ b ∈ Finset.antidiagonal q.2, F i b.1 q.1 b.2 := by
    intro i s
    rw [← sum_antidiagonal_assoc (fun x y z ↦ F i x y z)]
    trans ∑ p ∈ Finset.antidiagonal s, ∑ q ∈ Finset.antidiagonal p.1, F i q.2 q.1 p.2
    · refine Finset.sum_congr rfl fun p _ ↦ sum_antidiagonal_swap (fun x y ↦ F i x y p.2) p.1
    · exact sum_antidiagonal_assoc (fun x y z ↦ F i y x z) s
  have hstep :
      ∑ p ∈ Finset.antidiagonal n,
          ∑ q ∈ Finset.antidiagonal p.2, ∑ b ∈ Finset.antidiagonal q.2, F p.1 q.1 b.1 b.2 =
        ∑ p ∈ Finset.antidiagonal n,
          ∑ q ∈ Finset.antidiagonal p.2, ∑ b ∈ Finset.antidiagonal q.2, F p.1 b.1 q.1 b.2 :=
    Finset.sum_congr rfl fun p _ ↦ hmid p.1 p.2
  rw [hstep]
  exact (sum_antidiagonal_assoc
    (fun i j z ↦ ∑ w ∈ Finset.antidiagonal z, F i w.1 j w.2) n).symm

end AntidiagHelpers

section FormalDeformSpace

/-- The formal power series deformation space $A[[t]]$, represented by Mathlib's
`PowerSeries A`, equipped with Cauchy-product $K[[t]]$-scalar multiplication and coefficientwise
$\partial$-action. -/
@[ext]
structure FormalDeformSpace (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A] where
  /-- Underlying formal power series in $t$ with coefficients in $A$. -/
  toSeries : PowerSeries A

namespace FormalDeformSpace

section Basic

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

instance instZero : Zero (FormalDeformSpace K A) := ⟨⟨0⟩⟩
instance instAdd : Add (FormalDeformSpace K A) := ⟨fun x y ↦ ⟨x.toSeries + y.toSeries⟩⟩
instance instNeg : Neg (FormalDeformSpace K A) := ⟨fun x ↦ ⟨-x.toSeries⟩⟩
instance instSub : Sub (FormalDeformSpace K A) := ⟨fun x y ↦ ⟨x.toSeries - y.toSeries⟩⟩
instance instSMulNat : SMul ℕ (FormalDeformSpace K A) := ⟨fun n x ↦ ⟨n • x.toSeries⟩⟩
instance instSMulInt : SMul ℤ (FormalDeformSpace K A) := ⟨fun z x ↦ ⟨z • x.toSeries⟩⟩
instance instSMulK : SMul K (FormalDeformSpace K A) := ⟨fun r x ↦ ⟨r • x.toSeries⟩⟩

@[simp] theorem zero_toSeries : (0 : FormalDeformSpace K A).toSeries = 0 := rfl
@[simp] theorem add_toSeries (x y : FormalDeformSpace K A) :
    (x + y).toSeries = x.toSeries + y.toSeries := rfl
@[simp] theorem neg_toSeries (x : FormalDeformSpace K A) : (-x).toSeries = -x.toSeries := rfl
@[simp] theorem sub_toSeries (x y : FormalDeformSpace K A) :
    (x - y).toSeries = x.toSeries - y.toSeries := rfl
@[simp] theorem smul_toSeries (r : K) (x : FormalDeformSpace K A) :
    (r • x).toSeries = r • x.toSeries := rfl

instance instAddCommGroup : AddCommGroup (FormalDeformSpace K A) :=
  Function.Injective.addCommGroup FormalDeformSpace.toSeries
    (fun x y h ↦ by cases x; cases y; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleK : Module K (FormalDeformSpace K A) :=
  Function.Injective.module K
    { toFun := FormalDeformSpace.toSeries, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun x y h ↦ by cases x; cases y; cases h; rfl)
    (fun _ _ ↦ rfl)

section ConstSeries
variable (K A)

/-- Construct an element of `FormalDeformSpace K A` from its coefficient sequence `ℕ → A`. -/
def ofFn (f : ℕ → A) : FormalDeformSpace K A :=
  ⟨PowerSeries.mk f⟩

/-- Extract the coefficient of $t^n$ from an element of `FormalDeformSpace K A`. -/
def coeffSeries (n : ℕ) : FormalDeformSpace K A →ₗ[K] A where
  toFun x := x.toSeries (Finsupp.single () n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Constant embedding $a \mapsto a \cdot t^0$ from $A$ into $A[[t]]$. -/
def constSeries : A →ₗ[K] FormalDeformSpace K A where
  toFun a := ofFn K A fun n ↦ if n = 0 then a else 0
  map_add' a b := by
    apply FormalDeformSpace.ext; funext s
    change (if s () = 0 then a + b else 0) =
      (if s () = 0 then a else 0) + (if s () = 0 then b else 0)
    split_ifs <;> simp
  map_smul' r a := by
    apply FormalDeformSpace.ext; funext s
    change (if s () = 0 then r • a else 0) = r • (if s () = 0 then a else 0)
    split_ifs <;> simp

end ConstSeries

@[simp]
theorem coeffSeries_ofFn (n : ℕ) (f : ℕ → A) :
    coeffSeries K A n (ofFn K A f) = f n :=
  congr(f $Finsupp.single_eq_same)

@[ext]
theorem ext_coeff {x y : FormalDeformSpace K A}
    (h : ∀ n, coeffSeries K A n x = coeffSeries K A n y) : x = y := by
  apply FormalDeformSpace.ext
  funext s
  have hs : Finsupp.single () (s ()) = s := (Finsupp.unique_single s).symm
  simpa only [coeffSeries, LinearMap.coe_mk, AddHom.coe_mk, hs] using h (s ())

theorem coeffSeries_sum {ι : Type*} (s : Finset ι) (f : ι → FormalDeformSpace K A) (n : ℕ) :
    coeffSeries K A n (∑ i ∈ s, f i) = ∑ i ∈ s, coeffSeries K A n (f i) :=
  map_sum (coeffSeries K A n) f s

@[simp]
theorem coeffSeries_constSeries (n : ℕ) (a : A) :
    coeffSeries K A n (constSeries K A a) = if n = 0 then a else 0 :=
  coeffSeries_ofFn n _

instance instSMulPowerSeries : SMul (PowerSeries K) (FormalDeformSpace K A) where
  smul p x := ofFn K A fun n ↦
    ∑ q ∈ Finset.antidiagonal n, p.coeff q.1 • coeffSeries K A q.2 x

@[simp]
theorem coeffSeries_powerSeries_smul (n : ℕ) (p : PowerSeries K) (x : FormalDeformSpace K A) :
    coeffSeries K A n (p • x) =
      ∑ q ∈ Finset.antidiagonal n, p.coeff q.1 • coeffSeries K A q.2 x :=
  coeffSeries_ofFn n _

instance instModulePowerSeries : Module (PowerSeries K) (FormalDeformSpace K A) where
  one_smul x := ext_coeff fun n ↦ by
    rw [coeffSeries_powerSeries_smul, Finset.sum_eq_single (0, n)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hi : i ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      simp [PowerSeries.coeff_one, hi]
    · simp [Finset.mem_antidiagonal]
  mul_smul p q x := ext_coeff fun n ↦ by
    simp only [coeffSeries_powerSeries_smul, PowerSeries.coeff_mul, Finset.sum_smul]
    simp_rw [mul_smul]
    rw [sum_antidiagonal_assoc
      (fun a b c ↦ (PowerSeries.coeff a p) • ((PowerSeries.coeff b q) • coeffSeries K A c x))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
  smul_zero p := ext_coeff fun n ↦ by simp
  smul_add p x y := ext_coeff fun n ↦ by
    simp only [coeffSeries_powerSeries_smul, map_add, smul_add, Finset.sum_add_distrib]
  add_smul p q x := ext_coeff fun n ↦ by
    simp only [coeffSeries_powerSeries_smul, map_add, add_smul, Finset.sum_add_distrib]
  zero_smul x := ext_coeff fun n ↦ by simp

instance instIsScalarTowerK : IsScalarTower K (PowerSeries K) (FormalDeformSpace K A) where
  smul_assoc r p x := ext_coeff fun n ↦ by
    simp only [coeffSeries_powerSeries_smul, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem coeffSeries_X_pow_smul_constSeries (m k : ℕ) (a : A) :
    coeffSeries K A k (((PowerSeries.X : PowerSeries K) ^ m) • constSeries K A a) =
      if k = m then a else 0 := by
  rw [coeffSeries_powerSeries_smul]
  by_cases hkm : k = m
  · subst hkm
    rw [Finset.sum_eq_single (k, 0)]
    · simp
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hi : i ≠ k := fun h0 ↦ hne (Prod.ext h0 (by omega))
      simp [PowerSeries.coeff_X_pow, hi]
    · simp [Finset.mem_antidiagonal]
  · simp only [hkm, ↓reduceIte]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : ij.1 = m
    · have hj : ij.2 ≠ 0 := by omega
      simp [coeffSeries_constSeries, hj]
    · simp [PowerSeries.coeff_X_pow, hi]

end Basic

section PartialAction

variable (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A]

/-- Coefficientwise action of $\partial$ as a $K[[t]]$-linear endomorphism of $A[[t]]$. -/
def deformPartialEnd : Module.End (PowerSeries K) (FormalDeformSpace K A) where
  toFun x := ofFn K A fun n ↦ (Polynomial.X : K[X]) • coeffSeries K A n x
  map_add' _ _ := ext_coeff fun n ↦ by simp [smul_add]
  map_smul' p x := ext_coeff fun n ↦ by
    simp only [RingHom.id_apply, coeffSeries_ofFn, coeffSeries_powerSeries_smul,
      Finset.smul_sum, smul_comm (Polynomial.X : K[X])]

variable {K A}

@[simp]
theorem coeffSeries_deformPartialEnd (n : ℕ) (x : FormalDeformSpace K A) :
    coeffSeries K A n (deformPartialEnd K A x) = (Polynomial.X : K[X]) • coeffSeries K A n x :=
  coeffSeries_ofFn n _

instance instSMulPolySeries : SMul (PowerSeries K)[X] (FormalDeformSpace K A) where
  smul P x := Polynomial.aeval (deformPartialEnd K A) P x

instance instModulePolySeries : Module (PowerSeries K)[X] (FormalDeformSpace K A) where
  one_smul x := by change Polynomial.aeval (deformPartialEnd K A) 1 x = x; simp
  mul_smul P Q x := by
    change Polynomial.aeval (deformPartialEnd K A) (P * Q) x =
      Polynomial.aeval (deformPartialEnd K A) P (Polynomial.aeval (deformPartialEnd K A) Q x)
    simp [mul_apply_eq_comp]
  smul_zero P := (Polynomial.aeval (deformPartialEnd K A) P).map_zero
  smul_add P x y := (Polynomial.aeval (deformPartialEnd K A) P).map_add x y
  add_smul P Q x := by
    change Polynomial.aeval (deformPartialEnd K A) (P + Q) x =
      Polynomial.aeval (deformPartialEnd K A) P x + Polynomial.aeval (deformPartialEnd K A) Q x
    simp
  zero_smul x := by change Polynomial.aeval (deformPartialEnd K A) 0 x = 0; simp

instance instIsScalarTowerPolySeries :
    IsScalarTower (PowerSeries K) (PowerSeries K)[X] (FormalDeformSpace K A) where
  smul_assoc p P x := by
    change Polynomial.aeval (deformPartialEnd K A) (p • P) x =
      p • Polynomial.aeval (deformPartialEnd K A) P x
    rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.C_eq_algebraMap, AlgHom.commutes,
      mul_apply_eq_comp]
    rfl

@[simp]
theorem formalPoly_X_smul (x : FormalDeformSpace K A) :
    (Polynomial.X : (PowerSeries K)[X]) • x = deformPartialEnd K A x := by
  change Polynomial.aeval (deformPartialEnd K A) Polynomial.X x = _; simp

theorem formalPoly_X_smul_constSeries (a : A) :
    (Polynomial.X : (PowerSeries K)[X]) • constSeries K A a =
      constSeries K A ((Polynomial.X : K[X]) • a) :=
  ext_coeff fun n ↦ by
    simp only [formalPoly_X_smul, coeffSeries_deformPartialEnd, coeffSeries_constSeries]
    split_ifs <;> simp

end PartialAction

end FormalDeformSpace

end FormalDeformSpace

section FormalSeriesOps

section LinearSeries

variable {K M N P : Type*} [CommRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]

/-- Apply a $K$-linear map `f : M →ₗ[K] N` coefficientwise to $M[[t]] \to_{K[[t]]} N[[t]]$. -/
def constSeriesMap (f : M →ₗ[K] N) :
    FormalDeformSpace K M →ₗ[PowerSeries K] FormalDeformSpace K N where
  toFun x := FormalDeformSpace.ofFn K N fun n ↦ f (FormalDeformSpace.coeffSeries K M n x)
  map_add' _ _ := FormalDeformSpace.ext_coeff fun n ↦ by simp
  map_smul' p x := FormalDeformSpace.ext_coeff fun n ↦ by
    simp only [RingHom.id_apply, FormalDeformSpace.coeffSeries_ofFn,
      FormalDeformSpace.coeffSeries_powerSeries_smul, map_sum, map_smul]

@[simp]
theorem coeffSeries_constSeriesMap (f : M →ₗ[K] N) (n : ℕ) (x : FormalDeformSpace K M) :
    FormalDeformSpace.coeffSeries K N n (constSeriesMap f x) =
      f (FormalDeformSpace.coeffSeries K M n x) :=
  FormalDeformSpace.coeffSeries_ofFn n _

@[simp]
theorem constSeriesMap_constSeries (f : M →ₗ[K] N) (m : M) :
    constSeriesMap f (FormalDeformSpace.constSeries K M m) =
      FormalDeformSpace.constSeries K N (f m) :=
  FormalDeformSpace.ext_coeff fun n ↦ by
    simp only [coeffSeries_constSeriesMap, FormalDeformSpace.coeffSeries_constSeries]
    split_ifs <;> simp

/-- Apply a formal power series of $K$-linear maps $f = \sum_{i \ge 0} f_i t^i$ to $M[[t]]$,
yielding a $K[[t]]$-linear map $M[[t]] \to_{K[[t]]} N[[t]]$. -/
def formalSeriesMap (f : ℕ → M →ₗ[K] N) :
    FormalDeformSpace K M →ₗ[PowerSeries K] FormalDeformSpace K N where
  toFun x := FormalDeformSpace.ofFn K N fun n ↦
    ∑ p ∈ Finset.antidiagonal n, f p.1 (FormalDeformSpace.coeffSeries K M p.2 x)
  map_add' _ _ := FormalDeformSpace.ext_coeff fun n ↦ by
    simp [map_add, Finset.sum_add_distrib]
  map_smul' r x := FormalDeformSpace.ext_coeff fun n ↦ by
    simp only [RingHom.id_apply, FormalDeformSpace.coeffSeries_ofFn,
      FormalDeformSpace.coeffSeries_powerSeries_smul, map_sum, map_smul, Finset.smul_sum]
    rw [← sum_antidiagonal_assoc
      (fun a b c ↦ PowerSeries.coeff b r • f a (FormalDeformSpace.coeffSeries K M c x))]
    refine Eq.trans ?_
      (sum_antidiagonal_assoc
        (fun a b c ↦ PowerSeries.coeff a r • f b (FormalDeformSpace.coeffSeries K M c x)) n)
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact (sum_antidiagonal_swap
      (fun a b ↦ PowerSeries.coeff a r • f b (FormalDeformSpace.coeffSeries K M p.2 x)) p.1).symm

@[simp]
theorem coeffSeries_formalSeriesMap (f : ℕ → M →ₗ[K] N) (n : ℕ) (x : FormalDeformSpace K M) :
    FormalDeformSpace.coeffSeries K N n (formalSeriesMap f x) =
      ∑ p ∈ Finset.antidiagonal n, f p.1 (FormalDeformSpace.coeffSeries K M p.2 x) :=
  FormalDeformSpace.coeffSeries_ofFn n _

/-- Cauchy convolution of formal series of $K$-linear maps. -/
def seriesCompLin (f : ℕ → N →ₗ[K] P) (g : ℕ → M →ₗ[K] N) (n : ℕ) : M →ₗ[K] P :=
  ∑ p ∈ Finset.antidiagonal n, (f p.1).comp (g p.2)

theorem formalSeriesMap_comp (f : ℕ → N →ₗ[K] P) (g : ℕ → M →ₗ[K] N) :
    (formalSeriesMap f).comp (formalSeriesMap g) = formalSeriesMap (seriesCompLin f g) := by
  refine LinearMap.ext fun x ↦ FormalDeformSpace.ext_coeff fun n ↦ ?_
  simp only [LinearMap.comp_apply, coeffSeries_formalSeriesMap, map_sum, LinearMap.sum_apply,
    seriesCompLin]
  exact (sum_antidiagonal_assoc
    (fun a b c ↦ f a (g b (FormalDeformSpace.coeffSeries K M c x))) n).symm

/-- Cauchy product lifting of a formal series of $K$-bilinear maps $B_n : M \to N \to P$. -/
def formalSeriesBilin (B : ℕ → M →ₗ[K] N →ₗ[K] P) :
    FormalDeformSpace K M →ₗ[PowerSeries K]
      FormalDeformSpace K N →ₗ[PowerSeries K] FormalDeformSpace K P where
  toFun x :=
    { toFun := fun y ↦ FormalDeformSpace.ofFn K P fun n ↦
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
          B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
            (FormalDeformSpace.coeffSeries K N p.2 y)
      map_add' := fun _ _ ↦ FormalDeformSpace.ext_coeff fun n ↦ by
        simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ FormalDeformSpace.ext_coeff fun n ↦ by
        simp only [RingHom.id_apply, FormalDeformSpace.coeffSeries_ofFn,
          FormalDeformSpace.coeffSeries_powerSeries_smul, map_sum, map_smul, Finset.smul_sum]
        have hswap_in : ∀ p : ℕ × ℕ,
            ∑ q ∈ Finset.antidiagonal p.1, ∑ u ∈ Finset.antidiagonal p.2,
                PowerSeries.coeff u.1 r • B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
                  (FormalDeformSpace.coeffSeries K N u.2 y) =
              ∑ u ∈ Finset.antidiagonal p.2, PowerSeries.coeff u.1 r •
                ∑ q ∈ Finset.antidiagonal p.1, B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
                  (FormalDeformSpace.coeffSeries K N u.2 y) := fun p ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ (Finset.smul_sum).symm
        have hstep1 :
            ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
                ∑ u ∈ Finset.antidiagonal p.2,
                  PowerSeries.coeff u.1 r • B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
                    (FormalDeformSpace.coeffSeries K N u.2 y) =
              ∑ p ∈ Finset.antidiagonal n, ∑ u ∈ Finset.antidiagonal p.2,
                PowerSeries.coeff u.1 r •
                  ∑ q ∈ Finset.antidiagonal p.1, B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
                    (FormalDeformSpace.coeffSeries K N u.2 y) :=
          Finset.sum_congr rfl fun p _ ↦ hswap_in p
        rw [hstep1, sum_antidiagonal_swap (fun s₁ s₂ ↦ ∑ u ∈ Finset.antidiagonal s₂,
          PowerSeries.coeff u.1 r • ∑ q ∈ Finset.antidiagonal s₁,
            B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
              (FormalDeformSpace.coeffSeries K N u.2 y)) n]
        rw [sum_antidiagonal_assoc (fun a b c ↦ PowerSeries.coeff a r •
          ∑ q ∈ Finset.antidiagonal c, B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
            (FormalDeformSpace.coeffSeries K N b y)) n]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        refine (sum_antidiagonal_swap (fun a b ↦ PowerSeries.coeff t.1 r •
          ∑ q ∈ Finset.antidiagonal a, B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
            (FormalDeformSpace.coeffSeries K N b y)) t.2).symm.trans ?_
        simp_rw [Finset.smul_sum] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by
    apply FormalDeformSpace.ext_coeff; intro n
    simp [map_add, Finset.sum_add_distrib]
  map_smul' r x := LinearMap.ext fun y ↦ by
    apply FormalDeformSpace.ext_coeff; intro n
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      FormalDeformSpace.coeffSeries_ofFn, FormalDeformSpace.coeffSeries_powerSeries_smul]
    have hinner : ∀ (s m : ℕ),
        ∑ q ∈ Finset.antidiagonal s,
            B q.1 (∑ t ∈ Finset.antidiagonal q.2,
              PowerSeries.coeff t.1 r • FormalDeformSpace.coeffSeries K M t.2 x)
              (FormalDeformSpace.coeffSeries K N m y) =
          ∑ p ∈ Finset.antidiagonal s, PowerSeries.coeff p.1 r •
            ∑ u ∈ Finset.antidiagonal p.2, B u.1 (FormalDeformSpace.coeffSeries K M u.2 x)
              (FormalDeformSpace.coeffSeries K N m y) := by
      intro s m
      calc
        ∑ q ∈ Finset.antidiagonal s,
            B q.1 (∑ t ∈ Finset.antidiagonal q.2,
              PowerSeries.coeff t.1 r • FormalDeformSpace.coeffSeries K M t.2 x)
              (FormalDeformSpace.coeffSeries K N m y)
          = ∑ q ∈ Finset.antidiagonal s, ∑ t ∈ Finset.antidiagonal q.2,
              PowerSeries.coeff t.1 r • B q.1 (FormalDeformSpace.coeffSeries K M t.2 x)
                (FormalDeformSpace.coeffSeries K N m y) := by
            simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
        _ = ∑ q ∈ Finset.antidiagonal s, ∑ t ∈ Finset.antidiagonal q.2,
              PowerSeries.coeff t.2 r • B q.1 (FormalDeformSpace.coeffSeries K M t.1 x)
                (FormalDeformSpace.coeffSeries K N m y) :=
            Finset.sum_congr rfl fun q _ ↦ sum_antidiagonal_swap (fun a b ↦
              PowerSeries.coeff a r • B q.1 (FormalDeformSpace.coeffSeries K M b x)
                (FormalDeformSpace.coeffSeries K N m y)) q.2
        _ = ∑ p ∈ Finset.antidiagonal s, ∑ q ∈ Finset.antidiagonal p.1,
              PowerSeries.coeff p.2 r • B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
                (FormalDeformSpace.coeffSeries K N m y) :=
            (sum_antidiagonal_assoc (fun a b c ↦ PowerSeries.coeff c r •
              B a (FormalDeformSpace.coeffSeries K M b x)
                (FormalDeformSpace.coeffSeries K N m y)) s).symm
        _ = ∑ p ∈ Finset.antidiagonal s, ∑ q ∈ Finset.antidiagonal p.2,
              PowerSeries.coeff p.1 r • B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
                (FormalDeformSpace.coeffSeries K N m y) :=
            sum_antidiagonal_swap (fun u₁ u₂ ↦ ∑ q ∈ Finset.antidiagonal u₁,
              PowerSeries.coeff u₂ r • B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
                (FormalDeformSpace.coeffSeries K N m y)) s
        _ = ∑ p ∈ Finset.antidiagonal s, PowerSeries.coeff p.1 r •
              ∑ u ∈ Finset.antidiagonal p.2, B u.1 (FormalDeformSpace.coeffSeries K M u.2 x)
                (FormalDeformSpace.coeffSeries K N m y) :=
            Finset.sum_congr rfl fun p _ ↦ (Finset.smul_sum).symm
    have houter :
        ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
            B q.1 (∑ t ∈ Finset.antidiagonal q.2,
              PowerSeries.coeff t.1 r • FormalDeformSpace.coeffSeries K M t.2 x)
              (FormalDeformSpace.coeffSeries K N p.2 y) =
          ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, PowerSeries.coeff q.1 r •
            ∑ u ∈ Finset.antidiagonal q.2, B u.1 (FormalDeformSpace.coeffSeries K M u.2 x)
              (FormalDeformSpace.coeffSeries K N p.2 y) :=
      Finset.sum_congr rfl fun p _ ↦ hinner p.1 p.2
    rw [houter, sum_antidiagonal_assoc (fun a b c ↦ PowerSeries.coeff a r •
      ∑ u ∈ Finset.antidiagonal b, B u.1 (FormalDeformSpace.coeffSeries K M u.2 x)
        (FormalDeformSpace.coeffSeries K N c y)) n]
    exact Finset.sum_congr rfl fun t _ ↦ (Finset.smul_sum).symm

@[simp]
theorem coeffSeries_formalSeriesBilin (B : ℕ → M →ₗ[K] N →ₗ[K] P) (n : ℕ)
    (x : FormalDeformSpace K M) (y : FormalDeformSpace K N) :
    FormalDeformSpace.coeffSeries K P n (formalSeriesBilin B x y) =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1,
        B q.1 (FormalDeformSpace.coeffSeries K M q.2 x)
          (FormalDeformSpace.coeffSeries K N p.2 y) := by
  dsimp only [formalSeriesBilin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [FormalDeformSpace.coeffSeries_ofFn]

theorem coeffSeries_formalSeriesBilin_constSeries (B : ℕ → M →ₗ[K] N →ₗ[K] P) (n : ℕ)
    (m : M) (n' : N) :
    FormalDeformSpace.coeffSeries K P n
        (formalSeriesBilin B (FormalDeformSpace.constSeries K M m)
          (FormalDeformSpace.constSeries K N n')) =
      B n m n' := by
  rw [coeffSeries_formalSeriesBilin, Finset.sum_eq_single (n, 0)]
  · simp only [FormalDeformSpace.coeffSeries_constSeries, ↓reduceIte]
    rw [Finset.sum_eq_single (n, 0)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      have hb : b ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
      simp [hb]
    · simp [Finset.mem_antidiagonal]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hb : b ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
    simp [hb]
  · simp [Finset.mem_antidiagonal]

end LinearSeries

section EndSeries

section BasicEnd

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K[X] A]

section ExplicitId
variable (K A)

/-- Identity formal series of $K[\partial]$-endomorphisms. -/
@[expose] def formalEndId : ℕ → (A →ₗ[K[X]] A)
  | 0 => LinearMap.id
  | _ + 1 => 0

@[simp]
theorem formalEndId_zero : formalEndId K A 0 = LinearMap.id := rfl

@[simp]
theorem formalEndId_succ (n : ℕ) : formalEndId K A (n + 1) = 0 := rfl

end ExplicitId

/-- Cauchy convolution of two formal series of $K[\partial]$-endomorphisms. -/
@[expose] def formalEndComp (φ ψ : ℕ → (A →ₗ[K[X]] A)) (n : ℕ) : A →ₗ[K[X]] A :=
  ∑ p ∈ Finset.antidiagonal n, (φ p.1).comp (ψ p.2)

theorem formalEndComp_apply (φ ψ : ℕ → (A →ₗ[K[X]] A)) (n : ℕ) :
    formalEndComp φ ψ n = ∑ p ∈ Finset.antidiagonal n, (φ p.1).comp (ψ p.2) := rfl

theorem formalEndComp_assoc (φ ψ χ : ℕ → (A →ₗ[K[X]] A)) :
    formalEndComp (formalEndComp φ ψ) χ = formalEndComp φ (formalEndComp ψ χ) := by
  funext n; ext x
  simp only [formalEndComp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact sum_antidiagonal_assoc (fun a b c ↦ φ a (ψ b (χ c x))) n

theorem formalEndComp_id_left (φ : ℕ → (A →ₗ[K[X]] A)) :
    formalEndComp (formalEndId K A) φ = φ := by
  funext n
  rw [formalEndComp, Finset.sum_eq_single (0, n)]
  · simp [formalEndId]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    cases a with
    | zero => exact False.elim (hne (Prod.ext rfl (by omega)))
    | succ a' => simp [formalEndId]
  · simp [Finset.mem_antidiagonal]

theorem formalEndComp_id_right (φ : ℕ → (A →ₗ[K[X]] A)) :
    formalEndComp φ (formalEndId K A) = φ := by
  funext n
  rw [formalEndComp, Finset.sum_eq_single (n, 0)]
  · simp [formalEndId]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    cases b with
    | zero => exact False.elim (hne (Prod.ext (by omega) rfl))
    | succ b' => simp [formalEndId]
  · simp [Finset.mem_antidiagonal]

/-- Formal inverse of a series `φ : ℕ → (A →ₗ[K[X]] A)` satisfying `φ 0 = LinearMap.id`. -/
def formalEndInv (φ : ℕ → (A →ₗ[K[X]] A)) : ℕ → (A →ₗ[K[X]] A)
  | 0 => LinearMap.id
  | n + 1 => -∑ k : Fin (n + 1), (φ (n + 1 - k.1)).comp (formalEndInv φ k.1)
termination_by n => n
decreasing_by exact k.isLt

@[simp]
theorem formalEndInv_zero (φ : ℕ → (A →ₗ[K[X]] A)) :
    formalEndInv φ 0 = LinearMap.id := by
  rw [formalEndInv]

theorem formalEndInv_succ (φ : ℕ → (A →ₗ[K[X]] A)) (n : ℕ) :
    formalEndInv φ (n + 1) =
      -∑ k : Fin (n + 1), (φ (n + 1 - k.1)).comp (formalEndInv φ k.1) := by
  rw [formalEndInv]

theorem formalEndComp_formalEndInv_right {φ : ℕ → (A →ₗ[K[X]] A)}
    (h0 : φ 0 = LinearMap.id) :
    formalEndComp φ (formalEndInv φ) = formalEndId K A := by
  funext n
  cases n with
  | zero => simp [formalEndComp, formalEndId, h0]
  | succ m =>
    rw [formalEndComp, formalEndId]
    let emb : Fin (m + 1) ↪ ℕ × ℕ :=
      ⟨fun k ↦ (m + 1 - k.1, k.1), fun a b hab ↦ Fin.ext (Prod.mk.inj hab).2⟩
    have hdisj : (0, m + 1) ∉ (Finset.univ : Finset (Fin (m + 1))).map emb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
      intro k hk
      have hk2 : k.1 = m + 1 := (Prod.mk.inj hk).2
      omega
    have heq : Finset.antidiagonal (m + 1) =
        insert (0, m + 1) ((Finset.univ : Finset (Fin (m + 1))).map emb) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_map, Finset.mem_univ,
        true_and]
      constructor
      · intro hab
        by_cases ha : a = 0
        · exact Or.inl (Prod.ext ha (by omega))
        · refine Or.inr ⟨⟨b, by omega⟩, Prod.ext ?_ rfl⟩
          change m + 1 - b = a; omega
      · rintro (h1 | ⟨k, hk⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; omega
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hk
          change m + 1 - k.1 = a at h1; change k.1 = b at h2; omega
    rw [heq, Finset.sum_insert hdisj, Finset.sum_map, h0, LinearMap.id_comp, formalEndInv]
    have hsum :
        ∑ k : Fin (m + 1), (φ (emb k).1).comp (formalEndInv φ (emb k).2) =
          ∑ k : Fin (m + 1), (φ (m + 1 - k.1)).comp (formalEndInv φ k.1) := rfl
    rw [hsum]
    abel

theorem formalEndComp_formalEndInv_left {φ : ℕ → (A →ₗ[K[X]] A)}
    (h0 : φ 0 = LinearMap.id) :
    formalEndComp (formalEndInv φ) φ = formalEndId K A := by
  let ψ := formalEndInv φ
  have hψ0 : ψ 0 = LinearMap.id := formalEndInv_zero φ
  let χ := formalEndInv ψ
  have h1 : formalEndComp φ ψ = formalEndId K A := formalEndComp_formalEndInv_right h0
  have h2 : formalEndComp ψ χ = formalEndId K A := formalEndComp_formalEndInv_right hψ0
  calc
    formalEndComp ψ φ = formalEndComp (formalEndComp ψ φ) (formalEndId K A) :=
      (formalEndComp_id_right _).symm
    _ = formalEndComp (formalEndComp ψ φ) (formalEndComp ψ χ) := by rw [h2]
    _ = formalEndComp ψ (formalEndComp (formalEndComp φ ψ) χ) := by
      rw [formalEndComp_assoc, ← formalEndComp_assoc φ ψ χ]
    _ = formalEndComp ψ (formalEndComp (formalEndId K A) χ) := by rw [h1]
    _ = formalEndComp ψ χ := by rw [formalEndComp_id_left]
    _ = formalEndId K A := h2

end BasicEnd

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A]

/-- Lift a formal series `φ : ℕ → (A →ₗ[K[X]] A)` to a $K[[t]][\partial]$-linear endomorphism
of $A[[t]]$. -/
def formalEndSeries (φ : ℕ → (A →ₗ[K[X]] A)) :
    FormalDeformSpace K A →ₗ[(PowerSeries K)[X]] FormalDeformSpace K A where
  toFun x := formalSeriesMap (fun n ↦ (φ n).restrictScalars K) x
  map_add' x y := (formalSeriesMap (fun n ↦ (φ n).restrictScalars K)).map_add x y
  map_smul' P x := by
    simp only [RingHom.id_apply]
    change formalSeriesMap (fun n ↦ (φ n).restrictScalars K)
        (Polynomial.aeval (FormalDeformSpace.deformPartialEnd K A) P x) =
      Polynomial.aeval (FormalDeformSpace.deformPartialEnd K A) P
        (formalSeriesMap (fun n ↦ (φ n).restrictScalars K) x)
    have hcomm_X : ∀ u : FormalDeformSpace K A,
        formalSeriesMap (fun n ↦ (φ n).restrictScalars K)
            (FormalDeformSpace.deformPartialEnd K A u) =
          FormalDeformSpace.deformPartialEnd K A
            (formalSeriesMap (fun n ↦ (φ n).restrictScalars K) u) := fun u ↦
      FormalDeformSpace.ext_coeff fun n ↦ by
        simp only [coeffSeries_formalSeriesMap, FormalDeformSpace.coeffSeries_deformPartialEnd,
          LinearMap.coe_restrictScalars, Finset.smul_sum, (φ _).map_smul]
    revert x
    refine Polynomial.induction_on' P (fun Q R hQ hR x ↦ ?_) (fun n p x ↦ ?_)
    · rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hQ, hR]
    · rw [Polynomial.aeval_monomial, mul_apply_eq_comp, mul_apply_eq_comp,
        Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]
      congr 1
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hcomm_X, ih]

@[simp]
theorem coeffSeries_formalEndSeries (φ : ℕ → (A →ₗ[K[X]] A)) (n : ℕ)
    (x : FormalDeformSpace K A) :
    FormalDeformSpace.coeffSeries K A n (formalEndSeries φ x) =
      ∑ p ∈ Finset.antidiagonal n, φ p.1 (FormalDeformSpace.coeffSeries K A p.2 x) :=
  coeffSeries_formalSeriesMap (fun n ↦ (φ n).restrictScalars K) n x

theorem formalEndSeries_comp (φ ψ : ℕ → (A →ₗ[K[X]] A)) :
    (formalEndSeries φ).comp (formalEndSeries ψ) =
      formalEndSeries (formalEndComp φ ψ) := by
  refine LinearMap.ext fun x ↦ FormalDeformSpace.ext_coeff fun n ↦ ?_
  have h := congrArg (fun f : FormalDeformSpace K A →ₗ[PowerSeries K] FormalDeformSpace K A ↦
      FormalDeformSpace.coeffSeries K A n (f x))
    (formalSeriesMap_comp (fun k ↦ (φ k).restrictScalars K) (fun k ↦ (ψ k).restrictScalars K))
  simpa only [LinearMap.comp_apply, coeffSeries_formalSeriesMap, seriesCompLin,
    LinearMap.sum_apply, LinearMap.coe_restrictScalars, formalEndComp,
    coeffSeries_formalEndSeries] using h

@[simp]
theorem formalEndSeries_id :
    formalEndSeries (formalEndId K A) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ FormalDeformSpace.ext_coeff fun n ↦ ?_
  rw [coeffSeries_formalEndSeries, Finset.sum_eq_single (0, n)]
  · simp [formalEndId]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    cases a with
    | zero => exact False.elim (hne (Prod.ext rfl (by omega)))
    | succ a' => simp [formalEndId]
  · simp [Finset.mem_antidiagonal]

/-- Formal $K[[t]][\partial]$-linear automorphism of $A[[t]]$ induced by `φ` with `φ 0 = id`. -/
def formalEndSeriesEquiv {φ : ℕ → (A →ₗ[K[X]] A)} (h0 : φ 0 = LinearMap.id) :
    FormalDeformSpace K A ≃ₗ[(PowerSeries K)[X]] FormalDeformSpace K A where
  toLinearMap := formalEndSeries φ
  invFun := formalEndSeries (formalEndInv φ)
  left_inv x := by
    have h := congrArg (fun f : FormalDeformSpace K A →ₗ[(PowerSeries K)[X]] FormalDeformSpace K A ↦
      f x) (formalEndSeries_comp (formalEndInv φ) φ)
    rw [formalEndComp_formalEndInv_left h0, formalEndSeries_id] at h
    exact h
  right_inv x := by
    have h := congrArg (fun f : FormalDeformSpace K A →ₗ[(PowerSeries K)[X]] FormalDeformSpace K A ↦
      f x) (formalEndSeries_comp φ (formalEndInv φ))
    rw [formalEndComp_formalEndInv_right h0, formalEndSeries_id] at h
    exact h

end EndSeries

section FormalAssociatorAndJacobi

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  [Module K[X] A] [IsScalarTower K K[X] A]

/-- Apply a formal $\lambda$-product series `B` to `x : A[[t]]` on the left and a bivariate series
`V : (K[\lambda,\mu] \otimes A)[[t]]` on the right at spectral parameter `p`. -/
def formalEvalLeft (B : ℕ → A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (p : MvPolynomial (Fin 2) K[X]) (x : FormalDeformSpace K A)
    (V : FormalDeformSpace K (MvPolynomial (Fin 2) K ⊗[K] A)) :
    FormalDeformSpace K (MvPolynomial (Fin 2) K ⊗[K] A) :=
  FormalDeformSpace.ofFn K (MvPolynomial (Fin 2) K ⊗[K] A) fun n ↦
    ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
      evalMapAt K A (Fin 2) p (B b.1 (FormalDeformSpace.coeffSeries K A b.2 x))
        (FormalDeformSpace.coeffSeries K (MvPolynomial (Fin 2) K ⊗[K] A) a.2 V)

/-- Apply a formal $\lambda$-product series `B` to a bivariate series
`V : (K[\lambda,\mu] \otimes A)[[t]]` on the left and `z : A[[t]]` on the right at `p`. -/
def formalEvalFlip (B : ℕ → A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (p : MvPolynomial (Fin 2) K[X]) (z : FormalDeformSpace K A)
    (V : FormalDeformSpace K (MvPolynomial (Fin 2) K ⊗[K] A)) :
    FormalDeformSpace K (MvPolynomial (Fin 2) K ⊗[K] A) :=
  FormalDeformSpace.ofFn K (MvPolynomial (Fin 2) K ⊗[K] A) fun n ↦
    ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
      evalMapAt K A (Fin 2) p ((B b.1).flip (FormalDeformSpace.coeffSeries K A b.2 z))
        (FormalDeformSpace.coeffSeries K (MvPolynomial (Fin 2) K ⊗[K] A) a.2 V)

private lemma antidiag_nested_base {M : Type*} [AddCommMonoid M]
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
        ∑ p ∈ Finset.antidiagonal a.2, ∑ q ∈ Finset.antidiagonal p.1,
          G b.1 b.2 q.1 q.2 p.2 =
      ∑ u ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal u.1,
        ∑ rk ∈ Finset.antidiagonal u.2, ∑ xy ∈ Finset.antidiagonal rk.1,
          G ij.1 xy.1 xy.2 rk.2 ij.2 := by
  calc
    ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
        ∑ p ∈ Finset.antidiagonal a.2, ∑ q ∈ Finset.antidiagonal p.1,
          G b.1 b.2 q.1 q.2 p.2
      = ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
          ∑ p ∈ Finset.antidiagonal a.2, ∑ q ∈ Finset.antidiagonal p.2,
            G b.1 b.2 q.1 q.2 p.1 :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          sum_antidiagonal_swap (fun x y ↦ ∑ q ∈ Finset.antidiagonal x, G b.1 b.2 q.1 q.2 y) a.2
    _ = ∑ u ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal u.1,
          ∑ w ∈ Finset.antidiagonal u.2, ∑ t ∈ Finset.antidiagonal w.2,
            G ij.1 w.1 t.1 t.2 ij.2 :=
        sum_antidiagonal_2_2 (fun i r₁ j m ↦ ∑ t ∈ Finset.antidiagonal m, G i r₁ t.1 t.2 j) n
    _ = ∑ u ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal u.1,
          ∑ rk ∈ Finset.antidiagonal u.2, ∑ xy ∈ Finset.antidiagonal rk.1,
            G ij.1 xy.1 xy.2 rk.2 ij.2 :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun ij _ ↦
          (sum_antidiagonal_assoc (fun r₁ r₂ r₃ ↦ G ij.1 r₁ r₂ r₃ ij.2) u.2).symm

private lemma antidiag_nested_left {M : Type*} [AddCommMonoid M]
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
        ∑ p ∈ Finset.antidiagonal a.2, ∑ q ∈ Finset.antidiagonal p.1,
          G b.1 b.2 q.1 q.2 p.2 =
      ∑ u ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal u.1,
        ∑ rk ∈ Finset.antidiagonal u.2, ∑ xy ∈ Finset.antidiagonal rk.1,
          G ij.1 xy.1 ij.2 xy.2 rk.2 := by
  calc
    ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
        ∑ p ∈ Finset.antidiagonal a.2, ∑ q ∈ Finset.antidiagonal p.1,
          G b.1 b.2 q.1 q.2 p.2
      = ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
          ∑ p ∈ Finset.antidiagonal a.2, ∑ q ∈ Finset.antidiagonal p.2,
            G b.1 b.2 p.1 q.1 q.2 :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          sum_antidiagonal_assoc (fun x y z ↦ G b.1 b.2 x y z) a.2
    _ = ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
          ∑ p ∈ Finset.antidiagonal a.2, ∑ q ∈ Finset.antidiagonal p.1,
            G b.1 b.2 p.2 q.1 q.2 :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
          sum_antidiagonal_swap (fun x y ↦ ∑ q ∈ Finset.antidiagonal y, G b.1 b.2 x q.1 q.2) a.2
    _ = ∑ u ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal u.1,
          ∑ rk ∈ Finset.antidiagonal u.2, ∑ xy ∈ Finset.antidiagonal rk.1,
            G ij.1 xy.1 ij.2 xy.2 rk.2 :=
        antidiag_nested_base (fun x₁ x₂ x₃ x₄ x₅ ↦ G x₁ x₂ x₅ x₃ x₄) n

private lemma antidiag_nested_flip {M : Type*} [AddCommMonoid M]
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ a ∈ Finset.antidiagonal n, ∑ b ∈ Finset.antidiagonal a.1,
        ∑ p ∈ Finset.antidiagonal a.2, ∑ q ∈ Finset.antidiagonal p.1,
          G b.1 b.2 q.1 q.2 p.2 =
      ∑ u ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal u.1,
        ∑ rk ∈ Finset.antidiagonal u.2, ∑ xy ∈ Finset.antidiagonal rk.1,
          G ij.1 rk.2 ij.2 xy.1 xy.2 := by
  rw [antidiag_nested_left G n]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [sum_antidiagonal_assoc (fun r₁ r₂ r₃ ↦ G ij.1 r₁ ij.2 r₂ r₃) u.2]
  exact sum_antidiagonal_swap (fun w₁ w₂ ↦ ∑ t ∈ Finset.antidiagonal w₂, G ij.1 w₁ ij.2 t.1 t.2) u.2

private lemma coeffSeries_formalEvalLeft_nested
    (B₁ B₂ : ℕ → A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (p q : MvPolynomial (Fin 2) K[X]) (x y z : FormalDeformSpace K A) (n : ℕ) :
    FormalDeformSpace.coeffSeries K (MvPolynomial (Fin 2) K ⊗[K] A) n
        (formalEvalLeft B₁ p x
          (constSeriesMap (evalOnePolyAt K A (Fin 2) q) (formalSeriesBilin B₂ y z))) =
      ∑ u ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal u.1,
        ∑ rk ∈ Finset.antidiagonal u.2, ∑ xy ∈ Finset.antidiagonal rk.1,
          evalMapAt K A (Fin 2) p (B₁ ij.1 (FormalDeformSpace.coeffSeries K A xy.1 x))
            (evalOnePolyAt K A (Fin 2) q
              (B₂ ij.2 (FormalDeformSpace.coeffSeries K A xy.2 y)
                (FormalDeformSpace.coeffSeries K A rk.2 z))) := by
  simp only [formalEvalLeft, FormalDeformSpace.coeffSeries_ofFn, coeffSeries_constSeriesMap,
    coeffSeries_formalSeriesBilin, map_sum]
  exact antidiag_nested_left (fun i r₁ j r₂ r₃ ↦
    evalMapAt K A (Fin 2) p (B₁ i (FormalDeformSpace.coeffSeries K A r₁ x))
      (evalOnePolyAt K A (Fin 2) q
        (B₂ j (FormalDeformSpace.coeffSeries K A r₂ y)
          (FormalDeformSpace.coeffSeries K A r₃ z)))) n

private lemma coeffSeries_formalEvalFlip_nested
    (B₁ B₂ : ℕ → A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (p q : MvPolynomial (Fin 2) K[X]) (x y z : FormalDeformSpace K A) (n : ℕ) :
    FormalDeformSpace.coeffSeries K (MvPolynomial (Fin 2) K ⊗[K] A) n
        (formalEvalFlip B₁ p z
          (constSeriesMap (evalOnePolyAt K A (Fin 2) q) (formalSeriesBilin B₂ x y))) =
      ∑ u ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal u.1,
        ∑ rk ∈ Finset.antidiagonal u.2, ∑ xy ∈ Finset.antidiagonal rk.1,
          evalMapAt K A (Fin 2) p ((B₁ ij.1).flip (FormalDeformSpace.coeffSeries K A rk.2 z))
            (evalOnePolyAt K A (Fin 2) q
              (B₂ ij.2 (FormalDeformSpace.coeffSeries K A xy.1 x)
                (FormalDeformSpace.coeffSeries K A xy.2 y))) := by
  simp only [formalEvalFlip, FormalDeformSpace.coeffSeries_ofFn, coeffSeries_constSeriesMap,
    coeffSeries_formalSeriesBilin, map_sum]
  exact antidiag_nested_flip (fun i r₃ j r₁ r₂ ↦
    evalMapAt K A (Fin 2) p ((B₁ i).flip (FormalDeformSpace.coeffSeries K A r₃ z))
      (evalOnePolyAt K A (Fin 2) q
        (B₂ j (FormalDeformSpace.coeffSeries K A r₁ x)
          (FormalDeformSpace.coeffSeries K A r₂ y)))) n

/-- Formal cross-associator of two formal $\lambda$-product series `B₁, B₂` on `A[[t]]`. -/
def formalAssocCross (B₁ B₂ : ℕ → A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (x y z : FormalDeformSpace K A) : FormalDeformSpace K (MvPolynomial (Fin 2) K ⊗[K] A) :=
  (formalEvalFlip B₁ (MvPolynomial.X 0 + MvPolynomial.X 1) z
      (constSeriesMap (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0))
        (formalSeriesBilin B₂ x y)) -
    formalEvalLeft B₁ (MvPolynomial.X 0) x
      (constSeriesMap (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1))
        (formalSeriesBilin B₂ y z))) -
  (formalEvalFlip B₁ (MvPolynomial.X 0 + MvPolynomial.X 1) z
      (constSeriesMap (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1))
        (formalSeriesBilin B₂ y x)) -
    formalEvalLeft B₁ (MvPolynomial.X 1) y
      (constSeriesMap (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0))
        (formalSeriesBilin B₂ x z)))

theorem coeffSeries_formalAssocCross (B₁ B₂ : ℕ → A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (x y z : FormalDeformSpace K A) (n : ℕ) :
    FormalDeformSpace.coeffSeries K (MvPolynomial (Fin 2) K ⊗[K] A) n
        (formalAssocCross B₁ B₂ x y z) =
      ∑ u ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal u.1,
        ∑ rk ∈ Finset.antidiagonal u.2, ∑ xy ∈ Finset.antidiagonal rk.1,
          leftSymmAssocCross (B₁ ij.1) (B₂ ij.2)
            (FormalDeformSpace.coeffSeries K A xy.1 x)
            (FormalDeformSpace.coeffSeries K A xy.2 y)
            (FormalDeformSpace.coeffSeries K A rk.2 z) := by
  simp only [formalAssocCross, map_sub,
    coeffSeries_formalEvalFlip_nested, coeffSeries_formalEvalLeft_nested]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun ij _ ↦
    Finset.sum_congr rfl fun rk _ ↦ ?_
  simp_rw [Finset.sum_sub_distrib]
  have hs1 := sum_antidiagonal_swap (fun a b ↦
    evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
      ((B₁ ij.1).flip (FormalDeformSpace.coeffSeries K A rk.2 z))
      (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1)
        (B₂ ij.2 (FormalDeformSpace.coeffSeries K A a y)
          (FormalDeformSpace.coeffSeries K A b x)))) rk.1
  have hs2 := sum_antidiagonal_swap (fun a b ↦
    evalMapAt K A (Fin 2) (MvPolynomial.X 1)
      (B₁ ij.1 (FormalDeformSpace.coeffSeries K A a y))
      (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
        (B₂ ij.2 (FormalDeformSpace.coeffSeries K A b x)
          (FormalDeformSpace.coeffSeries K A rk.2 z)))) rk.1
  rw [hs1, hs2]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  exact (leftSymmAssocCross_def (B₁ ij.1) (B₂ ij.2)
    (FormalDeformSpace.coeffSeries K A xy.1 x)
    (FormalDeformSpace.coeffSeries K A xy.2 y)
    (FormalDeformSpace.coeffSeries K A rk.2 z)).symm

/-- Cross-Jacobi expression for two $K$-bilinear $\lambda$-brackets `B₁` and `B₂`:
`B₁_λ(a, B₂_μ(b, c)) - (B₁_{λ+μ}(B₂_λ(a, b), c) + B₁_μ(b, B₂_λ(a, c)))`. -/
@[expose] def lieJacobiCross (B₁ B₂ : A →ₗ[K] A →ₗ[K] PolynomialModule K A) (a b c : A) :
    MvPolynomial (Fin 2) K ⊗[K] A :=
  evalMapAt K A (Fin 2) (MvPolynomial.X 0) (B₁ a)
      (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (B₂ b c)) -
    (evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (B₁.flip c)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (B₂ a b)) +
      evalMapAt K A (Fin 2) (MvPolynomial.X 1) (B₁ b)
        (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (B₂ a c)))

theorem lieJacobiCross_def (B₁ B₂ : A →ₗ[K] A →ₗ[K] PolynomialModule K A) (a b c : A) :
    lieJacobiCross B₁ B₂ a b c =
      evalMapAt K A (Fin 2) (MvPolynomial.X 0) (B₁ a)
          (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1) (B₂ b c)) -
        (evalMapAt K A (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1) (B₁.flip c)
            (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (B₂ a b)) +
          evalMapAt K A (Fin 2) (MvPolynomial.X 1) (B₁ b)
            (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0) (B₂ a c))) := rfl

/-- Formal Jacobi cross-expression of two formal $\lambda$-bracket series `B₁, B₂` on `R[[t]]`. -/
def formalJacobiCross (B₁ B₂ : ℕ → A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (x y z : FormalDeformSpace K A) : FormalDeformSpace K (MvPolynomial (Fin 2) K ⊗[K] A) :=
  formalEvalLeft B₁ (MvPolynomial.X 0) x
      (constSeriesMap (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 1))
        (formalSeriesBilin B₂ y z)) -
    (formalEvalFlip B₁ (MvPolynomial.X 0 + MvPolynomial.X 1) z
        (constSeriesMap (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0))
          (formalSeriesBilin B₂ x y)) +
      formalEvalLeft B₁ (MvPolynomial.X 1) y
        (constSeriesMap (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0))
          (formalSeriesBilin B₂ x z)))

theorem coeffSeries_formalJacobiCross (B₁ B₂ : ℕ → A →ₗ[K] A →ₗ[K] PolynomialModule K A)
    (x y z : FormalDeformSpace K A) (n : ℕ) :
    FormalDeformSpace.coeffSeries K (MvPolynomial (Fin 2) K ⊗[K] A) n
        (formalJacobiCross B₁ B₂ x y z) =
      ∑ u ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal u.1,
        ∑ rk ∈ Finset.antidiagonal u.2, ∑ xy ∈ Finset.antidiagonal rk.1,
          lieJacobiCross (B₁ ij.1) (B₂ ij.2)
            (FormalDeformSpace.coeffSeries K A xy.1 x)
            (FormalDeformSpace.coeffSeries K A xy.2 y)
            (FormalDeformSpace.coeffSeries K A rk.2 z) := by
  simp only [formalJacobiCross, map_sub, map_add,
    coeffSeries_formalEvalFlip_nested, coeffSeries_formalEvalLeft_nested]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun ij _ ↦
    Finset.sum_congr rfl fun rk _ ↦ ?_
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs := sum_antidiagonal_swap (fun a b ↦
    evalMapAt K A (Fin 2) (MvPolynomial.X 1)
      (B₁ ij.1 (FormalDeformSpace.coeffSeries K A a y))
      (evalOnePolyAt K A (Fin 2) (MvPolynomial.X 0)
        (B₂ ij.2 (FormalDeformSpace.coeffSeries K A b x)
          (FormalDeformSpace.coeffSeries K A rk.2 z)))) rk.1
  rw [hs]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rfl

end FormalAssociatorAndJacobi

end FormalSeriesOps

end Papers.arxiv_2210_00466
