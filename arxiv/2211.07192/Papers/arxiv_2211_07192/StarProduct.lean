module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hasibul Hassan Chowdhury, Talal Ahmed
   Chowdhury, "On a charged spinless point particle minimally coupled to a constant magnetic
   field in a noncommutative plane", arXiv:2211.07192 (v3), https://arxiv.org/abs/2211.07192, DOI:
   https://doi.org/10.1016/j.aop.2023.169308. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.SmoothMap
public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.ExpBidiffStar

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Smooth Plane Algebra and 1-Parameter Exponential Star Product

This module formalizes the smooth function algebra `C^∞(ℝ², ℂ)` and the 1-parameter family of
associative bidifferential star products `*ʳ` from Chowdhury and Chowdhury (`arXiv:2211.07192`,
Sections 1 and 3):
- `SmoothPlane := SmoothMap (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) ℂ`, commuting coordinate
  derivations `smoothPartialX`, `smoothPartialY`, coordinate maps `coordX`, `coordY`, and the
  non-polynomial smooth witness `expCoordX`;
- the 1-parameter weights `ncStarWeightLeft r = -i (r - 1)` and `ncStarWeightRight r = -i r`,
  the exponential bidifferential cochains `ncStarCoeffs` and `ncPlaneStarCoeffs`, the Moyal–Weyl
  symmetric-gauge specialization `r = 1/2`, and the canonical star commutator
  `[x, y]_{*^r} = i \vartheta \mathbb{I}`;
- the Bayen–Flato `c`-equivalence `ncStarCEquiv` and `ncPlaneStarCEquiv` mapping `*ʳ` to `*^{r'}`
  via `exp(i(r - r') \vartheta ∂_x ∂_y)`.

## Main declarations

* `Papers.arxiv_2211_07192.SmoothPlane`, `Papers.arxiv_2211_07192.smoothPartialDeriv`,
  `Papers.arxiv_2211_07192.smoothPartialX`, `Papers.arxiv_2211_07192.smoothPartialY`,
  `Papers.arxiv_2211_07192.smoothPartialX_comm_smoothPartialY`: smooth functions on `ℝ²` and
  commuting coordinate derivations.
* `Papers.arxiv_2211_07192.coordX`, `Papers.arxiv_2211_07192.coordY`,
  `Papers.arxiv_2211_07192.expCoordX`, `Papers.arxiv_2211_07192.expCoordX_ne_mvPolynomial`:
  coordinate maps and non-polynomial witness.
* `Papers.arxiv_2211_07192.ncStarWeightLeft`, `Papers.arxiv_2211_07192.ncStarWeightRight`,
  `Papers.arxiv_2211_07192.ncStarCoeffs`, `Papers.arxiv_2211_07192.ncPlaneStarCoeffs`:
  1-parameter bidifferential star-product cochains `*ʳ`.
* `Papers.arxiv_2211_07192.starComm_constLinear_eq_of_canon`,
  `Papers.arxiv_2211_07192.starComm_coordX_coordY`: canonical star commutator `(3.5)–(3.6)`.
* `Papers.arxiv_2211_07192.ncStarCEquiv`, `Papers.arxiv_2211_07192.ncPlaneStarCEquiv`:
  Bayen–Flato `c`-equivalence `(3.8)–(3.10)`.

## Source correspondence

From `main.tex`:
* `(1.8)`, `(3.5)–(3.10)`, Remark following `(3.10)`.

## Formalization Notes

* In `(3.10)` (, `main.tex` line 363), the first
  exponent prints `+i(r' - 1)\vartheta` instead of `-i(r' - 1)\vartheta`; line 364 immediately
  below prints the intended minus sign.
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

section SmoothAlgebra

/-- The algebra `C^∞(ℝ², ℂ)` of complex-valued smooth maps on the Euclidean plane `ℝ²`. -/
abbrev SmoothPlane : Type :=
  SmoothMap (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) ℂ

private theorem smoothMap_mul_eq_mulLeftCLM (f g : SmoothPlane) :
    f * g = SmoothMap.mulLeftCLM f g := by
  ext x; simp [SmoothMap.mulLeftCLM_apply]

/-- Lift of the `j`-th coordinate partial derivative on `SmoothPlane` to a `ℂ`-derivation. -/
noncomputable def smoothPartialDeriv (j : Fin 2) : Derivation ℂ SmoothPlane SmoothPlane :=
  Derivation.mk' (SmoothMap.partialDerivCLM ℂ j).toLinearMap fun f g ↦ by
    change SmoothMap.partialDerivCLM ℂ j (f * g) =
      f • SmoothMap.partialDerivCLM ℂ j g + g • SmoothMap.partialDerivCLM ℂ j f
    rw [smoothMap_mul_eq_mulLeftCLM f g, SmoothMap.partialDerivCLM_def,
      SmoothMap.lineDerivCLM_mulLeftCLM, ← SmoothMap.partialDerivCLM_def,
      ← smoothMap_mul_eq_mulLeftCLM, ← smoothMap_mul_eq_mulLeftCLM]
    ext x; simp [mul_comm, add_comm]

theorem smoothPartialDeriv_def (j : Fin 2) :
    (smoothPartialDeriv j : SmoothPlane →ₗ[ℂ] SmoothPlane) =
      (SmoothMap.partialDerivCLM ℂ j).toLinearMap := rfl

theorem smoothPartialDeriv_apply (j : Fin 2) (f : SmoothPlane) :
    smoothPartialDeriv j f = SmoothMap.partialDerivCLM ℂ j f := rfl

/-- Coordinate `x`-partial derivative `∂_x` as a `ℂ`-derivation on `SmoothPlane`. -/
noncomputable def smoothPartialX : Derivation ℂ SmoothPlane SmoothPlane := smoothPartialDeriv 0

theorem smoothPartialX_def : smoothPartialX = smoothPartialDeriv 0 := rfl

theorem smoothPartialX_apply (f : SmoothPlane) :
    smoothPartialX f = SmoothMap.partialDerivCLM ℂ (0 : Fin 2) f := rfl

/-- Coordinate `y`-partial derivative `∂_y` as a `ℂ`-derivation on `SmoothPlane`. -/
noncomputable def smoothPartialY : Derivation ℂ SmoothPlane SmoothPlane := smoothPartialDeriv 1

theorem smoothPartialY_def : smoothPartialY = smoothPartialDeriv 1 := rfl

theorem smoothPartialY_apply (f : SmoothPlane) :
    smoothPartialY f = SmoothMap.partialDerivCLM ℂ (1 : Fin 2) f := rfl

/-- Schwarz symmetry `∂_x (∂_y f) = ∂_y (∂_x f)` on `SmoothPlane`. -/
theorem smoothPartialX_comm_smoothPartialY (f : SmoothPlane) :
    smoothPartialX (smoothPartialY f) = smoothPartialY (smoothPartialX f) :=
  SmoothMap.partialDerivCLM_comm ℂ (0 : Fin 2) 1 f

/-- First Euclidean coordinate function `x ↦ (x₀ : ℂ)` in `SmoothPlane`. -/
noncomputable def coordX : SmoothPlane :=
  SmoothMap.ofContDiff (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
    (ContinuousLinearMap.contDiff _)

theorem coordX_def :
    coordX = SmoothMap.ofContDiff
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
      (ContinuousLinearMap.contDiff _) := rfl

@[simp] theorem coordX_apply (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    coordX p = (p.1 0 : ℂ) := rfl

/-- Second Euclidean coordinate function `x ↦ (x₁ : ℂ)` in `SmoothPlane`. -/
noncomputable def coordY : SmoothPlane :=
  SmoothMap.ofContDiff (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
    (ContinuousLinearMap.contDiff _)

theorem coordY_def :
    coordY = SmoothMap.ofContDiff
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
      (ContinuousLinearMap.contDiff _) := rfl

@[simp] theorem coordY_apply (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    coordY p = (p.1 1 : ℂ) := rfl

private theorem smoothPartialDeriv_coord_aux (i j : Fin 2) :
    smoothPartialDeriv j
        (SmoothMap.ofContDiff (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i))
          (ContinuousLinearMap.contDiff _)) =
      if i = j then 1 else 0 := by
  ext p
  rw [smoothPartialDeriv_apply, SmoothMap.partialDerivCLM_def,
    SmoothMap.lineDerivCLM_ofContDiff_eq_fderiv, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, Complex.ofRealCLM_apply]
  by_cases hij : i = j
  · subst hij; simp [EuclideanSpace.single]
  · simp [hij, EuclideanSpace.single]

@[simp] theorem smoothPartialX_coordX : smoothPartialX coordX = 1 := by
  simpa [smoothPartialX_def, coordX_def] using smoothPartialDeriv_coord_aux 0 0

@[simp] theorem smoothPartialY_coordX : smoothPartialY coordX = 0 := by
  simpa [smoothPartialY_def, coordX_def] using smoothPartialDeriv_coord_aux 0 1

@[simp] theorem smoothPartialX_coordY : smoothPartialX coordY = 0 := by
  simpa [smoothPartialX_def, coordY_def] using smoothPartialDeriv_coord_aux 1 0

@[simp] theorem smoothPartialY_coordY : smoothPartialY coordY = 1 := by
  simpa [smoothPartialY_def, coordY_def] using smoothPartialDeriv_coord_aux 1 1

/-- Non-polynomial smooth map `(x, y) ↦ exp(x)` in `SmoothPlane`. -/
noncomputable def expCoordX : SmoothPlane :=
  SmoothMap.ofContDiff
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x))
    (ContinuousLinearMap.contDiff _).cexp

theorem expCoordX_def :
    expCoordX = SmoothMap.ofContDiff
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x))
      (ContinuousLinearMap.contDiff _).cexp := rfl

@[simp] theorem expCoordX_apply (p : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))) :
    expCoordX p = Complex.exp (p.1 0 : ℂ) := rfl

/-- The derivative `∂_x (exp x) = exp x` on `SmoothPlane`. -/
theorem smoothPartialX_expCoordX : smoothPartialX expCoordX = expCoordX := by
  ext p
  let L := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have hcomp := (L.hasFDerivAt (x := p.1)).cexp
  rw [smoothPartialX_apply, SmoothMap.partialDerivCLM_def, expCoordX_def,
    SmoothMap.lineDerivCLM_ofContDiff_eq_fderiv, hcomp.fderiv]
  simp [L, EuclideanSpace.single]

/-- The derivative `∂_y (exp x) = 0` on `SmoothPlane`. -/
theorem smoothPartialY_expCoordX : smoothPartialY expCoordX = 0 := by
  ext p
  let L := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have hcomp := (L.hasFDerivAt (x := p.1)).cexp
  rw [smoothPartialY_apply, SmoothMap.partialDerivCLM_def, expCoordX_def,
    SmoothMap.lineDerivCLM_ofContDiff_eq_fderiv, hcomp.fderiv]
  simp [L, EuclideanSpace.single]

/-- `SmoothPlane` strictly extends polynomials in `coordX, coordY`: `expCoordX` is not in the
image of `MvPolynomial (Fin 2) ℂ`. -/
theorem expCoordX_ne_mvPolynomial (q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then coordX else coordY) q ≠ expCoordX := by
  let evalPoly : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] SmoothPlane :=
    MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then coordX else coordY)
  have hderiv : ∀ (f : MvPolynomial (Fin 2) ℂ),
      smoothPartialX (evalPoly f) = evalPoly (MvPolynomial.pderiv 0 f) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C a => simp [evalPoly]
    | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X f i ih =>
      simp only [map_mul, Derivation.leibniz, ih, MvPolynomial.pderiv_X, smul_eq_mul,
        mul_comm (evalPoly f)]
      fin_cases i <;> simp [evalPoly, add_comm]
  have hiter : ∀ (n : ℕ) (f : MvPolynomial (Fin 2) ℂ),
      smoothPartialX^[n] (evalPoly f) = evalPoly ((MvPolynomial.pderiv 0)^[n] f) := fun n ↦ by
    induction n with
    | zero => intro f; rfl
    | succ n ih =>
      intro f; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hderiv]
  have hsupp : ∀ (k : ℕ) (f : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ),
      ((MvPolynomial.pderiv 0)^[k] f).coeff m ≠ 0 →
        f.coeff (m + Finsupp.single 0 k) ≠ 0 := fun k ↦ by
    induction k with
    | zero => intro f m hm; simpa using hm
    | succ k ih =>
      intro f m hm; rw [Function.iterate_succ_apply] at hm
      have h1 := ih (MvPolynomial.pderiv 0 f) m hm
      rw [MvPolynomial.coeff_pderiv] at h1
      intro h0; apply h1
      rw [add_assoc, ← Finsupp.single_add, h0, zero_mul]
  have hpderiv_zero : ∀ (f : MvPolynomial (Fin 2) ℂ),
      (MvPolynomial.pderiv (0 : Fin 2))^[f.degreeOf 0 + 1] f = 0 := fun f ↦ by
    ext m; rw [AddMonoidAlgebra.coeff_zero]; by_contra hm
    have hlt := (MvPolynomial.degreeOf_lt_iff (Nat.succ_pos (f.degreeOf 0))).mp
      (Nat.lt_succ_self (f.degreeOf 0)) _
      (MvPolynomial.mem_support_iff.mpr (hsupp (f.degreeOf 0 + 1) f m hm))
    simp at hlt; omega
  have hexp_iter : ∀ n : ℕ, smoothPartialX^[n] expCoordX = expCoordX := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, smoothPartialX_expCoordX]
  intro hEq
  have h0 := congrArg (smoothPartialX^[q.degreeOf 0 + 1]) hEq
  rw [hiter, hpderiv_zero, map_zero, hexp_iter] at h0
  have hpt := congrArg (fun (f : SmoothPlane) ↦ f ⟨0, Set.mem_univ 0⟩) h0
  change (0 : ℂ) = Complex.exp ((0 : EuclideanSpace ℝ (Fin 2)) 0 : ℂ) at hpt
  simp at hpt

end SmoothAlgebra

section StarProduct

/-- Left bidifferential weight `-i(r - 1)` in equation `(3.7)`. -/
noncomputable def ncStarWeightLeft (r : ℝ) : ℂ := -Complex.I * ((r - 1 : ℝ) : ℂ)
theorem ncStarWeightLeft_def (r : ℝ) : ncStarWeightLeft r = -Complex.I * ((r - 1 : ℝ) : ℂ) := rfl

/-- Right bidifferential weight `-ir` in equation `(3.7)`. -/
noncomputable def ncStarWeightRight (r : ℝ) : ℂ := -Complex.I * (r : ℂ)
theorem ncStarWeightRight_def (r : ℝ) : ncStarWeightRight r = -Complex.I * (r : ℂ) := rfl

/-- Difference of weights `ncStarWeightLeft r - ncStarWeightRight r = i` independent of `r`. -/
theorem ncStarWeightLeft_sub_ncStarWeightRight (r : ℝ) :
    ncStarWeightLeft r - ncStarWeightRight r = Complex.I := by
  rw [ncStarWeightLeft_def, ncStarWeightRight_def]; push_cast; ring

/-- Moyal–Weyl symmetric-gauge reduction (`r = 1/2`, Remark after `(3.10)`): left weight `i / 2`. -/
theorem ncStarWeightLeft_half : ncStarWeightLeft (1 / 2) = Complex.I / 2 := by
  rw [ncStarWeightLeft_def]; push_cast; ring

/-- Moyal–Weyl symmetric-gauge reduction (`r = 1/2`, Remark after `(3.10)`): right weight `-i / 2`.
-/
theorem ncStarWeightRight_half : ncStarWeightRight (1 / 2) = -(Complex.I / 2) := by
  rw [ncStarWeightRight_def]; push_cast; ring

/-- 1-parameter family of exponential bidifferential star-product cochains `(3.7)` on a
commutative `ℂ`-algebra `P` with derivations `Dx, Dy`. -/
noncomputable def ncStarCoeffs {P : Type*} [CommRing P] [Algebra ℂ P]
    (Dx Dy : Derivation ℂ P P) (r : ℝ) : ℕ → P →ₗ[ℂ] P →ₗ[ℂ] P :=
  LinearMap.expBidiffCoeffs Dx Dy (ncStarWeightLeft r) (ncStarWeightRight r)

theorem ncStarCoeffs_def {P : Type*} [CommRing P] [Algebra ℂ P]
    (Dx Dy : Derivation ℂ P P) (r : ℝ) :
    ncStarCoeffs Dx Dy r =
      LinearMap.expBidiffCoeffs Dx Dy (ncStarWeightLeft r) (ncStarWeightRight r) := rfl

/-- Normalized associative star-product property for `ncStarCoeffs Dx Dy r`. -/
theorem isStarProductCoeffs_ncStarCoeffs {P : Type*} [CommRing P] [Algebra ℂ P]
    (Dx Dy : Derivation ℂ P P) (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (r : ℝ) :
    LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r) :=
  LinearMap.isStarProductCoeffs_expBidiffCoeffs Dx Dy hcomm
    (ncStarWeightLeft r) (ncStarWeightRight r)

/-- Registered `Fact` instance for `ncStarCoeffs Dx Dy r` whenever `Dx` and `Dy` commute. -/
noncomputable scoped instance instFactIsStarProductCoeffsNcStarCoeffs {P : Type*} [CommRing P]
    [Algebra ℂ P] (Dx Dy : Derivation ℂ P P) [hc : Fact (∀ a : P, Dx (Dy a) = Dy (Dx a))]
    (r : ℝ) : Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r)) :=
  ⟨isStarProductCoeffs_ncStarCoeffs Dx Dy hc.out r⟩

/-- Bidifferential star-product property `(1.8)` / `(3.7)` for `ncStarCoeffs Dx Dy r`. -/
theorem isBidifferentialStarProduct_ncStarCoeffs {P : Type*} [CommRing P] [Algebra ℂ P]
    (Dx Dy : Derivation ℂ P P) (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (r : ℝ) :
    LinearMap.IsBidifferentialStarProduct (ncStarCoeffs Dx Dy r) :=
  LinearMap.isBidifferentialStarProduct_expBidiffCoeffs Dx Dy hcomm
    (ncStarWeightLeft r) (ncStarWeightRight r)

/-- 1-parameter star product `*ʳ` on `SmoothPlane`. -/
noncomputable def ncPlaneStarCoeffs (r : ℝ) :
    ℕ → SmoothPlane →ₗ[ℂ] SmoothPlane →ₗ[ℂ] SmoothPlane :=
  ncStarCoeffs smoothPartialX smoothPartialY r

theorem ncPlaneStarCoeffs_def (r : ℝ) :
    ncPlaneStarCoeffs r = ncStarCoeffs smoothPartialX smoothPartialY r := rfl

/-- Registered `Fact` instance for `ncPlaneStarCoeffs r`. -/
noncomputable scoped instance instFactIsStarProductCoeffsNcPlane (r : ℝ) :
    Fact (LinearMap.IsStarProductCoeffs (ncPlaneStarCoeffs r)) :=
  ⟨isStarProductCoeffs_ncStarCoeffs smoothPartialX smoothPartialY
    smoothPartialX_comm_smoothPartialY r⟩

/-- `ncPlaneStarCoeffs r` defines a bidifferential star product on `SmoothPlane`. -/
theorem isBidifferentialStarProduct_ncPlaneStarCoeffs (r : ℝ) :
    LinearMap.IsBidifferentialStarProduct (ncPlaneStarCoeffs r) :=
  isBidifferentialStarProduct_ncStarCoeffs smoothPartialX smoothPartialY
    smoothPartialX_comm_smoothPartialY r

/-- Leibniz compatibility of `smoothPartialX` with `ncPlaneStarCoeffs r`. -/
theorem ncPlaneStarCoeffs_deriv_left (r : ℝ) (m : ℕ) (a b : SmoothPlane) :
    smoothPartialX (ncPlaneStarCoeffs r m a b) =
      ncPlaneStarCoeffs r m (smoothPartialX a) b + ncPlaneStarCoeffs r m a (smoothPartialX b) :=
  FormalStarSeries.expBidiffCoeffs_deriv_left smoothPartialX smoothPartialY
    smoothPartialX_comm_smoothPartialY (ncStarWeightLeft r) (ncStarWeightRight r) m a b

/-- Leibniz compatibility of `smoothPartialY` with `ncPlaneStarCoeffs r`. -/
theorem ncPlaneStarCoeffs_deriv_right (r : ℝ) (m : ℕ) (a b : SmoothPlane) :
    smoothPartialY (ncPlaneStarCoeffs r m a b) =
      ncPlaneStarCoeffs r m (smoothPartialY a) b + ncPlaneStarCoeffs r m a (smoothPartialY b) :=
  FormalStarSeries.expBidiffCoeffs_deriv_right smoothPartialX smoothPartialY
    smoothPartialX_comm_smoothPartialY (ncStarWeightLeft r) (ncStarWeightRight r) m a b

private theorem constLinear_mul_constLinear_coeff {P : Type*} [CommRing P] [Algebra ℂ P]
    (c : ℕ → P →ₗ[ℂ] P →ₗ[ℂ] P) (n : ℕ) (a b : P) :
    (FormalStarSeries.constLinear c a * FormalStarSeries.constLinear c b).coeff n = c n a b := by
  rw [FormalStarSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
  · rw [Finset.sum_eq_single (0, 0)]
    · simp
    · rintro ⟨_ | u, _ | v⟩ huv hne <;> simp_all
    · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr rfl)).elim
  · rintro ⟨k, l⟩ hkl hne
    rw [Finset.mem_antidiagonal] at hkl
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rcases ab with ⟨_ | a', _ | b'⟩
    · simp only at hab; exact False.elim (hne (Prod.ext (by omega) hab.symm))
    · simp
    · simp
    · simp
  · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (add_zero n))).elim

private theorem iterate_deriv_zero_of_deriv2_zero {P : Type*} [CommRing P] [Algebra ℂ P]
    (D₁ D₂ : Derivation ℂ P P)
    {u : P} (h11 : D₁ (D₁ u) = 0) (h12 : D₁ (D₂ u) = 0) (h22 : D₂ (D₂ u) = 0) :
    ∀ i j : ℕ, 2 ≤ i + j → D₁^[i] (D₂^[j] u) = 0 := by
  have hkill : ∀ (D : Derivation ℂ P P) (k : ℕ), D^[k] 0 = 0 := fun D k ↦ by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, D.map_zero]
  intro i j hij
  rcases j with _ | _ | j
  · rcases i with _ | _ | i
    · omega
    · omega
    · rw [Function.iterate_zero_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
        h11, hkill D₁ i]
  · rcases i with _ | i
    · omega
    · rw [Function.iterate_one, Function.iterate_succ_apply, h12, hkill D₁ i]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h22, hkill D₂ j, hkill D₁ i]

/-- Canonical star commutator `(3.5)–(3.6)` on any commutative `ℂ`-algebra `P` with commuting
derivations `Dx, Dy` and conjugate elements `Dx x = 1`, `Dy x = 0`, `Dx y = 0`, `Dy y = 1`. -/
theorem starComm_constLinear_eq_of_canon {P : Type*} [CommRing P] [Algebra ℂ P]
    (Dx Dy : Derivation ℂ P P) [hc : Fact (∀ a : P, Dx (Dy a) = Dy (Dx a))]
    {x y : P} (hx1 : Dx x = 1) (hx0 : Dy x = 0) (hy0 : Dx y = 0) (hy1 : Dy y = 1) (r : ℝ) :
    FormalStarSeries.constLinear (ncStarCoeffs Dx Dy r) x *
        FormalStarSeries.constLinear (ncStarCoeffs Dx Dy r) y -
      FormalStarSeries.constLinear (ncStarCoeffs Dx Dy r) y *
        FormalStarSeries.constLinear (ncStarCoeffs Dx Dy r) x =
      (Complex.I • (1 : FormalStarSeries (ncStarCoeffs Dx Dy r))) *
        FormalStarSeries.formalParam (ncStarCoeffs Dx Dy r) := by
  refine FormalStarSeries.ext_coeff fun n ↦ ?_
  have hrhs :
      ((Complex.I • (1 : FormalStarSeries (ncStarCoeffs Dx Dy r))) *
        FormalStarSeries.formalParam (ncStarCoeffs Dx Dy r)).coeff n =
        if n = 1 then Complex.I • (1 : P) else 0 := by
    rw [smul_mul_assoc, one_mul, FormalStarSeries.coeff_smul, FormalStarSeries.coeff_formalParam]
    split_ifs <;> simp
  rw [FormalStarSeries.coeff_sub, constLinear_mul_constLinear_coeff,
    constLinear_mul_constLinear_coeff, hrhs]
  rcases n with _ | _ | n
  · simp [ncStarCoeffs_def, mul_comm x y]
  · simp only [↓reduceIte]
    rw [← FormalStarSeries.starPoissonBracket_apply, ncStarCoeffs_def,
      FormalStarSeries.starPoissonBracket_expBidiffCoeffs,
      ncStarWeightLeft_sub_ncStarWeightRight, hx1, hy1, hx0, hy0, mul_one, mul_zero, sub_zero]
  · simp only [show n + 2 ≠ 1 by omega, ↓reduceIte]
    have hx_van := iterate_deriv_zero_of_deriv2_zero Dx Dy
      (by rw [hx1, Dx.map_one_eq_zero]) (by rw [hx0, Dx.map_zero]) (by rw [hx0, Dy.map_zero])
    have hy_van := iterate_deriv_zero_of_deriv2_zero Dx Dy
      (by rw [hy0, Dx.map_zero]) (by rw [hy1, Dx.map_one_eq_zero]) (by rw [hy1, Dy.map_one_eq_zero])
    have hzero : ∀ a b : P,
        (∀ i j, 2 ≤ i + j → Dx^[i] (Dy^[j] a) = 0 ∨ Dy^[i] (Dx^[j] b) = 0) →
        ncStarCoeffs Dx Dy r (n + 2) a b = 0 := fun a b hab ↦ by
      rw [ncStarCoeffs_def, LinearMap.expBidiffCoeffs_apply_apply]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rcases hab ij.1 ij.2 (by omega) with hL | hR
      · simp [hL]
      · simp [hR]
    rw [hzero x y (fun i j hij ↦ Or.inl (hx_van i j hij)),
      hzero y x (fun i j hij ↦ Or.inl (hy_van i j hij)), sub_self]

/-- Canonical star commutator `(3.5)–(3.6)` on `SmoothPlane`:
`[x, y]_{*^r} = i \vartheta \mathbb{I}`. -/
theorem starComm_coordX_coordY (r : ℝ) :
    FormalStarSeries.constLinear (ncPlaneStarCoeffs r) coordX *
        FormalStarSeries.constLinear (ncPlaneStarCoeffs r) coordY -
      FormalStarSeries.constLinear (ncPlaneStarCoeffs r) coordY *
        FormalStarSeries.constLinear (ncPlaneStarCoeffs r) coordX =
      (Complex.I • (1 : FormalStarSeries (ncPlaneStarCoeffs r))) *
        FormalStarSeries.formalParam (ncPlaneStarCoeffs r) := by
  have hc : Fact (∀ a : SmoothPlane, smoothPartialX (smoothPartialY a) =
      smoothPartialY (smoothPartialX a)) := ⟨smoothPartialX_comm_smoothPartialY⟩
  exact starComm_constLinear_eq_of_canon smoothPartialX smoothPartialY
    smoothPartialX_coordX smoothPartialY_coordX smoothPartialX_coordY smoothPartialY_coordY r

private theorem ncStarWeightLeft_add_gamma (r r' : ℝ) :
    ncStarWeightLeft r + Complex.I * ((r - r' : ℝ) : ℂ) = ncStarWeightLeft r' := by
  rw [ncStarWeightLeft_def, ncStarWeightLeft_def]; push_cast; ring

private theorem ncStarWeightRight_add_gamma (r r' : ℝ) :
    ncStarWeightRight r + Complex.I * ((r - r' : ℝ) : ℂ) = ncStarWeightRight r' := by
  rw [ncStarWeightRight_def, ncStarWeightRight_def]; push_cast; ring

/-- Bayen–Flato `c`-equivalence `T : (P[[\vartheta]], *^r) ≃ₐ[ℂ] (P[[\vartheta]], *^{r'})`
induced by `exp(i(r - r') \vartheta ∂_x ∂_y)` (`(3.8)–(3.10)`). -/
noncomputable def ncStarCEquiv {P : Type*} [CommRing P] [Algebra ℂ P]
    (Dx Dy : Derivation ℂ P P) (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (r r' : ℝ)
    [hr : Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r))]
    [hr' : Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r'))] :
    FormalStarSeries (ncStarCoeffs Dx Dy r) ≃ₐ[ℂ] FormalStarSeries (ncStarCoeffs Dx Dy r') where
  toFun := FormalStarSeries.expBidiffTransition Dx Dy (ncStarWeightLeft r)
    (ncStarWeightRight r) (ncStarWeightLeft r') (ncStarWeightRight r')
    (Complex.I * ((r - r' : ℝ) : ℂ))
  invFun := FormalStarSeries.expBidiffTransition Dx Dy (ncStarWeightLeft r')
    (ncStarWeightRight r') (ncStarWeightLeft r) (ncStarWeightRight r)
    (Complex.I * ((r' - r : ℝ) : ℂ))
  left_inv f := by
    have h0 : Complex.I * ((r - r' : ℝ) : ℂ) + Complex.I * ((r' - r : ℝ) : ℂ) = 0 := by
      push_cast; ring
    exact (FormalStarSeries.expBidiffTransition_comp Dx Dy hcomm _ _ _ _ _ _ _ _ f).trans
      (FormalStarSeries.expBidiffTransition_zero Dx Dy _ _ _ h0 f)
  right_inv f := by
    have h0 : Complex.I * ((r' - r : ℝ) : ℂ) + Complex.I * ((r - r' : ℝ) : ℂ) = 0 := by
      push_cast; ring
    exact (FormalStarSeries.expBidiffTransition_comp Dx Dy hcomm _ _ _ _ _ _ _ _ f).trans
      (FormalStarSeries.expBidiffTransition_zero Dx Dy _ _ _ h0 f)
  map_mul' f g := by
    have hmul : ∀ (α' β' : ℂ)
        (hL : ncStarWeightLeft r + Complex.I * ((r - r' : ℝ) : ℂ) = α')
        (hR : ncStarWeightRight r + Complex.I * ((r - r' : ℝ) : ℂ) = β')
        [Fact (LinearMap.IsStarProductCoeffs (LinearMap.expBidiffCoeffs Dx Dy α' β'))],
        FormalStarSeries.expBidiffTransition Dx Dy (ncStarWeightLeft r)
            (ncStarWeightRight r) α' β' (Complex.I * ((r - r' : ℝ) : ℂ)) (f * g) =
          FormalStarSeries.expBidiffTransition Dx Dy (ncStarWeightLeft r)
              (ncStarWeightRight r) α' β' (Complex.I * ((r - r' : ℝ) : ℂ)) f *
            FormalStarSeries.expBidiffTransition Dx Dy (ncStarWeightLeft r)
              (ncStarWeightRight r) α' β' (Complex.I * ((r - r' : ℝ) : ℂ)) g := by
      intro α' β' hL hR hαβ'; subst hL hR
      exact (@FormalStarSeries.expBidiffCEquiv ℂ P _ _ _ _ Dx Dy hcomm (ncStarWeightLeft r)
        (ncStarWeightRight r) (Complex.I * ((r - r' : ℝ) : ℂ)) hr hαβ').map_mul f g
    exact @hmul (ncStarWeightLeft r') (ncStarWeightRight r')
      (ncStarWeightLeft_add_gamma r r') (ncStarWeightRight_add_gamma r r') hr'
  map_add' :=
    (FormalStarSeries.expBidiffTransition Dx Dy (ncStarWeightLeft r) (ncStarWeightRight r)
      (ncStarWeightLeft r') (ncStarWeightRight r') (Complex.I * ((r - r' : ℝ) : ℂ))).map_add
  commutes' z :=
    @FormalStarSeries.expBidiffTransition_algebraMap ℂ P _ _ _ _ Dx Dy (ncStarWeightLeft r)
      (ncStarWeightRight r) (ncStarWeightLeft r') (ncStarWeightRight r')
      (Complex.I * ((r - r' : ℝ) : ℂ)) hr hr' z

@[simp] theorem ncStarCEquiv_apply {P : Type*} [CommRing P] [Algebra ℂ P]
    (Dx Dy : Derivation ℂ P P) (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (r r' : ℝ)
    [Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r))]
    [Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r'))]
    (F : FormalStarSeries (ncStarCoeffs Dx Dy r)) :
    ncStarCEquiv Dx Dy hcomm r r' F =
      FormalStarSeries.expBidiffTransition Dx Dy (ncStarWeightLeft r)
        (ncStarWeightRight r) (ncStarWeightLeft r') (ncStarWeightRight r')
        (Complex.I * ((r - r' : ℝ) : ℂ)) F := rfl

@[simp] theorem ncStarCEquiv_symm_apply {P : Type*} [CommRing P] [Algebra ℂ P]
    (Dx Dy : Derivation ℂ P P) (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (r r' : ℝ)
    [Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r))]
    [Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r'))]
    (G : FormalStarSeries (ncStarCoeffs Dx Dy r')) :
    (ncStarCEquiv Dx Dy hcomm r r').symm G =
      FormalStarSeries.expBidiffTransition Dx Dy (ncStarWeightLeft r')
        (ncStarWeightRight r') (ncStarWeightLeft r) (ncStarWeightRight r)
        (Complex.I * ((r' - r : ℝ) : ℂ)) G := rfl

/-- `ncStarCEquiv` maps `formalParam` for `*ʳ` to `formalParam` for `*^{r'}`. -/
theorem ncStarCEquiv_formalParam {P : Type*} [CommRing P] [Algebra ℂ P]
    (Dx Dy : Derivation ℂ P P) (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (r r' : ℝ)
    [Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r))]
    [Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r'))] :
    ncStarCEquiv Dx Dy hcomm r r' (FormalStarSeries.formalParam (ncStarCoeffs Dx Dy r)) =
      FormalStarSeries.formalParam (ncStarCoeffs Dx Dy r') :=
  FormalStarSeries.expBidiffTransition_formalParam Dx Dy _ _ _ _ _

/-- Bayen–Flato multiplicativity `(3.8)`: `T(F *^r G) = T(F) *^{r'} T(G)`. -/
theorem ncStarCEquiv_map_mul {P : Type*} [CommRing P] [Algebra ℂ P]
    (Dx Dy : Derivation ℂ P P) (hcomm : ∀ a : P, Dx (Dy a) = Dy (Dx a)) (r r' : ℝ)
    [Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r))]
    [Fact (LinearMap.IsStarProductCoeffs (ncStarCoeffs Dx Dy r'))]
    (F G : FormalStarSeries (ncStarCoeffs Dx Dy r)) :
    ncStarCEquiv Dx Dy hcomm r r' (F * G) =
      ncStarCEquiv Dx Dy hcomm r r' F * ncStarCEquiv Dx Dy hcomm r r' G :=
  (ncStarCEquiv Dx Dy hcomm r r').map_mul F G

/-- Bayen–Flato `c`-equivalence specialized to `SmoothPlane`. -/
noncomputable def ncPlaneStarCEquiv (r r' : ℝ) :
    FormalStarSeries (ncPlaneStarCoeffs r) ≃ₐ[ℂ] FormalStarSeries (ncPlaneStarCoeffs r') :=
  @ncStarCEquiv SmoothPlane _ _ smoothPartialX smoothPartialY smoothPartialX_comm_smoothPartialY
    r r' (instFactIsStarProductCoeffsNcPlane r) (instFactIsStarProductCoeffsNcPlane r')

@[simp] theorem ncPlaneStarCEquiv_apply (r r' : ℝ) (F : FormalStarSeries (ncPlaneStarCoeffs r)) :
    ncPlaneStarCEquiv r r' F =
      FormalStarSeries.expBidiffTransition smoothPartialX smoothPartialY (ncStarWeightLeft r)
        (ncStarWeightRight r) (ncStarWeightLeft r') (ncStarWeightRight r')
        (Complex.I * ((r - r' : ℝ) : ℂ)) F := rfl

@[simp] theorem ncPlaneStarCEquiv_symm_apply (r r' : ℝ)
    (G : FormalStarSeries (ncPlaneStarCoeffs r')) :
    (ncPlaneStarCEquiv r r').symm G =
      FormalStarSeries.expBidiffTransition smoothPartialX smoothPartialY (ncStarWeightLeft r')
        (ncStarWeightRight r') (ncStarWeightLeft r) (ncStarWeightRight r)
        (Complex.I * ((r' - r : ℝ) : ℂ)) G := rfl

end StarProduct

end Papers.arxiv_2211_07192
