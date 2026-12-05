module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Fang, Anton Mosunov, "A Lower Bound
   for the Area of the Fundamental Region of a Binary Form", arXiv:2212.08752,
   https://arxiv.org/abs/2212.08752. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Algebra.Polynomial.Homogenize
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Definitions and Polar Area Infrastructure for Complex Binary Forms

Foundational objects, invariants, and polar integral formulas for complex binary forms studied by
Fang and Mosunov (`arXiv:2212.08752`), formalized under standard Lean axioms. Complex binary
forms of degree `n` are homogeneous polynomials `F : MvPolynomial (Fin 2) ℂ` (`F.IsHomogeneous n`).

## Main declarations

* `evalComplex`, `evalReal`, `linearForm`, `exists_linearForm_prod`, `formHeight`,
  `formHeight_eq_prod_sqrt`: evaluation, linear forms `δ X₀ - γ X₁`, factorization, and height.
* `realToComplexProj`, `realProjRootMult`, `realProjRootCount`, `exists_trig_decomposition`:
  projective roots on `ℝℙ¹` counting multiplicity and unit-norm trigonometric decomposition.
* `fundamentalRegion`, `fundamentalAreaENNReal`, `fundamentalArea`,
  `fundamentalAreaENNReal_eq_lintegral_polar`, `fundamentalArea_eq_polar_integral`: fundamental
  region `𝒟_F`, Lebesgue area `A_F` in `ℝ≥0∞` and `ℝ`, polar formulas on `(0, 2π)` and `(0, π)`,
  and complex scaling laws.
* `substRealMatrix`, `IsGL2REquiv`, `binaryFormDiscr`, `binaryFormDiscr_prod_linearForm`:
  `GL₂(ℝ)` action, Jacobian transformation of `A_F`, and the classical discriminant `D_F`.

## Source correspondence

* Section 1 (`F`, `h_F`, `𝒟_F`, polar formula, scaling, `GL₂(ℝ)`, `D_F`) and Section 3 (`ℝℙ¹`
  root decomposition and `[0, π]` polar reduction). Both `fundamentalAreaENNReal` (`ℝ≥0∞`) and
  `fundamentalArea` (`ℝ`) are provided so divergent areas (`n ∈ {1, 2}`, `r > 0`) are represented
  without truncation.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal LinearAlgebra.Projectivization Polynomial Real

namespace Papers.arxiv_2212_08752

/-! ### Evaluation, linear binary forms, factorization, and height -/

/-- Evaluates a bivariate complex polynomial `F` at `(x, y) ∈ ℂ × ℂ`. -/
noncomputable def evalComplex (F : MvPolynomial (Fin 2) ℂ) (x y : ℂ) : ℂ :=
  MvPolynomial.eval ![x, y] F
/-- Unfolds `evalComplex` to `MvPolynomial.eval`. -/
theorem evalComplex_def (F : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    evalComplex F x y = MvPolynomial.eval ![x, y] F := by rfl

/-- Evaluates a bivariate complex polynomial `F` at `p ∈ ℝ × ℝ`. -/
noncomputable def evalReal (F : MvPolynomial (Fin 2) ℂ) (p : ℝ × ℝ) : ℂ :=
  MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] F
/-- Unfolds `evalReal` to `MvPolynomial.eval`. -/
theorem evalReal_def (F : MvPolynomial (Fin 2) ℂ) (p : ℝ × ℝ) :
    evalReal F p = MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] F := by rfl

@[simp, grind =] theorem evalReal_mk (F : MvPolynomial (Fin 2) ℂ) (x y : ℝ) :
    evalReal F (x, y) = evalComplex F x y := by rfl
@[simp, grind =] theorem evalReal_C (c : ℂ) (p : ℝ × ℝ) : evalReal (MvPolynomial.C c) p = c := by
  simp [evalReal_def]
@[simp, grind =] theorem evalComplex_smul (c : ℂ) (F : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    evalComplex (c • F) x y = c * evalComplex F x y := by
  simp [evalComplex_def, MvPolynomial.smul_eq_C_mul]
@[simp, grind =] theorem evalReal_smul (c : ℂ) (F : MvPolynomial (Fin 2) ℂ) (p : ℝ × ℝ) :
    evalReal (c • F) p = c * evalReal F p := by simp [evalReal_def, MvPolynomial.smul_eq_C_mul]
@[simp, grind =] theorem evalComplex_mul (F G : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    evalComplex (F * G) x y = evalComplex F x y * evalComplex G x y := by simp [evalComplex_def]
@[simp, grind =] theorem evalReal_mul (F G : MvPolynomial (Fin 2) ℂ) (p : ℝ × ℝ) :
    evalReal (F * G) p = evalReal F p * evalReal G p := by simp [evalReal_def]
@[simp, grind =] theorem evalReal_pow (F : MvPolynomial (Fin 2) ℂ) (m : ℕ) (p : ℝ × ℝ) :
    evalReal (F ^ m) p = evalReal F p ^ m := by simp [evalReal_def]
/-- Real evaluation commutes with finite products. -/
theorem evalReal_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ) (p : ℝ × ℝ) :
    evalReal (∏ i ∈ s, f i) p = ∏ i ∈ s, evalReal (f i) p := by simp [evalReal_def, map_prod]

/-- Scaling `p ∈ ℝ × ℝ` by `t ∈ ℝ` scales a degree-`n` homogeneous binary form by `(t : ℂ) ^ n`. -/
theorem evalReal_smul_point {n : ℕ} {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n)
    (t : ℝ) (p : ℝ × ℝ) : evalReal F (t • p) = (t : ℂ) ^ n * evalReal F p := by
  have hvec : ![((t • p).1 : ℂ), ((t • p).2 : ℂ)] = (t : ℂ) • ![(p.1 : ℂ), (p.2 : ℂ)] := by
    ext i; fin_cases i <;> simp
  rw [evalReal_def, hvec, hF.eval_smul, ← evalReal_def]
/-- Negating `p ∈ ℝ × ℝ` multiplies a degree-`n` homogeneous form by `(-1) ^ n`. -/
theorem evalReal_neg_point {n : ℕ} {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n)
    (p : ℝ × ℝ) : evalReal F (-p) = (-1 : ℂ) ^ n * evalReal F p := by
  simpa using evalReal_smul_point hF (-1) p
/-- A homogeneous binary form of positive degree vanishes at `(0, 0)`. -/
theorem evalReal_zero_point {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) : evalReal F 0 = 0 := by
  simpa [zero_pow (by omega : n ≠ 0)] using evalReal_smul_point hF 0 0
/-- Evaluation of any complex binary polynomial on `ℝ × ℝ` is continuous. -/
@[fun_prop] theorem continuous_evalReal (F : MvPolynomial (Fin 2) ℂ) : Continuous (evalReal F) :=
  (MvPolynomial.continuous_eval F).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

/-- The linear binary form `δ X₀ - γ X₁` in `ℂ[X₀, X₁]`. -/
noncomputable def linearForm (γ δ : ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C δ * MvPolynomial.X 0 - MvPolynomial.C γ * MvPolynomial.X 1
/-- Unfolds `linearForm` to `C δ * X 0 - C γ * X 1`. -/
theorem linearForm_def (γ δ : ℂ) :
    linearForm γ δ = MvPolynomial.C δ * MvPolynomial.X 0 - MvPolynomial.C γ * MvPolynomial.X 1 := by
  rfl
/-- Every `linearForm γ δ` is homogeneous of degree `1`. -/
theorem isHomogeneous_linearForm (γ δ : ℂ) : (linearForm γ δ).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_C_mul_X δ 0).sub (MvPolynomial.isHomogeneous_C_mul_X γ 1)
@[simp, grind =] theorem evalComplex_linearForm (γ δ x y : ℂ) :
    evalComplex (linearForm γ δ) x y = δ * x - γ * y := by simp [evalComplex_def, linearForm_def]
@[simp, grind =] theorem evalReal_linearForm (γ δ : ℂ) (p : ℝ × ℝ) :
    evalReal (linearForm γ δ) p = δ * (p.1 : ℂ) - γ * (p.2 : ℂ) := by
  simp [evalReal_def, linearForm_def]
@[simp] theorem smul_linearForm (c γ δ : ℂ) : c • linearForm γ δ = linearForm (c * γ) (c * δ) := by
  simp [linearForm_def, MvPolynomial.smul_eq_C_mul, mul_sub, ← mul_assoc]
private theorem C_mul_linearForm (c γ δ : ℂ) :
    MvPolynomial.C c * linearForm γ δ = linearForm (c * γ) (c * δ) := by
  rw [← MvPolynomial.smul_eq_C_mul, smul_linearForm]
@[simp, grind =] theorem linearForm_eq_zero_iff {γ δ : ℂ} :
    linearForm γ δ = 0 ↔ γ = 0 ∧ δ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [linearForm_def, h1, h2]⟩
  have hδ : evalComplex (linearForm γ δ) 1 0 = 0 := by simp [h, evalComplex_def]
  have hγ : evalComplex (linearForm γ δ) 0 (-1) = 0 := by simp [h, evalComplex_def]
  exact ⟨by simpa using hγ, by simpa using hδ⟩
/-- A product of `linearForm`s indexed by `Fin n` is homogeneous of degree `n`. -/
theorem isHomogeneous_prod_linearForm {n : ℕ} (γ δ : Fin n → ℂ) :
    (∏ k : Fin n, linearForm (γ k) (δ k)).IsHomogeneous n := by
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun k ↦ linearForm (γ k) (δ k)) 1
    fun k _ ↦ isHomogeneous_linearForm (γ k) (δ k)

/-- Every homogeneous complex binary form `F` of degree `n ≥ 1` factors into `n` linear forms. -/
theorem exists_linearForm_prod {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) : ∃ γ δ : Fin n → ℂ, F = ∏ k : Fin n, linearForm (γ k) (δ k) := by
  classical
  rcases eq_or_ne F 0 with rfl | hF0
  · exact ⟨0, 0, (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp)).symm⟩
  set f : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, 1] F
  have hdeg : f.natDegree ≤ n := hF.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp
  have hroots : Multiset.card f.roots = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := f.homogenize_eq_C_mul_X_pow_mul_prod hdeg hroots
  rw [Polynomial.homogenize_eq_of_isHomogeneous hF rfl] at hfac
  let L : List (ℂ × ℂ) := f.roots.toList.map (fun a ↦ (a, (1 : ℂ))) ++
    List.replicate (n - f.natDegree) ((-1 : ℂ), (0 : ℂ))
  have hlen : L.length = n := by simp [L, Multiset.length_toList, hroots, Nat.add_sub_cancel' hdeg]
  have hLprod : (L.map fun p ↦ linearForm p.1 p.2).prod = MvPolynomial.X 1 ^ (n - f.natDegree) *
      (f.roots.map fun a ↦ MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1).prod := by
    rw [List.map_append, List.prod_append, List.map_map, List.map_replicate, List.prod_replicate,
      mul_comm]; congr 1; · simp [linearForm_def]
    have h1 : List.map ((fun p : ℂ × ℂ ↦ linearForm p.1 p.2) ∘ fun a ↦ (a, (1 : ℂ)))
        f.roots.toList = List.map (fun a ↦ linearForm a 1) f.roots.toList := rfl
    rw [h1, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by simp [linearForm_def])
  let i₀ : Fin n := ⟨0, hn⟩; let base : Fin n → ℂ × ℂ := fun k ↦ L[k.val]'(by omega)
  let γ : Fin n → ℂ := fun k ↦ if k = i₀ then f.leadingCoeff * (base k).1 else (base k).1
  let δ : Fin n → ℂ := fun k ↦ if k = i₀ then f.leadingCoeff * (base k).2 else (base k).2
  let Lm := L.map fun p ↦ linearForm p.1 p.2
  have hLm : Lm.length = n := by simp [Lm, hlen]
  have hfinProd : ∏ k : Fin n, linearForm (base k).1 (base k).2 = Lm.prod := by
    conv_rhs => rw [← List.ofFn_getElem (xs := Lm)]
    rw [List.prod_ofFn]; exact Fintype.prod_equiv (finCongr hLm.symm) _ _ fun k ↦ by simp [Lm, base]
  have her : ∏ k ∈ Finset.univ.erase i₀, linearForm (γ k) (δ k) =
      ∏ k ∈ Finset.univ.erase i₀, linearForm (base k).1 (base k).2 :=
    Finset.prod_congr rfl fun k hk ↦ by simp [γ, δ, Finset.ne_of_mem_erase hk]
  have hscale : ∏ k : Fin n, linearForm (γ k) (δ k) =
      MvPolynomial.C f.leadingCoeff * ∏ k : Fin n, linearForm (base k).1 (base k).2 := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀),
      ← Finset.prod_erase_mul _ (fun k ↦ linearForm (base k).1 (base k).2) (Finset.mem_univ i₀),
      her]; simp only [γ, δ, ↓reduceIte, ← C_mul_linearForm]; ring
  exact ⟨γ, δ, by rw [hscale, hfinProd, hLprod, ← mul_assoc, hfac]⟩

/-- Intrinsic height `h_F` of `F`, defined via `f(X) = F(X, 1)`. -/
noncomputable def formHeight (F : MvPolynomial (Fin 2) ℂ) : ℝ :=
  let f : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, 1] F
  ‖f.leadingCoeff‖ * (f.roots.map fun α : ℂ ↦ Real.sqrt (‖α‖ ^ 2 + 1)).prod
/-- Unfolds `formHeight` in terms of `F(X, 1)`. -/
theorem formHeight_def (F : MvPolynomial (Fin 2) ℂ) :
    formHeight F = ‖(MvPolynomial.aeval ![Polynomial.X, 1] F : ℂ[X]).leadingCoeff‖ *
      (((MvPolynomial.aeval ![Polynomial.X, 1] F : ℂ[X]).roots.map
        fun α : ℂ ↦ Real.sqrt (‖α‖ ^ 2 + 1)).prod) := by rfl
@[simp, grind =] theorem formHeight_zero : formHeight 0 = 0 := by simp [formHeight_def]
@[simp, grind =] theorem formHeight_C (c : ℂ) : formHeight (MvPolynomial.C c) = ‖c‖ := by
  simp [formHeight_def]
/-- `formHeight F` is nonnegative. -/
theorem formHeight_nonneg (F : MvPolynomial (Fin 2) ℂ) : 0 ≤ formHeight F := by
  rw [formHeight_def]; refine mul_nonneg (norm_nonneg _) (Multiset.prod_nonneg fun x hx ↦ ?_)
  obtain ⟨α, -, rfl⟩ := Multiset.mem_map.mp hx; exact Real.sqrt_nonneg _
@[simp, grind =] theorem formHeight_mul (F G : MvPolynomial (Fin 2) ℂ) :
    formHeight (F * G) = formHeight F * formHeight G := by
  simp only [formHeight_def, map_mul]
  set f : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, 1] F
  set g : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, 1] G
  rcases eq_or_ne f 0 with hf | hf; · simp [hf]
  rcases eq_or_ne g 0 with hg | hg; · simp [hg]
  rw [Polynomial.leadingCoeff_mul, norm_mul, Polynomial.roots_mul (mul_ne_zero hf hg),
    Multiset.map_add, Multiset.prod_add]; ring
@[simp, grind =] theorem formHeight_smul (c : ℂ) (F : MvPolynomial (Fin 2) ℂ) :
    formHeight (c • F) = ‖c‖ * formHeight F := by
  rw [MvPolynomial.smul_eq_C_mul, formHeight_mul, formHeight_C]
@[simp, grind =] theorem formHeight_pow (F : MvPolynomial (Fin 2) ℂ) (m : ℕ) :
    formHeight (F ^ m) = formHeight F ^ m := by
  induction m with | zero => simp [formHeight_def] | succ m ih => simp [pow_succ, ih]
/-- `formHeight` commutes with finite products. -/
theorem formHeight_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ) :
    formHeight (∏ i ∈ s, f i) = ∏ i ∈ s, formHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formHeight_def]
  | insert a s ha ih => rw [Finset.prod_insert ha, formHeight_mul, ih, Finset.prod_insert ha]
@[simp, grind =] theorem formHeight_linearForm (γ δ : ℂ) :
    formHeight (linearForm γ δ) = Real.sqrt (‖γ‖ ^ 2 + ‖δ‖ ^ 2) := by
  rw [formHeight_def, show (MvPolynomial.aeval ![Polynomial.X, 1] (linearForm γ δ) : ℂ[X]) =
    Polynomial.C δ * Polynomial.X - Polynomial.C γ by simp [linearForm_def]]
  rcases eq_or_ne δ 0 with rfl | hδ
  · rw [show (Polynomial.C 0 * Polynomial.X - Polynomial.C γ : ℂ[X]) = Polynomial.C (-γ) by simp]
    simp [Real.sqrt_sq (norm_nonneg γ)]
  · rw [show (Polynomial.C δ * Polynomial.X - Polynomial.C γ : ℂ[X]) =
        Polynomial.C δ * (Polynomial.X - Polynomial.C (γ / δ)) by
        rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ hδ],
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (Polynomial.monic_X_sub_C (γ / δ)).leadingCoeff, mul_one, Polynomial.roots_C_mul _ hδ,
      Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.prod_singleton, norm_div]
    rw [show ‖γ‖ ^ 2 + ‖δ‖ ^ 2 = ‖δ‖ ^ 2 * ((‖γ‖ / ‖δ‖) ^ 2 + 1) by
      field_simp [norm_ne_zero_iff.mpr hδ], Real.sqrt_mul (sq_nonneg ‖δ‖),
      Real.sqrt_sq (norm_nonneg δ)]
/-- On any linear factorization, `formHeight` equals `∏ k, √(‖γ k‖ ^ 2 + ‖δ k‖ ^ 2)`. -/
theorem formHeight_eq_prod_sqrt {n : ℕ} (γ δ : Fin n → ℂ) :
    formHeight (∏ k : Fin n, linearForm (γ k) (δ k)) =
      ∏ k : Fin n, Real.sqrt (‖γ k‖ ^ 2 + ‖δ k‖ ^ 2) := by simp [formHeight_prod]
/-- For homogeneous `F` of degree `n`, `formHeight F = 0` iff `F = 0`. -/
theorem formHeight_eq_zero_iff {n : ℕ} {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) :
    formHeight F = 0 ↔ F = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ formHeight_zero⟩
  rw [formHeight_def, mul_eq_zero] at h; rcases h with hlc | hprod
  · rw [← Polynomial.homogenize_eq_of_isHomogeneous hF rfl,
      Polynomial.leadingCoeff_eq_zero.mp (norm_eq_zero.mp hlc), Polynomial.homogenize_zero]
  · obtain ⟨α, -, hα⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
    linarith [Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg ‖α‖) zero_lt_one)]
/-- Every nonzero homogeneous complex binary form has strictly positive height. -/
theorem formHeight_pos {n : ℕ} {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n)
    (hF0 : F ≠ 0) : 0 < formHeight F :=
  (formHeight_nonneg F).lt_of_ne' ((formHeight_eq_zero_iff hF).not.mpr hF0)

/-! ### Projective roots on `ℝℙ¹` counting multiplicity -/

private noncomputable def realToComplexPair : ℝ × ℝ →ₛₗ[algebraMap ℝ ℂ] ℂ × ℂ where
  toFun p := ((p.1 : ℂ), (p.2 : ℂ))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
private theorem realToComplexPair_injective : Function.Injective realToComplexPair := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  simp only [realToComplexPair, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq,
    Complex.ofReal_inj] at h; exact Prod.ext h.1 h.2
/-- The natural embedding of `ℙ ℝ (ℝ × ℝ)` (`ℝℙ¹`) into `ℙ ℂ (ℂ × ℂ)` (`ℂℙ¹`). -/
noncomputable def realToComplexProj : ℙ ℝ (ℝ × ℝ) → ℙ ℂ (ℂ × ℂ) :=
  Projectivization.map realToComplexPair realToComplexPair_injective
@[simp] theorem realToComplexProj_mk (v : ℝ × ℝ) (hv : v ≠ 0) :
    realToComplexProj (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℂ ((v.1 : ℂ), (v.2 : ℂ))
        (fun h ↦ hv (Prod.ext (Complex.ofReal_eq_zero.mp (Prod.ext_iff.mp h).1)
          (Complex.ofReal_eq_zero.mp (Prod.ext_iff.mp h).2))) := by rfl
/-- The natural map `realToComplexProj : ℝℙ¹ → ℂℙ¹` is injective. -/
theorem realToComplexProj_injective : Function.Injective realToComplexProj := by
  intro p q hpq
  induction p using Projectivization.ind with | h u hu =>
  induction q using Projectivization.ind with | h v hv =>
  rw [realToComplexProj_mk, realToComplexProj_mk, Projectivization.mk_eq_mk_iff'] at hpq
  rw [Projectivization.mk_eq_mk_iff']; obtain ⟨c, hc⟩ := hpq
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hc
  have hv0 : v.1 ≠ 0 ∨ v.2 ≠ 0 := by by_contra! h; exact hv (Prod.ext h.1 h.2)
  have hcim : c.im = 0 := by
    rcases hv0 with hv1 | hv2
    · have h1 := congrArg Complex.im hc.1; simp at h1; exact h1.resolve_right hv1
    · have h2 := congrArg Complex.im hc.2; simp at h2; exact h2.resolve_right hv2
  have hcre : (c.re : ℂ) = c := Complex.ext rfl hcim.symm
  rw [← hcre] at hc; norm_cast at hc; exact ⟨c.re, Prod.ext hc.1 hc.2⟩

private theorem realToComplexProj_mk_eq_of_evalReal_eq_zero {γ δ : ℂ} (h : (γ, δ) ≠ 0)
    {v : ℝ × ℝ} (hv : v ≠ 0) (hv0 : evalReal (linearForm γ δ) v = 0) :
    realToComplexProj (Projectivization.mk ℝ v hv) = Projectivization.mk ℂ (γ, δ) h := by
  rw [evalReal_linearForm, sub_eq_zero] at hv0
  rw [realToComplexProj_mk, eq_comm, Projectivization.mk_eq_mk_iff']
  have hv_nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by by_contra! h0; exact hv (Prod.ext h0.1 h0.2)
  rcases hv_nz with hv1 | hv2
  · have hv1C : (v.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv1
    refine ⟨γ / (v.1 : ℂ), Prod.ext (div_mul_cancel₀ _ hv1C) ?_⟩
    change γ / (v.1 : ℂ) * (v.2 : ℂ) = δ
    rw [div_mul_eq_mul_div, ← hv0, mul_div_cancel_right₀ _ hv1C]
  · have hv2C : (v.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv2
    refine ⟨δ / (v.2 : ℂ), Prod.ext ?_ (div_mul_cancel₀ _ hv2C)⟩
    change δ / (v.2 : ℂ) * (v.1 : ℂ) = γ
    rw [div_mul_eq_mul_div, hv0, mul_div_cancel_right₀ _ hv2C]
/-- A nonzero complex pair `(γ, δ)` lies on `ℝℙ¹ ⊆ ℂℙ¹` iff `δ x - γ y` has a nonzero real root. -/
theorem mk_mem_range_realToComplexProj_iff {γ δ : ℂ} (h : (γ, δ) ≠ 0) :
    Projectivization.mk ℂ (γ, δ) h ∈ Set.range realToComplexProj ↔
      ∃ v : ℝ × ℝ, v ≠ 0 ∧ evalReal (linearForm γ δ) v = 0 := by
  refine ⟨?_, fun ⟨v, hv, hv0⟩ ↦
    ⟨Projectivization.mk ℝ v hv, realToComplexProj_mk_eq_of_evalReal_eq_zero h hv hv0⟩⟩
  rintro ⟨p, hp⟩; induction p using Projectivization.ind with | h v hv =>
  rw [realToComplexProj_mk, Projectivization.mk_eq_mk_iff'] at hp; obtain ⟨c, hc⟩ := hp
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hc
  exact ⟨v, hv, by rw [evalReal_linearForm, ← hc.1, ← hc.2]; ring⟩

private noncomputable def slicePoly (G : MvPolynomial (Fin 2) ℂ) (u v : ℝ) : ℂ[X] :=
  MvPolynomial.aeval ![Polynomial.C (u : ℂ) - Polynomial.C (v : ℂ) * Polynomial.X,
    Polynomial.C (v : ℂ) + Polynomial.C (u : ℂ) * Polynomial.X] G
private theorem slicePoly_smul_dir {n : ℕ} {G : MvPolynomial (Fin 2) ℂ} (hG : G.IsHomogeneous n)
    (t u v : ℝ) : slicePoly G (t * u) (t * v) = Polynomial.C ((t : ℂ) ^ n) * slicePoly G u v := by
  have hvec : ![Polynomial.C ((t * u : ℝ) : ℂ) - Polynomial.C ((t * v : ℝ) : ℂ) * Polynomial.X,
      Polynomial.C ((t * v : ℝ) : ℂ) + Polynomial.C ((t * u : ℝ) : ℂ) * Polynomial.X] =
      (t : ℂ) • ![Polynomial.C (u : ℂ) - Polynomial.C (v : ℂ) * Polynomial.X,
        Polynomial.C (v : ℂ) + Polynomial.C (u : ℂ) * Polynomial.X] := by
    funext i; fin_cases i <;> simp [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.C_mul]
      <;> ring
  rw [slicePoly, hvec, hG.aeval_smul, Algebra.smul_def, Polynomial.algebraMap_eq, ← slicePoly]
private theorem slicePoly_ne_zero {n : ℕ} {G : MvPolynomial (Fin 2) ℂ} (hG : G.IsHomogeneous n)
    (hG0 : G ≠ 0) {v : ℝ × ℝ} (hv : v ≠ 0) : slicePoly G v.1 v.2 ≠ 0 := by
  intro h0
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-(v.2 : ℂ), (v.1 : ℂ)], ![(v.1 : ℂ), (v.2 : ℂ)]]
  have hvec : ![Polynomial.C (v.1 : ℂ) - Polynomial.C (v.2 : ℂ) * Polynomial.X,
      Polynomial.C (v.2 : ℂ) + Polynomial.C (v.1 : ℂ) * Polynomial.X] =
      (N.map (algebraMap ℂ ℂ[X])) *ᵥ ![Polynomial.X, 1] := by
    funext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Polynomial.algebraMap_eq] <;> ring
  rw [slicePoly, hvec, ← MvPolynomial.aeval_linearSubst] at h0
  have hNG0 : MvPolynomial.linearSubst N G = 0 := by
    rw [← Polynomial.homogenize_eq_of_isHomogeneous (hG.linearSubst N) rfl, h0,
      Polynomial.homogenize_zero]
  have hsq : N * N = ((v.1 ^ 2 + v.2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hsm := hG.linearSubst_smul ((v.1 ^ 2 + v.2 ^ 2 : ℝ) : ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [← hsq, MvPolynomial.linearSubst_mul_apply, hNG0, map_zero, MvPolynomial.linearSubst_one,
    AlgHom.id_apply] at hsm
  have hrpos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    rcases ne_or_eq v.1 0 with h1 | h1; · positivity
    have h2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext h1 h2); positivity
  exact hG0 ((smul_eq_zero.mp hsm.symm).resolve_left
    (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hrpos.ne')))

/-- Multiplicity of `p ∈ ℙ ℝ (ℝ × ℝ)` (`ℝℙ¹`) as a projective root of `homogeneousComponent n F`. -/
noncomputable def realProjRootMult (n : ℕ) (F : MvPolynomial (Fin 2) ℂ) (p : ℙ ℝ (ℝ × ℝ)) : ℕ :=
  Projectivization.lift
    (fun w : {v : ℝ × ℝ // v ≠ 0} ↦
      (slicePoly (MvPolynomial.homogeneousComponent n F) w.1.1 w.1.2).rootMultiplicity 0)
    (by
      intro a b t hab; have ht : t ≠ 0 := by rintro rfl; exact a.2 (by simpa using hab)
      have ha1 : a.1.1 = t * b.1.1 := congrArg Prod.fst hab
      have ha2 : a.1.2 = t * b.1.2 := congrArg Prod.snd hab
      rw [ha1, ha2, slicePoly_smul_dir (MvPolynomial.homogeneousComponent_isHomogeneous n F),
        Polynomial.rootMultiplicity_C_mul (pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht))]) p
/-- Unfolds `realProjRootMult` on `Projectivization.mk` for a homogeneous binary form `F`. -/
theorem realProjRootMult_mk_of_isHomogeneous {n : ℕ} {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) {v : ℝ × ℝ} (hv : v ≠ 0) :
    realProjRootMult n F (Projectivization.mk ℝ v hv) =
      (MvPolynomial.aeval ![Polynomial.C (v.1 : ℂ) - Polynomial.C (v.2 : ℂ) * Polynomial.X,
        Polynomial.C (v.2 : ℂ) + Polynomial.C (v.1 : ℂ) * Polynomial.X] F :
        ℂ[X]).rootMultiplicity 0 := by
  simp [realProjRootMult, slicePoly, MvPolynomial.homogeneousComponent_eq_self hF]

/-- Total number of roots of a degree-`n` binary form `F` on `ℝℙ¹`, counting multiplicity. -/
noncomputable def realProjRootCount (n : ℕ) (F : MvPolynomial (Fin 2) ℂ) : ℕ :=
  ∑ᶠ p : ℙ ℝ (ℝ × ℝ), realProjRootMult n F p
/-- Unfolds `realProjRootCount` as the finsum of `realProjRootMult` over `ℙ ℝ (ℝ × ℝ)`. -/
theorem realProjRootCount_def (n : ℕ) (F : MvPolynomial (Fin 2) ℂ) :
    realProjRootCount n F = ∑ᶠ p : ℙ ℝ (ℝ × ℝ), realProjRootMult n F p := by rfl
@[simp, grind =] theorem realProjRootCount_zero (n : ℕ) : realProjRootCount n 0 = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
  induction p using Projectivization.ind with | h v hv =>
  simp [realProjRootMult_mk_of_isHomogeneous (MvPolynomial.isHomogeneous_zero _ _ n)]
@[simp, grind =] theorem realProjRootCount_zero_deg (F : MvPolynomial (Fin 2) ℂ) :
    realProjRootCount 0 F = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
  induction p using Projectivization.ind with | h v hv =>
  simp [realProjRootMult, slicePoly, MvPolynomial.homogeneousComponent_zero]
/-- Nonzero complex scalar multiples preserve `realProjRootCount`. -/
theorem realProjRootCount_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (F : MvPolynomial (Fin 2) ℂ) :
    realProjRootCount n (c • F) = realProjRootCount n F := by
  rw [realProjRootCount_def, realProjRootCount_def]; congr 1; ext p
  induction p using Projectivization.ind with | h v hv =>
  simp only [realProjRootMult, Projectivization.lift_mk, LinearMap.map_smul]
  have hsmul : slicePoly (c • MvPolynomial.homogeneousComponent n F) v.1 v.2 =
      Polynomial.C c * slicePoly (MvPolynomial.homogeneousComponent n F) v.1 v.2 := by
    simp [slicePoly, Algebra.smul_def, Polynomial.algebraMap_eq]
  rw [hsmul, Polynomial.rootMultiplicity_C_mul hc]

/-- Projective root multiplicity on `ℝℙ¹` is additive over products of nonzero homogeneous forms. -/
theorem realProjRootMult_mul {m k : ℕ} {F G : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous k) (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (p : ℙ ℝ (ℝ × ℝ)) :
    realProjRootMult (m + k) (F * G) p = realProjRootMult m F p + realProjRootMult k G p := by
  induction p using Projectivization.ind with | h v hv =>
  rw [realProjRootMult_mk_of_isHomogeneous (hF.mul hG),
    realProjRootMult_mk_of_isHomogeneous hF, realProjRootMult_mk_of_isHomogeneous hG]
  change (slicePoly (F * G) v.1 v.2).rootMultiplicity 0 =
    (slicePoly F v.1 v.2).rootMultiplicity 0 + (slicePoly G v.1 v.2).rootMultiplicity 0
  rw [show slicePoly (F * G) v.1 v.2 = slicePoly F v.1 v.2 * slicePoly G v.1 v.2 from map_mul _ F G,
    Polynomial.rootMultiplicity_mul
      (mul_ne_zero (slicePoly_ne_zero hF hF0 hv) (slicePoly_ne_zero hG hG0 hv))]

/-- Multiplicity of a nonzero `linearForm γ δ` at `[v] ∈ ℝℙ¹`. -/
theorem realProjRootMult_linearForm_mk {γ δ : ℂ} (hγδ : linearForm γ δ ≠ 0) {v : ℝ × ℝ}
    (hv : v ≠ 0) : realProjRootMult 1 (linearForm γ δ) (Projectivization.mk ℝ v hv) =
      if evalReal (linearForm γ δ) v = 0 then 1 else 0 := by
  rw [realProjRootMult_mk_of_isHomogeneous (isHomogeneous_linearForm γ δ)]
  have hpoly : (MvPolynomial.aeval ![Polynomial.C (v.1 : ℂ) - Polynomial.C (v.2 : ℂ) * Polynomial.X,
      Polynomial.C (v.2 : ℂ) + Polynomial.C (v.1 : ℂ) * Polynomial.X] (linearForm γ δ) : ℂ[X]) =
      Polynomial.C (evalReal (linearForm γ δ) v) -
        Polynomial.C (δ * (v.2 : ℂ) + γ * (v.1 : ℂ)) * Polynomial.X := by
    rw [evalReal_linearForm]
    simp only [linearForm_def, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq, Polynomial.C_add]; ring
  rw [hpoly]; split_ifs with hev
  · rw [hev, map_zero, zero_sub, ← neg_mul, ← map_neg]
    have hcoeff : -(δ * (v.2 : ℂ) + γ * (v.1 : ℂ)) ≠ 0 := fun hc0 ↦ by
      have hc := neg_eq_zero.mp hc0; rw [evalReal_linearForm] at hev
      have hrpos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
        rcases ne_or_eq v.1 0 with h1 | h1; · positivity
        have h2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext h1 h2); positivity
      have hrC : ((v.1 ^ 2 + v.2 ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
      have hδ0 : δ * ((v.1 ^ 2 + v.2 ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination (v.1 : ℂ) * hev + (v.2 : ℂ) * hc
      have hγ0 : γ * ((v.1 ^ 2 + v.2 ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast; linear_combination -(v.2 : ℂ) * hev + (v.1 : ℂ) * hc
      exact hγδ (linearForm_eq_zero_iff.mpr
        ⟨mul_eq_zero.mp hγ0 |>.resolve_right hrC, mul_eq_zero.mp hδ0 |>.resolve_right hrC⟩)
    rw [Polynomial.rootMultiplicity_C_mul hcoeff, ← sub_zero Polynomial.X, ← Polynomial.C_0,
      Polynomial.rootMultiplicity_X_sub_C_self]
  · exact Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hev)

private theorem mk_eq_mk_of_linearForm_evalReal_eq_zero {γ δ : ℂ} (hγδ : linearForm γ δ ≠ 0)
    {v₁ v₂ : ℝ × ℝ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h₁ : evalReal (linearForm γ δ) v₁ = 0) (h₂ : evalReal (linearForm γ δ) v₂ = 0) :
    Projectivization.mk ℝ v₁ hv₁ = Projectivization.mk ℝ v₂ hv₂ := by
  have h : (γ, δ) ≠ 0 := fun h0 ↦
    hγδ (linearForm_eq_zero_iff.mpr ⟨(Prod.ext_iff.mp h0).1, (Prod.ext_iff.mp h0).2⟩)
  exact realToComplexProj_injective
    ((realToComplexProj_mk_eq_of_evalReal_eq_zero h hv₁ h₁).trans
      (realToComplexProj_mk_eq_of_evalReal_eq_zero h hv₂ h₂).symm)
private theorem realProjRootCount_linearForm_of_exists {γ δ : ℂ} (hγδ : linearForm γ δ ≠ 0)
    (hex : ∃ v : ℝ × ℝ, v ≠ 0 ∧ evalReal (linearForm γ δ) v = 0) :
    realProjRootCount 1 (linearForm γ δ) = 1 := by
  obtain ⟨v₀, hv₀, hev₀⟩ := hex
  rw [realProjRootCount_def, finsum_eq_single _ (Projectivization.mk ℝ v₀ hv₀)]
  · rw [realProjRootMult_linearForm_mk hγδ hv₀, ite_eq_left_iff.mpr fun h ↦ absurd hev₀ h]
  · intro p hp; induction p using Projectivization.ind with | h v hv =>
    rw [realProjRootMult_linearForm_mk hγδ hv, ite_eq_right_iff]
    exact fun hev ↦ absurd (mk_eq_mk_of_linearForm_evalReal_eq_zero hγδ hv hv₀ hev hev₀) hp
private theorem realProjRootCount_linearForm_of_forall {γ δ : ℂ} (hγδ : linearForm γ δ ≠ 0)
    (hall : ∀ v : ℝ × ℝ, v ≠ 0 → evalReal (linearForm γ δ) v ≠ 0) :
    realProjRootCount 1 (linearForm γ δ) = 0 := by
  rw [realProjRootCount_def]; refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
  induction p using Projectivization.ind with | h v hv =>
  rw [realProjRootMult_linearForm_mk hγδ hv, ite_eq_right_iff]
  exact fun hev ↦ absurd hev (hall v hv)
/-- Every linear binary form has at most `1` projective root on `ℝℙ¹`. -/
theorem realProjRootCount_linearForm_le_one (γ δ : ℂ) :
    realProjRootCount 1 (linearForm γ δ) ≤ 1 := by
  rcases eq_or_ne (linearForm γ δ) 0 with h0 | hγδ; · simp [h0]
  by_cases hex : ∃ v : ℝ × ℝ, v ≠ 0 ∧ evalReal (linearForm γ δ) v = 0
  · exact (realProjRootCount_linearForm_of_exists hγδ hex).le
  · push Not at hex; exact (realProjRootCount_linearForm_of_forall hγδ hex).le.trans zero_le_one
theorem realProjRootCount_linearForm_eq_one_iff {γ δ : ℂ} (hγδ : linearForm γ δ ≠ 0) :
    realProjRootCount 1 (linearForm γ δ) = 1 ↔
      ∃ v : ℝ × ℝ, v ≠ 0 ∧ evalReal (linearForm γ δ) v = 0 := by
  refine ⟨fun h1 ↦ ?_, realProjRootCount_linearForm_of_exists hγδ⟩
  by_contra hnot; push Not at hnot; linarith [realProjRootCount_linearForm_of_forall hγδ hnot]
theorem realProjRootCount_linearForm_eq_zero_iff {γ δ : ℂ} (hγδ : linearForm γ δ ≠ 0) :
    realProjRootCount 1 (linearForm γ δ) = 0 ↔
      ∀ v : ℝ × ℝ, v ≠ 0 → evalReal (linearForm γ δ) v ≠ 0 := by
  refine ⟨fun h0 v hv hev ↦ ?_, realProjRootCount_linearForm_of_forall hγδ⟩
  linarith [realProjRootCount_linearForm_of_exists hγδ ⟨v, hv, hev⟩]
/-- Any nonzero real linear form `b x - a y` (`(a, b) ∈ ℝ² \ {(0, 0)}`) has `1` root on `ℝℙ¹`. -/
theorem realProjRootCount_linearForm_real {a b : ℝ} (hab : (a, b) ≠ 0) :
    realProjRootCount 1 (linearForm (a : ℂ) (b : ℂ)) = 1 := by
  have hnz : linearForm (a : ℂ) (b : ℂ) ≠ 0 := by
    rw [ne_eq, linearForm_eq_zero_iff]; rintro ⟨ha, hb⟩
    exact hab (Prod.ext (Complex.ofReal_eq_zero.mp ha) (Complex.ofReal_eq_zero.mp hb))
  exact (realProjRootCount_linearForm_eq_one_iff hnz).mpr
    ⟨(a, b), hab, by rw [evalReal_linearForm]; ring⟩
/-- A linear form `x - γ y` with `γ.im ≠ 0` has `0` roots on `ℝℙ¹`. -/
theorem realProjRootCount_linearForm_of_im_ne_zero {γ : ℂ} (hγ : γ.im ≠ 0) :
    realProjRootCount 1 (linearForm γ 1) = 0 := by
  refine (realProjRootCount_linearForm_eq_zero_iff (by simp)).mpr fun ⟨u, w⟩ huw hev ↦ ?_
  rw [evalReal_linearForm, one_mul, sub_eq_zero] at hev
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [Complex.ofReal_zero, mul_zero, Complex.ofReal_eq_zero] at hev
    exact huw (Prod.ext hev rfl)
  · have him := congrArg Complex.im hev
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
    exact hγ (mul_eq_zero.mp him.symm |>.resolve_right hw)

private theorem realProjRootMult_zero_deg (G : MvPolynomial (Fin 2) ℂ) (p : ℙ ℝ (ℝ × ℝ)) :
    realProjRootMult 0 G p = 0 := by
  induction p using Projectivization.ind with | h v hv =>
  simp [realProjRootMult, slicePoly, MvPolynomial.homogeneousComponent_zero]
private theorem finite_support_realProjRootMult {n : ℕ} {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) :
    (Function.support (realProjRootMult n F)).Finite := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp [Function.support, realProjRootMult_zero_deg]
  obtain ⟨γ, δ, rfl⟩ := exists_linearForm_prod (Nat.one_le_iff_ne_zero.mpr hn0) hF
  have hlin : ∀ {a b : ℂ} (hab : linearForm a b ≠ 0),
      (Function.support (realProjRootMult 1 (linearForm a b))).Finite := fun {a b} hab ↦ by
    by_cases hex : ∃ v : ℝ × ℝ, v ≠ 0 ∧ evalReal (linearForm a b) v = 0
    · obtain ⟨v₀, hv₀, hev₀⟩ := hex
      refine (Set.finite_singleton (Projectivization.mk ℝ v₀ hv₀)).subset fun p hp ↦ ?_
      induction p using Projectivization.ind with | h v hv =>
      rw [Function.mem_support, realProjRootMult_linearForm_mk hab hv] at hp
      have hev : evalReal (linearForm a b) v = 0 := by
        by_contra hne; exact hp (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      exact Set.mem_singleton_iff.mpr
        (mk_eq_mk_of_linearForm_evalReal_eq_zero hab hv hv₀ hev hev₀)
    · push Not at hex; convert Set.finite_empty; ext p
      induction p using Projectivization.ind with | h v hv =>
      rw [Set.mem_empty_iff_false, iff_false, Function.mem_support,
        realProjRootMult_linearForm_mk hab hv, ite_eq_right_iff.mpr fun h ↦ absurd h (hex v hv)]
      exact not_not.mpr rfl
  have hfin : ∀ s : Finset (Fin n), (∏ k ∈ s, linearForm (γ k) (δ k)) ≠ 0 →
      (Function.support (realProjRootMult s.card (∏ k ∈ s, linearForm (γ k) (δ k)))).Finite := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro _; simp [Function.support, realProjRootMult_zero_deg]
    | insert a s ha ih =>
      intro hs; rw [Finset.prod_insert ha] at hs
      have hsH : (∏ k ∈ s, linearForm (γ k) (δ k)).IsHomogeneous s.card := by
        simpa using MvPolynomial.IsHomogeneous.prod s (fun k ↦ linearForm (γ k) (δ k)) 1
          fun k _ ↦ isHomogeneous_linearForm _ _
      refine ((hlin (left_ne_zero_of_mul hs)).union (ih (right_ne_zero_of_mul hs))).subset
        fun p hp ↦ ?_
      rw [Function.mem_support, Finset.card_insert_of_notMem ha, add_comm s.card 1,
        Finset.prod_insert ha, realProjRootMult_mul (isHomogeneous_linearForm _ _) hsH
          (left_ne_zero_of_mul hs) (right_ne_zero_of_mul hs), ne_eq, Nat.add_eq_zero_iff,
        not_and_or] at hp; exact hp
  simpa using hfin Finset.univ hF0

/-- `realProjRootCount` is additive on products of nonzero homogeneous binary forms. -/
theorem realProjRootCount_mul {m k : ℕ} {F G : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous k) (hF0 : F ≠ 0) (hG0 : G ≠ 0) :
    realProjRootCount (m + k) (F * G) = realProjRootCount m F + realProjRootCount k G := by
  simp_rw [realProjRootCount_def, realProjRootMult_mul hF hG hF0 hG0]
  exact finsum_add_distrib (finite_support_realProjRootMult hF hF0)
    (finite_support_realProjRootMult hG hG0)
/-- `realProjRootCount` scales by `k` under `k`-th powers of a nonzero homogeneous form. -/
theorem realProjRootCount_pow {m : ℕ} {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous m)
    (hF0 : F ≠ 0) (k : ℕ) : realProjRootCount (m * k) (F ^ k) = k * realProjRootCount m F := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_succ', add_comm (m * k) m,
      realProjRootCount_mul hF (hF.pow k) hF0 (pow_ne_zero k hF0), ih, Nat.succ_mul, add_comm]
/-- On a nonzero linear factorization, `realProjRootCount` sums the factor counts. -/
theorem realProjRootCount_prod_linearForm {n : ℕ} {γ δ : Fin n → ℂ}
    (h0 : (∏ k : Fin n, linearForm (γ k) (δ k)) ≠ 0) :
    realProjRootCount n (∏ k : Fin n, linearForm (γ k) (δ k)) =
      ∑ k : Fin n, realProjRootCount 1 (linearForm (γ k) (δ k)) := by
  have key : ∀ s : Finset (Fin n), (∏ k ∈ s, linearForm (γ k) (δ k)) ≠ 0 →
      realProjRootCount s.card (∏ k ∈ s, linearForm (γ k) (δ k)) =
        ∑ k ∈ s, realProjRootCount 1 (linearForm (γ k) (δ k)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hp; rw [Finset.prod_insert ha] at hp
      have hsH : (∏ k ∈ s, linearForm (γ k) (δ k)).IsHomogeneous s.card := by
        simpa using MvPolynomial.IsHomogeneous.prod s (fun k ↦ linearForm (γ k) (δ k)) 1
          fun k _ ↦ isHomogeneous_linearForm _ _
      rw [Finset.card_insert_of_notMem ha, add_comm s.card 1, Finset.prod_insert ha,
        realProjRootCount_mul (isHomogeneous_linearForm _ _) hsH
          (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp), ih (right_ne_zero_of_mul hp),
        Finset.sum_insert ha]
  simpa using key Finset.univ h0
/-- A homogeneous binary form of degree `n` has at most `n` roots on `ℝℙ¹`. -/
theorem realProjRootCount_le_degree {n : ℕ} {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) :
    realProjRootCount n F ≤ n := by
  rcases eq_or_ne F 0 with rfl | hF0; · simp
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  obtain ⟨γ, δ, rfl⟩ := exists_linearForm_prod (Nat.one_le_iff_ne_zero.mpr hn0) hF
  rw [realProjRootCount_prod_linearForm hF0]
  exact (Finset.sum_le_sum fun k _ ↦
    realProjRootCount_linearForm_le_one (γ k) (δ k)).trans (by simp)

/-- Canonical unit-sphere factorization of a nonzero homogeneous binary form `F` of degree `n ≥ 1`
into `r = realProjRootCount n F` real trigonometric linear forms and `n - r` unit-norm complex
linear forms that never vanish on `(cos θ, sin θ)`. -/
theorem exists_trig_decomposition {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) :
    ∃ (u : ℂ) (α : Fin (realProjRootCount n F) → ℝ)
      (γ δ : Fin (n - realProjRootCount n F) → ℂ),
      ‖u‖ = 1 ∧ (∀ k, ‖γ k‖ ^ 2 + ‖δ k‖ ^ 2 = 1) ∧
      (∀ k, ∀ θ : ℝ, δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ) ≠ 0) ∧
      F = MvPolynomial.C (u * (formHeight F : ℂ)) *
        (∏ j, linearForm (Real.cos (α j)) (Real.sin (α j))) *
        (∏ k, linearForm (γ k) (δ k)) := by
  classical
  set r := realProjRootCount n F
  obtain ⟨γ₀, δ₀, hFprod⟩ := exists_linearForm_prod hn hF
  have hfac0 : ∀ i : Fin n, linearForm (γ₀ i) (δ₀ i) ≠ 0 := fun i hi ↦
    hF0 (hFprod ▸ Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let s : Fin n → ℝ := fun i ↦ Real.sqrt (‖γ₀ i‖ ^ 2 + ‖δ₀ i‖ ^ 2)
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i ↦ by
    dsimp [s]; rw [← formHeight_linearForm]
    exact formHeight_pos (isHomogeneous_linearForm _ _) (hfac0 i)
  let γ₁ : Fin n → ℂ := fun i ↦ γ₀ i / (s i : ℂ)
  let δ₁ : Fin n → ℂ := fun i ↦ δ₀ i / (s i : ℂ)
  have hnorm₁ : ∀ i : Fin n, ‖γ₁ i‖ ^ 2 + ‖δ₁ i‖ ^ 2 = 1 := fun i ↦ by
    have hsi : 0 < s i := hs_pos i
    simp only [γ₁, δ₁, norm_div, Complex.norm_real, Real.norm_of_nonneg hsi.le, div_pow, ← add_div]
    rw [show s i ^ 2 = ‖γ₀ i‖ ^ 2 + ‖δ₀ i‖ ^ 2 from Real.sq_sqrt (by positivity),
      div_self (Real.sqrt_pos.mp hsi).ne']
  have hlin₁ : ∀ i : Fin n, linearForm (γ₀ i) (δ₀ i) =
      MvPolynomial.C (s i : ℂ) * linearForm (γ₁ i) (δ₁ i) := fun i ↦ by
    have hsiC : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos i).ne'
    rw [C_mul_linearForm]; simp [γ₁, δ₁, mul_div_cancel₀ _ hsiC]
  have hfac₁ : ∀ i : Fin n, linearForm (γ₁ i) (δ₁ i) ≠ 0 := fun i hi ↦
    hfac0 i (by rw [hlin₁ i, hi, mul_zero])
  let P : Fin n → Prop := fun i ↦ ∃ v : ℝ × ℝ, v ≠ 0 ∧ evalReal (linearForm (γ₁ i) (δ₁ i)) v = 0
  let S : Finset (Fin n) := Finset.univ.filter P
  let T : Finset (Fin n) := Finset.univ.filter (fun i ↦ ¬ P i)
  have hr_eq : S.card = r := by
    have hrc : ∀ i : Fin n, realProjRootCount 1 (linearForm (γ₀ i) (δ₀ i)) =
        if P i then 1 else 0 := fun i ↦ by
      have hsiC : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos i).ne'
      rw [show linearForm (γ₀ i) (δ₀ i) = (s i : ℂ) • linearForm (γ₁ i) (δ₁ i) by
        rw [MvPolynomial.smul_eq_C_mul, ← hlin₁ i], realProjRootCount_smul hsiC]
      split_ifs with hPi
      · exact (realProjRootCount_linearForm_eq_one_iff (hfac₁ i)).mpr hPi
      · dsimp [P] at hPi; push Not at hPi
        exact (realProjRootCount_linearForm_eq_zero_iff (hfac₁ i)).mpr hPi
    have hr1 : r = ∑ i : Fin n, realProjRootCount 1 (linearForm (γ₀ i) (δ₀ i)) := by
      dsimp [r]; rw [hFprod, realProjRootCount_prod_linearForm (hFprod ▸ hF0)]
    rw [hr1]; simp [S, hrc]
  have hST_card : T.card = n - r := by
    have hadd := Finset.card_filter_add_card_filter_not P (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    change S.card + T.card = n at hadd; omega
  have hreal_factor : ∀ i ∈ S, ∃ (ui : ℂ) (αi : ℝ), ‖ui‖ = 1 ∧
      linearForm (γ₁ i) (δ₁ i) = MvPolynomial.C ui * linearForm (Real.cos αi) (Real.sin αi) := by
    intro i hi; obtain ⟨v, hv, hev⟩ := (Finset.mem_filter.mp hi).2
    let z : ℂ := (v.1 : ℂ) + (v.2 : ℂ) * Complex.I
    have hz : z ≠ 0 := fun hz0 ↦ hv (Prod.ext
      (by simpa [z] using congrArg Complex.re hz0) (by simpa [z] using congrArg Complex.im hz0))
    let αi : ℝ := Complex.arg z
    have hcosR : v.1 = ‖z‖ * Real.cos αi := by
      have hre : z.re = v.1 := by simp [z]
      rw [← hre, ← Complex.norm_mul_cos_arg z]
    have hsinR : v.2 = ‖z‖ * Real.sin αi := by
      have him : z.im = v.2 := by simp [z]
      rw [← him, ← Complex.norm_mul_sin_arg z]
    have hev_trig : δ₁ i * (Real.cos αi : ℂ) - γ₁ i * (Real.sin αi : ℂ) = 0 := by
      rw [evalReal_linearForm, hcosR, hsinR, Complex.ofReal_mul, Complex.ofReal_mul] at hev
      have hznorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hmul : (‖z‖ : ℂ) * (δ₁ i * (Real.cos αi : ℂ) - γ₁ i * (Real.sin αi : ℂ)) = 0 := by
        linear_combination hev
      exact mul_eq_zero.mp hmul |>.resolve_left hznorm
    have hcs1C : (Real.cos αi : ℂ) ^ 2 + (Real.sin αi : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq αi
    let ui : ℂ := γ₁ i * (Real.cos αi : ℂ) + δ₁ i * (Real.sin αi : ℂ)
    have hui_cos : ui * (Real.cos αi : ℂ) = γ₁ i := by
      dsimp [ui]; linear_combination γ₁ i * hcs1C + (Real.sin αi : ℂ) * hev_trig
    have hui_sin : ui * (Real.sin αi : ℂ) = δ₁ i := by
      dsimp [ui]; linear_combination δ₁ i * hcs1C - (Real.cos αi : ℂ) * hev_trig
    have hui_norm : ‖ui‖ = 1 := by
      have h1 := hnorm₁ i
      rw [← hui_cos, ← hui_sin, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, _root_.sq_abs, _root_.sq_abs,
        ← mul_add, Real.cos_sq_add_sin_sq, mul_one] at h1
      nlinarith [norm_nonneg ui]
    exact ⟨ui, αi, hui_norm, by rw [C_mul_linearForm, hui_cos, hui_sin]⟩
  let eS : Fin r ≃ S := (finCongr hr_eq.symm).trans S.equivFin.symm
  let eT : Fin (n - r) ≃ T := (finCongr hST_card.symm).trans T.equivFin.symm
  let u_fun : Fin r → ℂ := fun j ↦ (hreal_factor (eS j).1 (eS j).2).choose
  let α : Fin r → ℝ := fun j ↦ (hreal_factor (eS j).1 (eS j).2).choose_spec.choose
  have hu_spec : ∀ j : Fin r, ‖u_fun j‖ = 1 ∧ linearForm (γ₁ (eS j).1) (δ₁ (eS j).1) =
      MvPolynomial.C (u_fun j) * linearForm (Real.cos (α j)) (Real.sin (α j)) :=
    fun j ↦ (hreal_factor (eS j).1 (eS j).2).choose_spec.choose_spec
  let γ : Fin (n - r) → ℂ := fun k ↦ γ₁ (eT k).1
  let δ : Fin (n - r) → ℂ := fun k ↦ δ₁ (eT k).1
  refine ⟨∏ j : Fin r, u_fun j, α, γ, δ, ?_, fun k ↦ hnorm₁ (eT k).1, ?_, ?_⟩
  · rw [norm_prod]; exact Finset.prod_eq_one fun j _ ↦ (hu_spec j).1
  · intro k θ hzero; refine (Finset.mem_filter.mp (eT k).2).2 ⟨(Real.cos θ, Real.sin θ), ?_, ?_⟩
    · intro hc0; have hcs := Real.cos_sq_add_sin_sq θ
      have hc1 := congrArg Prod.fst hc0; have hc2 := congrArg Prod.snd hc0
      dsimp at hc1 hc2; rw [hc1, hc2] at hcs; norm_num at hcs
    · simpa [evalReal_linearForm, γ, δ] using hzero
  · have hH : formHeight F = ∏ i : Fin n, s i := by rw [hFprod, formHeight_eq_prod_sqrt]
    have hsplit : ∏ i : Fin n, linearForm (γ₁ i) (δ₁ i) =
        (∏ i ∈ S, linearForm (γ₁ i) (δ₁ i)) * (∏ i ∈ T, linearForm (γ₁ i) (δ₁ i)) := by
      simpa [S, T] using (Finset.prod_filter_mul_prod_filter_not Finset.univ P
        (fun i ↦ linearForm (γ₁ i) (δ₁ i))).symm
    have hSprod : ∏ i ∈ S, linearForm (γ₁ i) (δ₁ i) = MvPolynomial.C (∏ j : Fin r, u_fun j) *
        ∏ j : Fin r, linearForm (Real.cos (α j)) (Real.sin (α j)) := by
      rw [← Finset.prod_coe_sort S,
        Fintype.prod_equiv eS.symm _ (fun j ↦ linearForm (γ₁ (eS j).1) (δ₁ (eS j).1))
          (fun x ↦ by simp),
        Finset.prod_congr rfl fun j _ ↦ (hu_spec j).2, Finset.prod_mul_distrib, map_prod]
    have hTprod : ∏ i ∈ T, linearForm (γ₁ i) (δ₁ i) =
        ∏ k : Fin (n - r), linearForm (γ k) (δ k) := by
      rw [← Finset.prod_coe_sort T]; exact Fintype.prod_equiv eT.symm _ _ fun x ↦ by simp [γ, δ]
    calc F = ∏ i : Fin n, (MvPolynomial.C (s i : ℂ) * linearForm (γ₁ i) (δ₁ i)) := by
          rw [hFprod]; exact Finset.prod_congr rfl fun i _ ↦ hlin₁ i
      _ = MvPolynomial.C (formHeight F : ℂ) * ∏ i : Fin n, linearForm (γ₁ i) (δ₁ i) := by
          rw [Finset.prod_mul_distrib, ← map_prod, hH, Complex.ofReal_prod]
      _ = _ := by rw [hsplit, hSprod, hTprod, map_mul]; ring

/-- Pointwise polar modulus identity corresponding to `exists_trig_decomposition`. -/
theorem norm_evalReal_cos_sin_of_trig_decomposition {r m : ℕ} {F : MvPolynomial (Fin 2) ℂ}
    {u : ℂ} {α : Fin r → ℝ} {γ δ : Fin m → ℂ} (hu : ‖u‖ = 1)
    (hF : F = MvPolynomial.C (u * (formHeight F : ℂ)) *
      (∏ j, linearForm (Real.cos (α j)) (Real.sin (α j))) *
      (∏ k, linearForm (γ k) (δ k))) (θ : ℝ) :
    ‖evalReal F (Real.cos θ, Real.sin θ)‖ = formHeight F * (∏ j, |Real.sin (θ - α j)|) *
      (∏ k, ‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖) := by
  conv_lhs => rw [hF]
  rw [evalReal_mul, evalReal_mul, evalReal_C, norm_mul, norm_mul, norm_mul, hu, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (formHeight_nonneg F), evalReal_prod, evalReal_prod,
    norm_prod, norm_prod]; congr 1
  · congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have htrigR : Real.sin (α j) * Real.cos θ - Real.cos (α j) * Real.sin θ =
        -Real.sin (θ - α j) := by rw [Real.sin_sub]; ring
    have htrig : (Real.sin (α j) : ℂ) * (Real.cos θ : ℂ) -
        (Real.cos (α j) : ℂ) * (Real.sin θ : ℂ) = ((-Real.sin (θ - α j) : ℝ) : ℂ) := by
      exact_mod_cast htrigR
    rw [evalReal_linearForm, htrig, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  · exact Finset.prod_congr rfl fun k _ ↦ by rw [evalReal_linearForm]

/-! ### Fundamental region, area, and polar integral formulas -/

/-- The fundamental region `𝒟_F = {(x, y) ∈ ℝ² | ‖F(x, y)‖ ≤ 1}` of a binary form `F`. -/
def fundamentalRegion (F : MvPolynomial (Fin 2) ℂ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ‖evalReal F p‖ ≤ 1}
/-- Unfolds `fundamentalRegion`. -/
theorem fundamentalRegion_def (F : MvPolynomial (Fin 2) ℂ) :
    fundamentalRegion F = {p : ℝ × ℝ | ‖evalReal F p‖ ≤ 1} := by rfl
@[simp, grind =] theorem mem_fundamentalRegion_iff {F : MvPolynomial (Fin 2) ℂ} {p : ℝ × ℝ} :
    p ∈ fundamentalRegion F ↔ ‖evalReal F p‖ ≤ 1 := by rfl
/-- `fundamentalRegion F` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_fundamentalRegion (F : MvPolynomial (Fin 2) ℂ) :
    MeasurableSet (fundamentalRegion F) :=
  (isClosed_le (continuous_evalReal F).norm continuous_const).measurableSet

/-- Lebesgue area `A_F` of `fundamentalRegion F` valued in `ℝ≥0∞`. -/
noncomputable def fundamentalAreaENNReal (F : MvPolynomial (Fin 2) ℂ) : ℝ≥0∞ :=
  volume (fundamentalRegion F)
/-- Unfolds `fundamentalAreaENNReal` as `volume (fundamentalRegion F)`. -/
theorem fundamentalAreaENNReal_def (F : MvPolynomial (Fin 2) ℂ) :
    fundamentalAreaENNReal F = volume (fundamentalRegion F) := by rfl
/-- Real-valued Lebesgue area `A_F = (fundamentalAreaENNReal F).toReal` of `fundamentalRegion F`. -/
noncomputable def fundamentalArea (F : MvPolynomial (Fin 2) ℂ) : ℝ :=
  (fundamentalAreaENNReal F).toReal
/-- Unfolds `fundamentalArea` as `(fundamentalAreaENNReal F).toReal`. -/
theorem fundamentalArea_def (F : MvPolynomial (Fin 2) ℂ) :
    fundamentalArea F = (fundamentalAreaENNReal F).toReal := by rfl
/-- `fundamentalArea F` is nonnegative. -/
theorem fundamentalArea_nonneg (F : MvPolynomial (Fin 2) ℂ) : 0 ≤ fundamentalArea F :=
  ENNReal.toReal_nonneg
/-- Any homogeneous binary form `F` of degree `n ≥ 1` has `0 < fundamentalAreaENNReal F`. -/
theorem fundamentalAreaENNReal_pos {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) : 0 < fundamentalAreaENNReal F :=
  ((isOpen_lt (continuous_evalReal F).norm continuous_const).measure_pos volume
    ⟨0, by simp [evalReal_zero_point hn hF]⟩).trans_le
    (measure_mono fun _ hp ↦ mem_fundamentalRegion_iff.mpr (le_of_lt hp))
/-- When `fundamentalAreaENNReal F ≠ ⊤`, a homogeneous form of degree `n ≥ 1` has
`0 < fundamentalArea F`. -/
theorem fundamentalArea_pos {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hfin : fundamentalAreaENNReal F ≠ ⊤) : 0 < fundamentalArea F :=
  ENNReal.toReal_pos (fundamentalAreaENNReal_pos hn hF).ne' hfin

private theorem setLIntegral_Ioo_two_pi_of_pi_periodic {g : ℝ → ℝ≥0∞}
    (hper : ∀ θ : ℝ, g (θ + Real.pi) = g θ) (a : ℝ) :
    ∫⁻ θ in Set.Ioo a (a + 2 * Real.pi), g θ = 2 * ∫⁻ θ in Set.Ioo a (a + Real.pi), g θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdisj : Disjoint (Set.Ioc a (a + Real.pi)) (Set.Ioc (a + Real.pi) (a + 2 * Real.pi)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hunion : Set.Ioc a (a + Real.pi) ∪ Set.Ioc (a + Real.pi) (a + 2 * Real.pi) =
      Set.Ioc a (a + 2 * Real.pi) := Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← hunion, lintegral_union measurableSet_Ioc hdisj,
    ← setLIntegral_congr Ioo_ae_eq_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc]
  have himg : (fun θ : ℝ ↦ θ + Real.pi) '' Set.Ioo a (a + Real.pi) =
      Set.Ioo (a + Real.pi) (a + 2 * Real.pi) := by
    ext y; exact ⟨fun ⟨x, ⟨h1, h2⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨y - Real.pi, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [← himg, ← (measurePreserving_add_right volume Real.pi).setLIntegral_comp_emb
    (Homeomorph.addRight Real.pi).measurableEmbedding]
  simp only [hper]; rw [two_mul]

private theorem radial_lintegral_fundamentalRegion {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) (θ : ℝ) :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r *
        (fundamentalRegion F).indicator 1 (r * Real.cos θ, r * Real.sin θ)) =
      ENNReal.ofReal (1 / 2) *
        (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ))) := by
  set a : ℝ := ‖evalReal F (Real.cos θ, Real.sin θ)‖
  have ha_nn : 0 ≤ a := norm_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_neg : -(2 / (n : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
  have hpoint : ∀ r : ℝ, 0 < r →
      ((r * Real.cos θ, r * Real.sin θ) ∈ fundamentalRegion F ↔ r ^ n * a ≤ 1) := fun r hr ↦ by
    have hsm : (r * Real.cos θ, r * Real.sin θ) = r • (Real.cos θ, Real.sin θ) := rfl
    rw [mem_fundamentalRegion_iff, hsm, evalReal_smul_point hF, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · rw [← ha0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hn_neg, ENNReal.mul_top (by norm_num)]
    rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      rw [Set.indicator_of_mem ((hpoint r hr).mpr (by rw [← ha0, mul_zero]; exact zero_le_one)),
        Pi.one_apply, mul_one]]
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = volume (Set.Ici (1 : ℝ)) := Real.volume_Ici.symm
      _ = ∫⁻ _r in Set.Ici (1 : ℝ), 1 := (setLIntegral_one _).symm
      _ ≤ ∫⁻ r in Set.Ici (1 : ℝ), ENNReal.ofReal r :=
            setLIntegral_mono' measurableSet_Ici fun r hr ↦ ENNReal.one_le_ofReal.mpr hr
      _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r :=
            lintegral_mono_set fun r hr ↦ lt_of_lt_of_le zero_lt_one hr
  · let R : ℝ := a ^ (-(1 / (n : ℝ)))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos ha_pos _
    have hRn : R ^ (n : ℝ) = a⁻¹ := by
      rw [← Real.rpow_mul ha_pos.le, neg_mul, one_div_mul_cancel hn_pos.ne', Real.rpow_neg_one]
    have hcond : ∀ r : ℝ, 0 < r → (r ^ n * a ≤ 1 ↔ r ≤ R) := fun r hr ↦ by
      rw [← Real.rpow_natCast r n, ← inv_mul_cancel₀ ha_pos.ne', mul_le_mul_iff_left₀ ha_pos,
        ← hRn, Real.rpow_le_rpow_iff hr.le hR_pos.le hn_pos]
    have hind : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r *
        (fundamentalRegion F).indicator 1 (r * Real.cos θ, r * Real.sin θ)) =
        ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal r := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Set.Iic R).indicator
        (fun r ↦ ENNReal.ofReal r)) fun r hr ↦ by
        by_cases hrR : r ≤ R
        · rw [Set.indicator_of_mem ((hpoint r hr).mpr ((hcond r hr).mpr hrR)),
            Set.indicator_of_mem hrR, Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem (fun hm ↦ hrR ((hcond r hr).mp ((hpoint r hr).mp hm))),
            Set.indicator_of_notMem hrR, mul_zero],
        lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Set.Iic_inter_Ioi]
    have hderiv : ∀ r ∈ Set.uIcc 0 R, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r := fun r _ ↦ by
      convert (hasDerivAt_pow 2 r).div_const 2 using 1; ring
    have hftc : ∫ r in (0 : ℝ)..R, r = R ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable 0 R)]; ring
    have hcont : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioc 0 R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp
        (continuous_id.intervalIntegrable 0 R)
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 R)] fun r : ℝ ↦ r :=
      (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hr.1.le
    have hint : ∫⁻ r in Set.Ioc (0 : ℝ) R, ENNReal.ofReal r = ENNReal.ofReal (R ^ 2 / 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hcont hnonneg,
        ← intervalIntegral.integral_of_le hR_pos.le, hftc]
    have hR2 : R ^ 2 = a ^ (-(2 / (n : ℝ))) := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul ha_pos.le]; congr 1; push_cast; ring
    rw [hind, hint, hR2, div_eq_inv_mul, ← one_div, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_pos ha_pos]

/-- Reduced `ℝ≥0∞` polar-coordinate formula on `(0, π)`:
`A_F = ∫⁻ θ in (0, π), ‖F(cos θ, sin θ)‖ ^ (-2 / n)`. -/
theorem fundamentalAreaENNReal_eq_lintegral_polar_pi {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) :
    fundamentalAreaENNReal F = ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ))) := by
  let g : ℝ → ℝ≥0∞ := fun θ ↦
    (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ)))
  have hg_meas : Measurable g :=
    (((continuous_evalReal F).comp
      (Real.continuous_cos.prodMk Real.continuous_sin)).norm.measurable.ennreal_ofReal).pow_const _
  have hg_per : ∀ θ : ℝ, g (θ + Real.pi) = g θ := fun θ ↦ by
    have hneg : (Real.cos (θ + Real.pi), Real.sin (θ + Real.pi)) = -(Real.cos θ, Real.sin θ) := by
      ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]
    simp only [g, hneg, evalReal_neg_point hF, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
  rw [fundamentalAreaENNReal_def, ← lintegral_indicator_one (measurableSet_fundamentalRegion F),
    ← lintegral_comp_polarCoord_symm]
  simp only [smul_eq_mul]
  have hmeas_prod : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * (fundamentalRegion F).indicator 1 (polarCoord.symm p) :=
    measurable_fst.ennreal_ofReal.mul
      ((measurable_const.indicator (measurableSet_fundamentalRegion F)).comp
        continuous_polarCoord_symm.measurable)
  rw [show (volume : Measure (ℝ × ℝ)).restrict polarCoord.target =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) by
    rw [polarCoord_target, Measure.prod_restrict]; rfl,
    lintegral_prod_symm _ hmeas_prod.aemeasurable]; simp only [polarCoord_symm_apply]
  simp_rw [radial_lintegral_fundamentalRegion hn hF]; rw [lintegral_const_mul _ hg_meas]
  have hneg_pi := setLIntegral_Ioo_two_pi_of_pi_periodic hg_per (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
    show -Real.pi + Real.pi = 0 by ring] at hneg_pi
  have himg : (fun θ : ℝ ↦ θ + Real.pi) '' Set.Ioo (-Real.pi) 0 = Set.Ioo (0 : ℝ) Real.pi := by
    ext y; exact ⟨fun ⟨x, ⟨h1, h2⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨y - Real.pi, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hshift0 : ∫⁻ θ in Set.Ioo (-Real.pi) 0, g θ = ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, g θ := by
    rw [← himg, ← (measurePreserving_add_right volume Real.pi).setLIntegral_comp_emb
      (Homeomorph.addRight Real.pi).measurableEmbedding]; simp only [hg_per]
  have hhalf : ENNReal.ofReal (1 / 2) * 2 = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]; norm_num
  rw [hneg_pi, hshift0, ← mul_assoc, hhalf, one_mul]

/-- Unconditional polar-coordinate formula for `fundamentalAreaENNReal F` in `ℝ≥0∞`:
`A_F = (1 / 2) * ∫⁻ θ in (0, 2π), ‖F(cos θ, sin θ)‖ ^ (-2 / n)`. -/
theorem fundamentalAreaENNReal_eq_lintegral_polar {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) :
    fundamentalAreaENNReal F = ENNReal.ofReal (1 / 2) *
      ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ))) := by
  let g : ℝ → ℝ≥0∞ := fun θ ↦
    (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ)))
  have hg_per : ∀ θ : ℝ, g (θ + Real.pi) = g θ := fun θ ↦ by
    have hneg : (Real.cos (θ + Real.pi), Real.sin (θ + Real.pi)) = -(Real.cos θ, Real.sin θ) := by
      ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]
    simp only [g, hneg, evalReal_neg_point hF, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
  have h2pi := setLIntegral_Ioo_two_pi_of_pi_periodic hg_per 0; simp only [zero_add] at h2pi
  have hhalf : ENNReal.ofReal (1 / 2) * 2 = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]; norm_num
  rw [fundamentalAreaENNReal_eq_lintegral_polar_pi hn hF]
  change ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, g θ =
    ENNReal.ofReal (1 / 2) * ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), g θ
  rw [h2pi, ← mul_assoc, hhalf, one_mul]

private theorem polar_intervalIntegrable_and_ofReal_integral {n : ℕ} (hn : 1 ≤ n)
    (F : MvPolynomial (Fin 2) ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hlt : ∫⁻ θ in Set.Ioo (0 : ℝ) b,
      (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ))) < ⊤) :
    IntervalIntegrable (fun θ : ℝ ↦ (‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (2 / (n : ℝ)))⁻¹)
        volume 0 b ∧
      ENNReal.ofReal (∫ θ : ℝ in (0 : ℝ)..b,
        (‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (2 / (n : ℝ)))⁻¹) =
      ∫⁻ θ in Set.Ioo (0 : ℝ) b,
        (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ))) := by
  let a : ℝ → ℝ := fun θ ↦ ‖evalReal F (Real.cos θ, Real.sin θ)‖
  let φ : ℝ → ℝ := fun θ ↦ (a θ ^ (2 / (n : ℝ)))⁻¹
  let g : ℝ → ℝ≥0∞ := fun θ ↦ (ENNReal.ofReal (a θ)) ^ (-(2 / (n : ℝ)))
  have ha_cont : Continuous a :=
    ((continuous_evalReal F).comp (Real.continuous_cos.prodMk Real.continuous_sin)).norm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_neg : -(2 / (n : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
  have hae_pos : ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) b), 0 < a θ :=
    (ae_lt_top (ha_cont.measurable.ennreal_ofReal.pow_const _) hlt.ne).mono fun θ hθ ↦
      (norm_nonneg _).lt_of_ne' fun h0 ↦ hθ.ne (by
        dsimp [g, a]; rw [h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hn_neg])
  have hae_ofReal : (fun θ ↦ ENNReal.ofReal (φ θ)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) b)] g :=
    hae_pos.mono fun θ hθ ↦ by
      dsimp [φ, g]; rw [← Real.rpow_neg hθ.le, ENNReal.ofReal_rpow_of_pos hθ]
  have hae_enorm : (fun θ ↦ ‖φ θ‖ₑ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) b)] g :=
    hae_ofReal.mono fun θ hθ ↦ by
      dsimp only at hθ ⊢
      rwa [Real.eNorm_eq_ofReal (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))]
  have hint : IntegrableOn φ (Set.Ioc (0 : ℝ) b) volume :=
    ⟨(ha_cont.measurable.pow_const _).inv.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        lintegral_congr_ae hae_enorm]; exact hlt⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr hint, ?_⟩
  rw [intervalIntegral.integral_of_le hb, ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _)),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, lintegral_congr_ae hae_ofReal]

private theorem lintegral_polar_two_pi_lt_top {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hfin : fundamentalAreaENNReal F ≠ ⊤) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
      (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ))) < ⊤ := by
  rw [fundamentalAreaENNReal_eq_lintegral_polar hn hF] at hfin
  refine lt_top_iff_ne_top.mpr fun htop ↦ hfin ?_; rw [htop, ENNReal.mul_top (by norm_num)]
/-- When `fundamentalAreaENNReal F ≠ ⊤`, the polar integrand is interval-integrable on `0..2π`. -/
theorem intervalIntegrable_polar_two_pi {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hfin : fundamentalAreaENNReal F ≠ ⊤) :
    IntervalIntegrable (fun θ : ℝ ↦ (‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (2 / (n : ℝ)))⁻¹)
      volume 0 (2 * Real.pi) :=
  (polar_intervalIntegrable_and_ofReal_integral hn F (by positivity)
    (lintegral_polar_two_pi_lt_top hn hF hfin)).1
/-- When `fundamentalAreaENNReal F ≠ ⊤`, the polar integrand is interval-integrable on `0..π`. -/
theorem intervalIntegrable_polar_pi {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hfin : fundamentalAreaENNReal F ≠ ⊤) :
    IntervalIntegrable (fun θ : ℝ ↦ (‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (2 / (n : ℝ)))⁻¹)
      volume 0 Real.pi :=
  (polar_intervalIntegrable_and_ofReal_integral hn F Real.pi_pos.le
    (lt_top_iff_ne_top.mpr (fundamentalAreaENNReal_eq_lintegral_polar_pi hn hF ▸ hfin))).1
/-- Real interval-integral polar formula on `0..(2 * π)` when `fundamentalAreaENNReal F ≠ ⊤`. -/
theorem fundamentalArea_eq_polar_integral {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hfin : fundamentalAreaENNReal F ≠ ⊤) :
    fundamentalArea F = (1 / 2) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      (‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (2 / (n : ℝ)))⁻¹ := by
  have heq := (polar_intervalIntegrable_and_ofReal_integral hn F (by positivity)
    (lintegral_polar_two_pi_lt_top hn hF hfin)).2
  rw [fundamentalArea_def, fundamentalAreaENNReal_eq_lintegral_polar hn hF, ← heq,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
      (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
        inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))]
/-- Reduced real interval-integral polar formula on `0..π` when `fundamentalAreaENNReal F ≠ ⊤`. -/
theorem fundamentalArea_eq_polar_integral_pi {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hfin : fundamentalAreaENNReal F ≠ ⊤) :
    fundamentalArea F = ∫ θ : ℝ in (0 : ℝ)..Real.pi,
      (‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (2 / (n : ℝ)))⁻¹ := by
  have heq := (polar_intervalIntegrable_and_ofReal_integral hn F Real.pi_pos.le
    (lt_top_iff_ne_top.mpr (fundamentalAreaENNReal_eq_lintegral_polar_pi hn hF ▸ hfin))).2
  rw [fundamentalArea_def, fundamentalAreaENNReal_eq_lintegral_polar_pi hn hF, ← heq,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦
      inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))]

/-! ### `GL₂(ℝ)` action, Jacobian transformation, scaling invariance, and discriminant -/

/-- Substitutes a `2 × 2` real matrix `M` into the variables of `F`. -/
noncomputable def substRealMatrix (M : Matrix (Fin 2) (Fin 2) ℝ)
    (F : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.linearSubst (M.map Complex.ofReal) F
/-- Unfolds `substRealMatrix` to `MvPolynomial.linearSubst`. -/
theorem substRealMatrix_def (M : Matrix (Fin 2) (Fin 2) ℝ) (F : MvPolynomial (Fin 2) ℂ) :
    substRealMatrix M F = MvPolynomial.linearSubst (M.map Complex.ofReal) F := by rfl
@[simp, grind =] theorem evalComplex_substRealMatrix (M : Matrix (Fin 2) (Fin 2) ℝ)
    (F : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    evalComplex (substRealMatrix M F) x y =
      evalComplex F ((M 0 0 : ℂ) * x + (M 0 1 : ℂ) * y)
        ((M 1 0 : ℂ) * x + (M 1 1 : ℂ) * y) := by
  have hvec : (M.map Complex.ofReal) *ᵥ ![x, y] =
      ![(M 0 0 : ℂ) * x + (M 0 1 : ℂ) * y, (M 1 0 : ℂ) * x + (M 1 1 : ℂ) * y] := by
    funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  rw [evalComplex_def, substRealMatrix_def, MvPolynomial.eval_linearSubst, hvec, ← evalComplex_def]
@[simp, grind =] theorem evalReal_substRealMatrix (M : Matrix (Fin 2) (Fin 2) ℝ)
    (F : MvPolynomial (Fin 2) ℂ) (p : ℝ × ℝ) :
    evalReal (substRealMatrix M F) p =
      evalReal F (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2) := by
  simp [evalReal_def, ← evalComplex_def]
/-- `substRealMatrix` preserves homogeneity of degree `n`. -/
theorem isHomogeneous_substRealMatrix {n : ℕ} {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (substRealMatrix M F).IsHomogeneous n := hF.linearSubst _
@[simp, grind =] theorem substRealMatrix_one (F : MvPolynomial (Fin 2) ℂ) :
    substRealMatrix 1 F = F := by
  rw [substRealMatrix_def, show (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 by
    ext i j; fin_cases i <;> fin_cases j <;> simp, MvPolynomial.linearSubst_one, AlgHom.id_apply]
/-- `substRealMatrix` is a right action of `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem substRealMatrix_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) (F : MvPolynomial (Fin 2) ℂ) :
    substRealMatrix (M * N) F = substRealMatrix N (substRealMatrix M F) := by
  have hmap : (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [substRealMatrix_def, hmap, MvPolynomial.linearSubst_mul_apply, ← substRealMatrix_def,
    ← substRealMatrix_def]
private theorem substRealMatrix_linearForm (M : Matrix (Fin 2) (Fin 2) ℝ) (γ δ : ℂ) :
    substRealMatrix M (linearForm γ δ) =
      linearForm ((M 1 1 : ℂ) * γ - (M 0 1 : ℂ) * δ) ((M 0 0 : ℂ) * δ - (M 1 0 : ℂ) * γ) := by
  simp only [substRealMatrix_def, linearForm_def, map_sub, map_mul, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq, MvPolynomial.linearSubst_X, Fin.sum_univ_two, Matrix.map_apply]
  ring

/-- Jacobian transformation of `fundamentalAreaENNReal` under an invertible `2 × 2` real matrix. -/
theorem fundamentalAreaENNReal_substRealMatrix {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0)
    (F : MvPolynomial (Fin 2) ℂ) :
    fundamentalAreaENNReal (substRealMatrix M F) =
      ENNReal.ofReal |M.det|⁻¹ * fundamentalAreaENNReal F := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) M
  have hpre : fundamentalRegion (substRealMatrix M F) = L ⁻¹' fundamentalRegion F := by
    ext ⟨x, y⟩
    have hL : L (x, y) = (M 0 0 * x + M 0 1 * y, M 1 0 * x + M 1 1 * y) := by
      dsimp [L]; conv_lhs => rw [Matrix.eta_fin_two M, Matrix.toLin_finTwoProd_apply]
    simp [mem_fundamentalRegion_iff, hL]
  rw [fundamentalAreaENNReal_def, hpre,
    Measure.addHaar_preimage_linearMap volume (by simpa [L, LinearMap.det_toLin] using hM),
    LinearMap.det_toLin, abs_inv, ← fundamentalAreaENNReal_def]
/-- Real Jacobian transformation of `fundamentalArea` under an invertible `2 × 2` real matrix. -/
theorem fundamentalArea_substRealMatrix {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0)
    (F : MvPolynomial (Fin 2) ℂ) :
    fundamentalArea (substRealMatrix M F) = |M.det|⁻¹ * fundamentalArea F := by
  rw [fundamentalArea_def, fundamentalAreaENNReal_substRealMatrix hM, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← fundamentalArea_def]

/-- Two complex binary forms `F` and `G` are `GL₂(ℝ)`-equivalent if `G = substRealMatrix M F` for
some `M ∈ GL₂(ℝ)`. -/
def IsGL2REquiv (F G : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℝ,
    substRealMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) F = G
theorem IsGL2REquiv_def (F G : MvPolynomial (Fin 2) ℂ) :
    IsGL2REquiv F G ↔ ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℝ,
      substRealMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) F = G := by rfl
/-- `IsGL2REquiv` is reflexive. -/
theorem IsGL2REquiv.refl (F : MvPolynomial (Fin 2) ℂ) : IsGL2REquiv F F :=
  ⟨1, substRealMatrix_one F⟩
/-- `IsGL2REquiv` is symmetric. -/
theorem IsGL2REquiv.symm {F G : MvPolynomial (Fin 2) ℂ} (h : IsGL2REquiv F G) :
    IsGL2REquiv G F := by
  obtain ⟨M, rfl⟩ := h; exact ⟨M⁻¹, by
    rw [← substRealMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, substRealMatrix_one]⟩
/-- `IsGL2REquiv` is transitive. -/
theorem IsGL2REquiv.trans {F G H : MvPolynomial (Fin 2) ℂ} (hFG : IsGL2REquiv F G)
    (hGH : IsGL2REquiv G H) : IsGL2REquiv F H := by
  obtain ⟨M, rfl⟩ := hFG; obtain ⟨N, rfl⟩ := hGH; exact ⟨M * N, substRealMatrix_mul _ _ F⟩

/-- Scaling a homogeneous binary form `F` of degree `n ≥ 1` by nonzero `c ∈ ℂ` scales
`fundamentalAreaENNReal` by `‖c‖ ^ (-2 / n)`. -/
theorem fundamentalAreaENNReal_smul {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) {c : ℂ} (hc : c ≠ 0) :
    fundamentalAreaENNReal (c • F) =
      ENNReal.ofReal (‖c‖ ^ (-(2 / (n : ℝ)))) * fundamentalAreaENNReal F := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let s : ℝ := ‖c‖ ^ (1 / (n : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hc_pos _
  have hsn : s ^ n = ‖c‖ := by
    rw [← Real.rpow_natCast s n, ← Real.rpow_mul hc_pos.le, one_div_mul_cancel hn_pos.ne',
      Real.rpow_one]
  let M : Matrix (Fin 2) (Fin 2) ℝ := s • 1
  have hdet : M.det = s ^ 2 := by simp [M, sq]
  have hreg : fundamentalRegion (c • F) = fundamentalRegion (substRealMatrix M F) := by
    ext ⟨x, y⟩
    have hpt : (M 0 0 * x + M 0 1 * y, M 1 0 * x + M 1 1 * y) = s • (x, y) := by ext <;> simp [M]
    simp only [mem_fundamentalRegion_iff, evalReal_smul, norm_mul, evalReal_substRealMatrix, hpt,
      evalReal_smul_point hF, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hsn]
  rw [fundamentalAreaENNReal_def, hreg, ← fundamentalAreaENNReal_def,
    fundamentalAreaENNReal_substRealMatrix (by rw [hdet]; positivity)]
  congr 2; rw [hdet, abs_of_pos (sq_pos_of_pos hs_pos), ← Real.rpow_natCast s 2,
    ← Real.rpow_mul hc_pos.le, ← Real.rpow_neg hc_pos.le]; congr 1; push_cast; ring
/-- Scaling a homogeneous binary form `F` of degree `n ≥ 1` by nonzero `c ∈ ℂ` scales
`fundamentalArea` by `‖c‖ ^ (-2 / n)`. -/
theorem fundamentalArea_smul {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) {c : ℂ} (hc : c ≠ 0) :
    fundamentalArea (c • F) = ‖c‖ ^ (-(2 / (n : ℝ))) * fundamentalArea F := by
  rw [fundamentalArea_def, fundamentalAreaENNReal_smul hn hF hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg c) _), ← fundamentalArea_def]
/-- Complex scaling invariance of
`ENNReal.ofReal (formHeight F ^ (2 / n)) * fundamentalAreaENNReal F`. -/
theorem formHeight_rpow_mul_fundamentalAreaENNReal_smul {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) {c : ℂ} (hc : c ≠ 0) :
    ENNReal.ofReal (formHeight (c • F) ^ (2 / (n : ℝ))) * fundamentalAreaENNReal (c • F) =
      ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ))) * fundamentalAreaENNReal F := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [formHeight_smul, Real.mul_rpow hc_pos.le (formHeight_nonneg F),
    ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _), fundamentalAreaENNReal_smul hn hF hc]
  calc ENNReal.ofReal (‖c‖ ^ (2 / (n : ℝ))) * ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ))) *
        (ENNReal.ofReal (‖c‖ ^ (-(2 / (n : ℝ)))) * fundamentalAreaENNReal F)
      = (ENNReal.ofReal (‖c‖ ^ (2 / (n : ℝ))) * ENNReal.ofReal (‖c‖ ^ (-(2 / (n : ℝ))))) *
          (ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ))) * fundamentalAreaENNReal F) := by ring
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _),
        ← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
/-- Complex scaling invariance of `formHeight F ^ (2 / n) * fundamentalArea F`. -/
theorem formHeight_rpow_mul_fundamentalArea_smul {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hF : F.IsHomogeneous n) {c : ℂ} (hc : c ≠ 0) :
    formHeight (c • F) ^ (2 / (n : ℝ)) * fundamentalArea (c • F) =
      formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [formHeight_smul, Real.mul_rpow hc_pos.le (formHeight_nonneg F),
    fundamentalArea_smul hn hF hc]
  calc ‖c‖ ^ (2 / (n : ℝ)) * formHeight F ^ (2 / (n : ℝ)) *
        (‖c‖ ^ (-(2 / (n : ℝ))) * fundamentalArea F)
      = (‖c‖ ^ (2 / (n : ℝ)) * ‖c‖ ^ (-(2 / (n : ℝ)))) *
          (formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F) := by ring
    _ = _ := by rw [← Real.rpow_add hc_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- The classical discriminant `D_F` of a complex binary form `F` of degree `n`. -/
noncomputable def binaryFormDiscr (n : ℕ) (F : MvPolynomial (Fin 2) ℂ) : ℂ :=
  if n ≤ 1 then 1 else
    let f : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, 1] F
    if f.natDegree = n then f.discr
    else if f.natDegree + 1 = n then f.leadingCoeff ^ 2 * f.discr else 0
theorem binaryFormDiscr_def (n : ℕ) (F : MvPolynomial (Fin 2) ℂ) :
    binaryFormDiscr n F = if n ≤ 1 then 1 else
      let f : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, 1] F
      if f.natDegree = n then f.discr
      else if f.natDegree + 1 = n then f.leadingCoeff ^ 2 * f.discr else 0 := by rfl

private theorem prod_Ioi_mul_eq_prod_pow {M : Type*} [CommMonoid M] :
    ∀ {m : ℕ} (w : Fin m → M),
      ∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (w j * w k) = (∏ i : Fin m, w i) ^ (m - 1)
  | 0, _ => by simp
  | 1, _ => by
    rw [Fin.prod_univ_one, show Finset.Ioi (0 : Fin 1) = ∅ by ext k; fin_cases k; simp]; simp
  | m + 2, w => by
    rw [Fin.prod_univ_succ]
    have h0 : Finset.Ioi (0 : Fin (m + 2)) = Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext k; simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and]
      exact ⟨fun hk ↦ ⟨k.pred (Fin.pos_iff_ne_zero.mp hk), Fin.succ_pred _ _⟩,
        fun ⟨j, hj⟩ ↦ hj ▸ Fin.succ_pos j⟩
    have hs : ∀ j : Fin (m + 1), Finset.Ioi j.succ =
        (Finset.Ioi j).map ⟨Fin.succ, Fin.succ_injective _⟩ := fun j ↦ by
      ext k; simp only [Finset.mem_Ioi, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun hk ↦ ?_, fun ⟨l, hl, hlk⟩ ↦ hlk ▸ Fin.succ_lt_succ_iff.mpr hl⟩
      have hk0 : k ≠ 0 := Fin.pos_iff_ne_zero.mp ((Fin.succ_pos j).trans hk)
      exact ⟨k.pred hk0, by rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred], Fin.succ_pred k hk0⟩
    simp_rw [hs, Finset.prod_map]
    rw [h0, Finset.prod_map, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; simp only [Function.Embedding.coeFn_mk]
    rw [prod_Ioi_mul_eq_prod_pow (fun j : Fin (m + 1) ↦ w j.succ), Nat.add_sub_cancel]
    let P : M := ∏ i : Fin (m + 1), w i.succ
    rw [show ∏ i : Fin (m + 2), w i = w 0 * P from Fin.prod_univ_succ w]
    change w 0 ^ (m + 1) * P * P ^ m = (w 0 * P) ^ (m + 1); rw [mul_assoc, ← pow_succ', mul_pow]

private theorem prod_Ioi_det_sq_perm {n : ℕ} (γ δ : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    (∏ j : Fin n, ∏ k ∈ Finset.Ioi j, (δ (σ j) * γ (σ k) - δ (σ k) * γ (σ j)) ^ 2) =
      ∏ j : Fin n, ∏ k ∈ Finset.Ioi j, (δ j * γ k - δ k * γ j) ^ 2 := by
  have hsq : ∀ (f : Fin n → Fin n → ℂ), (∏ j : Fin n, ∏ k ∈ Finset.Ioi j, f j k ^ 2) =
      (∏ j : Fin n, ∏ k ∈ Finset.Ioi j, f j k) ^ 2 := fun f ↦ by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_pow _ 2 (f j)
  rw [hsq (fun j k ↦ δ (σ j) * γ (σ k) - δ (σ k) * γ (σ j)),
    hsq (fun j k ↦ δ j * γ k - δ k * γ j),
    σ.prod_Ioi_comp_eq_sign_mul_prod (f := fun j k ↦ δ j * γ k - δ k * γ j) (fun _ _ ↦ by ring),
    mul_pow, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one,
    one_mul]

private theorem aeval_prod_linearForm_of_ne_zero {m : ℕ} (γ : Fin m → ℂ) {δ : Fin m → ℂ}
    (hδ : ∀ i : Fin m, δ i ≠ 0) :
    (MvPolynomial.aeval ![Polynomial.X, 1] (∏ i : Fin m, linearForm (γ i) (δ i)) : ℂ[X]) =
      Polynomial.C (∏ i : Fin m, δ i) * ∏ i : Fin m, (Polynomial.X - Polynomial.C (γ i / δ i)) := by
  simp only [linearForm_def, map_prod, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq, mul_one,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ (hδ i)]

private theorem prod_X_sub_C_discr_scale {m : ℕ} (hm : 1 ≤ m) (γ δ : Fin m → ℂ)
    (hδ : ∀ i : Fin m, δ i ≠ 0) :
    (∏ i : Fin m, δ i) ^ (2 * m - 2) *
        (∏ i : Fin m, (Polynomial.X - Polynomial.C (γ i / δ i))).discr =
      ∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (δ j * γ k - δ k * γ j) ^ 2 := by
  rw [Polynomial.discr_prod_X_sub_C]
  have hw := prod_Ioi_mul_eq_prod_pow (fun i : Fin m ↦ (δ i) ^ 2); simp only [← mul_pow] at hw
  have hexp : (∏ i : Fin m, δ i) ^ (2 * m - 2) =
      ∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (δ j * δ k) ^ 2 := by
    rw [hw, Finset.prod_pow, ← pow_mul]; congr 1; omega
  rw [hexp, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← mul_pow, show δ j * δ k * (γ j / δ j - γ k / δ k) = -(δ j * γ k - δ k * γ j) by
    field_simp [hδ j, hδ k]; ring, neg_sq]

private theorem binaryFormDiscr_prod_linearForm_of_card_one {m : ℕ} (γ δ : Fin (m + 2) → ℂ)
    (hfac0 : ∀ i : Fin (m + 2), linearForm (γ i) (δ i) ≠ 0) {i₀ : Fin (m + 2)}
    (hi₀_eq : Finset.univ.filter (fun i : Fin (m + 2) ↦ δ i = 0) = {i₀}) :
    binaryFormDiscr (m + 2) (∏ k : Fin (m + 2), linearForm (γ k) (δ k)) =
      ∏ j : Fin (m + 2), ∏ k ∈ Finset.Ioi j, (δ j * γ k - δ k * γ j) ^ 2 := by
  let S₀ : Finset (Fin (m + 2)) := Finset.univ.filter (fun i ↦ δ i = 0)
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap i₀ (Fin.last (m + 1))
  let γ' : Fin (m + 2) → ℂ := fun k ↦ γ (σ k)
  let δ' : Fin (m + 2) → ℂ := fun k ↦ δ (σ k)
  rw [(Equiv.Perm.prod_comp σ Finset.univ (fun k ↦ linearForm (γ k) (δ k)) (by simp)).symm,
    ← prod_Ioi_det_sq_perm γ δ σ]
  have hi₀_mem : i₀ ∈ S₀ := by dsimp [S₀]; rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
  have hδ'_last : δ' (Fin.last (m + 1)) = 0 := by
    simp only [δ', σ, Equiv.swap_apply_right]; exact (Finset.mem_filter.mp hi₀_mem).2
  have hγ'_last : γ' (Fin.last (m + 1)) ≠ 0 := fun h0 ↦
    hfac0 i₀ (linearForm_eq_zero_iff.mpr ⟨by simpa [γ', σ] using h0,
      by simpa [δ', σ] using hδ'_last⟩)
  have hδ'_cast : ∀ p : Fin (m + 1), δ' p.castSucc ≠ 0 := fun p hp0 ↦ by
    have hmem : σ p.castSucc ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩
    dsimp [S₀] at hmem; rw [hi₀_eq, Finset.mem_singleton] at hmem
    exact p.castSucc_lt_last.ne
      (σ.injective (hmem.trans (Equiv.swap_apply_right i₀ (Fin.last (m + 1))).symm))
  let c : ℂ := -γ' (Fin.last (m + 1)) * ∏ p : Fin (m + 1), δ' p.castSucc
  have hc0 : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hγ'_last)
    (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hδ'_cast p)
  have hf_eq : (MvPolynomial.aeval ![Polynomial.X, 1]
      (∏ k : Fin (m + 2), linearForm (γ' k) (δ' k)) : ℂ[X]) = Polynomial.C c *
        ∏ p : Fin (m + 1), (Polynomial.X - Polynomial.C (γ' p.castSucc / δ' p.castSucc)) := by
    rw [Fin.prod_univ_castSucc, map_mul,
      aeval_prod_linearForm_of_ne_zero (fun p ↦ γ' p.castSucc) hδ'_cast,
      show (MvPolynomial.aeval ![Polynomial.X, 1]
        (linearForm (γ' (Fin.last (m + 1))) (δ' (Fin.last (m + 1)))) : ℂ[X]) =
        Polynomial.C (-γ' (Fin.last (m + 1))) by simp [linearForm_def, hδ'_last]]
    simp only [c, map_mul]; ring
  have hg_deg : (∏ p : Fin (m + 1),
      (Polynomial.X - Polynomial.C (γ' p.castSucc / δ' p.castSucc))).natDegree = m + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hf_deg : (MvPolynomial.aeval ![Polynomial.X, 1]
      (∏ k : Fin (m + 2), linearForm (γ' k) (δ' k)) : ℂ[X]).natDegree = m + 1 := by
    rw [hf_eq, Polynomial.natDegree_C_mul hc0, hg_deg]
  have hf_lc : (MvPolynomial.aeval ![Polynomial.X, 1]
      (∏ k : Fin (m + 2), linearForm (γ' k) (δ' k)) : ℂ[X]).leadingCoeff = c := by
    rw [hf_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).leadingCoeff,
      mul_one]
  rw [binaryFormDiscr_def]; dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by rw [hf_deg]; omega),
    ite_eq_left_iff.mpr fun h ↦ absurd (by rw [hf_deg] : _ + 1 = m + 2) h,
    hf_lc, hf_eq, TauCeti.discr_C_mul c hc0, hg_deg, ← mul_assoc, ← pow_add,
    show 2 + (2 * (m + 1) - 2) = 2 * (m + 1) by omega]
  have hc2 : c ^ (2 * (m + 1)) =
      (∏ p : Fin (m + 1), (δ' p.castSucc * γ' (Fin.last (m + 1))) ^ 2) *
        (∏ p : Fin (m + 1), δ' p.castSucc) ^ (2 * (m + 1) - 2) := by
    have h1 : c ^ (2 * (m + 1)) =
        ((γ' (Fin.last (m + 1)) ^ 2) ^ (m + 1) * ∏ p : Fin (m + 1), δ' p.castSucc ^ 2) *
          (∏ p : Fin (m + 1), δ' p.castSucc) ^ (2 * m) := by
      dsimp [c]; rw [mul_pow, pow_mul (-γ' (Fin.last (m + 1))) 2 (m + 1), neg_sq,
        show 2 * (m + 1) = 2 + 2 * m by ring,
        pow_add (∏ p : Fin (m + 1), δ' p.castSucc) 2 (2 * m), ← Finset.prod_pow, mul_assoc]
    have h2 : (γ' (Fin.last (m + 1)) ^ 2) ^ (m + 1) * (∏ p : Fin (m + 1), δ' p.castSucc ^ 2) =
        ∏ p : Fin (m + 1), (δ' p.castSucc * γ' (Fin.last (m + 1))) ^ 2 := by
      simp [mul_pow, Finset.prod_mul_distrib, mul_comm]
    rw [h1, h2, show 2 * (m + 1) - 2 = 2 * m by omega]
  rw [hc2, mul_assoc, prod_X_sub_C_discr_scale (by omega) (fun p ↦ γ' p.castSucc)
    (fun p ↦ δ' p.castSucc) hδ'_cast]
  conv_rhs => rw [Fin.prod_univ_castSucc]
  rw [show Finset.Ioi (Fin.last (m + 1)) = ∅ by ext k; simp [Fin.le_last],
    Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  let emb : Fin (m + 1) ↪ Fin (m + 2) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have hIoi_cast : Finset.Ioi p.castSucc =
      insert (Fin.last (m + 1)) ((Finset.Ioi p).map emb) := by
    ext k; simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    rcases Fin.eq_castSucc_or_eq_last k with ⟨q, rfl⟩ | rfl
    · simp [Fin.castSucc_lt_castSucc_iff, q.castSucc_lt_last.ne]
    · simp [p.castSucc_lt_last]
  have hnotMem : Fin.last (m + 1) ∉ (Finset.Ioi p).map emb := fun hm ↦ by
    obtain ⟨q, -, hq⟩ := Finset.mem_map.mp hm; exact q.castSucc_lt_last.ne hq
  rw [hIoi_cast, Finset.prod_insert hnotMem, Finset.prod_map]
  dsimp [γ', δ'] at hδ'_last ⊢; simp [emb, hδ'_last]

/-- Classical root-determinant formula for `binaryFormDiscr` on `∏ k, (δ k X₀ - γ k X₁)`. -/
theorem binaryFormDiscr_prod_linearForm {n : ℕ} (γ δ : Fin n → ℂ) :
    binaryFormDiscr n (∏ k : Fin n, linearForm (γ k) (δ k)) =
      ∏ j : Fin n, ∏ k ∈ Finset.Ioi j, (δ j * γ k - δ k * γ j) ^ 2 := by
  classical
  rcases le_or_gt n 1 with hn1 | hn1
  · rw [binaryFormDiscr_def, ite_eq_left_iff.mpr fun h ↦ absurd hn1 h]
    interval_cases n; · simp
    rw [Fin.prod_univ_one, show Finset.Ioi (0 : Fin 1) = ∅ by ext k; fin_cases k; simp]; simp
  have hn_not_le : ¬ n ≤ 1 := not_le.mpr hn1
  by_cases hF0 : (∏ k : Fin n, linearForm (γ k) (δ k)) = 0
  · obtain ⟨i₀, -, hi₀⟩ := Finset.prod_eq_zero_iff.mp hF0
    obtain ⟨hγ0, hδ0⟩ := linearForm_eq_zero_iff.mp hi₀
    rw [hF0, binaryFormDiscr_def]
    simp only [hn_not_le, ↓reduceIte, map_zero, Polynomial.natDegree_zero,
      show ¬ (0 : ℕ) = n by omega, show ¬ (0 : ℕ) + 1 = n by omega]; symm
    obtain ⟨m, hm_ne⟩ : ∃ m : Fin n, m ≠ i₀ := by
      by_cases h0 : i₀.val = 0
      · exact ⟨⟨1, hn1⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩
    rcases lt_or_gt_of_ne hm_ne with hlt | hlt
    · exact Finset.prod_eq_zero (Finset.mem_univ m)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hγ0, hδ0]))
    · exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hγ0, hδ0]))
  have hfac0 : ∀ i : Fin n, linearForm (γ i) (δ i) ≠ 0 := fun i hi ↦
    hF0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun i ↦ δ i = 0)
  rcases eq_or_ne S₀.card 0 with hS0_0 | hS0_ne0
  · have hδ_ne : ∀ i : Fin n, δ i ≠ 0 := fun i h0 ↦ by
      have : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
      rw [Finset.card_eq_zero.mp hS0_0] at this; simp at this
    have hc0 : (∏ i : Fin n, δ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hδ_ne i
    have hf_eq := aeval_prod_linearForm_of_ne_zero γ hδ_ne
    have hg_deg : (∏ i : Fin n, (Polynomial.X - Polynomial.C (γ i / δ i))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp
    have hdeg : (MvPolynomial.aeval ![Polynomial.X, 1]
        (∏ k : Fin n, linearForm (γ k) (δ k)) : ℂ[X]).natDegree = n := by
      rw [hf_eq, Polynomial.natDegree_C_mul hc0, hg_deg]
    rw [binaryFormDiscr_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn_not_le,
      ite_eq_left_iff.mpr fun h ↦ absurd hdeg h, hf_eq, TauCeti.discr_C_mul _ hc0, hg_deg,
      prod_X_sub_C_discr_scale (by omega) γ δ hδ_ne]
  · rcases eq_or_ne S₀.card 1 with hS0_1 | hS0_gt1
    · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hS0_1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact binaryFormDiscr_prod_linearForm_of_card_one γ δ hfac0 hi₀_eq
    · let S₁ : Finset (Fin n) := Finset.univ.filter (fun i ↦ ¬ δ i = 0)
      have hS1_card : S₁.card + 2 ≤ n := by
        have hsum := Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ δ i = 0)
          (s := Finset.univ)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        change S₀.card + S₁.card = n at hsum; omega
      have hf_deg_le : (MvPolynomial.aeval ![Polynomial.X, 1]
          (∏ k : Fin n, linearForm (γ k) (δ k)) : ℂ[X]).natDegree ≤ S₁.card := by
        rw [map_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin n ↦ δ i = 0)]
        refine Polynomial.natDegree_mul_le.trans ?_
        have hc : (∏ i ∈ S₀, MvPolynomial.aeval ![Polynomial.X, 1] (linearForm (γ i) (δ i)) :
            ℂ[X]) = Polynomial.C (∏ i ∈ S₀, -γ i) := by
          rw [map_prod]; exact Finset.prod_congr rfl fun i hi ↦ by
            simp [linearForm_def, (Finset.mem_filter.mp hi).2]
        rw [hc, Polynomial.natDegree_C, zero_add]
        refine (Polynomial.natDegree_prod_le S₁ _).trans ?_
        simpa using Finset.sum_le_card_nsmul S₁ _ 1 fun i _ ↦
          (isHomogeneous_linearForm (γ i) (δ i)).natDegree_aeval_le fun j ↦ by fin_cases j <;> simp
      rw [binaryFormDiscr_def]; dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn_not_le,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; symm
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S₀.card)
      have hδa : δ a = 0 := (Finset.mem_filter.mp ha).2
      have hδb : δ b = 0 := (Finset.mem_filter.mp hb).2
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact Finset.prod_eq_zero (Finset.mem_univ a)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hδa, hδb]))
      · exact Finset.prod_eq_zero (Finset.mem_univ b)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by simp [hδa, hδb]))

private theorem sum_card_Ioi_fin (n : ℕ) :
    ∑ j : Fin n, (Finset.Ioi j).card = n * (n - 1) / 2 := by
  simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ n - 1 - i]
  rw [Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id]
/-- Scaling a homogeneous binary form `F` of degree `n ≥ 1` by `c ∈ ℂ` scales `binaryFormDiscr n`
by `c ^ (2 * n - 2)`. -/
theorem binaryFormDiscr_smul {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (c : ℂ) :
    binaryFormDiscr n (c • F) = c ^ (2 * n - 2) * binaryFormDiscr n F := by
  obtain ⟨γ, δ, rfl⟩ := exists_linearForm_prod hn hF
  rcases eq_or_lt_of_le hn with rfl | hn2; · simp [binaryFormDiscr_def]
  let i₀ : Fin n := ⟨0, hn⟩
  let γ' : Fin n → ℂ := fun i ↦ if i = i₀ then c * γ i else γ i
  let δ' : Fin n → ℂ := fun i ↦ if i = i₀ then c * δ i else δ i
  have her : ∏ k ∈ Finset.univ.erase i₀, linearForm (γ' k) (δ' k) =
      ∏ k ∈ Finset.univ.erase i₀, linearForm (γ k) (δ k) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [γ', δ', Finset.ne_of_mem_erase hk]
  have hsmul : c • ∏ k : Fin n, linearForm (γ k) (δ k) =
      ∏ k : Fin n, linearForm (γ' k) (δ' k) := by
    rw [MvPolynomial.smul_eq_C_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀),
      ← Finset.prod_erase_mul _ (fun k ↦ linearForm (γ' k) (δ' k)) (Finset.mem_univ i₀), her]
    simp only [γ', δ', ↓reduceIte, ← C_mul_linearForm]; ring
  rw [hsmul, binaryFormDiscr_prod_linearForm, binaryFormDiscr_prod_linearForm]
  have hstep : ∀ j : Fin n, ∏ k ∈ Finset.Ioi j, (δ' j * γ' k - δ' k * γ' j) ^ 2 =
      (if j = i₀ then c ^ (2 * (n - 1)) else 1) *
        ∏ k ∈ Finset.Ioi j, (δ j * γ k - δ k * γ j) ^ 2 := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; have hcard : (Finset.Ioi i₀).card = n - 1 := by simp [i₀]
      have hterm : ∀ k ∈ Finset.Ioi i₀,
          (δ' i₀ * γ' k - δ' k * γ' i₀) ^ 2 = c ^ 2 * (δ i₀ * γ k - δ k * γ i₀) ^ 2 := fun k hk ↦ by
        simp only [γ', δ', ↓reduceIte, (Finset.mem_Ioi.mp hk).ne']; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard,
        ← pow_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, one_mul]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ i₀ :=
        (lt_of_le_of_lt (Fin.le_def.mpr (Nat.zero_le j.val)) (Finset.mem_Ioi.mp hk)).ne'
      simp [γ', δ', hj, hk_ne]
  rw [Finset.prod_congr rfl fun j _ ↦ hstep j, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i₀) h,
    show 2 * (n - 1) = 2 * n - 2 by omega]

/-- Under linear substitution by `M : Matrix (Fin 2) (Fin 2) ℝ`, `binaryFormDiscr n` transforms by
`(det M) ^ (n * (n - 1))`. -/
theorem binaryFormDiscr_substRealMatrix {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    binaryFormDiscr n (substRealMatrix M F) =
      (M.det : ℂ) ^ (n * (n - 1)) * binaryFormDiscr n F := by
  obtain ⟨γ, δ, rfl⟩ := exists_linearForm_prod hn hF
  rw [show substRealMatrix M (∏ k : Fin n, linearForm (γ k) (δ k)) =
      ∏ k : Fin n, linearForm ((M 1 1 : ℂ) * γ k - (M 0 1 : ℂ) * δ k)
        ((M 0 0 : ℂ) * δ k - (M 1 0 : ℂ) * γ k) by
    rw [substRealMatrix_def, map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ substRealMatrix_linearForm M (γ k) (δ k),
    binaryFormDiscr_prod_linearForm, binaryFormDiscr_prod_linearForm]
  have hdetC : (M.det : ℂ) = (M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ) := by
    simp [Matrix.det_fin_two]
  have hpair : ∀ j k : Fin n,
      ((((M 0 0 : ℂ) * δ j - (M 1 0 : ℂ) * γ j) * ((M 1 1 : ℂ) * γ k - (M 0 1 : ℂ) * δ k) -
          ((M 0 0 : ℂ) * δ k - (M 1 0 : ℂ) * γ k) *
            ((M 1 1 : ℂ) * γ j - (M 0 1 : ℂ) * δ j)) ^ 2) =
        (M.det : ℂ) ^ 2 * (δ j * γ k - δ k * γ j) ^ 2 := fun j k ↦ by rw [hdetC]; ring
  simp_rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
    sum_card_Ioi_fin, ← pow_mul, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]

end Papers.arxiv_2212_08752
