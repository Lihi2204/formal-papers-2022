module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. K. Vamsi, C. Bishal Chhetri, D. Bhanu
   Prakash, Seshasainath Ch., D. Surabhi Pandey, "A Mathematical Modeling Study of COVID-19 With
   Reference to Immigration from Urban to Rural Population", arXiv:2205.05618,
   https://arxiv.org/abs/2205.05618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.Compartmental

import TauCeti.Analysis.ODE.ScalarComparison

/-!
# SEIR Immigration Multi-Compartment Model: Formulation, Positivity, and Boundedness

Formalization of Chapter 2, Sections 2.1 and 2.2 of Vamsi et al., *A Mathematical Modeling Study
of COVID-19 With Reference to Immigration from Urban to Rural Population* (`arXiv:2205.05618`).

## Main declarations

- **State & parameters**: `Compartment`, `instFintypeCompartment`, `card_compartment`,
  `sum_compartment`, `totalPop`, `mkState`, `totalPop_mkState`, `mkState_eta`,
  `norm_le_sum_abs_compartment`, `mem_nonnegOrthant_iff_coords`, `coord_le_totalPop_of_nonneg`,
  `Params`, `Params.IsBiological`, `Params.IsPos`, `Params.minDeathRate`, `Params.maxDeathRate`,
  `Params.maxDecayRate`, `paperParams`, `paperBaselineParams`.
- **Vector field & Section 2.2**: `seirFieldFixedN`, `seirField`, `sum_seirFieldFixedN`,
  `sum_seirField`, `exists_lipschitz_seirField_slab`, `posPopRegion`, `isOpen_posPopRegion`,
  `IsSEIRSolOn`, `IsGlobalSEIRSol`, `seirField_inward`, `seirField_coord_lower_bound`,
  `seirSolOn_mem_nonnegOrthant`, `globalSEIRSol_mem_nonnegOrthant`, `seirSolOn_coord_ge_mul_exp`,
  `seirSolOn_pos`, `globalSEIRSol_coord_ge_mul_exp`, `globalSEIRSol_pos`,
  `hasDerivWithinAt_totalPop_seirSolOn`, `totalPop_seirSolOn_le`, `totalPop_seirSolOn_ge`,
  `totalPop_seirSolOn_ge_mul_exp`, `eventually_totalPop_le_globalSEIRSol`,
  `limsup_totalPop_le_globalSEIRSol`, `feasibleRegion`, `posFeasibleRegion`,
  `isCompact_feasibleRegion`, `seirSolOn_mem_feasibleRegion`, `globalSEIRSol_mem_posFeasibleRegion`.
- **Witnesses**: `paperBaselineInitialState`, `paperBaselineInitialState_mem_posFeasibleRegion`,
  `seirField_Iu_ne_Ir_of_ne`, `erratum_sec2equ8_lhs_discrepancy`.

## Source correspondence & discrepancies

- `Chapters/chapter02.tex` (Sections 2.1–2.2, Eqs. (2.1.1)–(2.1.9)),
  `Chapters/chapter04.tex` (Table 4.2, Section 4.2.1).
- Source discrepancies: Eq. (2.1.8) prints `dI_u/dt` instead of `dI_r/dt`
  (witnessed by `erratum_sec2equ8_lhs_discrepancy`).
- Formalization notes: Section 2.2 boundary inequalities cover all nine compartments; the
  unsubscripted decay rate `\mu` in Section 2.2 is formalized sharply as
  `Params.minDeathRate = min μc d₁`.
-/

public section

namespace Papers.arxiv_2205_05618

open Filter Function Metric Real Set
open scoped RealInnerProductSpace Topology
/-! ## 1. Compartments and State Space -/
section StateSpace
/-- Nine population compartments: urban (`Su, Eu, Iu, Ru`), rural quarantined (`Qr`), and
rural (`Sr, Er, Ir, Rr`). -/
inductive Compartment | Su | Eu | Iu | Ru | Qr | Sr | Er | Ir | Rr
  deriving DecidableEq, Repr
/-- Enumeration of all nine population compartments. -/
instance instFintypeCompartment : Fintype Compartment where
  elems := {.Su, .Eu, .Iu, .Ru, .Qr, .Sr, .Er, .Ir, .Rr}
  complete c := by cases c <;> simp
/-- There are nine population compartments. -/
theorem card_compartment : Fintype.card Compartment = 9 := rfl
/-- Expansion of a finite sum over `Compartment`. -/
theorem sum_compartment {α : Type*} [AddCommMonoid α] (f : Compartment → α) : (∑ c, f c) =
    f .Su + f .Eu + f .Iu + f .Ru + f .Qr + f .Sr + f .Er + f .Ir + f .Rr := by
  change Finset.sum {.Su, .Eu, .Iu, .Ru, .Qr, .Sr, .Er, .Ir, .Rr} f = _
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, add_assoc]
/-- Total population `N(x) = ∑ c, x c` across all nine compartments. -/
noncomputable def totalPop (x : EuclideanSpace ℝ Compartment) : ℝ := ∑ c : Compartment, x c
/-- Defining equality for `totalPop`. -/
theorem totalPop_def (x : EuclideanSpace ℝ Compartment) : totalPop x = ∑ c : Compartment, x c := by
  rfl
@[simp, grind =] theorem totalPop_zero : totalPop 0 = 0 := by simp [totalPop_def]
@[simp, grind =] theorem totalPop_add (x y : EuclideanSpace ℝ Compartment) :
    totalPop (x + y) = totalPop x + totalPop y := by simp [totalPop_def, Finset.sum_add_distrib]
@[simp, grind =] theorem totalPop_sub (x y : EuclideanSpace ℝ Compartment) :
    totalPop (x - y) = totalPop x - totalPop y := by simp [totalPop_def, Finset.sum_sub_distrib]
@[simp, grind =] theorem totalPop_smul (r : ℝ) (x : EuclideanSpace ℝ Compartment) :
    totalPop (r • x) = r * totalPop x := by simp [totalPop_def, Finset.mul_sum]
/-- Total population is continuous on `EuclideanSpace ℝ Compartment`. -/
theorem continuous_totalPop : Continuous totalPop := by
  change Continuous (fun x : EuclideanSpace ℝ Compartment ↦ ∑ c : Compartment, x c)
  have hproj (c : Compartment) : Continuous (fun x : EuclideanSpace ℝ Compartment ↦ x c) :=
    (EuclideanSpace.proj c).continuous
  fun_prop
/-- Construct a state vector in order `(Su, Eu, Iu, Ru, Qr, Sr, Er, Ir, Rr)`. -/
def mkState (su eu iu ru qr sr er ir rr : ℝ) : EuclideanSpace ℝ Compartment :=
  WithLp.toLp 2 fun c ↦ match c with
    | .Su => su | .Eu => eu | .Iu => iu | .Ru => ru | .Qr => qr
    | .Sr => sr | .Er => er | .Ir => ir | .Rr => rr
/-- Defining equality for `mkState`. -/
theorem mkState_def (su eu iu ru qr sr er ir rr : ℝ) :
    mkState su eu iu ru qr sr er ir rr = WithLp.toLp 2 fun c ↦ match c with
      | .Su => su | .Eu => eu | .Iu => iu | .Ru => ru | .Qr => qr
      | .Sr => sr | .Er => er | .Ir => ir | .Rr => rr := by rfl
section MkStateEval
variable (su eu iu ru qr sr er ir rr : ℝ)
@[simp, grind =] theorem mkState_Su : mkState su eu iu ru qr sr er ir rr .Su = su := by rfl
@[simp, grind =] theorem mkState_Eu : mkState su eu iu ru qr sr er ir rr .Eu = eu := by rfl
@[simp, grind =] theorem mkState_Iu : mkState su eu iu ru qr sr er ir rr .Iu = iu := by rfl
@[simp, grind =] theorem mkState_Ru : mkState su eu iu ru qr sr er ir rr .Ru = ru := by rfl
@[simp, grind =] theorem mkState_Qr : mkState su eu iu ru qr sr er ir rr .Qr = qr := by rfl
@[simp, grind =] theorem mkState_Sr : mkState su eu iu ru qr sr er ir rr .Sr = sr := by rfl
@[simp, grind =] theorem mkState_Er : mkState su eu iu ru qr sr er ir rr .Er = er := by rfl
@[simp, grind =] theorem mkState_Ir : mkState su eu iu ru qr sr er ir rr .Ir = ir := by rfl
@[simp, grind =] theorem mkState_Rr : mkState su eu iu ru qr sr er ir rr .Rr = rr := by rfl
end MkStateEval
/-- Total population of a state constructed via `mkState`. -/
@[simp, grind =] theorem totalPop_mkState (su eu iu ru qr sr er ir rr : ℝ) :
    totalPop (mkState su eu iu ru qr sr er ir rr) =
      su + eu + iu + ru + qr + sr + er + ir + rr := by rw [totalPop_def, sum_compartment]; rfl
/-- Eta expansion of any state vector in terms of `mkState`. -/
theorem mkState_eta (x : EuclideanSpace ℝ Compartment) :
    mkState (x .Su) (x .Eu) (x .Iu) (x .Ru) (x .Qr) (x .Sr) (x .Er) (x .Ir) (x .Rr) = x := by
  ext c; cases c <;> rfl
/-- Euclidean norm is bounded above by the `l¹` sum of coordinate absolute values. -/
theorem norm_le_sum_abs_compartment (x : EuclideanSpace ℝ Compartment) :
    ‖x‖ ≤ ∑ c : Compartment, |x c| := by
  rw [← sq_le_sq₀ (norm_nonneg x) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum fun c _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, sq])
  rw [← sq_abs (x c), sq]; exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun d _ ↦ abs_nonneg (x d)) (Finset.mem_univ c)) (abs_nonneg (x c))
/-- Every coordinate absolute value is bounded above by the Euclidean norm. -/
theorem abs_coord_le_norm (x : EuclideanSpace ℝ Compartment) (c : Compartment) : |x c| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x c
/-- Coordinatewise expansion of membership in `ODE.nonnegOrthant Compartment`. -/
theorem mem_nonnegOrthant_iff_coords (x : EuclideanSpace ℝ Compartment) :
    x ∈ ODE.nonnegOrthant Compartment ↔ 0 ≤ x .Su ∧ 0 ≤ x .Eu ∧ 0 ≤ x .Iu ∧ 0 ≤ x .Ru ∧
      0 ≤ x .Qr ∧ 0 ≤ x .Sr ∧ 0 ≤ x .Er ∧ 0 ≤ x .Ir ∧ 0 ≤ x .Rr :=
  ⟨fun h ↦ ⟨h .Su, h .Eu, h .Iu, h .Ru, h .Qr, h .Sr, h .Er, h .Ir, h .Rr⟩,
    fun h c ↦ by cases c <;> tauto⟩
/-- Every compartment of a nonnegative state is bounded above by the total population. -/
theorem coord_le_totalPop_of_nonneg {x : EuclideanSpace ℝ Compartment}
    (hx : x ∈ ODE.nonnegOrthant Compartment) (c : Compartment) : x c ≤ totalPop x :=
  Finset.single_le_sum (fun d _ ↦ hx d) (Finset.mem_univ c)
end StateSpace

/-! ## 2. Model Parameters and Baseline Regimes -/

section Parameters

/-- Parameters of the nine-compartment urban-rural SEIR immigration model. -/
@[ext] structure Params where
  /-- Constant recruitment (birth) rate entering `Su`. -/ b₁ : ℝ
  /-- Standard-incidence disease transmission rate. -/ β : ℝ
  /-- Natural death rate across non-quarantined compartments. -/ μc : ℝ
  /-- Urban-to-rural immigration rate for `Su` and `Eu`. -/ m : ℝ
  /-- Quarantined fraction of immigrants (`0 ≤ p ≤ 1`). -/ p : ℝ
  /-- Incubation progression rate from exposed to infected. -/ k : ℝ
  /-- Recovery rate from infected to recovered. -/ γ : ℝ
  /-- Disease-induced death rate of the rural quarantined compartment `Qr`. -/ d₁ : ℝ

namespace Params

/-- Biological admissibility: nonnegative rates, `p ∈ [0, 1]`, and `0 < μ_c`, `0 < d₁`. -/
@[expose] def IsBiological (params : Params) : Prop :=
  0 ≤ params.b₁ ∧ 0 ≤ params.β ∧ 0 < params.μc ∧ 0 ≤ params.m ∧
    0 ≤ params.p ∧ params.p ≤ 1 ∧ 0 ≤ params.k ∧ 0 ≤ params.γ ∧ 0 < params.d₁
/-- Defining equality for `Params.IsBiological`. -/
theorem isBiological_def (params : Params) : params.IsBiological =
    (0 ≤ params.b₁ ∧ 0 ≤ params.β ∧ 0 < params.μc ∧ 0 ≤ params.m ∧
      0 ≤ params.p ∧ params.p ≤ 1 ∧ 0 ≤ params.k ∧ 0 ≤ params.γ ∧ 0 < params.d₁) := by rfl
@[grind =] theorem isBiological_iff {params : Params} : params.IsBiological ↔
    0 ≤ params.b₁ ∧ 0 ≤ params.β ∧ 0 < params.μc ∧ 0 ≤ params.m ∧
      0 ≤ params.p ∧ params.p ≤ 1 ∧ 0 ≤ params.k ∧ 0 ≤ params.γ ∧ 0 < params.d₁ := by
  exact Iff.rfl
/-- Strict positivity: positive `b₁, β, μ_c, k, γ, d₁`, nonnegative `m`, and `0 ≤ p ≤ 1`. -/
@[expose] def IsPos (params : Params) : Prop :=
  0 < params.b₁ ∧ 0 < params.β ∧ 0 < params.μc ∧ 0 ≤ params.m ∧
    0 ≤ params.p ∧ params.p ≤ 1 ∧ 0 < params.k ∧ 0 < params.γ ∧ 0 < params.d₁
/-- Defining equality for `Params.IsPos`. -/
theorem isPos_def (params : Params) : params.IsPos =
    (0 < params.b₁ ∧ 0 < params.β ∧ 0 < params.μc ∧ 0 ≤ params.m ∧
      0 ≤ params.p ∧ params.p ≤ 1 ∧ 0 < params.k ∧ 0 < params.γ ∧ 0 < params.d₁) := by rfl
@[grind =] theorem isPos_iff {params : Params} : params.IsPos ↔
    0 < params.b₁ ∧ 0 < params.β ∧ 0 < params.μc ∧ 0 ≤ params.m ∧
      0 ≤ params.p ∧ params.p ≤ 1 ∧ 0 < params.k ∧ 0 < params.γ ∧ 0 < params.d₁ := by
  exact Iff.rfl
/-- Every strictly positive parameter set is biologically admissible. -/
theorem IsPos.isBiological {params : Params} (hp : params.IsPos) : params.IsBiological := by
  exact ⟨hp.1.le, hp.2.1.le, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1.le, hp.2.2.2.2.2.2.2.1.le, hp.2.2.2.2.2.2.2.2⟩
/-- Minimum compartmental death rate `min μ_c d₁`. -/
def minDeathRate (params : Params) : ℝ := min params.μc params.d₁
/-- Defining equality for `Params.minDeathRate`. -/
theorem minDeathRate_def (params : Params) : params.minDeathRate = min params.μc params.d₁ := by rfl
/-- Maximum compartmental death rate `max μ_c d₁`. -/
def maxDeathRate (params : Params) : ℝ := max params.μc params.d₁
/-- Defining equality for `Params.maxDeathRate`. -/
theorem maxDeathRate_def (params : Params) : params.maxDeathRate = max params.μc params.d₁ := by rfl
/-- Upper bound `β + k + γ + μ_c + m + d₁` on per-capita compartmental outflow rates. -/
def maxDecayRate (params : Params) : ℝ :=
  params.β + params.k + params.γ + params.μc + params.m + params.d₁
/-- Defining equality for `Params.maxDecayRate`. -/
theorem maxDecayRate_def (params : Params) : params.maxDecayRate =
    params.β + params.k + params.γ + params.μc + params.m + params.d₁ := by rfl
theorem minDeathRate_le_μc (params : Params) : params.minDeathRate ≤ params.μc := by
  exact min_le_left _ _
theorem minDeathRate_le_d₁ (params : Params) : params.minDeathRate ≤ params.d₁ := by
  exact min_le_right _ _
theorem μc_le_maxDeathRate (params : Params) : params.μc ≤ params.maxDeathRate := by
  exact le_max_left _ _
theorem d₁_le_maxDeathRate (params : Params) : params.d₁ ≤ params.maxDeathRate := by
  exact le_max_right _ _
theorem minDeathRate_le_maxDeathRate (params : Params) :
    params.minDeathRate ≤ params.maxDeathRate := by
  exact (min_le_left _ _).trans (le_max_left _ _)
theorem IsBiological.minDeathRate_pos {params : Params} (hp : params.IsBiological) :
    0 < params.minDeathRate := by
  exact lt_min hp.2.2.1 hp.2.2.2.2.2.2.2.2
theorem IsBiological.maxDeathRate_pos {params : Params} (hp : params.IsBiological) :
    0 < params.maxDeathRate := by
  exact lt_of_lt_of_le hp.2.2.1 (le_max_left _ _)
theorem IsBiological.maxDecayRate_pos {params : Params} (hp : params.IsBiological) :
    0 < params.maxDecayRate := by
  rcases hp with ⟨_, _, _, _, _, _, _, _, _⟩; rw [maxDecayRate_def]; linarith
theorem IsBiological.one_sub_p_nonneg {params : Params} (hp : params.IsBiological) :
    0 ≤ 1 - params.p := by
  exact sub_nonneg.mpr hp.2.2.2.2.2.1
end Params

/-- Table 4.2 parameter values indexed by quarantine fraction `p`. -/
def paperParams (p : ℝ) : Params where
  b₁ := 350; β := 0.00028; μc := 0.0062; m := 0.000182
  p := p; k := 0.1961; γ := 0.0714; d₁ := 0.013
/-- Defining equality for `paperParams`. -/
theorem paperParams_def (p : ℝ) :
    paperParams p = ⟨350, 0.00028, 0.0062, 0.000182, p, 0.1961, 0.0714, 0.013⟩ := by rfl
@[simp, grind =] theorem paperParams_b₁ (p : ℝ) : (paperParams p).b₁ = 350 := by rfl
@[simp, grind =] theorem paperParams_β (p : ℝ) : (paperParams p).β = 0.00028 := by rfl
@[simp, grind =] theorem paperParams_μc (p : ℝ) : (paperParams p).μc = 0.0062 := by rfl
@[simp, grind =] theorem paperParams_m (p : ℝ) : (paperParams p).m = 0.000182 := by rfl
@[simp, grind =] theorem paperParams_p (p : ℝ) : (paperParams p).p = p := by rfl
@[simp, grind =] theorem paperParams_k (p : ℝ) : (paperParams p).k = 0.1961 := by rfl
@[simp, grind =] theorem paperParams_γ (p : ℝ) : (paperParams p).γ = 0.0714 := by rfl
@[simp, grind =] theorem paperParams_d₁ (p : ℝ) : (paperParams p).d₁ = 0.013 := by rfl
/-- `paperParams p` satisfies `Params.IsPos` whenever `0 ≤ p ≤ 1`. -/
theorem paperParams_isPos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (paperParams p).IsPos := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hp0, hp1,
    by norm_num, by norm_num, by norm_num⟩
/-- Baseline parameter set `paperParams (1 / 2)`. -/
noncomputable def paperBaselineParams : Params := paperParams (1 / 2)
/-- Defining equality for `paperBaselineParams`. -/
theorem paperBaselineParams_def : paperBaselineParams = paperParams (1 / 2) := by rfl
/-- `paperBaselineParams` satisfies `Params.IsPos`. -/
theorem paperBaselineParams_isPos : paperBaselineParams.IsPos :=
  paperParams_isPos (by norm_num) (by norm_num)
/-- `paperBaselineParams` satisfies `Params.IsBiological`. -/
theorem paperBaselineParams_isBiological : paperBaselineParams.IsBiological :=
  paperBaselineParams_isPos.isBiological
end Parameters

/-! ## 3. Vector Field, Lipschitz Regularity, and Solution Predicates -/

section VectorField

/-- Fixed-population version of the SEIR immigration vector field with parameter `N`. -/
noncomputable def seirFieldFixedN (params : Params) (N : ℝ)
    (x : EuclideanSpace ℝ Compartment) : EuclideanSpace ℝ Compartment :=
  mkState
    (params.b₁ - params.β * x .Su * x .Iu / N - params.μc * x .Su - params.m * x .Su)
    (params.β * x .Su * x .Iu / N - params.k * x .Eu - params.μc * x .Eu - params.m * x .Eu)
    (params.k * x .Eu - params.γ * x .Iu - params.μc * x .Iu)
    (params.γ * x .Iu - params.μc * x .Ru)
    (params.p * params.m * (x .Su + x .Eu) - params.d₁ * x .Qr)
    ((1 - params.p) * params.m * x .Su - params.β * x .Sr * x .Ir / N - params.μc * x .Sr)
    ((1 - params.p) * params.m * x .Eu + params.β * x .Sr * x .Ir / N -
      params.k * x .Er - params.μc * x .Er)
    (params.k * x .Er - params.γ * x .Ir - params.μc * x .Ir)
    (params.γ * x .Ir - params.μc * x .Rr)
/-- Defining equality for `seirFieldFixedN`. -/
theorem seirFieldFixedN_def (params : Params) (N : ℝ) (x : EuclideanSpace ℝ Compartment) :
    seirFieldFixedN params N x = mkState
      (params.b₁ - params.β * x .Su * x .Iu / N - params.μc * x .Su - params.m * x .Su)
      (params.β * x .Su * x .Iu / N - params.k * x .Eu - params.μc * x .Eu - params.m * x .Eu)
      (params.k * x .Eu - params.γ * x .Iu - params.μc * x .Iu)
      (params.γ * x .Iu - params.μc * x .Ru)
      (params.p * params.m * (x .Su + x .Eu) - params.d₁ * x .Qr)
      ((1 - params.p) * params.m * x .Su - params.β * x .Sr * x .Ir / N - params.μc * x .Sr)
      ((1 - params.p) * params.m * x .Eu + params.β * x .Sr * x .Ir / N -
        params.k * x .Er - params.μc * x .Er)
      (params.k * x .Er - params.γ * x .Ir - params.μc * x .Ir)
      (params.γ * x .Ir - params.μc * x .Rr) := by rfl
section FieldEval
variable (params : Params) (N : ℝ) (x : EuclideanSpace ℝ Compartment)
@[simp, grind =] theorem seirFieldFixedN_Su : seirFieldFixedN params N x .Su =
    params.b₁ - params.β * x .Su * x .Iu / N - params.μc * x .Su - params.m * x .Su := by rfl
@[simp, grind =] theorem seirFieldFixedN_Eu : seirFieldFixedN params N x .Eu =
    params.β * x .Su * x .Iu / N - params.k * x .Eu - params.μc * x .Eu - params.m * x .Eu := by
  rfl
@[simp, grind =] theorem seirFieldFixedN_Iu : seirFieldFixedN params N x .Iu =
    params.k * x .Eu - params.γ * x .Iu - params.μc * x .Iu := by rfl
@[simp, grind =] theorem seirFieldFixedN_Ru : seirFieldFixedN params N x .Ru =
    params.γ * x .Iu - params.μc * x .Ru := by rfl
@[simp, grind =] theorem seirFieldFixedN_Qr : seirFieldFixedN params N x .Qr =
    params.p * params.m * (x .Su + x .Eu) - params.d₁ * x .Qr := by rfl
@[simp, grind =] theorem seirFieldFixedN_Sr : seirFieldFixedN params N x .Sr =
    (1 - params.p) * params.m * x .Su - params.β * x .Sr * x .Ir / N - params.μc * x .Sr := by rfl
@[simp, grind =] theorem seirFieldFixedN_Er : seirFieldFixedN params N x .Er =
    (1 - params.p) * params.m * x .Eu + params.β * x .Sr * x .Ir / N -
      params.k * x .Er - params.μc * x .Er := by rfl
@[simp, grind =] theorem seirFieldFixedN_Ir : seirFieldFixedN params N x .Ir =
    params.k * x .Er - params.γ * x .Ir - params.μc * x .Ir := by rfl
@[simp, grind =] theorem seirFieldFixedN_Rr : seirFieldFixedN params N x .Rr =
    params.γ * x .Ir - params.μc * x .Rr := by rfl
end FieldEval
/-- Vector field of the nine-compartment SEIR immigration ODE system (`N = totalPop x`)
implementing Equations (2.1.1)–(2.1.9) with the eighth equation acting on `.Ir`. -/
noncomputable def seirField (params : Params) (x : EuclideanSpace ℝ Compartment) :
    EuclideanSpace ℝ Compartment := seirFieldFixedN params (totalPop x) x
/-- Defining equality for `seirField`. -/
theorem seirField_def (params : Params) (x : EuclideanSpace ℝ Compartment) :
    seirField params x = seirFieldFixedN params (totalPop x) x := by rfl
section SEIRFieldEval
variable (params : Params) (x : EuclideanSpace ℝ Compartment)
@[simp, grind =] theorem seirField_Su : seirField params x .Su =
    params.b₁ - params.β * x .Su * x .Iu / totalPop x - params.μc * x .Su - params.m * x .Su := by
  rfl
@[simp, grind =] theorem seirField_Eu : seirField params x .Eu =
    params.β * x .Su * x .Iu / totalPop x - params.k * x .Eu -
      params.μc * x .Eu - params.m * x .Eu := by rfl
@[simp, grind =] theorem seirField_Iu : seirField params x .Iu =
    params.k * x .Eu - params.γ * x .Iu - params.μc * x .Iu := by rfl
@[simp, grind =] theorem seirField_Ru : seirField params x .Ru =
    params.γ * x .Iu - params.μc * x .Ru := by rfl
@[simp, grind =] theorem seirField_Qr : seirField params x .Qr =
    params.p * params.m * (x .Su + x .Eu) - params.d₁ * x .Qr := by rfl
@[simp, grind =] theorem seirField_Sr : seirField params x .Sr =
    (1 - params.p) * params.m * x .Su - params.β * x .Sr * x .Ir / totalPop x -
      params.μc * x .Sr := by rfl
@[simp, grind =] theorem seirField_Er : seirField params x .Er =
    (1 - params.p) * params.m * x .Eu + params.β * x .Sr * x .Ir / totalPop x -
      params.k * x .Er - params.μc * x .Er := by rfl
@[simp, grind =] theorem seirField_Ir : seirField params x .Ir =
    params.k * x .Er - params.γ * x .Ir - params.μc * x .Ir := by rfl
@[simp, grind =] theorem seirField_Rr : seirField params x .Rr =
    params.γ * x .Ir - params.μc * x .Rr := by rfl
end SEIRFieldEval
/-- Coordinate sum of `seirFieldFixedN params N x`. -/
theorem sum_seirFieldFixedN (params : Params) (N : ℝ) (x : EuclideanSpace ℝ Compartment) :
    (∑ c : Compartment, seirFieldFixedN params N x c) =
      params.b₁ - params.μc * (totalPop x - x .Qr) - params.d₁ * x .Qr := by
  rw [sum_compartment, totalPop_def, sum_compartment]
  simp only [seirFieldFixedN_Su, seirFieldFixedN_Eu, seirFieldFixedN_Iu, seirFieldFixedN_Ru,
    seirFieldFixedN_Qr, seirFieldFixedN_Sr, seirFieldFixedN_Er, seirFieldFixedN_Ir,
    seirFieldFixedN_Rr]
  ring

/-- Coordinate sum of `seirField params x`. -/
theorem sum_seirField (params : Params) (x : EuclideanSpace ℝ Compartment) :
    (∑ c : Compartment, seirField params x c) =
      params.b₁ - params.μc * (totalPop x - x .Qr) - params.d₁ * x .Qr :=
  sum_seirFieldFixedN params (totalPop x) x

private lemma abs_mul_div_totalPop_sub_le {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    {y z : EuclideanSpace ℝ Compartment} (hyN : ε ≤ totalPop y) (hzN : ε ≤ totalPop z)
    (hyR : ‖y‖ ≤ R) (hzR : ‖z‖ ≤ R) (a b : Compartment) :
    |y a * y b / totalPop y - z a * z b / totalPop z| ≤
      (2 * R / ε + 9 * R ^ 2 / ε ^ 2) * ‖y - z‖ := by
  have hy_pos := hε.trans_le hyN; have hz_pos := hε.trans_le hzN
  have hid : y a * y b / totalPop y - z a * z b / totalPop z =
      ((y a - z a) * y b + z a * (y b - z b)) / totalPop y +
        z a * z b * (totalPop z - totalPop y) / (totalPop y * totalPop z) := by
    field_simp [hy_pos.ne', hz_pos.ne']; ring
  have hN_diff : |totalPop z - totalPop y| ≤ 9 * ‖y - z‖ := by
    rw [← totalPop_sub, totalPop_def]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun c _ ↦ by
      simpa only [norm_sub_rev] using abs_coord_le_norm (z - y) c).trans_eq
      (by simp [card_compartment])
  have hnum1 : |(y a - z a) * y b + z a * (y b - z b)| ≤ 2 * R * ‖y - z‖ := by
    have ha : |y a - z a| * |y b| ≤ ‖y - z‖ * R := by
      simpa only [PiLp.sub_apply] using mul_le_mul (abs_coord_le_norm (y - z) a)
        ((abs_coord_le_norm y b).trans hyR) (abs_nonneg _) (norm_nonneg _)
    have hb : |z a| * |y b - z b| ≤ R * ‖y - z‖ := by
      simpa only [PiLp.sub_apply] using mul_le_mul ((abs_coord_le_norm z a).trans hzR)
        (abs_coord_le_norm (y - z) b) (abs_nonneg _) hR
    calc |(y a - z a) * y b + z a * (y b - z b)|
      _ ≤ |y a - z a| * |y b| + |z a| * |y b - z b| := by
          simpa only [abs_mul] using abs_add_le ((y a - z a) * y b) (z a * (y b - z b))
      _ ≤ 2 * R * ‖y - z‖ := by linarith
  have hnum2 : |z a * z b * (totalPop z - totalPop y)| ≤ 9 * R ^ 2 * ‖y - z‖ := by
    rw [abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul ((abs_coord_le_norm z a).trans hzR)
      ((abs_coord_le_norm z b).trans hzR) (abs_nonneg _) hR) hN_diff (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have h1 : |((y a - z a) * y b + z a * (y b - z b)) / totalPop y| ≤ (2 * R / ε) * ‖y - z‖ := by
    rw [abs_div, abs_of_pos hy_pos]
    exact (div_le_div₀ (by positivity) hnum1 hε hyN).trans_eq (by ring)
  have h2 : |z a * z b * (totalPop z - totalPop y) / (totalPop y * totalPop z)| ≤
      (9 * R ^ 2 / ε ^ 2) * ‖y - z‖ := by
    rw [abs_div, abs_of_pos (mul_pos hy_pos hz_pos)]
    exact (div_le_div₀ (by positivity) hnum2 (pow_pos hε 2)
      (by rw [sq]; exact mul_le_mul hyN hzN hε.le hy_pos.le)).trans_eq (by ring)
  rw [hid]; exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma le_abs_sum4 {x₁ x₂ x₃ x₄ b₁ b₂ b₃ b₄ B N : ℝ} (hN : 0 ≤ N)
    (h₁ : |x₁| ≤ b₁ * N) (h₂ : |x₂| ≤ b₂ * N) (h₃ : |x₃| ≤ b₃ * N) (h₄ : |x₄| ≤ b₄ * N)
    (hb : b₁ + b₂ + b₃ + b₄ ≤ B) : |x₁ + x₂ + x₃ + x₄| ≤ B * N :=
  ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans <| (add_le_add (add_le_add
    (add_le_add h₁ h₂) h₃) h₄).trans (by rw [← add_mul, ← add_mul, ← add_mul]; gcongr)

/-- Explicit global Lipschitz bound for `seirField params` on any norm-bounded slab
`{y | ε ≤ totalPop y ∧ ‖y‖ ≤ R}` (`0 < ε`, `0 ≤ R`). -/
theorem exists_lipschitz_seirField_slab (params : Params) {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    ∃ L ≥ (0 : ℝ), ∀ y z : EuclideanSpace ℝ Compartment,
      ε ≤ totalPop y → ε ≤ totalPop z → ‖y‖ ≤ R → ‖z‖ ≤ R →
        ‖seirField params y - seirField params z‖ ≤ L * ‖y - z‖ := by
  let Q : ℝ := 2 * R / ε + 9 * R ^ 2 / ε ^ 2
  let M : ℝ := |params.β| * Q + |params.μc| + |params.m| + |params.k| + |params.γ| +
    |params.d₁| + |params.p * params.m| + |(1 - params.p) * params.m|
  refine ⟨9 * (2 * M), by positivity, fun y z hyN hzN hyR hzR ↦ ?_⟩
  have hβQ : 0 ≤ |params.β| * Q := by positivity
  have ha1 := abs_nonneg params.μc; have ha2 := abs_nonneg params.m
  have ha3 := abs_nonneg params.k; have ha4 := abs_nonneg params.γ; have ha5 := abs_nonneg params.d₁
  have ha6 := abs_nonneg (params.p * params.m); have ha7 := abs_nonneg ((1 - params.p) * params.m)
  let N := ‖y - z‖; have hN : 0 ≤ N := norm_nonneg _
  let d : Compartment → ℝ := fun c ↦ y c - z c
  let q₁ := params.β * (y .Su * y .Iu / totalPop y - z .Su * z .Iu / totalPop z)
  let q₂ := params.β * (y .Sr * y .Ir / totalPop y - z .Sr * z .Ir / totalPop z)
  have hl (α : ℝ) (c : Compartment) : |α * d c| ≤ |α| * N := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_coord_le_norm (y - z) c) (abs_nonneg α)
  have hn (α : ℝ) (c : Compartment) : |-(α * d c)| ≤ |α| * N := by rw [abs_neg]; exact hl α c
  have h0 : |(0 : ℝ)| ≤ 0 * N := by simp
  have hq (a b : Compartment) : |params.β * (y a * y b / totalPop y - z a * z b / totalPop z)| ≤
      |params.β| * Q * N := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_mul_div_totalPop_sub_le hε hR hyN hzN hyR hzR a b)
      (abs_nonneg _)
  have hqn₁ : |-q₁| ≤ |params.β| * Q * N := (abs_neg q₁).trans_le (hq .Su .Iu)
  have hqn₂ : |-q₂| ≤ |params.β| * Q * N := (abs_neg q₂).trans_le (hq .Sr .Ir)
  have hcoord (c : Compartment) : |seirField params y c - seirField params z c| ≤ 2 * M * N := by
    cases c
    · rw [show seirField params y .Su - seirField params z .Su =
          -q₁ + -(params.μc * d .Su) + -(params.m * d .Su) + 0 by simp [q₁, d]; ring]
      exact le_abs_sum4 hN hqn₁ (hn _ .Su) (hn _ .Su) h0 (by dsimp [M]; linarith)
    · rw [show seirField params y .Eu - seirField params z .Eu = q₁ + -(params.k * d .Eu) +
          -(params.μc * d .Eu) + -(params.m * d .Eu) by simp [q₁, d]; ring]
      exact le_abs_sum4 hN (hq .Su .Iu) (hn _ .Eu) (hn _ .Eu) (hn _ .Eu) (by dsimp [M]; linarith)
    · rw [show seirField params y .Iu - seirField params z .Iu =
          params.k * d .Eu + -(params.γ * d .Iu) + -(params.μc * d .Iu) + 0 by simp [d]; ring]
      exact le_abs_sum4 hN (hl _ .Eu) (hn _ .Iu) (hn _ .Iu) h0 (by dsimp [M]; linarith)
    · rw [show seirField params y .Ru - seirField params z .Ru =
          params.γ * d .Iu + -(params.μc * d .Ru) + 0 + 0 by simp [d]; ring]
      exact le_abs_sum4 hN (hl _ .Iu) (hn _ .Ru) h0 h0 (by dsimp [M]; linarith)
    · rw [show seirField params y .Qr - seirField params z .Qr = params.p * params.m * d .Su +
          params.p * params.m * d .Eu + -(params.d₁ * d .Qr) + 0 by simp [d]; ring]
      exact le_abs_sum4 hN (hl _ .Su) (hl _ .Eu) (hn _ .Qr) h0 (by dsimp [M]; linarith)
    · rw [show seirField params y .Sr - seirField params z .Sr =
          (1 - params.p) * params.m * d .Su + -q₂ + -(params.μc * d .Sr) + 0 by simp [q₂, d]; ring]
      exact le_abs_sum4 hN (hl _ .Su) hqn₂ (hn _ .Sr) h0 (by dsimp [M]; linarith)
    · rw [show seirField params y .Er - seirField params z .Er =
          (1 - params.p) * params.m * d .Eu + q₂ + -(params.k * d .Er) + -(params.μc * d .Er) by
        simp [q₂, d]; ring]
      exact le_abs_sum4 hN (hl _ .Eu) (hq .Sr .Ir) (hn _ .Er) (hn _ .Er) (by dsimp [M]; linarith)
    · rw [show seirField params y .Ir - seirField params z .Ir =
          params.k * d .Er + -(params.γ * d .Ir) + -(params.μc * d .Ir) + 0 by simp [d]; ring]
      exact le_abs_sum4 hN (hl _ .Er) (hn _ .Ir) (hn _ .Ir) h0 (by dsimp [M]; linarith)
    · rw [show seirField params y .Rr - seirField params z .Rr =
          params.γ * d .Ir + -(params.μc * d .Rr) + 0 + 0 by simp [d]; ring]
      exact le_abs_sum4 hN (hl _ .Ir) (hn _ .Rr) h0 h0 (by dsimp [M]; linarith)
  exact (norm_le_sum_abs_compartment _).trans <|
    (Finset.sum_le_sum fun c _ ↦ hcoord c).trans_eq (by simp [N, card_compartment, mul_assoc])

/-- Open half-space `{x | 0 < totalPop x}` where the vector field is locally Lipschitz. -/
@[expose] def posPopRegion : Set (EuclideanSpace ℝ Compartment) := {x | 0 < totalPop x}
/-- Defining equality for `posPopRegion`. -/
theorem posPopRegion_def : posPopRegion = {x : EuclideanSpace ℝ Compartment | 0 < totalPop x} := by
  rfl
@[simp, grind =] theorem mem_posPopRegion_iff {x : EuclideanSpace ℝ Compartment} :
    x ∈ posPopRegion ↔ 0 < totalPop x := by exact Iff.rfl
/-- `posPopRegion` is open in `EuclideanSpace ℝ Compartment`. -/
theorem isOpen_posPopRegion : IsOpen posPopRegion := by
  exact isOpen_Ioi.preimage continuous_totalPop

/-- Local forward ODE solution predicate on `[0, T]` inside `posPopRegion`. -/
@[expose] def IsSEIRSolOn (params : Params) (x₀ : EuclideanSpace ℝ Compartment) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ Compartment) : Prop :=
  ODE.IsLocalForwardODESol (seirField params) posPopRegion x₀ T x
/-- Defining equality for `IsSEIRSolOn`. -/
theorem isSEIRSolOn_def (params : Params) (x₀ : EuclideanSpace ℝ Compartment) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ Compartment) : IsSEIRSolOn params x₀ T x =
      ODE.IsLocalForwardODESol (seirField params) posPopRegion x₀ T x := by rfl
@[grind =] theorem isSEIRSolOn_iff {params : Params} {x₀ : EuclideanSpace ℝ Compartment} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ Compartment} : IsSEIRSolOn params x₀ T x ↔
      ODE.IsLocalForwardODESol (seirField params) posPopRegion x₀ T x := by exact Iff.rfl

/-- Global forward ODE solution predicate on `[0, ∞)` inside `posPopRegion`. -/
@[expose] def IsGlobalSEIRSol (params : Params) (x₀ : EuclideanSpace ℝ Compartment)
    (x : ℝ → EuclideanSpace ℝ Compartment) : Prop :=
  ODE.IsGlobalForwardODESol (seirField params) posPopRegion x₀ x
/-- Defining equality for `IsGlobalSEIRSol`. -/
theorem isGlobalSEIRSol_def (params : Params) (x₀ : EuclideanSpace ℝ Compartment)
    (x : ℝ → EuclideanSpace ℝ Compartment) : IsGlobalSEIRSol params x₀ x =
      ODE.IsGlobalForwardODESol (seirField params) posPopRegion x₀ x := by rfl
@[grind =] theorem isGlobalSEIRSol_iff {params : Params} {x₀ : EuclideanSpace ℝ Compartment}
    {x : ℝ → EuclideanSpace ℝ Compartment} : IsGlobalSEIRSol params x₀ x ↔
      ODE.IsGlobalForwardODESol (seirField params) posPopRegion x₀ x := by exact Iff.rfl

namespace IsSEIRSolOn
variable {p : Params} {x₀ : EuclideanSpace ℝ Compartment} {T T' : ℝ}
  {x : ℝ → EuclideanSpace ℝ Compartment}
theorem nonneg (hx : IsSEIRSolOn p x₀ T x) : 0 ≤ T := by
  exact ODE.IsLocalForwardODESol.nonneg hx
theorem apply_zero (hx : IsSEIRSolOn p x₀ T x) : x 0 = x₀ := by
  exact ODE.IsLocalForwardODESol.apply_zero hx
theorem totalPop_pos (hx : IsSEIRSolOn p x₀ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < totalPop (x t) := by exact ODE.IsLocalForwardODESol.mem_domain hx ht
theorem continuousOn (hx : IsSEIRSolOn p x₀ T x) : ContinuousOn x (Icc 0 T) := by
  exact ODE.IsLocalForwardODESol.continuousOn hx
theorem hasDerivWithinAt (hx : IsSEIRSolOn p x₀ T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt x (seirField p (x t)) (Icc 0 T) t := by
  exact ODE.IsLocalForwardODESol.hasDerivWithinAt hx ht
theorem hasDerivAt (hx : IsSEIRSolOn p x₀ T x) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt x (seirField p (x t)) t := by exact ODE.IsLocalForwardODESol.hasDerivAt hx ht
theorem restrict_Icc (hx : IsSEIRSolOn p x₀ T x) (h0 : 0 ≤ T') (hT' : T' ≤ T) :
    IsSEIRSolOn p x₀ T' x := by exact ODE.IsLocalForwardODESol.restrict_Icc hx h0 hT'
end IsSEIRSolOn
namespace IsGlobalSEIRSol
variable {p : Params} {x₀ : EuclideanSpace ℝ Compartment} {x : ℝ → EuclideanSpace ℝ Compartment}
  {T : ℝ}
theorem mem_posPopRegion (hx : IsGlobalSEIRSol p x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ posPopRegion := by exact ODE.IsGlobalForwardODESol.mem_domain hx ht
theorem restrict_Icc (hx : IsGlobalSEIRSol p x₀ x) (hT : 0 ≤ T) :
    IsSEIRSolOn p x₀ T x := by exact ODE.IsGlobalForwardODESol.restrict_Icc hx hT
end IsGlobalSEIRSol
end VectorField
/-! ## 4. Section 2.2: Positivity and Orthant Forward Invariance -/
section Positivity

/-- **Inward-pointing boundary condition**: on `ODE.nonnegOrthant Compartment` with
`0 < totalPop y`, `y c = 0 → 0 ≤ seirField params y c`. -/
theorem seirField_inward {params : Params} (hp : params.IsBiological)
    {y : EuclideanSpace ℝ Compartment} (hy : y ∈ ODE.nonnegOrthant Compartment)
    (hy_pos : 0 < totalPop y) (c : Compartment) (hyc : y c = 0) : 0 ≤ seirField params y c := by
  have hN := hy_pos.le; have h1p := hp.one_sub_p_nonneg
  rcases hp with ⟨hb₁, hβ, _, hm, hp0, _, hk, hγ, _⟩
  cases c
  · simp only [seirField_Su, hyc, mul_zero, zero_mul, zero_div, sub_zero]; exact hb₁
  · simp only [seirField_Eu, hyc, mul_zero, sub_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hβ (hy .Su)) (hy .Iu)) hN
  · simp only [seirField_Iu, hyc, mul_zero, sub_zero]; exact mul_nonneg hk (hy .Eu)
  · simp only [seirField_Ru, hyc, mul_zero, sub_zero]; exact mul_nonneg hγ (hy .Iu)
  · simp only [seirField_Qr, hyc, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg hp0 hm) (add_nonneg (hy .Su) (hy .Eu))
  · simp only [seirField_Sr, hyc, mul_zero, zero_mul, zero_div, sub_zero]
    exact mul_nonneg (mul_nonneg h1p hm) (hy .Su)
  · simp only [seirField_Er, hyc, mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg h1p hm) (hy .Eu))
      (div_nonneg (mul_nonneg (mul_nonneg hβ (hy .Sr)) (hy .Ir)) hN)
  · simp only [seirField_Ir, hyc, mul_zero, sub_zero]; exact mul_nonneg hk (hy .Er)
  · simp only [seirField_Rr, hyc, mul_zero, sub_zero]; exact mul_nonneg hγ (hy .Ir)

/-- **Uniform per-capita lower bound on `ODE.nonnegOrthant Compartment`**: for `0 < totalPop y`
and `params.IsBiological`, `-params.maxDecayRate * y c ≤ seirField params y c`. -/
theorem seirField_coord_lower_bound {params : Params} (hp : params.IsBiological)
    {y : EuclideanSpace ℝ Compartment} (hy : y ∈ ODE.nonnegOrthant Compartment)
    (hy_pos : 0 < totalPop y) (c : Compartment) :
    -params.maxDecayRate * y c ≤ seirField params y c := by
  have h1p := hp.one_sub_p_nonneg; rcases hp with ⟨_, hβ, _, hm, hp0, _, hk, hγ, _⟩
  have hfoi (a b : Compartment) : params.β * y a * y b / totalPop y ≤ params.β * y a := by
    rw [mul_div_assoc]; exact mul_le_of_le_one_right (mul_nonneg hβ (hy a))
      ((div_le_one hy_pos).mpr (coord_le_totalPop_of_nonneg hy b))
  have hle (r : ℝ) (c' : Compartment) (hr : r ≤ params.maxDecayRate) :
      r * y c' ≤ params.maxDecayRate * y c' := mul_le_mul_of_nonneg_right hr (hy c')
  have hmax := params.maxDecayRate_def
  cases c
  · have := hfoi .Su .Iu
    have := hle (params.β + params.μc + params.m) .Su (by rw [hmax]; linarith)
    simp only [seirField_Su]; linarith
  · have := div_nonneg (mul_nonneg (mul_nonneg hβ (hy .Su)) (hy .Iu)) hy_pos.le
    have := hle (params.k + params.μc + params.m) .Eu (by rw [hmax]; linarith)
    simp only [seirField_Eu]; linarith
  · have := mul_nonneg hk (hy .Eu)
    have := hle (params.γ + params.μc) .Iu (by rw [hmax]; linarith)
    simp only [seirField_Iu]; linarith
  · have := mul_nonneg hγ (hy .Iu)
    have := hle params.μc .Ru (by rw [hmax]; linarith); simp only [seirField_Ru]; linarith
  · have := mul_nonneg (mul_nonneg hp0 hm) (add_nonneg (hy .Su) (hy .Eu))
    have := hle params.d₁ .Qr (by rw [hmax]; linarith); simp only [seirField_Qr]; linarith
  · have := mul_nonneg (mul_nonneg h1p hm) (hy .Su); have := hfoi .Sr .Ir
    have := hle (params.β + params.μc) .Sr (by rw [hmax]; linarith)
    simp only [seirField_Sr]; linarith
  · have := mul_nonneg (mul_nonneg h1p hm) (hy .Eu)
    have := div_nonneg (mul_nonneg (mul_nonneg hβ (hy .Sr)) (hy .Ir)) hy_pos.le
    have := hle (params.k + params.μc) .Er (by rw [hmax]; linarith)
    simp only [seirField_Er]; linarith
  · have := mul_nonneg hk (hy .Er)
    have := hle (params.γ + params.μc) .Ir (by rw [hmax]; linarith)
    simp only [seirField_Ir]; linarith
  · have := mul_nonneg hγ (hy .Ir)
    have := hle params.μc .Rr (by rw [hmax]; linarith); simp only [seirField_Rr]; linarith

private theorem hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [min_eq_left hr.le]; exact (by convert hasDerivAt_pow 2 r using 1; ring :
      HasDerivAt (fun s ↦ s ^ 2) (2 * r) r).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le])
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hm : |min h 0| ≤ |h| := (le_total h 0).elim (fun h0 ↦ by rw [min_eq_left h0])
      (fun h0 ↦ by rw [min_eq_right h0, abs_zero]; exact abs_nonneg h)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    calc |h|⁻¹ * (|min h 0| * |min h 0|) ≤ |h|⁻¹ * (|h| * |h|) := by gcongr
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · rw [min_eq_right hr.le, mul_zero]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le])

private lemma norm_max_zero_le (u : EuclideanSpace ℝ Compartment) :
    ‖WithLp.toLp 2 (fun c ↦ max (u c) 0)‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun c _ ↦ (le_total (u c) 0).elim
    (fun h ↦ by
      change (max (u c) 0) ^ 2 ≤ u c ^ 2; rw [max_eq_right h, zero_pow two_ne_zero]; positivity)
    (fun h ↦ by change (max (u c) 0) ^ 2 ≤ u c ^ 2; rw [max_eq_left h])

private lemma sub_max_zero_eq_min (r : ℝ) : r - max r 0 = min r 0 :=
  (le_total r 0).elim (fun h ↦ by rw [max_eq_right h, min_eq_left h, sub_zero])
    (fun h ↦ by rw [max_eq_left h, min_eq_right h, sub_self])

/-- **Forward invariance of the nonnegative orthant on `[0, T]`**: if `params.IsBiological`,
`x₀ ∈ ODE.nonnegOrthant Compartment`, and `IsSEIRSolOn params x₀ T x`, then `x t` remains in
`ODE.nonnegOrthant Compartment` for all `t ∈ Icc 0 T`. -/
theorem seirSolOn_mem_nonnegOrthant {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsSEIRSolOn params x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant Compartment := by
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr hx.nonneg⟩ (continuous_totalPop.comp_continuousOn hx.continuousOn)
  let ε : ℝ := totalPop (x t_min); have hε : 0 < ε := hx.totalPop_pos ht_min
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hx.continuousOn
  obtain ⟨L, _, hL⟩ := exists_lipschitz_seirField_slab params hε (le_max_right B 0)
  let E : ℝ → ℝ := fun t ↦ ∑ c : Compartment, (min (x t c) 0) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have hcoord (c : Compartment) : ContinuousOn (fun t ↦ x t c) (Icc 0 T) :=
      (EuclideanSpace.proj c).continuous.comp_continuousOn hx.continuousOn
    have hterm (c : Compartment) : ContinuousOn (fun t ↦ (min (x t c) 0) ^ 2) (Icc 0 T) := by
      have := hcoord c; fun_prop
    change ContinuousOn (fun t ↦ ∑ c : Compartment, (min (x t c) 0) ^ 2) (Icc 0 T); fun_prop
  have hE_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt E (2 * ∑ c : Compartment, min (x t c) 0 * seirField params (x t) c) t := by
    intro t ht
    have hsum : HasDerivAt E (∑ c : Compartment, 2 * min (x t c) 0 * seirField params (x t) c) t :=
      HasDerivAt.fun_sum fun c _ ↦ by
        have hxc : HasDerivAt (fun s ↦ x s c) (seirField params (x t) c) t := by
          change HasDerivAt (EuclideanSpace.proj c ∘ x)
            (EuclideanSpace.proj c (seirField params (x t))) t
          exact (EuclideanSpace.proj c).hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt ht)
        exact (hasDerivAt_sq_min_zero (x t c)).comp t hxc
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  have hE_ineq : ∀ t ∈ Ioo 0 T, deriv E t ≤ (2 * L) * E t := fun t ht ↦ by
    rw [(hE_deriv t ht).deriv]
    let yPos : EuclideanSpace ℝ Compartment := WithLp.toLp 2 (fun c ↦ max (x t c) 0)
    have hxt : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hyPos_pop : ε ≤ totalPop yPos :=
      (hmin hxt).trans (by change ∑ c, x t c ≤ ∑ c, max (x t c) 0
                           exact Finset.sum_le_sum fun c _ ↦ le_max_left _ _)
    have hnorm_sq : ‖x t - yPos‖ ^ 2 = E t := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [PiLp.sub_apply, sub_max_zero_eq_min]
    have hsum_le : ∑ c : Compartment, min (x t c) 0 * seirField params (x t) c ≤
        ⟪x t - yPos, seirField params (x t) - seirField params yPos⟫ := by
      have hdot : (∑ c : Compartment, min (x t c) 0 *
          (seirField params (x t) c - seirField params yPos c)) =
          ⟪x t - yPos, seirField params (x t) - seirField params yPos⟫ := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun c _ ↦ by
          rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.sub_apply,
            show x t c - yPos c = min (x t c) 0 from sub_max_zero_eq_min _, mul_comm]
      rw [← hdot]; refine Finset.sum_le_sum fun c _ ↦ ?_
      have : min (x t c) 0 * seirField params yPos c ≤ 0 := (lt_or_ge (x t c) 0).elim
        (fun hlt ↦ mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (seirField_inward hp
          (fun _ ↦ le_max_right _ _) (hε.trans_le hyPos_pop) c (max_eq_right hlt.le)))
        (fun hge ↦ by rw [min_eq_right hge, zero_mul])
      linarith
    have hcs : ⟪x t - yPos, seirField params (x t) - seirField params yPos⟫ ≤ L * E t :=
      (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left (hL (x t) yPos (hmin hxt)
        hyPos_pop ((hB t hxt).trans (le_max_left B 0)) ((norm_max_zero_le (x t)).trans
        ((hB t hxt).trans (le_max_left B 0)))) (norm_nonneg _)).trans_eq
        (by rw [← hnorm_sq]; ring)
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt)
    (Finset.sum_eq_zero fun c _ ↦ by rw [hx.apply_zero, min_eq_right (hx₀ c), zero_pow two_ne_zero])
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE_ineq
  intro t ht c; exact min_eq_right_iff.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ sq_nonneg _).mp (hE_zero ht) c (Finset.mem_univ c)))
/-- **Global forward invariance of the nonnegative orthant** on `[0, ∞)`. -/
theorem globalSEIRSol_mem_nonnegOrthant {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    ∀ t ∈ Ici 0, x t ∈ ODE.nonnegOrthant Compartment := fun t ht ↦
  seirSolOn_mem_nonnegOrthant hp hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩
/-- **Exponential coordinatewise lower bound on `[0, T]`**:
`x₀ c * Real.exp (-params.maxDecayRate * t) ≤ x t c`. -/
theorem seirSolOn_coord_ge_mul_exp {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsSEIRSolOn params x₀ T x) :
    ∀ t ∈ Icc 0 T, ∀ c : Compartment, x₀ c * Real.exp (-params.maxDecayRate * t) ≤ x t c := by
  intro t ht c
  have hx_nn := seirSolOn_mem_nonnegOrthant hp hx₀ hx
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hf_cont : ContinuousOn (fun u ↦ x u c) (Icc 0 t) :=
    (EuclideanSpace.proj c).continuous.comp_continuousOn (hx.continuousOn.mono hsub)
  have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ x u c) (seirField params (x s) c) s :=
    fun s hs ↦ by
      change HasDerivAt (EuclideanSpace.proj c ∘ x)
        (EuclideanSpace.proj c (seirField params (x s))) s
      exact (EuclideanSpace.proj c).hasFDerivAt.comp_hasDerivAt s
        (hx.hasDerivAt ⟨hs.1, hs.2.trans_le ht.2⟩)
  have hineq : ∀ s ∈ Ioo 0 t, 0 ≤ seirField params (x s) c + params.maxDecayRate * x s c :=
    fun s hs ↦ by
      have hs_icc := hsub (Ioo_subset_Icc_self hs)
      linarith [seirField_coord_lower_bound hp (hx_nn s hs_icc) (hx.totalPop_pos hs_icc) c]
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
    hf_cont continuousOn_const intervalIntegrable_const hf_deriv hineq
  simpa only [hx.apply_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero, neg_mul,
    mul_comm t params.maxDecayRate] using hcomp
/-- **Section 2.2 positivity on `[0, T]`** in every compartment. -/
theorem seirSolOn_pos {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : ∀ c : Compartment, 0 < x₀ c)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsSEIRSolOn params x₀ T x) :
    ∀ t ∈ Icc 0 T, ∀ c : Compartment, 0 < x t c := fun t ht c ↦
  lt_of_lt_of_le (mul_pos (hx₀ c) (Real.exp_pos _))
    (seirSolOn_coord_ge_mul_exp hp (fun d ↦ (hx₀ d).le) hx t ht c)
/-- **Global exponential coordinatewise lower bound on `[0, ∞)`**. -/
theorem globalSEIRSol_coord_ge_mul_exp {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    ∀ t ∈ Ici 0, ∀ c : Compartment, x₀ c * Real.exp (-params.maxDecayRate * t) ≤ x t c :=
  fun t ht c ↦ seirSolOn_coord_ge_mul_exp hp hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩ c
/-- **Global Section 2.2 positivity on `[0, ∞)`**. -/
theorem globalSEIRSol_pos {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : ∀ c : Compartment, 0 < x₀ c)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    ∀ t ∈ Ici 0, ∀ c : Compartment, 0 < x t c := fun t ht c ↦
  seirSolOn_pos hp hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩ c
end Positivity
/-! ## 5. Section 2.2: Boundedness and Feasible Region -/
section Boundedness
/-- Differential equation satisfied by `totalPop (x t)` along any local SEIR solution. -/
theorem hasDerivWithinAt_totalPop_seirSolOn {params : Params} {x₀ : EuclideanSpace ℝ Compartment}
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsSEIRSolOn params x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun s ↦ totalPop (x s))
      (params.b₁ - params.μc * (totalPop (x t) - x t .Qr) - params.d₁ * x t .Qr) (Icc 0 T) t := by
  change HasDerivWithinAt (fun s ↦ ∑ c : Compartment, x s c) _ (Icc 0 T) t
  rw [← sum_seirField]
  exact HasDerivWithinAt.fun_sum fun c _ ↦ by
    change HasDerivWithinAt (EuclideanSpace.proj c ∘ x)
      (EuclideanSpace.proj c (seirField params (x t))) (Icc 0 T) t
    exact (EuclideanSpace.proj c).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)
private lemma hasDerivAt_totalPop_sub_seirSolOn {params : Params}
    {x₀ : EuclideanSpace ℝ Compartment} {T t : ℝ} {x : ℝ → EuclideanSpace ℝ Compartment}
    (hx : IsSEIRSolOn params x₀ T x) (ht : t ∈ Icc 0 T) (c₀ : ℝ) :
    ContinuousOn (fun s ↦ totalPop (x s) - c₀) (Icc 0 t) ∧
      ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ totalPop (x u) - c₀)
        (params.b₁ - params.μc * (totalPop (x s) - x s .Qr) - params.d₁ * x s .Qr) s :=
  ⟨(continuous_totalPop.comp_continuousOn (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))).sub
    continuousOn_const, fun _s hs ↦ ((hasDerivWithinAt_totalPop_seirSolOn hx
      (Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le ht.2⟩)).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).sub_const c₀⟩
private lemma totalPop_sub_Qr_nonneg {y : EuclideanSpace ℝ Compartment}
    (hy : y ∈ ODE.nonnegOrthant Compartment) : 0 ≤ totalPop y - y .Qr := by
  rw [totalPop_def, sum_compartment]
  linarith [hy .Su, hy .Eu, hy .Iu, hy .Ru, hy .Sr, hy .Er, hy .Ir, hy .Rr]

/-- **Section 2.2 exponential upper bound for total population on `[0, T]`**. -/
theorem totalPop_seirSolOn_le {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsSEIRSolOn params x₀ T x) :
    ∀ t ∈ Icc 0 T, totalPop (x t) ≤ params.b₁ / params.minDeathRate +
      (totalPop x₀ - params.b₁ / params.minDeathRate) * Real.exp (-params.minDeathRate * t) := by
  intro t ht; have hx_nn := seirSolOn_mem_nonnegOrthant hp hx₀ hx
  let c₀ : ℝ := params.b₁ / params.minDeathRate
  obtain ⟨hf_cont, hf_deriv⟩ := hasDerivAt_totalPop_sub_seirSolOn hx ht c₀
  have hineq : ∀ s ∈ Ioo 0 t, params.b₁ - params.μc * (totalPop (x s) - x s .Qr) -
      params.d₁ * x s .Qr ≤ (-params.minDeathRate) * (totalPop (x s) - c₀) := fun s hs ↦ by
    have hs_icc := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs)
    have := mul_le_mul_of_nonneg_right params.minDeathRate_le_μc
      (totalPop_sub_Qr_nonneg (hx_nn s hs_icc))
    have := mul_le_mul_of_nonneg_right params.minDeathRate_le_d₁ (hx_nn s hs_icc .Qr)
    have : params.b₁ - params.minDeathRate * totalPop (x s) = (-params.minDeathRate) *
        (totalPop (x s) - c₀) := by dsimp [c₀]; field_simp [hp.minDeathRate_pos.ne']; ring
    linarith
  have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hf_cont continuousOn_const
    intervalIntegrable_const hf_deriv hineq
  simp only [hx.apply_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm t (-params.minDeathRate)] at hcomp; dsimp only [c₀] at hcomp; linarith
/-- **Section 2.2 exponential lower bound for total population on `[0, T]`**. -/
theorem totalPop_seirSolOn_ge {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsSEIRSolOn params x₀ T x) :
    ∀ t ∈ Icc 0 T, params.b₁ / params.maxDeathRate +
      (totalPop x₀ - params.b₁ / params.maxDeathRate) * Real.exp (-params.maxDeathRate * t) ≤
        totalPop (x t) := by
  intro t ht; have hx_nn := seirSolOn_mem_nonnegOrthant hp hx₀ hx
  let c₁ : ℝ := params.b₁ / params.maxDeathRate
  obtain ⟨hf_cont, hf_deriv⟩ := hasDerivAt_totalPop_sub_seirSolOn hx ht c₁
  have hineq : ∀ s ∈ Ioo 0 t, 0 ≤ params.b₁ - params.μc * (totalPop (x s) - x s .Qr) -
      params.d₁ * x s .Qr + params.maxDeathRate * (totalPop (x s) - c₁) := fun s hs ↦ by
    have hs_icc := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs)
    have := mul_le_mul_of_nonneg_right params.μc_le_maxDeathRate
      (totalPop_sub_Qr_nonneg (hx_nn s hs_icc))
    have := mul_le_mul_of_nonneg_right params.d₁_le_maxDeathRate (hx_nn s hs_icc .Qr)
    have : params.b₁ - params.maxDeathRate * totalPop (x s) + params.maxDeathRate *
        (totalPop (x s) - c₁) = 0 := by dsimp [c₁]; field_simp [hp.maxDeathRate_pos.ne']; ring
    linarith
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 hf_cont
    continuousOn_const intervalIntegrable_const hf_deriv hineq
  simp only [hx.apply_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm t params.maxDeathRate] at hcomp; rw [← neg_mul] at hcomp
  dsimp only [c₁] at hcomp; linarith
/-- **Simplified exponential lower bound for total population on `[0, T]`**. -/
theorem totalPop_seirSolOn_ge_mul_exp {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsSEIRSolOn params x₀ T x) :
    ∀ t ∈ Icc 0 T, totalPop x₀ * Real.exp (-params.maxDeathRate * t) ≤ totalPop (x t) := by
  intro t ht; have hge := totalPop_seirSolOn_ge hp hx₀ hx t ht; have hM := hp.maxDeathRate_pos
  have := mul_nonneg (div_nonneg hp.1 hM.le) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM.le) ht.1)))
  linarith
/-- Global exponential upper bound for total population along any `IsGlobalSEIRSol`. -/
theorem totalPop_globalSEIRSol_le {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    ∀ t ∈ Ici 0, totalPop (x t) ≤ params.b₁ / params.minDeathRate +
      (totalPop x₀ - params.b₁ / params.minDeathRate) * Real.exp (-params.minDeathRate * t) :=
  fun t ht ↦ totalPop_seirSolOn_le hp hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩
/-- Asymptotic ultimate upper bound `totalPop (x t) ≤ b₁ / minDeathRate + ε` for `ε > 0`. -/
theorem eventually_totalPop_le_globalSEIRSol {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, totalPop (x t) ≤ params.b₁ / params.minDeathRate + ε := by
  intro ε hε
  have h_tend : Tendsto (fun t ↦ (totalPop x₀ - params.b₁ / params.minDeathRate) *
      Real.exp (-params.minDeathRate * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hp.minDeathRate_pos) tendsto_id)).const_mul _
  filter_upwards [eventually_ge_atTop (0 : ℝ), h_tend.eventually (Iic_mem_nhds hε)] with t ht hr
  exact (totalPop_globalSEIRSol_le hp hx₀ hx t ht).trans (add_le_add le_rfl hr)
/-- **Section 2.2 asymptotic `limsup` bound** on `totalPop (x t)`. -/
theorem limsup_totalPop_le_globalSEIRSol {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ ODE.nonnegOrthant Compartment)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    Filter.limsup (fun t ↦ totalPop (x t)) atTop ≤ params.b₁ / params.minDeathRate := by
  refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le ⟨0, fun a ha ↦ ?_⟩
    (eventually_totalPop_le_globalSEIRSol hp hx₀ hx ε hε)
  obtain ⟨t, ht0, hta⟩ := ((eventually_ge_atTop (0 : ℝ)).and ha).exists
  exact (Finset.sum_nonneg fun c _ ↦ globalSEIRSol_mem_nonnegOrthant hp hx₀ hx t ht0 c).trans hta
/-- Biologically feasible invariant region
`Ω = {x | (∀ c, 0 ≤ x c) ∧ totalPop x ≤ params.b₁ / params.minDeathRate}`. -/
@[expose] def feasibleRegion (params : Params) : Set (EuclideanSpace ℝ Compartment) :=
  {x | (∀ c : Compartment, 0 ≤ x c) ∧ totalPop x ≤ params.b₁ / params.minDeathRate}
/-- Defining equality for `feasibleRegion`. -/
theorem feasibleRegion_def (params : Params) : feasibleRegion params =
    {x : EuclideanSpace ℝ Compartment |
      (∀ c : Compartment, 0 ≤ x c) ∧ totalPop x ≤ params.b₁ / params.minDeathRate} := by rfl
@[grind =] theorem mem_feasibleRegion_iff {params : Params}
    {x : EuclideanSpace ℝ Compartment} : x ∈ feasibleRegion params ↔
      (∀ c : Compartment, 0 ≤ x c) ∧ totalPop x ≤ params.b₁ / params.minDeathRate := by
  exact Iff.rfl
/-- Positive-population slice `feasibleRegion params ∩ posPopRegion` of the feasible region. -/
@[expose] def posFeasibleRegion (params : Params) : Set (EuclideanSpace ℝ Compartment) :=
  feasibleRegion params ∩ posPopRegion
/-- Defining equality for `posFeasibleRegion`. -/
theorem posFeasibleRegion_def (params : Params) :
    posFeasibleRegion params = feasibleRegion params ∩ posPopRegion := by rfl
@[grind =] theorem mem_posFeasibleRegion_iff {params : Params}
    {x : EuclideanSpace ℝ Compartment} : x ∈ posFeasibleRegion params ↔
      (∀ c : Compartment, 0 ≤ x c) ∧ totalPop x ≤ params.b₁ / params.minDeathRate ∧
        0 < totalPop x := by
  exact ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
/-- `feasibleRegion params` is closed in `EuclideanSpace ℝ Compartment`. -/
theorem isClosed_feasibleRegion (params : Params) : IsClosed (feasibleRegion params) := by
  exact (ODE.isClosed_nonnegOrthant Compartment).inter
    (isClosed_le continuous_totalPop continuous_const)
/-- `feasibleRegion params` is compact in `EuclideanSpace ℝ Compartment`. -/
theorem isCompact_feasibleRegion (params : Params) : IsCompact (feasibleRegion params) := by
  by_cases hB : 0 ≤ params.b₁ / params.minDeathRate
  · exact Metric.isCompact_of_isClosed_isBounded (isClosed_feasibleRegion params)
      (isBounded_iff_forall_norm_le.mpr ⟨params.b₁ / params.minDeathRate, fun x hx ↦
        (norm_le_sum_abs_compartment x).trans <| (Finset.sum_congr rfl fun c _ ↦
          abs_of_nonneg (hx.1 c)).symm ▸ hx.2⟩)
  · exact (eq_empty_of_forall_notMem fun x (hx : x ∈ feasibleRegion params) ↦
      hB ((Finset.sum_nonneg fun c _ ↦ hx.1 c).trans hx.2)) ▸ isCompact_empty
/-- **Forward invariance of `feasibleRegion params` on `[0, T]`**. -/
theorem seirSolOn_mem_feasibleRegion {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ feasibleRegion params)
    {T : ℝ} {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsSEIRSolOn params x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ feasibleRegion params := by
  intro t ht; refine ⟨seirSolOn_mem_nonnegOrthant hp hx₀.1 hx t ht, ?_⟩
  have := totalPop_seirSolOn_le hp hx₀.1 hx t ht
  have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx₀.2)
    (Real.exp_pos (-params.minDeathRate * t)).le; linarith
/-- **Global forward invariance of `posFeasibleRegion params`**. -/
theorem globalSEIRSol_mem_posFeasibleRegion {params : Params} (hp : params.IsBiological)
    {x₀ : EuclideanSpace ℝ Compartment} (hx₀ : x₀ ∈ posFeasibleRegion params)
    {x : ℝ → EuclideanSpace ℝ Compartment} (hx : IsGlobalSEIRSol params x₀ x) :
    ∀ t ∈ Ici 0, x t ∈ posFeasibleRegion params := fun t ht ↦ by
  exact ⟨seirSolOn_mem_feasibleRegion hp hx₀.1 (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩,
    hx.mem_posPopRegion ht⟩
end Boundedness
/-! ## 6. Intended-Domain Witnesses and Equation (2.1.8) LHS Discrepancy -/
section Witnesses
/-- Simulation initial state `(100, 85, 50, 20, 10, 100, 85, 50, 20)` from Section 4.2.1. -/
def paperBaselineInitialState : EuclideanSpace ℝ Compartment := mkState 100 85 50 20 10 100 85 50 20
/-- Defining equality for `paperBaselineInitialState`. -/
theorem paperBaselineInitialState_def :
    paperBaselineInitialState = mkState 100 85 50 20 10 100 85 50 20 := by rfl
/-- `paperBaselineInitialState` lies in `posFeasibleRegion paperBaselineParams` with strictly
positive coordinates in all nine compartments. -/
theorem paperBaselineInitialState_mem_posFeasibleRegion :
    paperBaselineInitialState ∈ posFeasibleRegion paperBaselineParams ∧
      ∀ c : Compartment, 0 < paperBaselineInitialState c := by
  have hpos : ∀ c, 0 < paperBaselineInitialState c := fun c ↦ by
    cases c <;> simp [paperBaselineInitialState]
  have hpop : totalPop paperBaselineInitialState = 520 := by
    simp [paperBaselineInitialState]; norm_num
  refine ⟨⟨⟨fun c ↦ (hpos c).le, ?_⟩, ?_⟩, hpos⟩
  · rw [hpop, Params.minDeathRate_def]; simp [paperBaselineParams]; norm_num
  · rw [mem_posPopRegion_iff, hpop]; norm_num
/-- Whenever `0 < params.k`, `x .Eu ≠ x .Er`, and `x .Iu = x .Ir`, `seirField params x .Iu`
differs from `seirField params x .Ir`. -/
theorem seirField_Iu_ne_Ir_of_ne {params : Params} (hk : 0 < params.k)
    {x : EuclideanSpace ℝ Compartment} (hE : x .Eu ≠ x .Er) (hI : x .Iu = x .Ir) :
    seirField params x .Iu ≠ seirField params x .Ir := by
  simp only [seirField_Iu, seirField_Ir, hI]
  exact fun heq ↦ hE (mul_left_cancel₀ hk.ne' (by linarith : params.k * x .Eu = params.k * x .Er))
/-- **Source discrepancy witness for Eq. (2.1.8) LHS**: printing `dI_u/dt` on the LHS of
Eq. (2.1.8) contradicts Eq. (2.1.3) whenever `0 < params.k`, `x .Eu ≠ x .Er`, and `x .Iu = x .Ir`,
and this contradiction is realized on `posFeasibleRegion params` when `0 < params.b₁` and
`0 < params.k`. -/
theorem erratum_sec2equ8_lhs_discrepancy {params : Params} (hp : params.IsBiological)
    (hb₁ : 0 < params.b₁) (hk : 0 < params.k) :
    (∀ x : EuclideanSpace ℝ Compartment, x .Eu ≠ x .Er → x .Iu = x .Ir →
      seirField params x .Iu ≠ seirField params x .Ir) ∧
    ∃ x ∈ posFeasibleRegion params,
      x .Eu ≠ x .Er ∧ x .Iu = x .Ir ∧ seirField params x .Iu ≠ seirField params x .Ir := by
  refine ⟨fun x hE hI ↦ seirField_Iu_ne_Ir_of_ne hk hE hI, ?_⟩
  have hμ := hp.minDeathRate_pos; let e : ℝ := params.b₁ / (2 * params.minDeathRate)
  have he : 0 < e := div_pos hb₁ (mul_pos two_pos hμ)
  let x : EuclideanSpace ℝ Compartment := mkState 0 e 0 0 0 0 0 0 0
  have hx_pop : totalPop x = e := by simp [x]
  exact ⟨x, ⟨⟨fun c ↦ by cases c <;> simp [x, he.le],
    hx_pop ▸ div_le_div_of_nonneg_left hb₁.le hμ (by linarith)⟩,
    mem_posPopRegion_iff.mpr (hx_pop ▸ he)⟩, by simp [x, he.ne'], by simp [x],
    seirField_Iu_ne_Ir_of_ne hk (by simp [x, he.ne']) rfl⟩
end Witnesses
end Papers.arxiv_2205_05618
