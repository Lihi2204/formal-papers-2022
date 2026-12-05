module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463, https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ContactProcessPhaseTransition.BernoulliProduct
public import PaperLib.Probability.MarkovProcess.FiniteDiscrepancy

/-!
# Negatively Dependent Perturbations of Finite Bernoulli Product Measures

Formalizes Section 2.1 and the negative-dependence framework of Section 2.2–2.3 (`\label{sec:pert}`)
of Justin Salez, *Universality of cutoff for exclusion with reservoirs* (`arXiv:2201.03463`,
`draft.tex`, lines 106–108, 248–254, 389–425, and 462–466):

1. **Reference Bernoulli product and extremal parameters**: `rhoStar`
   ($\rho_\star = \min(\rho, 1 - \rho)$), `bernoulliProdDist`, `coordReal`, and `extremalState`
   ($x_\star$).
2. **Coordinatewise perturbation and noise marginals**: `perturbCoord`, `perturbMap`,
   `perturbedDist` with its factorized product representation (`perturbedDist_eq_sum_prod`),
   `zMarginal`, `meanBoolVec`, and `meanNoiseVec`.
3. **Negative dependence and negative correlation**: `IsNegDep`, `coordCov`, `IsNegCorr`,
   the implication `IsNegDep.isNegCorr`, product-measure equality `isNegDep_bernWeight`, closure
   under pointwise and total-variation limits (`IsNegDep.of_tendsto_pointwise`,
   `IsNegDep.of_tendsto_tvDistVec`), and `[Nontrivial V]` positive/negative witnesses.

## Main declarations

- `rhoStar`, `bernoulliProdDist`, `coordReal`, `extremalState`,
  `sq_coordReal_extremalState_sub`.
- `perturbCoord`, `perturbMap`, `perturbedDist`, `perturbedDist_eq_sum_prod`,
  `zMarginal`, `meanBoolVec`, `meanNoiseVec`, `meanNoiseVec_eq_meanBoolVec_zMarginal`.
- `IsNegDep`, `coordCov`, `IsNegCorr`, `IsNegDep.isNegCorr`, `isNegDep_bernWeight`,
  `IsNegDep.of_tendsto_pointwise`, `IsNegDep.of_tendsto_tvDistVec`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463`):
  - Section 1.2 (`lines 248–254`): `rhoStar`, `extremalState`,
    `sq_coordReal_extremalState_sub`, `quarter_le_sq_coordReal_extremalState_sub`.
  - Section 2.1 (`lines 391–403`, `\label{def:pert}`): `bernoulliProdDist`, `coordReal`,
    `perturbCoord`, `perturbMap`, `perturbedDist`, `zMarginal`, `meanBoolVec`, `meanNoiseVec`.
  - Sections 2.2–2.3 (`lines 420–425`, `462–466`, `\label{assume:NA}`, `\label{assume:NC}`):
    `IsNegDep`, `isNegDep_bernWeight`, `coordCov`, `IsNegCorr`, `IsNegDep.isNegCorr`.

-/

@[expose] public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Topology
open Filter Finset ProbabilityTheory

/-! ### 1. Reference Bernoulli product and extremal parameters -/

section ReferenceBernoulli

/-- Extremal Bernoulli parameter $\rho_\star = \min(\rho, 1 - \rho)$. -/
def rhoStar (ρ : ℝ) : ℝ := min ρ (1 - ρ)

/-- Definitional expansion of `ProbabilityTheory.rhoStar`. -/
theorem rhoStar_def (ρ : ℝ) : rhoStar ρ = min ρ (1 - ρ) := rfl

/-- Evaluation formula for `ProbabilityTheory.rhoStar`. -/
@[simp, grind =]
theorem rhoStar_eq (ρ : ℝ) : rhoStar ρ = min ρ (1 - ρ) := rfl

/-- `rhoStar ρ ≤ ρ` for all `ρ : ℝ`. -/
theorem rhoStar_le_left (ρ : ℝ) : rhoStar ρ ≤ ρ := min_le_left ρ (1 - ρ)

/-- `rhoStar ρ ≤ 1 - ρ` for all `ρ : ℝ`. -/
theorem rhoStar_le_right (ρ : ℝ) : rhoStar ρ ≤ 1 - ρ := min_le_right ρ (1 - ρ)

/-- `rhoStar ρ ≤ 1 / 2` for every real `ρ`. -/
theorem rhoStar_le_half (ρ : ℝ) : rhoStar ρ ≤ 1 / 2 := by
  linarith [rhoStar_le_left ρ, rhoStar_le_right ρ]

/-- Nonnegativity of `rhoStar ρ` when `0 ≤ ρ ≤ 1`. -/
theorem rhoStar_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : 0 ≤ rhoStar ρ :=
  le_min h0 (sub_nonneg.mpr h1)

/-- Strict positivity of `rhoStar ρ` when `0 < ρ < 1`. -/
theorem rhoStar_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : 0 < rhoStar ρ :=
  lt_min h0 (sub_pos.mpr h1)

/-- Nonnegativity of `(1 - rhoStar ρ) / rhoStar ρ` when `0 < ρ < 1`. -/
theorem one_sub_rhoStar_div_rhoStar_nonneg {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 ≤ (1 - rhoStar ρ) / rhoStar ρ :=
  div_nonneg (by linarith [rhoStar_le_half ρ]) (rhoStar_pos h0 h1).le

/-- Upper bound `(1 - rhoStar ρ) / rhoStar ρ ≤ 1 / rhoStar ρ` when `0 < ρ < 1`. -/
theorem one_sub_rhoStar_div_rhoStar_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    (1 - rhoStar ρ) / rhoStar ρ ≤ 1 / rhoStar ρ :=
  div_le_div_of_nonneg_right (sub_le_self 1 (rhoStar_pos h0 h1).le) (rhoStar_pos h0 h1).le

/-- Lower bound `rhoStar ρ ≤ if b then ρ else 1 - ρ` for every `b : Bool`. -/
theorem rhoStar_le_bernoulliFactor {ρ : ℝ} (b : Bool) :
    rhoStar ρ ≤ if b then ρ else 1 - ρ := by
  cases b <;> [exact rhoStar_le_right ρ; exact rhoStar_le_left ρ]

/-- Reference product Bernoulli distribution $\pi = \mathcal{B}_\rho^{\otimes V}$ on `V → Bool`. -/
def bernoulliProdDist (V : Type*) [Fintype V] (ρ : ℝ) : (V → Bool) → ℝ :=
  bernWeight (Function.const V ρ)

/-- Definitional expansion of `ProbabilityTheory.bernoulliProdDist`. -/
theorem bernoulliProdDist_def (V : Type*) [Fintype V] (ρ : ℝ) :
    bernoulliProdDist V ρ = bernWeight (Function.const V ρ) := rfl

/-- Product evaluation formula for `ProbabilityTheory.bernoulliProdDist`. -/
@[simp, grind =]
theorem bernoulliProdDist_apply (V : Type*) [Fintype V] (ρ : ℝ) (x : V → Bool) :
    bernoulliProdDist V ρ x = ∏ i : V, if x i then ρ else 1 - ρ := by
  rw [bernoulliProdDist_def, bernWeight_def]; rfl

/-- When `0 ≤ ρ ≤ 1`, `bernoulliProdDist V ρ` is a probability distribution on `V → Bool`. -/
theorem isProbDist_bernoulliProdDist {V : Type*} [Fintype V] [DecidableEq V]
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    IsProbDist (bernoulliProdDist V ρ) :=
  isProbDist_iff.mpr ⟨fun x ↦ bernWeight_nonneg (fun _ ↦ ⟨h0, h1⟩) x, sum_bernWeight_eq_one _⟩

/-- When `0 < ρ < 1`, `bernoulliProdDist V ρ` is strictly positive everywhere on `V → Bool`. -/
theorem bernoulliProdDist_pos {V : Type*} [Fintype V]
    {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (x : V → Bool) :
    0 < bernoulliProdDist V ρ x := by
  rw [bernoulliProdDist_apply]
  exact Finset.prod_pos fun i _ ↦ by cases x i <;> simp <;> linarith

/-- Real-valued coordinate indicator `x_i ∈ {0, 1}` of `x : V → Bool` at vertex `i : V`. -/
def coordReal {V : Type*} (i : V) (x : V → Bool) : ℝ := if x i then 1 else 0

/-- Definitional expansion of `ProbabilityTheory.coordReal`. -/
theorem coordReal_def {V : Type*} (i : V) (x : V → Bool) :
    coordReal i x = if x i then 1 else 0 := rfl

/-- Evaluation formula for `ProbabilityTheory.coordReal`. -/
@[simp, grind =]
theorem coordReal_apply {V : Type*} (i : V) (x : V → Bool) :
    coordReal i x = if x i then 1 else 0 := rfl

/-- Idempotence of the `{0, 1}`-valued coordinate indicator `coordReal i x`. -/
theorem coordReal_sq {V : Type*} (i : V) (x : V → Bool) : coordReal i x ^ 2 = coordReal i x := by
  cases h : x i <;> simp [h]

/-- Nonnegativity `0 ≤ coordReal i x`. -/
theorem coordReal_nonneg {V : Type*} (i : V) (x : V → Bool) : 0 ≤ coordReal i x := by
  cases h : x i <;> simp [h]

/-- Upper bound `coordReal i x ≤ 1`. -/
theorem coordReal_le_one {V : Type*} (i : V) (x : V → Bool) : coordReal i x ≤ 1 := by
  cases h : x i <;> simp [h]

/-- Single-coordinate expectation under a general product Bernoulli weight `bernWeight π`. -/
theorem ctmcExpect_bernWeight_coordReal {V : Type*} [Fintype V] [DecidableEq V]
    (π : V → ℝ) (i : V) :
    ctmcExpect (bernWeight π) (coordReal i) = π i := by
  have hunit :
      bernExp (Function.const Unit (π i)) (fun ω : Unit → Bool ↦ if ω () then 1 else 0) =
        π i := by
    rw [bernExp_def]
    have hsum :
        ∑ ω : Unit → Bool,
            bernWeight (Function.const Unit (π i)) ω * (if ω () then (1 : ℝ) else 0) =
          ∑ b : Bool,
            bernWeight (Function.const Unit (π i)) (fun _ ↦ b) * (if b then (1 : ℝ) else 0) :=
      Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ fun ω ↦ by simp [Equiv.funUnique]
    rw [hsum, Fintype.sum_bool, bernWeight_def]; simp
  have hpull := bernExp_comp_inj (ι := fun _ : Unit ↦ i) (fun _ _ _ ↦ rfl)
    (π₁ := Function.const Unit (π i)) (π₂ := π) (fun _ ↦ rfl)
    (fun ω : Unit → Bool ↦ if ω () then (1 : ℝ) else 0)
  rw [ctmcExpect_def, ← bernExp_def]
  exact hpull.trans hunit

/-- Exact factorization of subset product expectations under `bernWeight π`. -/
theorem ctmcExpect_bernWeight_prod_coordReal {V : Type*} [Fintype V] [DecidableEq V]
    (π : V → ℝ) (S : Finset V) :
    ctmcExpect (bernWeight π) (fun x ↦ ∏ i ∈ S, coordReal i x) = ∏ i ∈ S, π i := by
  induction S using Finset.induction with
  | empty => simp [ctmcExpect_def, sum_bernWeight_eq_one]
  | insert a S ha ih =>
    have hcongr : (∑ x : V → Bool, bernWeight π x * ∏ i ∈ insert a S, coordReal i x) =
        ∑ x : V → Bool, bernWeight π x * (coordReal a x * ∏ i ∈ S, coordReal i x) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Finset.prod_insert ha]
    rw [ctmcExpect_def, hcongr, ← bernExp_def]
    have hfact := bernExp_mul_of_disjoint π (fun j ↦ j = a)
      (F₁ := coordReal a) (F₂ := fun x ↦ ∏ i ∈ S, coordReal i x)
      (fun ω ω' h ↦ by simp [coordReal_apply, h a rfl])
      (fun ω ω' h ↦ Finset.prod_congr rfl fun i hi ↦ by
        simp [coordReal_apply, h i (fun hia ↦ ha (hia ▸ hi))])
    rw [hfact, bernExp_def, ← ctmcExpect_def, bernExp_def, ← ctmcExpect_def,
      ctmcExpect_bernWeight_coordReal, ih, Finset.prod_insert ha]

/-- Coordinate expectation under `bernoulliProdDist V ρ` equals `ρ`. -/
theorem ctmcExpect_bernoulliProdDist_coordReal {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (i : V) :
    ctmcExpect (bernoulliProdDist V ρ) (coordReal i) = ρ :=
  ctmcExpect_bernWeight_coordReal (Function.const V ρ) i

/-- Coordinate variance under `bernoulliProdDist V ρ` equals `ρ * (1 - ρ)`. -/
theorem ctmcVar_bernoulliProdDist_coordReal {V : Type*} [Fintype V] [DecidableEq V]
    (ρ : ℝ) (i : V) :
    ctmcVar (bernoulliProdDist V ρ) (coordReal i) = ρ * (1 - ρ) := by
  rw [ctmcVar_def, ctmcExpect_bernoulliProdDist_coordReal]
  have hexp : ∑ x : V → Bool, bernoulliProdDist V ρ x * (coordReal i x - ρ) ^ 2 =
      (∑ x : V → Bool, bernoulliProdDist V ρ x * coordReal i x) -
        2 * ρ * (∑ x : V → Bool, bernoulliProdDist V ρ x * coordReal i x) +
        ρ ^ 2 * ∑ x : V → Bool, bernoulliProdDist V ρ x := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    linear_combination bernoulliProdDist V ρ x * coordReal_sq i x
  have hsum1 : ∑ x : V → Bool, bernoulliProdDist V ρ x = 1 := by
    rw [bernoulliProdDist_def]; exact sum_bernWeight_eq_one _
  have hm : ∑ x : V → Bool, bernoulliProdDist V ρ x * coordReal i x = ρ := by
    rw [← ctmcExpect_def]; exact ctmcExpect_bernoulliProdDist_coordReal ρ i
  rw [hexp, hm, hsum1]; ring

/-- The extremal configuration $x_\star$ (`true` everywhere if $\rho \le 1/2$, `false` everywhere
if $\rho > 1/2$). -/
def extremalState (V : Type*) (ρ : ℝ) : V → Bool := Function.const V (decide (ρ ≤ 1 / 2))

/-- Definitional expansion of `ProbabilityTheory.extremalState`. -/
theorem extremalState_def (V : Type*) (ρ : ℝ) :
    extremalState V ρ = Function.const V (decide (ρ ≤ 1 / 2)) := rfl

/-- Evaluation formula for `ProbabilityTheory.extremalState`. -/
@[simp, grind =]
theorem extremalState_apply (V : Type*) (ρ : ℝ) (i : V) :
    extremalState V ρ i = decide (ρ ≤ 1 / 2) := rfl

/-- Exact algebraic identity `(coordReal i (extremalState V ρ) - ρ) ^ 2 = (1 - rhoStar ρ) ^ 2`. -/
theorem sq_coordReal_extremalState_sub (V : Type*) (ρ : ℝ) (i : V) :
    (coordReal i (extremalState V ρ) - ρ) ^ 2 = (1 - rhoStar ρ) ^ 2 := by
  rw [coordReal_apply, extremalState_apply, rhoStar_eq]
  cases hb : decide (ρ ≤ 1 / 2)
  · have hgt : 1 - ρ ≤ ρ := by linarith [of_decide_eq_false hb]
    simp [min_eq_right hgt]
  · have hle : ρ ≤ 1 - ρ := by linarith [decide_eq_true_eq.mp hb]
    simp [min_eq_left hle]

/-- Universal lower bound `1 / 4 ≤ (coordReal i (extremalState V ρ) - ρ) ^ 2`. -/
theorem quarter_le_sq_coordReal_extremalState_sub (V : Type*) (ρ : ℝ) (i : V) :
    1 / 4 ≤ (coordReal i (extremalState V ρ) - ρ) ^ 2 := by
  rw [sq_coordReal_extremalState_sub]
  nlinarith [rhoStar_le_half ρ]

end ReferenceBernoulli

/-! ### 2. Coordinatewise perturbation and noise marginals -/

section PerturbationMap

/-- Single-coordinate perturbation: retain `xStar` when `z = false`, replace by `y` when
`z = true`. -/
def perturbCoord (xStar y z : Bool) : Bool := if z then y else xStar

/-- Definitional expansion of `ProbabilityTheory.perturbCoord`. -/
theorem perturbCoord_def (xStar y z : Bool) :
    perturbCoord xStar y z = if z then y else xStar := rfl

/-- Evaluation of `perturbCoord` when `z = true`. -/
@[simp, grind =]
theorem perturbCoord_true (xStar y : Bool) : perturbCoord xStar y true = y := rfl

/-- Evaluation of `perturbCoord` when `z = false`. -/
@[simp, grind =]
theorem perturbCoord_false (xStar y : Bool) : perturbCoord xStar y false = xStar := rfl

/-- Coordinatewise perturbation map `(xStar, y, z) ↦ (if z i then y i else xStar i)`. -/
def perturbMap {V : Type*} (xStar y z : V → Bool) : V → Bool :=
  fun i ↦ perturbCoord (xStar i) (y i) (z i)

/-- Definitional expansion of `ProbabilityTheory.perturbMap`. -/
theorem perturbMap_def {V : Type*} (xStar y z : V → Bool) :
    perturbMap xStar y z = fun i ↦ perturbCoord (xStar i) (y i) (z i) := rfl

/-- Coordinate evaluation formula for `ProbabilityTheory.perturbMap`. -/
@[simp, grind =]
theorem perturbMap_apply {V : Type*} (xStar y z : V → Bool) (i : V) :
    perturbMap xStar y z i = perturbCoord (xStar i) (y i) (z i) := rfl

/-- Linear-algebraic coordinate identity for `perturbMap`:
`X_i = (1 - Z_i) X_i^\star + Z_i Y_i`. -/
theorem coordReal_perturbMap {V : Type*} (i : V) (xStar y z : V → Bool) :
    coordReal i (perturbMap xStar y z) =
      (1 - coordReal i z) * coordReal i xStar + coordReal i z * coordReal i y := by
  cases hz : z i <;> simp [hz]

section PerturbedDist

variable {V : Type*} [Fintype V]

/-- Law of the perturbed binary vector `perturbMap X^\star Y Z` where `X^\star ~ B_ρ^{\otimes V}`
is independent of the noise pair `(Y, Z) ~ ν`. -/
def perturbedDist (ρ : ℝ) (ν : (V → Bool) × (V → Bool) → ℝ) (x : V → Bool) : ℝ := by
  classical
  exact ∑ xStar : V → Bool, bernoulliProdDist V ρ xStar *
    ∑ p : (V → Bool) × (V → Bool), if perturbMap xStar p.1 p.2 = x then ν p else 0

/-- Definitional expansion of `ProbabilityTheory.perturbedDist`. -/
theorem perturbedDist_def [DecidableEq V] (ρ : ℝ) (ν : (V → Bool) × (V → Bool) → ℝ)
    (x : V → Bool) :
    perturbedDist ρ ν x =
      ∑ xStar : V → Bool, bernoulliProdDist V ρ xStar *
        ∑ p : (V → Bool) × (V → Bool), if perturbMap xStar p.1 p.2 = x then ν p else 0 := by
  unfold perturbedDist; convert rfl

/-- For `0 ≤ ρ ≤ 1` and a probability distribution `ν` on `(V → Bool) × (V → Bool)`,
`perturbedDist ρ ν` is a probability distribution on `V → Bool`. -/
theorem isProbDist_perturbedDist [DecidableEq V] {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {ν : (V → Bool) × (V → Bool) → ℝ} (hν : IsProbDist ν) :
    IsProbDist (perturbedDist ρ ν) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · rw [perturbedDist_def]
    exact Finset.sum_nonneg fun xStar _ ↦ mul_nonneg
      ((isProbDist_bernoulliProdDist h0 h1).nonneg xStar)
      (Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact hν.nonneg p; exact le_rfl])
  · have hrow (xStar : V → Bool) :
        ∑ x : V → Bool, bernoulliProdDist V ρ xStar *
          ∑ p : (V → Bool) × (V → Bool), (if perturbMap xStar p.1 p.2 = x then ν p else 0) =
          bernoulliProdDist V ρ xStar := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hterm (p : (V → Bool) × (V → Bool)) :
          ∑ x : V → Bool, bernoulliProdDist V ρ xStar *
              (if perturbMap xStar p.1 p.2 = x then ν p else 0) =
            bernoulliProdDist V ρ xStar * ν p := by
        have hite (x : V → Bool) :
            bernoulliProdDist V ρ xStar * (if perturbMap xStar p.1 p.2 = x then ν p else 0) =
              if x = perturbMap xStar p.1 p.2 then bernoulliProdDist V ρ xStar * ν p else 0 := by
          by_cases hx : perturbMap xStar p.1 p.2 = x
          · subst hx; simp
          · simp [hx, Ne.symm hx]
        simp_rw [hite]; simp
      simp_rw [hterm, ← Finset.mul_sum, hν.sum_eq_one, mul_one]
    simp_rw [perturbedDist_def]
    rw [Finset.sum_comm]; simp_rw [hrow]
    exact (isProbDist_bernoulliProdDist h0 h1).sum_eq_one

/-- Expectation of an observable `f : (V → Bool) → ℝ` under `perturbedDist ρ ν`. -/
theorem ctmcExpect_perturbedDist [DecidableEq V] (ρ : ℝ)
    (ν : (V → Bool) × (V → Bool) → ℝ) (f : (V → Bool) → ℝ) :
    ctmcExpect (perturbedDist ρ ν) f =
      ∑ xStar : V → Bool, bernoulliProdDist V ρ xStar *
        ∑ p : (V → Bool) × (V → Bool), ν p * f (perturbMap xStar p.1 p.2) := by
  rw [ctmcExpect_def]; simp_rw [perturbedDist_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xStar _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hite (x : V → Bool) :
      bernoulliProdDist V ρ xStar * (if perturbMap xStar p.1 p.2 = x then ν p else 0) * f x =
      if x = perturbMap xStar p.1 p.2 then
        bernoulliProdDist V ρ xStar * (ν p * f (perturbMap xStar p.1 p.2)) else 0 := by
    by_cases hx : perturbMap xStar p.1 p.2 = x
    · subst hx; simp [mul_assoc]
    · simp [hx, Ne.symm hx]
  simp_rw [hite]; simp

/-- Factorized product representation of `perturbedDist ρ ν x`:
$$\mu(x) = \mathbb{E}\!\left[\prod_{i \in V} \bigl(\mathbf{1}_{Z_i=1}\mathbf{1}_{Y_i=x_i} +
\mathbf{1}_{Z_i=0}\mathcal{B}_\rho(x_i)\bigr)\right].$$ -/
theorem perturbedDist_eq_sum_prod [DecidableEq V] (ρ : ℝ)
    (ν : (V → Bool) × (V → Bool) → ℝ) (x : V → Bool) :
    perturbedDist ρ ν x =
      ∑ p : (V → Bool) × (V → Bool), ν p *
        ∏ i : V, if p.2 i then (if p.1 i = x i then 1 else 0) else (if x i then ρ else 1 - ρ) := by
  rw [perturbedDist_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinner : ∑ xStar : V → Bool,
      bernoulliProdDist V ρ xStar * (if perturbMap xStar p.1 p.2 = x then ν p else 0) =
      ν p * ∑ xStar : V → Bool,
        ∏ i : V, (if perturbCoord (xStar i) (p.1 i) (p.2 i) = x i then (1 : ℝ) else 0) *
          (if xStar i then ρ else 1 - ρ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xStar _ ↦ ?_
    have hcond : (if perturbMap xStar p.1 p.2 = x then (1 : ℝ) else 0) =
        ∏ i : V, if perturbCoord (xStar i) (p.1 i) (p.2 i) = x i then 1 else 0 := by
      by_cases h : perturbMap xStar p.1 p.2 = x
      · have hi (i : V) : perturbCoord (xStar i) (p.1 i) (p.2 i) = x i := congrFun h i
        simp [h, hi]
      · have hex : ∃ i : V, perturbCoord (xStar i) (p.1 i) (p.2 i) ≠ x i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (ite_eq_right_iff.mpr fun hc ↦ absurd hc hi₀)).symm
    have hmul : bernoulliProdDist V ρ xStar * (if perturbMap xStar p.1 p.2 = x then ν p else 0) =
        ν p * ((if perturbMap xStar p.1 p.2 = x then (1 : ℝ) else 0) *
          bernoulliProdDist V ρ xStar) := by
      by_cases h : perturbMap xStar p.1 p.2 = x
      · simp [h, mul_comm]
      · simp [h]
    rw [hmul, hcond, bernoulliProdDist_apply, ← Finset.prod_mul_distrib]
  rw [hinner]; congr 1
  have hswap := (Fintype.prod_sum fun (i : V) (b : Bool) ↦
    (if perturbCoord b (p.1 i) (p.2 i) = x i then (1 : ℝ) else 0) *
      (if b then ρ else 1 - ρ)).symm
  refine hswap.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [Fintype.sum_bool]
  cases p.2 i <;> cases p.1 i <;> cases x i <;> simp

/-- Second marginal (law of the perturbation indicator vector `Z`) of `ν`. -/
def zMarginal (ν : (V → Bool) × (V → Bool) → ℝ) (z : V → Bool) : ℝ := by
  classical exact ∑ y : V → Bool, ν (y, z)

/-- Definitional expansion of `ProbabilityTheory.zMarginal`. -/
theorem zMarginal_def (ν : (V → Bool) × (V → Bool) → ℝ) :
    zMarginal ν = fun z ↦ by classical exact ∑ y : V → Bool, ν (y, z) := rfl

/-- Evaluation formula for `ProbabilityTheory.zMarginal`. -/
@[simp, grind =]
theorem zMarginal_apply [DecidableEq V] (ν : (V → Bool) × (V → Bool) → ℝ) (z : V → Bool) :
    zMarginal ν z = ∑ y : V → Bool, ν (y, z) := by
  rw [zMarginal_def]; dsimp only; convert rfl

/-- If `ν` is a probability distribution on `(V → Bool) × (V → Bool)`, then `zMarginal ν` is a
probability distribution on `V → Bool`. -/
theorem isProbDist_zMarginal [DecidableEq V] {ν : (V → Bool) × (V → Bool) → ℝ}
    (hν : IsProbDist ν) : IsProbDist (zMarginal ν) := by
  refine isProbDist_iff.mpr ⟨fun z ↦ Finset.sum_nonneg fun y _ ↦ hν.nonneg (y, z), ?_⟩
  simp_rw [zMarginal_apply]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hν.sum_eq_one

/-- Coordinate mean vector `i ↦ E_η[X_i]` of a distribution `η` on `V → Bool`. -/
def meanBoolVec (η : (V → Bool) → ℝ) (i : V) : ℝ := by
  classical exact ctmcExpect η (coordReal i)

/-- Definitional expansion of `ProbabilityTheory.meanBoolVec`. -/
theorem meanBoolVec_def [DecidableEq V] (η : (V → Bool) → ℝ) (i : V) :
    meanBoolVec η i = ctmcExpect η (coordReal i) := by
  unfold meanBoolVec; convert rfl

/-- Nonnegativity `0 ≤ meanBoolVec η i` when `η ≥ 0` pointwise. -/
theorem meanBoolVec_nonneg {η : (V → Bool) → ℝ} (hη : ∀ x, 0 ≤ η x) (i : V) :
    0 ≤ meanBoolVec η i := by
  classical rw [meanBoolVec_def]; exact ctmcExpect_nonneg hη fun x ↦ coordReal_nonneg i x

/-- Upper bound `meanBoolVec η i ≤ 1` when `η` is a probability distribution. -/
theorem meanBoolVec_le_one [DecidableEq V] {η : (V → Bool) → ℝ} (hη : IsProbDist η) (i : V) :
    meanBoolVec η i ≤ 1 := by
  rw [meanBoolVec_def]
  exact (ctmcExpect_mono hη.nonneg fun x ↦ coordReal_le_one i x).trans_eq (ctmcExpect_const hη 1)

/-- Mean noise vector `z_i = E_ν[Z_i]` of a joint noise law `ν` on `(V → Bool) × (V → Bool)`. -/
def meanNoiseVec (ν : (V → Bool) × (V → Bool) → ℝ) (i : V) : ℝ := by
  classical exact ∑ p : (V → Bool) × (V → Bool), if p.2 i then ν p else 0

/-- Definitional expansion of `ProbabilityTheory.meanNoiseVec`. -/
theorem meanNoiseVec_def [DecidableEq V] (ν : (V → Bool) × (V → Bool) → ℝ) (i : V) :
    meanNoiseVec ν i = ∑ p : (V → Bool) × (V → Bool), if p.2 i then ν p else 0 := by
  unfold meanNoiseVec; convert rfl

/-- The mean noise vector `meanNoiseVec ν` coincides with `meanBoolVec (zMarginal ν)`. -/
theorem meanNoiseVec_eq_meanBoolVec_zMarginal (ν : (V → Bool) × (V → Bool) → ℝ) (i : V) :
    meanNoiseVec ν i = meanBoolVec (zMarginal ν) i := by
  classical
  rw [meanNoiseVec_def, meanBoolVec_def, ctmcExpect_def, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [zMarginal_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ ↦ by cases hz : z i <;> simp [hz]

/-- Nonnegativity `0 ≤ meanNoiseVec ν i` when `ν ≥ 0` pointwise. -/
theorem meanNoiseVec_nonneg {ν : (V → Bool) × (V → Bool) → ℝ} (hν : ∀ p, 0 ≤ ν p) (i : V) :
    0 ≤ meanNoiseVec ν i := by
  classical rw [meanNoiseVec_def]
  exact Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact hν p; exact le_rfl]

/-- Upper bound `meanNoiseVec ν i ≤ 1` when `ν` is a probability distribution. -/
theorem meanNoiseVec_le_one [DecidableEq V] {ν : (V → Bool) × (V → Bool) → ℝ}
    (hν : IsProbDist ν) (i : V) : meanNoiseVec ν i ≤ 1 := by
  rw [meanNoiseVec_eq_meanBoolVec_zMarginal]
  exact meanBoolVec_le_one (isProbDist_zMarginal hν) i

end PerturbedDist

end PerturbationMap

/-! ### 3. Negative dependence, negative correlation, and limit closure -/

section NegativeDependence

variable {V : Type*} [Fintype V]

/-- Negative dependence (`ND`) for a measure `η` on `V → Bool`:
for every `S : Finset V`, `E_η[∏ i ∈ S, x_i] ≤ ∏ i ∈ S, E_η[x_i]`. -/
def IsNegDep (η : (V → Bool) → ℝ) : Prop := by
  classical
  exact ∀ S : Finset V,
    ctmcExpect η (fun x ↦ ∏ i ∈ S, coordReal i x) ≤ ∏ i ∈ S, ctmcExpect η (coordReal i)

/-- Definitional expansion of `ProbabilityTheory.IsNegDep`. -/
theorem isNegDep_def [DecidableEq V] (η : (V → Bool) → ℝ) :
    IsNegDep η =
      (∀ S : Finset V,
        ctmcExpect η (fun x ↦ ∏ i ∈ S, coordReal i x) ≤ ∏ i ∈ S, ctmcExpect η (coordReal i)) := by
  unfold IsNegDep; convert rfl

/-- Characterization of `ProbabilityTheory.IsNegDep` by subset product expectations. -/
@[simp, grind =]
theorem isNegDep_iff [DecidableEq V] {η : (V → Bool) → ℝ} :
    IsNegDep η ↔
      ∀ S : Finset V,
        ctmcExpect η (fun x ↦ ∏ i ∈ S, coordReal i x) ≤ ∏ i ∈ S, ctmcExpect η (coordReal i) := by
  unfold IsNegDep; convert Iff.rfl

/-- Subset projection from `IsNegDep η`. -/
theorem IsNegDep.prod_le [DecidableEq V] {η : (V → Bool) → ℝ} (hη : IsNegDep η) (S : Finset V) :
    ctmcExpect η (fun x ↦ ∏ i ∈ S, coordReal i x) ≤ ∏ i ∈ S, ctmcExpect η (coordReal i) :=
  isNegDep_iff.mp hη S

/-- Pairwise coordinate covariance `Cov_η(X_i, X_j)` for `η` on `V → Bool`. -/
def coordCov (η : (V → Bool) → ℝ) (i j : V) : ℝ := by
  classical
  exact ctmcExpect η (fun x ↦ coordReal i x * coordReal j x) -
    ctmcExpect η (coordReal i) * ctmcExpect η (coordReal j)

/-- Definitional expansion of `ProbabilityTheory.coordCov`. -/
theorem coordCov_def [DecidableEq V] (η : (V → Bool) → ℝ) (i j : V) :
    coordCov η i j =
      ctmcExpect η (fun x ↦ coordReal i x * coordReal j x) -
        ctmcExpect η (coordReal i) * ctmcExpect η (coordReal j) := by
  unfold coordCov; convert rfl

/-- Symmetry of `ProbabilityTheory.coordCov`. -/
theorem coordCov_symm (η : (V → Bool) → ℝ) (i j : V) : coordCov η i j = coordCov η j i := by
  classical simp only [coordCov_def, mul_comm]

/-- Pairwise coordinate covariance of `bernoulliProdDist V ρ` vanishes for distinct vertices. -/
theorem coordCov_bernoulliProdDist_eq_zero (ρ : ℝ) {i j : V} (hij : i ≠ j) :
    coordCov (bernoulliProdDist V ρ) i j = 0 := by
  classical
  rw [coordCov_def, ctmcExpect_bernoulliProdDist_coordReal,
    ctmcExpect_bernoulliProdDist_coordReal, bernoulliProdDist_def]
  have hprod : (fun x : V → Bool ↦ coordReal i x * coordReal j x) =
      fun x ↦ ∏ k ∈ ({i, j} : Finset V), coordReal k x := by
    ext x; rw [Finset.prod_pair hij]
  rw [hprod, ctmcExpect_bernWeight_prod_coordReal, Finset.prod_pair hij]; simp

/-- Negative correlation (`NC`) for `η` on `V → Bool`: `Cov_η(X_i, X_j) ≤ 0` for all `i ≠ j`. -/
def IsNegCorr (η : (V → Bool) → ℝ) : Prop := ∀ ⦃i j : V⦄, i ≠ j → coordCov η i j ≤ 0

/-- Definitional expansion of `ProbabilityTheory.IsNegCorr`. -/
theorem isNegCorr_def (η : (V → Bool) → ℝ) :
    IsNegCorr η = ∀ ⦃i j : V⦄, i ≠ j → coordCov η i j ≤ 0 := rfl

/-- Characterization of `ProbabilityTheory.IsNegCorr` by nonpositive off-diagonal covariances. -/
@[simp, grind =]
theorem isNegCorr_iff {η : (V → Bool) → ℝ} :
    IsNegCorr η ↔ ∀ ⦃i j : V⦄, i ≠ j → coordCov η i j ≤ 0 := Iff.rfl

/-- Every negatively dependent measure (`IsNegDep`) is negatively correlated (`IsNegCorr`). -/
theorem IsNegDep.isNegCorr {η : (V → Bool) → ℝ} (hη : IsNegDep η) : IsNegCorr η := by
  classical
  intro i j hij
  have hpair := hη.prod_le ({i, j} : Finset V)
  have hprod : (fun x : V → Bool ↦ ∏ k ∈ ({i, j} : Finset V), coordReal k x) =
      fun x ↦ coordReal i x * coordReal j x := by ext x; rw [Finset.prod_pair hij]
  rw [hprod, Finset.prod_pair hij] at hpair
  rw [coordCov_def]
  exact sub_nonpos.mpr hpair

/-- Every product Bernoulli weight `bernWeight π` is negatively dependent (`IsNegDep`, with
equality). -/
theorem isNegDep_bernWeight (π : V → ℝ) : IsNegDep (bernWeight π) := by
  classical
  rw [isNegDep_iff]
  intro S
  rw [ctmcExpect_bernWeight_prod_coordReal]
  exact le_of_eq (Finset.prod_congr rfl fun i _ ↦ (ctmcExpect_bernWeight_coordReal π i).symm)

/-- The reference Bernoulli product `bernoulliProdDist V ρ` is negatively dependent (`IsNegDep`).
-/
theorem isNegDep_bernoulliProdDist (ρ : ℝ) : IsNegDep (bernoulliProdDist V ρ) :=
  isNegDep_bernWeight (Function.const V ρ)

/-- Closure of `IsNegDep` under pointwise limits along any nontrivial filter. -/
theorem IsNegDep.of_tendsto_pointwise {α : Type*} {l : Filter α} [l.NeBot]
    {ηs : α → (V → Bool) → ℝ} {η : (V → Bool) → ℝ} (hND : ∀ᶠ a in l, IsNegDep (ηs a))
    (htend : ∀ x : V → Bool, Tendsto (fun a ↦ ηs a x) l (𝓝 (η x))) :
    IsNegDep η := by
  classical
  rw [isNegDep_iff]; intro S
  have hL : Tendsto (fun a ↦ ctmcExpect (ηs a) (fun x ↦ ∏ i ∈ S, coordReal i x)) l
      (𝓝 (ctmcExpect η (fun x ↦ ∏ i ∈ S, coordReal i x))) := by
    simp_rw [ctmcExpect_def]
    exact tendsto_finsetSum Finset.univ fun x _ ↦ (htend x).mul_const (∏ i ∈ S, coordReal i x)
  have hR : Tendsto (fun a ↦ ∏ i ∈ S, ctmcExpect (ηs a) (coordReal i)) l
      (𝓝 (∏ i ∈ S, ctmcExpect η (coordReal i))) :=
    tendsto_finsetProd S fun i _ ↦ by
      simp_rw [ctmcExpect_def]
      exact tendsto_finsetSum Finset.univ fun x _ ↦ (htend x).mul_const (coordReal i x)
  exact le_of_tendsto_of_tendsto hL hR (hND.mono fun a ha ↦ ha.prod_le S)

/-- Closure of `IsNegDep` under total-variation convergence along any nontrivial filter. -/
theorem IsNegDep.of_tendsto_tvDistVec {α : Type*} {l : Filter α} [l.NeBot] [DecidableEq V]
    {ηs : α → (V → Bool) → ℝ} {η : (V → Bool) → ℝ} (hND : ∀ᶠ a in l, IsNegDep (ηs a))
    (htend : Tendsto (fun a ↦ tvDistVec (ηs a) η) l (𝓝 0)) :
    IsNegDep η := by
  refine IsNegDep.of_tendsto_pointwise hND fun x ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun a ↦ 2 * tvDistVec (ηs a) η) l (𝓝 0) := by simpa using htend.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
  rw [Real.norm_eq_abs, tvDistVec_apply]
  have hle : |ηs a x - η x| ≤ ∑ y : V → Bool, |ηs a y - η y| :=
    Finset.single_le_sum (f := fun y : V → Bool ↦ |ηs a y - η y|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
  linarith

section NegDepWitnesses

variable [DecidableEq V]

private lemma ctmcExpect_twoPointHalf (x₀ x₁ : V → Bool) (f : (V → Bool) → ℝ) :
    ctmcExpect (fun x ↦ (1 / 2 : ℝ) * (if x = x₀ then 1 else 0) +
        (1 / 2 : ℝ) * (if x = x₁ then 1 else 0)) f =
      (1 / 2 : ℝ) * f x₀ + (1 / 2 : ℝ) * f x₁ := by
  rw [ctmcExpect_def]
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma isProbDist_twoPointHalf (x₀ x₁ : V → Bool) :
    IsProbDist (fun x : V → Bool ↦
      (1 / 2 : ℝ) * (if x = x₀ then 1 else 0) + (1 / 2 : ℝ) * (if x = x₁ then 1 else 0)) := by
  refine isProbDist_iff.mpr ⟨fun x ↦ by split_ifs <;> norm_num, ?_⟩
  have h1 := ctmcExpect_twoPointHalf x₀ x₁ (fun _ ↦ (1 : ℝ))
  simp only [ctmcExpect_def, mul_one] at h1; linarith

variable [Nontrivial V]

/-- Positive `[Nontrivial V]` witness for `IsNegDep` and `IsNegCorr`: a two-point anti-correlated
probability distribution on `V → Bool` with strictly negative covariance between two distinct
vertices. -/
theorem exists_isProbDist_isNegDep_and_isNegCorr :
    ∃ η : (V → Bool) → ℝ,
      IsProbDist η ∧ IsNegDep η ∧ IsNegCorr η ∧ ∃ i j : V, i ≠ j ∧ coordCov η i j < 0 := by
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne V
  let x₀ : V → Bool := fun i ↦ decide (i = i₀)
  let x₁ : V → Bool := fun i ↦ decide (i = i₁)
  let η : (V → Bool) → ℝ := fun x ↦
    (1 / 2 : ℝ) * (if x = x₀ then 1 else 0) + (1 / 2 : ℝ) * (if x = x₁ then 1 else 0)
  have hprob : IsProbDist η := isProbDist_twoPointHalf x₀ x₁
  have hexp (f : (V → Bool) → ℝ) : ctmcExpect η f = (1 / 2 : ℝ) * f x₀ + (1 / 2 : ℝ) * f x₁ :=
    ctmcExpect_twoPointHalf x₀ x₁ f
  have hmean (i : V) : ctmcExpect η (coordReal i) =
      (if i = i₀ then (1 / 2 : ℝ) else 0) + (if i = i₁ then (1 / 2 : ℝ) else 0) := by
    rw [hexp]; simp only [coordReal_apply, x₀, x₁, decide_eq_true_eq]; split_ifs <;> ring
  have hND : IsNegDep η := by
    rw [isNegDep_iff]; intro S
    by_cases hout : ∃ j ∈ S, j ≠ i₀ ∧ j ≠ i₁
    · obtain ⟨j, hj, hj0, hj1⟩ := hout
      have h0 : ∏ i ∈ S, coordReal i x₀ = 0 := Finset.prod_eq_zero hj (by simp [x₀, hj0])
      have h1 : ∏ i ∈ S, coordReal i x₁ = 0 := Finset.prod_eq_zero hj (by simp [x₁, hj1])
      rw [hexp, h0, h1, mul_zero, add_zero]
      exact Finset.prod_nonneg fun i _ ↦ ctmcExpect_nonneg hprob.nonneg fun x ↦ coordReal_nonneg i x
    · have hin : ∀ j ∈ S, j = i₀ ∨ j = i₁ := fun j hj ↦ by
        by_contra hnot; push Not at hnot; exact hout ⟨j, hj, hnot.1, hnot.2⟩
      by_cases h0 : i₀ ∈ S <;> by_cases h1 : i₁ ∈ S
      · have hx0 : ∏ i ∈ S, coordReal i x₀ = 0 := Finset.prod_eq_zero h1 (by simp [x₀, hne.symm])
        have hx1 : ∏ i ∈ S, coordReal i x₁ = 0 := Finset.prod_eq_zero h0 (by simp [x₁, hne])
        rw [hexp, hx0, hx1, mul_zero, add_zero]
        exact Finset.prod_nonneg fun i _ ↦
          ctmcExpect_nonneg hprob.nonneg fun x ↦ coordReal_nonneg i x
      · have hS : S = {i₀} := Finset.ext fun i ↦
          ⟨fun hi ↦ Finset.mem_singleton.mpr ((hin i hi).elim id (fun h ↦ absurd (h ▸ hi) h1)),
            fun hi ↦ (Finset.mem_singleton.mp hi) ▸ h0⟩
        subst hS; simp [hexp, x₀, x₁, hne]
      · have hS : S = {i₁} := Finset.ext fun i ↦
          ⟨fun hi ↦ Finset.mem_singleton.mpr ((hin i hi).elim (fun h ↦ absurd (h ▸ hi) h0) id),
            fun hi ↦ (Finset.mem_singleton.mp hi) ▸ h1⟩
        subst hS; simp [hexp, x₀, x₁, hne.symm]
      · have hS : S = ∅ := Finset.ext fun i ↦
          ⟨fun hi ↦ (hin i hi).elim (fun h ↦ absurd (h ▸ hi) h0) (fun h ↦ absurd (h ▸ hi) h1),
            fun hi ↦ absurd hi (Finset.notMem_empty i)⟩
        subst hS; simp [hexp]; norm_num
  have hcov : coordCov η i₀ i₁ < 0 := by
    rw [coordCov_def, hexp, hmean i₀, hmean i₁]
    simp only [coordReal_apply, x₀, x₁, decide_eq_true_eq, ↓reduceIte, hne, hne.symm, mul_zero,
      zero_mul, add_zero, zero_add]
    norm_num
  exact ⟨η, hprob, hND, hND.isNegCorr, i₀, i₁, hne, hcov⟩

/-- Negative `[Nontrivial V]` witness for `IsNegCorr` and `IsNegDep`: an all-equal two-point
probability distribution on `V → Bool` has strictly positive covariance between distinct vertices.
-/
theorem exists_isProbDist_not_isNegCorr_and_not_isNegDep :
    ∃ η : (V → Bool) → ℝ, IsProbDist η ∧ ¬ IsNegCorr η ∧ ¬ IsNegDep η := by
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne V
  let y₀ : V → Bool := fun _ ↦ false
  let y₁ : V → Bool := fun _ ↦ true
  let η : (V → Bool) → ℝ := fun x ↦
    (1 / 2 : ℝ) * (if x = y₀ then 1 else 0) + (1 / 2 : ℝ) * (if x = y₁ then 1 else 0)
  have hprob : IsProbDist η := isProbDist_twoPointHalf y₀ y₁
  have hexp (f : (V → Bool) → ℝ) : ctmcExpect η f = (1 / 2 : ℝ) * f y₀ + (1 / 2 : ℝ) * f y₁ :=
    ctmcExpect_twoPointHalf y₀ y₁ f
  have hcov : 0 < coordCov η i₀ i₁ := by
    rw [coordCov_def, hexp, hexp, hexp]
    simp only [coordReal_apply, y₀, y₁, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, zero_add]
    norm_num
  have hnotNC : ¬ IsNegCorr η := fun hNC ↦ by linarith [hNC hne]
  exact ⟨η, hprob, hnotNC, fun hND ↦ hnotNC hND.isNegCorr⟩

end NegDepWitnesses

end NegativeDependence


end

end Papers.arxiv_2201_03463
