module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RuijsenaarsMacdonald.DifferenceAlgebra
public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2204_03677.RatFuncHyperplane
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Localization.NumDen

/-!
# Algebra of Rational Shift Operators and Analytic / Exponential Actions

This module instantiates, under standard Lean axioms, the non-commutative `ℂ`-algebra
`RationalShiftOp n` of multivariate shift operators $\sum_\tau a_\tau(z) T_\tau$ with rational
coefficients $a_\tau \in \mathbb{C}(z_1, \dots, z_n)$ as `RuijsenaarsMacdonald.ShiftDiffOp
(shiftRatFuncAct n)`, together with its algebraic action `applyRatExp` on rational-exponential
functions $R(z) \exp\langle z, x \rangle$, its unique analytic action `applyEntire` on entire
functions on $\mathbb{C}^n$, the iterated hyperplane division criterion
`hasEntireApplication_of_forall_isNonSingular`, and the polynomiality bridge
`exists_mvPolynomial_of_entire_ratExp`.

## Main declarations

* `shiftRatFuncAct`, `RationalShiftOp`, `singleShift`, `diffOp`: `ℂ`-algebra of finitely supported
  shift operators instantiated via `RuijsenaarsMacdonald.ShiftDiffOp` with twisted multiplication
  $a_\tau(z) T_\tau \cdot b_\sigma(z) T_\sigma = a_\tau(z) b_\sigma(z + \tau) T_{\tau + \sigma}$
  and difference operator constructor $\sum_{\tau \in S} a_\tau(z) (T_\tau - 1)$.
* `applyRatExp`, `applyRatExp_mul_op`, `applyRatExp_pow`: left algebra action of `RationalShiftOp n`
  on `R(z) exp⟨z, x⟩`.
* `IsEntireExtension`, `HasEntireApplication`, `applyEntire`, `applyEntire_mul`: unique analytic
  continuation of $(D p)(z)$ to an entire function on `ℂⁿ`, closed under operator addition, scalar
  multiplication, and composition.
* `IsNonSingularAtHyperplane`, `hasEntireApplication_of_forall_isNonSingular`: hyperplane
  residue-cancellation predicate and global entire-application theorem via iterated `hypDiv`.
* `HasLinearFactorDenominators`, `exists_mvPolynomial_of_entire_ratExp`: algebra-closed linear
  denominator predicate and polynomiality of $(D [P_0(z) e^{\langle z, x \rangle}]) e^{-\langle z,
  x \rangle}$ whenever the analytic action is entire.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

* Section 3, lines 551–556:
  `shiftRatFuncAct`, `RationalShiftOp`, `singleShift`, `diffOp`.
* Section 3, lines 594–681:
  `IsEntireExtension`, `HasEntireApplication`, `applyEntire`, `IsNonSingularAtHyperplane`,
  `hasEntireApplication_of_forall_isNonSingular`.
* Section 5, lines 944–952, 1001–1006: `applyRatExp`, `applyEntire_mul`,
  `exists_mvPolynomial_of_entire_ratExp`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. The Rational Shift Algebra `RationalShiftOp n` via `RuijsenaarsMacdonald.ShiftDiffOp` -/

section ShiftAlgebra

/-- Monoid homomorphism `Multiplicative (Fin n → ℂ) →* (RatFuncn n →ₐ[ℂ] RatFuncn n)`
sending `Multiplicative.ofAdd τ` to the translation automorphism `shiftRatFunc τ`. -/
@[expose] noncomputable def shiftRatFuncAct (n : ℕ) :
    Multiplicative (Fin n → ℂ) →* (RatFuncn n →ₐ[ℂ] RatFuncn n) where
  toFun τ := (shiftRatFunc (Multiplicative.toAdd τ)).toAlgHom
  map_one' := AlgHom.ext fun f ↦ shiftRatFunc_zero f
  map_mul' τ σ :=
    AlgHom.ext fun f ↦ shiftRatFunc_add (Multiplicative.toAdd τ) (Multiplicative.toAdd σ) f

@[simp]
theorem shiftRatFuncAct_ofAdd {n : ℕ} (τ : Fin n → ℂ) (f : RatFuncn n) :
    shiftRatFuncAct n (Multiplicative.ofAdd τ) f = shiftRatFunc τ f := rfl

/-- Multivariate difference/shift operators $\sum_{\tau \in \mathbb{C}^n} a_\tau(z) T_\tau$ with
rational coefficients `a_τ : RatFuncn n` and finite shift support, instantiated as
`RuijsenaarsMacdonald.ShiftDiffOp (shiftRatFuncAct n)`. -/
abbrev RationalShiftOp (n : ℕ) := RuijsenaarsMacdonald.ShiftDiffOp (shiftRatFuncAct n)

/-- Rational coefficient $a_\tau(z)$ of $T_\tau$ in `D : RationalShiftOp n`. -/
def RationalShiftOp.coeff {n : ℕ} (D : RationalShiftOp n) (τ : Fin n → ℂ) : RatFuncn n :=
  D.toFinsupp τ

/-- Finite support of shifts `τ` with `D.coeff τ ≠ 0`. -/
def RationalShiftOp.support {n : ℕ} (D : RationalShiftOp n) : Finset (Fin n → ℂ) :=
  D.toFinsupp.support

@[ext]
theorem RationalShiftOp.ext {n : ℕ} {D₁ D₂ : RationalShiftOp n}
    (h : ∀ τ : Fin n → ℂ, D₁.coeff τ = D₂.coeff τ) : D₁ = D₂ :=
  RuijsenaarsMacdonald.ShiftDiffOp.toFinsupp_injective (Finsupp.ext h)

@[simp]
theorem RationalShiftOp.mem_support_iff {n : ℕ} {D : RationalShiftOp n} {τ : Fin n → ℂ} :
    τ ∈ D.support ↔ D.coeff τ ≠ 0 :=
  Finsupp.mem_support_iff

theorem RationalShiftOp.coeff_eq_zero_of_notMem_support {n : ℕ} {D : RationalShiftOp n}
    {τ : Fin n → ℂ} (h : τ ∉ D.support) : D.coeff τ = 0 := by
  rwa [RationalShiftOp.mem_support_iff, not_not] at h

/-- Atomic shift operator $c(z) T_\tau$. -/
noncomputable abbrev singleShift {n : ℕ} (τ : Fin n → ℂ) (c : RatFuncn n) :
    RationalShiftOp n :=
  RuijsenaarsMacdonald.ShiftDiffOp.single τ c

theorem singleShift_def {n : ℕ} (τ : Fin n → ℂ) (c : RatFuncn n) :
    singleShift τ c = RuijsenaarsMacdonald.ShiftDiffOp.single τ c := rfl

@[simp]
theorem coeff_singleShift {n : ℕ} (τ : Fin n → ℂ) (c : RatFuncn n) (ν : Fin n → ℂ) :
    (singleShift τ c).coeff ν = by classical exact if τ = ν then c else 0 := by
  classical
  change (RuijsenaarsMacdonald.ShiftDiffOp.single τ c : RationalShiftOp n).toFinsupp ν = _
  rw [RuijsenaarsMacdonald.ShiftDiffOp.toFinsupp_single, Finsupp.single_apply]

@[simp]
theorem RationalShiftOp.coeff_zero {n : ℕ} (τ : Fin n → ℂ) :
    (0 : RationalShiftOp n).coeff τ = 0 := by
  change (0 : RationalShiftOp n).toFinsupp τ = 0
  rw [RuijsenaarsMacdonald.ShiftDiffOp.toFinsupp_zero, Finsupp.zero_apply]

@[simp]
theorem RationalShiftOp.coeff_add {n : ℕ} (D₁ D₂ : RationalShiftOp n) (τ : Fin n → ℂ) :
    (D₁ + D₂).coeff τ = D₁.coeff τ + D₂.coeff τ := by
  change (D₁ + D₂).toFinsupp τ = D₁.toFinsupp τ + D₂.toFinsupp τ
  rw [RuijsenaarsMacdonald.ShiftDiffOp.toFinsupp_add, Finsupp.add_apply]

@[simp]
theorem RationalShiftOp.coeff_neg {n : ℕ} (D : RationalShiftOp n) (τ : Fin n → ℂ) :
    (-D).coeff τ = -D.coeff τ := by
  change (-D).toFinsupp τ = -D.toFinsupp τ
  rw [RuijsenaarsMacdonald.ShiftDiffOp.toFinsupp_neg, Finsupp.neg_apply]

@[simp]
theorem RationalShiftOp.coeff_sub {n : ℕ} (D₁ D₂ : RationalShiftOp n) (τ : Fin n → ℂ) :
    (D₁ - D₂).coeff τ = D₁.coeff τ - D₂.coeff τ := by
  change (D₁ - D₂).toFinsupp τ = D₁.toFinsupp τ - D₂.toFinsupp τ
  rw [RuijsenaarsMacdonald.ShiftDiffOp.toFinsupp_sub, Finsupp.sub_apply]

@[simp]
theorem RationalShiftOp.support_zero {n : ℕ} : (0 : RationalShiftOp n).support = ∅ := by
  change (0 : RationalShiftOp n).toFinsupp.support = ∅
  rw [RuijsenaarsMacdonald.ShiftDiffOp.toFinsupp_zero, Finsupp.support_zero]

theorem RationalShiftOp.support_add_subset {n : ℕ} (D₁ D₂ : RationalShiftOp n) :
    (D₁ + D₂).support ⊆ by classical exact D₁.support ∪ D₂.support := by
  classical
  change (D₁ + D₂).toFinsupp.support ⊆ D₁.toFinsupp.support ∪ D₂.toFinsupp.support
  rw [RuijsenaarsMacdonald.ShiftDiffOp.toFinsupp_add]
  exact Finsupp.support_add

@[simp]
theorem RationalShiftOp.support_neg {n : ℕ} (D : RationalShiftOp n) :
    (-D).support = D.support := by
  ext ν
  simp [RationalShiftOp.mem_support_iff]

theorem RationalShiftOp.support_sub_subset {n : ℕ} (D₁ D₂ : RationalShiftOp n) :
    (D₁ - D₂).support ⊆ by classical exact D₁.support ∪ D₂.support := by
  classical
  rw [sub_eq_add_neg, ← D₂.support_neg]
  exact RationalShiftOp.support_add_subset D₁ (-D₂)

@[simp]
theorem RationalShiftOp.coeff_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → RationalShiftOp n) (τ : Fin n → ℂ) :
    (∑ i ∈ s, f i).coeff τ = ∑ i ∈ s, (f i).coeff τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, RationalShiftOp.coeff_add, ih, Finset.sum_insert ha]

theorem singleShift_zero {n : ℕ} (τ : Fin n → ℂ) : singleShift τ (0 : RatFuncn n) = 0 :=
  RuijsenaarsMacdonald.ShiftDiffOp.single_zero τ

theorem singleShift_add {n : ℕ} (τ : Fin n → ℂ) (c₁ c₂ : RatFuncn n) :
    singleShift τ (c₁ + c₂) = singleShift τ c₁ + singleShift τ c₂ :=
  RuijsenaarsMacdonald.ShiftDiffOp.single_add τ c₁ c₂

theorem singleShift_neg {n : ℕ} (τ : Fin n → ℂ) (c : RatFuncn n) :
    singleShift τ (-c) = -singleShift τ c :=
  RuijsenaarsMacdonald.ShiftDiffOp.single_neg τ c

theorem singleShift_sub {n : ℕ} (τ : Fin n → ℂ) (c₁ c₂ : RatFuncn n) :
    singleShift τ (c₁ - c₂) = singleShift τ c₁ - singleShift τ c₂ :=
  RuijsenaarsMacdonald.ShiftDiffOp.single_sub τ c₁ c₂

theorem support_singleShift_subset {n : ℕ} (τ : Fin n → ℂ) (c : RatFuncn n) :
    (singleShift τ c).support ⊆ {τ} := by
  classical
  change (RuijsenaarsMacdonald.ShiftDiffOp.single τ c : RationalShiftOp n).toFinsupp.support ⊆
    {τ}
  rw [RuijsenaarsMacdonald.ShiftDiffOp.toFinsupp_single]
  exact Finsupp.support_single_subset

theorem RationalShiftOp.sum_support_singleShift {n : ℕ} (D : RationalShiftOp n) :
    ∑ τ ∈ D.support, singleShift τ (D.coeff τ) = D :=
  RuijsenaarsMacdonald.ShiftDiffOp.sum_toFinsupp_single D

private lemma mul_eq_sum_of_subset {n : ℕ} (D₁ D₂ : RationalShiftOp n)
    {U₁ U₂ : Finset (Fin n → ℂ)} (h₁ : D₁.support ⊆ U₁) (h₂ : D₂.support ⊆ U₂) :
    D₁ * D₂ = ∑ τ ∈ U₁, ∑ σ ∈ U₂,
      singleShift (τ + σ) (D₁.coeff τ * shiftRatFunc τ (D₂.coeff σ)) := by
  conv_lhs => rw [← D₁.sum_support_singleShift, ← D₂.sum_support_singleShift]
  rw [Finset.sum_mul]
  rw [Finset.sum_subset h₁]
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_subset h₂]
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [RuijsenaarsMacdonald.ShiftDiffOp.single_mul_single, shiftRatFuncAct_ofAdd]
    · intro σ _ hσ
      rw [D₂.coeff_eq_zero_of_notMem_support hσ, singleShift_zero, mul_zero]
  · intro τ _ hτ
    rw [D₁.coeff_eq_zero_of_notMem_support hτ]
    simp

theorem RationalShiftOp.coeff_mul {n : ℕ} (D₁ D₂ : RationalShiftOp n) (ν : Fin n → ℂ) :
    (D₁ * D₂).coeff ν = by
      classical
      exact ∑ τ ∈ D₁.support, ∑ σ ∈ D₂.support with τ + σ = ν,
        D₁.coeff τ * shiftRatFunc τ (D₂.coeff σ) := by
  classical
  rw [mul_eq_sum_of_subset D₁ D₂ Finset.Subset.rfl Finset.Subset.rfl]
  simp only [RationalShiftOp.coeff_finset_sum, coeff_singleShift]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.sum_filter]

theorem singleShift_mul_singleShift {n : ℕ} (τ σ : Fin n → ℂ) (c₁ c₂ : RatFuncn n) :
    singleShift τ c₁ * singleShift σ c₂ = singleShift (τ + σ) (c₁ * shiftRatFunc τ c₂) := by
  rw [RuijsenaarsMacdonald.ShiftDiffOp.single_mul_single, shiftRatFuncAct_ofAdd]

theorem RationalShiftOp.one_def {n : ℕ} : (1 : RationalShiftOp n) = singleShift 0 1 :=
  RuijsenaarsMacdonald.ShiftDiffOp.one_def

@[simp]
theorem RationalShiftOp.coeff_one {n : ℕ} (ν : Fin n → ℂ) :
    (1 : RationalShiftOp n).coeff ν = by classical exact if 0 = ν then 1 else 0 := by
  rw [RationalShiftOp.one_def, coeff_singleShift]

theorem RationalShiftOp.algebraMap_eq {n : ℕ} (c : ℂ) :
    algebraMap ℂ (RationalShiftOp n) c = singleShift 0 (algebraMap ℂ (RatFuncn n) c) :=
  RuijsenaarsMacdonald.ShiftDiffOp.algebraMap_apply c

@[simp]
theorem RationalShiftOp.coeff_smul {n : ℕ} (c : ℂ) (D : RationalShiftOp n) (ν : Fin n → ℂ) :
    (c • D).coeff ν = algebraMap ℂ (RatFuncn n) c * D.coeff ν := by
  change (c • D).toFinsupp ν = algebraMap ℂ (RatFuncn n) c * D.toFinsupp ν
  rw [RuijsenaarsMacdonald.ShiftDiffOp.toFinsupp_smul, Finsupp.smul_apply, Algebra.smul_def]

/-- Difference operator $\sum_{\tau \in S} a_\tau(z) (T_\tau - 1) \in \mathrm{RationalShiftOp}\, n$
in the Macdonald–Ruijsenaars ansatz. -/
noncomputable def diffOp {n : ℕ} (S : Finset (Fin n → ℂ)) (a : (Fin n → ℂ) → RatFuncn n) :
    RationalShiftOp n :=
  ∑ τ ∈ S, (singleShift τ (a τ) - singleShift 0 (a τ))

theorem diffOp_def {n : ℕ} (S : Finset (Fin n → ℂ)) (a : (Fin n → ℂ) → RatFuncn n) :
    diffOp S a = ∑ τ ∈ S, (singleShift τ (a τ) - singleShift 0 (a τ)) := by rfl

theorem support_diffOp_subset {n : ℕ} (S : Finset (Fin n → ℂ)) (a : (Fin n → ℂ) → RatFuncn n) :
    (diffOp S a).support ⊆ by classical exact insert 0 S := by
  classical
  intro ν hν
  rw [RationalShiftOp.mem_support_iff, diffOp_def, RationalShiftOp.coeff_finset_sum] at hν
  by_contra hnot
  rw [Finset.mem_insert, not_or] at hnot
  refine hν (Finset.sum_eq_zero fun τ hτ ↦ ?_)
  have hτν : τ ≠ ν := fun heq ↦ hnot.2 (heq ▸ hτ)
  simp [hτν, Ne.symm hnot.1]

theorem coeff_diffOp_of_mem {n : ℕ} {S : Finset (Fin n → ℂ)} (hS0 : (0 : Fin n → ℂ) ∉ S)
    (a : (Fin n → ℂ) → RatFuncn n) {τ : Fin n → ℂ} (hτ : τ ∈ S) :
    (diffOp S a).coeff τ = a τ := by
  classical
  have hτ0 : (0 : Fin n → ℂ) ≠ τ := fun heq ↦ hS0 (heq ▸ hτ)
  rw [diffOp_def, RationalShiftOp.coeff_finset_sum, Finset.sum_eq_single τ]
  · simp [hτ0]
  · intro σ _ hστ; simp [hστ, hτ0]
  · intro h; exact (h hτ).elim

theorem coeff_diffOp_zero {n : ℕ} {S : Finset (Fin n → ℂ)} (hS0 : (0 : Fin n → ℂ) ∉ S)
    (a : (Fin n → ℂ) → RatFuncn n) :
    (diffOp S a).coeff 0 = -∑ τ ∈ S, a τ := by
  classical
  rw [diffOp_def, RationalShiftOp.coeff_finset_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hτ0 : τ ≠ 0 := fun heq ↦ hS0 (heq ▸ hτ)
  simp [hτ0]

end ShiftAlgebra

/-! ### 2. Algebraic Action `applyRatExp` on $R(z) \exp\langle z, x \rangle$ -/

section RatExpAction

/-- Algebraic action of `D : RationalShiftOp n` on the rational-exponential function
$R(z) \exp\langle z, x \rangle$, returning the rational prefactor $R_1(z)$ of
$D [R(z) \exp\langle z, x \rangle] = R_1(z) \exp\langle z, x \rangle$. -/
noncomputable def applyRatExp {n : ℕ} (D : RationalShiftOp n) (x : Fin n → ℂ) (R : RatFuncn n) :
    RatFuncn n :=
  ∑ τ ∈ D.support,
    algebraMap ℂ (RatFuncn n) (Complex.exp (bilinPair τ x)) * D.coeff τ * shiftRatFunc τ R

theorem applyRatExp_def {n : ℕ} (D : RationalShiftOp n) (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp D x R =
      ∑ τ ∈ D.support,
        algebraMap ℂ (RatFuncn n) (Complex.exp (bilinPair τ x)) * D.coeff τ *
          shiftRatFunc τ R := by rfl

private lemma applyRatExp_eq_sum_of_subset {n : ℕ} (D : RationalShiftOp n) (x : Fin n → ℂ)
    (R : RatFuncn n) {U : Finset (Fin n → ℂ)} (hU : D.support ⊆ U) :
    applyRatExp D x R =
      ∑ τ ∈ U, algebraMap ℂ (RatFuncn n) (Complex.exp (bilinPair τ x)) * D.coeff τ *
        shiftRatFunc τ R := by
  rw [applyRatExp_def, Finset.sum_subset hU]
  intro τ _ hτ
  rw [D.coeff_eq_zero_of_notMem_support hτ, mul_zero, zero_mul]

@[simp]
theorem applyRatExp_zero_op {n : ℕ} (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp (0 : RationalShiftOp n) x R = 0 := by
  simp [applyRatExp_def]

@[simp]
theorem applyRatExp_singleShift {n : ℕ} (τ : Fin n → ℂ) (c : RatFuncn n) (x : Fin n → ℂ)
    (R : RatFuncn n) :
    applyRatExp (singleShift τ c) x R =
      algebraMap ℂ (RatFuncn n) (Complex.exp (bilinPair τ x)) * c * shiftRatFunc τ R := by
  rw [applyRatExp_eq_sum_of_subset _ _ _ (support_singleShift_subset τ c)]
  simp

@[simp]
theorem applyRatExp_one_op {n : ℕ} (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp (1 : RationalShiftOp n) x R = R := by
  rw [RationalShiftOp.one_def, applyRatExp_singleShift]
  simp

@[simp]
theorem applyRatExp_algebraMap_op {n : ℕ} (c : ℂ) (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp (algebraMap ℂ (RationalShiftOp n) c) x R =
      algebraMap ℂ (RatFuncn n) c * R := by
  rw [RationalShiftOp.algebraMap_eq, applyRatExp_singleShift]
  simp

theorem applyRatExp_add_op {n : ℕ} (D₁ D₂ : RationalShiftOp n) (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp (D₁ + D₂) x R = applyRatExp D₁ x R + applyRatExp D₂ x R := by
  classical
  rw [applyRatExp_eq_sum_of_subset _ _ _ (RationalShiftOp.support_add_subset D₁ D₂),
    applyRatExp_eq_sum_of_subset D₁ _ _
      (Finset.subset_union_left (s₁ := D₁.support) (s₂ := D₂.support)),
    applyRatExp_eq_sum_of_subset D₂ _ _
      (Finset.subset_union_right (s₁ := D₁.support) (s₂ := D₂.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [RationalShiftOp.coeff_add]; ring

theorem applyRatExp_neg_op {n : ℕ} (D : RationalShiftOp n) (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp (-D) x R = -applyRatExp D x R := by
  have h := applyRatExp_add_op D (-D) x R
  rw [add_neg_cancel, applyRatExp_zero_op] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem applyRatExp_sub_op {n : ℕ} (D₁ D₂ : RationalShiftOp n) (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp (D₁ - D₂) x R = applyRatExp D₁ x R - applyRatExp D₂ x R := by
  rw [sub_eq_add_neg, applyRatExp_add_op, applyRatExp_neg_op, sub_eq_add_neg]

theorem applyRatExp_finset_sum_op {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → RationalShiftOp n) (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp (∑ i ∈ s, f i) x R = ∑ i ∈ s, applyRatExp (f i) x R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, applyRatExp_add_op, ih, Finset.sum_insert ha]

theorem applyRatExp_add_right {n : ℕ} (D : RationalShiftOp n) (x : Fin n → ℂ)
    (R₁ R₂ : RatFuncn n) :
    applyRatExp D x (R₁ + R₂) = applyRatExp D x R₁ + applyRatExp D x R₂ := by
  simp only [applyRatExp_def, map_add, mul_add, Finset.sum_add_distrib]

/-- Composition law `applyRatExp (D₁ * D₂) x R = applyRatExp D₁ x (applyRatExp D₂ x R)`. -/
theorem applyRatExp_mul_op {n : ℕ} (D₁ D₂ : RationalShiftOp n) (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp (D₁ * D₂) x R = applyRatExp D₁ x (applyRatExp D₂ x R) := by
  have hsum_right : ∀ (M : RationalShiftOp n) (s : Finset (Fin n → ℂ))
      (g : (Fin n → ℂ) → RatFuncn n),
      applyRatExp M x (∑ i ∈ s, g i) = ∑ i ∈ s, applyRatExp M x (g i) := by
    intro M s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [applyRatExp_def]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, applyRatExp_add_right, ih, Finset.sum_insert ha]
  conv_lhs => rw [← D₁.sum_support_singleShift, ← D₂.sum_support_singleShift, Finset.sum_mul]
  rw [applyRatExp_finset_sum_op]
  conv_rhs => rw [← D₁.sum_support_singleShift, ← D₂.sum_support_singleShift]
  rw [applyRatExp_finset_sum_op, applyRatExp_finset_sum_op]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.mul_sum, applyRatExp_finset_sum_op, hsum_right]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [singleShift_mul_singleShift, applyRatExp_singleShift, applyRatExp_singleShift,
    applyRatExp_singleShift, bilinPair_add_left, Complex.exp_add, map_mul, map_mul, map_mul,
    AlgEquiv.commutes, shiftRatFunc_add]
  ring

/-- Iterated power law `applyRatExp (D ^ k) x R = (applyRatExp D x)^[k] R`. -/
theorem applyRatExp_pow {n : ℕ} (D : RationalShiftOp n) (k : ℕ) (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp (D ^ k) x R = (applyRatExp D x)^[k] R := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', applyRatExp_mul_op, ih, Function.iterate_succ_apply']

theorem applyRatExp_diffOp {n : ℕ} (S : Finset (Fin n → ℂ)) (a : (Fin n → ℂ) → RatFuncn n)
    (x : Fin n → ℂ) (R : RatFuncn n) :
    applyRatExp (diffOp S a) x R =
      ∑ τ ∈ S, a τ *
        (algebraMap ℂ (RatFuncn n) (Complex.exp (bilinPair τ x)) * shiftRatFunc τ R - R) := by
  rw [diffOp_def, applyRatExp_finset_sum_op]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [applyRatExp_sub_op, applyRatExp_singleShift, applyRatExp_singleShift, bilinPair_zero_left,
    Complex.exp_zero, map_one, one_mul, shiftRatFunc_zero]
  ring

end RatExpAction

/-! ### 3. Analytic Action `applyEntire` on Entire Functions on `ℂⁿ` -/

section AnalyticAction

private lemma analyticOnNhd_eval_poly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    AnalyticOnNhd ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) Set.univ := by
  intro z₀ _
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfn : (fun z : Fin n → ℂ ↦ MvPolynomial.eval z (MvPolynomial.C c)) = fun _ ↦ c := by
      ext z; simp
    rw [hfn]; exact analyticAt_const
  | add p q hp hq =>
    have hfn : (fun z : Fin n → ℂ ↦ MvPolynomial.eval z (p + q)) =
        fun z ↦ MvPolynomial.eval z p + MvPolynomial.eval z q := by
      ext z; simp
    rw [hfn]; exact hp.add hq
  | mul_X p i hp =>
    have hfn : (fun z : Fin n → ℂ ↦ MvPolynomial.eval z (p * MvPolynomial.X i)) =
        fun z ↦ MvPolynomial.eval z p *
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i) z := by
      ext z; simp
    rw [hfn]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt z₀)

private lemma continuous_eval_poly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous fun z : Fin n → ℂ ↦ MvPolynomial.eval z P :=
  continuous_iff_continuousAt.mpr fun z ↦ (analyticOnNhd_eval_poly P z (mem_univ z)).continuousAt

private lemma continuous_of_analytic {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) : Continuous f :=
  continuous_iff_continuousAt.mpr fun z ↦ (hf z (mem_univ z)).continuousAt

private lemma continuous_sum_finset {n : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → (Fin n → ℂ) → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfn : (fun z ↦ ∑ i ∈ insert a s, f i z) =
        fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhd_sum_finset {n : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → (Fin n → ℂ) → ℂ) (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Set.univ) :
    AnalyticOnNhd ℂ (fun z ↦ ∑ i ∈ s, f i z) Set.univ := by
  classical
  intro z₀ _
  induction s using Finset.induction_on with
  | empty =>
    have hfn : (fun z : Fin n → ℂ ↦ ∑ i ∈ (∅ : Finset ι), f i z) = fun _ ↦ 0 := by
      ext z; simp
    rw [hfn]; exact analyticAt_const
  | insert a s ha ih =>
    have hfn : (fun z ↦ ∑ i ∈ insert a s, f i z) =
        fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s) z₀ (mem_univ z₀)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every `D : RationalShiftOp n` admits a non-zero common polynomial denominator `Q` clearing all
coefficients `D.coeff τ`. -/
theorem exists_commonDenom {n : ℕ} (D : RationalShiftOp n) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ),
      Q ≠ 0 ∧ ∀ τ : Fin n → ℂ,
        D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q =
          algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P τ) := by
  classical
  let d : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun τ ↦
    (IsFractionRing.den (MvPolynomial (Fin n) ℂ) (D.coeff τ)).1
  let m : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun τ ↦
    IsFractionRing.num (MvPolynomial (Fin n) ℂ) (D.coeff τ)
  let Q : MvPolynomial (Fin n) ℂ := ∏ τ ∈ D.support, d τ
  have hd_ne : ∀ τ, d τ ≠ 0 := fun _ ↦ nonZeroDivisors.coe_ne_zero _
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ hd_ne τ
  let P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun τ ↦
    if τ ∈ D.support then m τ * ∏ σ ∈ D.support.erase τ, d σ else 0
  refine ⟨Q, P, hQ_ne, fun τ ↦ ?_⟩
  by_cases hτ : τ ∈ D.support
  · have hQ_split : Q = d τ * ∏ σ ∈ D.support.erase τ, d σ :=
      (Finset.mul_prod_erase D.support d hτ).symm
    have hnd : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (m τ) /
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (d τ) = D.coeff τ :=
      IsFractionRing.mk'_num_den' (MvPolynomial (Fin n) ℂ) (D.coeff τ)
    have hmul_d : D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (d τ) =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (m τ) := by
      rw [← hnd, div_mul_cancel₀]
      exact (map_ne_zero_iff _
        (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n))).mpr (hd_ne τ)
    simp only [P, hτ, ↓reduceIte, hQ_split, map_mul, ← mul_assoc, hmul_d]
  · simp [P, D.coeff_eq_zero_of_notMem_support hτ]

/-- `IsEntireExtension D p q` states that `q : (Fin n → ℂ) → ℂ` is entire on `ℂⁿ` and agrees with
`(D p)(z)` after clearing any common polynomial denominator `(Q, P)` of `D`. -/
def IsEntireExtension {n : ℕ} (D : RationalShiftOp n) (p q : (Fin n → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ q Set.univ ∧
    ∀ (Q : MvPolynomial (Fin n) ℂ) (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ),
      Q ≠ 0 →
      (∀ τ ∈ D.support, D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P τ)) →
      ∀ z : Fin n → ℂ,
        MvPolynomial.eval z Q * q z = ∑ τ ∈ D.support, MvPolynomial.eval z (P τ) * p (z + τ)

theorem isEntireExtension_iff {n : ℕ} (D : RationalShiftOp n) (p q : (Fin n → ℂ) → ℂ) :
    IsEntireExtension D p q ↔
      AnalyticOnNhd ℂ q Set.univ ∧
        ∀ (Q : MvPolynomial (Fin n) ℂ) (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ),
          Q ≠ 0 →
          (∀ τ ∈ D.support, D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q =
            algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P τ)) →
          ∀ z : Fin n → ℂ,
            MvPolynomial.eval z Q * q z =
              ∑ τ ∈ D.support, MvPolynomial.eval z (P τ) * p (z + τ) := by rfl

/-- For continuous `p`, checking a single non-zero clearing pair `(Q₀, P₀)` suffices to establish
`IsEntireExtension D p q`. -/
theorem isEntireExtension_iff_exists {n : ℕ} {D : RationalShiftOp n}
    {p q : (Fin n → ℂ) → ℂ} (hp : Continuous p) :
    IsEntireExtension D p q ↔
      AnalyticOnNhd ℂ q Set.univ ∧
        ∃ (Q₀ : MvPolynomial (Fin n) ℂ) (P₀ : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ),
          Q₀ ≠ 0 ∧
          (∀ τ ∈ D.support, D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₀ =
            algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P₀ τ)) ∧
          ∀ z : Fin n → ℂ,
            MvPolynomial.eval z Q₀ * q z =
              ∑ τ ∈ D.support, MvPolynomial.eval z (P₀ τ) * p (z + τ) := by
  constructor
  · rintro ⟨hq, hall⟩
    obtain ⟨Q₀, P₀, hQ₀, hclear⟩ := exists_commonDenom D
    exact ⟨hq, Q₀, P₀, hQ₀, fun τ _ ↦ hclear τ, hall Q₀ P₀ hQ₀ fun τ _ ↦ hclear τ⟩
  · rintro ⟨hq, Q₀, P₀, hQ₀, hP₀, heval₀⟩
    refine ⟨hq, fun Q P hQ hP ↦ ?_⟩
    have hrel : ∀ τ ∈ D.support, P τ * Q₀ = P₀ τ * Q := fun τ hτ ↦ by
      apply IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n)
      rw [map_mul, map_mul, ← hP τ hτ, ← hP₀ τ hτ]
      ring
    let F : (Fin n → ℂ) → ℂ := fun z ↦
      MvPolynomial.eval z Q * q z - ∑ τ ∈ D.support, MvPolynomial.eval z (P τ) * p (z + τ)
    have hF_cont : Continuous F := by
      refine ((continuous_eval_poly Q).mul (continuous_of_analytic hq)).sub ?_
      exact continuous_sum_finset D.support
        (fun τ z ↦ MvPolynomial.eval z (P τ) * p (z + τ)) fun τ _ ↦
        (continuous_eval_poly (P τ)).mul (hp.comp (continuous_id.add continuous_const))
    have hzero := eq_zero_of_eval_mul_eq_zero hQ₀ hF_cont fun z ↦ by
      dsimp only [F]
      have h1 : MvPolynomial.eval z Q₀ * (MvPolynomial.eval z Q * q z) =
          MvPolynomial.eval z Q * (MvPolynomial.eval z Q₀ * q z) := by ring
      rw [mul_sub, h1, heval₀ z, Finset.mul_sum, Finset.mul_sum]
      have hsum_eq :
          ∑ τ ∈ D.support, MvPolynomial.eval z Q * (MvPolynomial.eval z (P₀ τ) * p (z + τ)) =
            ∑ τ ∈ D.support, MvPolynomial.eval z Q₀ * (MvPolynomial.eval z (P τ) * p (z + τ)) := by
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hτ_ev := congrArg (MvPolynomial.eval z) (hrel τ hτ)
        simp only [map_mul] at hτ_ev
        linear_combination -p (z + τ) * hτ_ev
      rw [hsum_eq, sub_self]
    intro z
    exact sub_eq_zero.mp (congrFun hzero z)

/-- Uniqueness of entire extensions: at most one entire function `q` can extend `D p`. -/
theorem IsEntireExtension.unique {n : ℕ} {D : RationalShiftOp n} {p q₁ q₂ : (Fin n → ℂ) → ℂ}
    (h₁ : IsEntireExtension D p q₁) (h₂ : IsEntireExtension D p q₂) : q₁ = q₂ := by
  obtain ⟨Q₀, P₀, hQ₀, hclear⟩ := exists_commonDenom D
  have heq₁ := h₁.2 Q₀ P₀ hQ₀ fun τ _ ↦ hclear τ
  have heq₂ := h₂.2 Q₀ P₀ hQ₀ fun τ _ ↦ hclear τ
  have hdiff := eq_zero_of_eval_mul_eq_zero hQ₀
    ((continuous_of_analytic h₁.1).sub (continuous_of_analytic h₂.1)) fun z ↦ by
      simp only [Pi.sub_apply, mul_sub, heq₁ z, heq₂ z, sub_self]
  ext z
  exact sub_eq_zero.mp (congrFun hdiff z)

/-- `HasEntireApplication D p` asserts that `(D p)(z)` extends to an entire function on `ℂⁿ`. -/
def HasEntireApplication {n : ℕ} (D : RationalShiftOp n) (p : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ q : (Fin n → ℂ) → ℂ, IsEntireExtension D p q

/-- Canonical entire function $(D p)(z)$ extending the rational shift action of `D` on `p`,
returning `0` if `¬ HasEntireApplication D p`. -/
noncomputable def applyEntire {n : ℕ} (D : RationalShiftOp n) (p : (Fin n → ℂ) → ℂ) :
    (Fin n → ℂ) → ℂ := by
  classical
  exact if h : HasEntireApplication D p then Classical.choose h else 0

theorem applyEntire_spec {n : ℕ} {D : RationalShiftOp n} {p : (Fin n → ℂ) → ℂ}
    (h : HasEntireApplication D p) : IsEntireExtension D p (applyEntire D p) := by
  classical
  simp only [applyEntire, h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem IsEntireExtension.applyEntire_eq {n : ℕ} {D : RationalShiftOp n}
    {p q : (Fin n → ℂ) → ℂ} (h : IsEntireExtension D p q) : applyEntire D p = q :=
  (applyEntire_spec ⟨q, h⟩).unique h

theorem analyticOnNhd_applyEntire {n : ℕ} (D : RationalShiftOp n) (p : (Fin n → ℂ) → ℂ) :
    AnalyticOnNhd ℂ (applyEntire D p) Set.univ := by
  by_cases h : HasEntireApplication D p
  · exact (applyEntire_spec h).1
  · classical
    simp only [applyEntire, h, ↓reduceDIte]
    exact fun _ _ ↦ analyticAt_const

theorem hasEntireApplication_zero {n : ℕ} (p : (Fin n → ℂ) → ℂ) :
    HasEntireApplication (0 : RationalShiftOp n) p :=
  ⟨0, fun _ _ ↦ analyticAt_const, fun _ _ _ _ _ ↦ by simp⟩

@[simp]
theorem applyEntire_zero_op {n : ℕ} (p : (Fin n → ℂ) → ℂ) :
    applyEntire (0 : RationalShiftOp n) p = 0 :=
  (IsEntireExtension.applyEntire_eq ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ _ _ ↦ by simp⟩)

private lemma isEntireExtension_algebraMap {n : ℕ} (c : ℂ) {p : (Fin n → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ) :
    IsEntireExtension (algebraMap ℂ (RationalShiftOp n) c) p (fun z ↦ c * p z) := by
  rw [isEntireExtension_iff_exists (continuous_of_analytic hp)]
  refine ⟨fun z₀ _ ↦ analyticAt_const.mul (hp z₀ (mem_univ z₀)),
    1, fun ν ↦ if ν = 0 then MvPolynomial.C c else 0,
    one_ne_zero, fun τ hτ ↦ ?_, fun z ↦ ?_⟩
  · rw [RationalShiftOp.algebraMap_eq] at hτ ⊢
    have hτ0 : τ = 0 := Finset.mem_singleton.mp (support_singleShift_subset _ _ hτ)
    subst hτ0
    simp [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n),
      MvPolynomial.algebraMap_eq]
  · rw [RationalShiftOp.algebraMap_eq]
    by_cases hc : c = 0
    · subst hc; simp
    · have hsup : (singleShift 0 (algebraMap ℂ (RatFuncn n) c)).support = {0} := by
        ext ν
        rw [RationalShiftOp.mem_support_iff, coeff_singleShift, Finset.mem_singleton]
        split_ifs with h
        · subst h; simp [hc]
        · simp [Ne.symm h]
      simp [hsup]

theorem hasEntireApplication_algebraMap {n : ℕ} (c : ℂ) {p : (Fin n → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ) :
    HasEntireApplication (algebraMap ℂ (RationalShiftOp n) c) p :=
  ⟨fun z ↦ c * p z, isEntireExtension_algebraMap c hp⟩

theorem applyEntire_algebraMap {n : ℕ} (c : ℂ) {p : (Fin n → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ) :
    applyEntire (algebraMap ℂ (RationalShiftOp n) c) p = fun z ↦ c * p z :=
  (isEntireExtension_algebraMap c hp).applyEntire_eq

theorem hasEntireApplication_one {n : ℕ} {p : (Fin n → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ) : HasEntireApplication (1 : RationalShiftOp n) p := by
  simpa using hasEntireApplication_algebraMap 1 hp

theorem applyEntire_one_op {n : ℕ} {p : (Fin n → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ) : applyEntire (1 : RationalShiftOp n) p = p := by
  simpa using applyEntire_algebraMap 1 hp

private lemma isEntireExtension_add_aux {n : ℕ} {D₁ D₂ : RationalShiftOp n}
    {p q₁ q₂ : (Fin n → ℂ) → ℂ} (hp : Continuous p)
    (hs₁ : IsEntireExtension D₁ p q₁) (hs₂ : IsEntireExtension D₂ p q₂) :
    IsEntireExtension (D₁ + D₂) p (q₁ + q₂) := by
  classical
  obtain ⟨Q₁, P₁, hQ₁, hc₁⟩ := exists_commonDenom D₁
  obtain ⟨Q₂, P₂, hQ₂, hc₂⟩ := exists_commonDenom D₂
  rw [isEntireExtension_iff_exists hp]
  refine ⟨fun z₀ _ ↦ (hs₁.1 z₀ (mem_univ z₀)).add (hs₂.1 z₀ (mem_univ z₀)),
    Q₁ * Q₂, fun τ ↦ P₁ τ * Q₂ + P₂ τ * Q₁, mul_ne_zero hQ₁ hQ₂,
    fun τ _ ↦ ?_, fun z ↦ ?_⟩
  · simp only [RationalShiftOp.coeff_add, add_mul, map_add, map_mul, ← hc₁ τ, ← hc₂ τ]
    ring
  · simp only [Pi.add_apply, map_mul, mul_add]
    have ev₁ := hs₁.2 Q₁ P₁ hQ₁ (fun τ _ ↦ hc₁ τ) z
    have ev₂ := hs₂.2 Q₂ P₂ hQ₂ (fun τ _ ↦ hc₂ τ) z
    have hlhs : MvPolynomial.eval z Q₁ * MvPolynomial.eval z Q₂ * q₁ z +
        MvPolynomial.eval z Q₁ * MvPolynomial.eval z Q₂ * q₂ z =
        MvPolynomial.eval z Q₂ * (MvPolynomial.eval z Q₁ * q₁ z) +
          MvPolynomial.eval z Q₁ * (MvPolynomial.eval z Q₂ * q₂ z) := by ring
    rw [hlhs, ev₁, ev₂]
    let U := D₁.support ∪ D₂.support
    have hsum₁ : ∑ τ ∈ D₁.support, MvPolynomial.eval z (P₁ τ) * p (z + τ) =
        ∑ τ ∈ U, MvPolynomial.eval z (P₁ τ) * p (z + τ) := by
      refine Finset.sum_subset Finset.subset_union_left fun τ _ hτ ↦ ?_
      have hP0 : P₁ τ = 0 := IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n) (by
        rw [← hc₁ τ, D₁.coeff_eq_zero_of_notMem_support hτ, zero_mul, map_zero])
      simp [hP0]
    have hsum₂ : ∑ τ ∈ D₂.support, MvPolynomial.eval z (P₂ τ) * p (z + τ) =
        ∑ τ ∈ U, MvPolynomial.eval z (P₂ τ) * p (z + τ) := by
      refine Finset.sum_subset Finset.subset_union_right fun τ _ hτ ↦ ?_
      have hP0 : P₂ τ = 0 := IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n) (by
        rw [← hc₂ τ, D₂.coeff_eq_zero_of_notMem_support hτ, zero_mul, map_zero])
      simp [hP0]
    have hsum₁₂ : ∑ τ ∈ (D₁ + D₂).support,
          MvPolynomial.eval z (P₁ τ * Q₂ + P₂ τ * Q₁) * p (z + τ) =
        ∑ τ ∈ U, MvPolynomial.eval z (P₁ τ * Q₂ + P₂ τ * Q₁) * p (z + τ) := by
      refine Finset.sum_subset (RationalShiftOp.support_add_subset D₁ D₂) fun τ _ hτ ↦ ?_
      have hP0 : P₁ τ * Q₂ + P₂ τ * Q₁ = 0 :=
        IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n) (by
          have hc0 : D₁.coeff τ + D₂.coeff τ = 0 := by
            rw [← RationalShiftOp.coeff_add]
            exact (D₁ + D₂).coeff_eq_zero_of_notMem_support hτ
          rw [map_add, map_mul, map_mul, map_zero, ← hc₁ τ, ← hc₂ τ]
          linear_combination hc0 * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₁ *
            algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₂)
      simp [hP0]
    rw [hsum₁, hsum₂, hsum₁₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [map_add, map_mul]; ring

theorem HasEntireApplication.add {n : ℕ} {D₁ D₂ : RationalShiftOp n} {p : (Fin n → ℂ) → ℂ}
    (hp : Continuous p) (h₁ : HasEntireApplication D₁ p) (h₂ : HasEntireApplication D₂ p) :
    HasEntireApplication (D₁ + D₂) p :=
  ⟨applyEntire D₁ p + applyEntire D₂ p,
    isEntireExtension_add_aux hp (applyEntire_spec h₁) (applyEntire_spec h₂)⟩

theorem applyEntire_add {n : ℕ} {D₁ D₂ : RationalShiftOp n} {p : (Fin n → ℂ) → ℂ}
    (hp : Continuous p) (h₁ : HasEntireApplication D₁ p) (h₂ : HasEntireApplication D₂ p) :
    applyEntire (D₁ + D₂) p = applyEntire D₁ p + applyEntire D₂ p :=
  (isEntireExtension_add_aux hp (applyEntire_spec h₁) (applyEntire_spec h₂)).applyEntire_eq

private lemma isEntireExtension_neg_aux {n : ℕ} {D : RationalShiftOp n}
    {p q : (Fin n → ℂ) → ℂ} (hs : IsEntireExtension D p q) :
    IsEntireExtension (-D) p (-q) := by
  refine ⟨fun z₀ _ ↦ (hs.1 z₀ (mem_univ z₀)).neg, fun Q P hQ hP z ↦ ?_⟩
  have hP' : ∀ τ ∈ D.support,
      D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (-P τ) := fun τ hτ ↦ by
    have h1 := hP τ (by rwa [RationalShiftOp.support_neg])
    rw [RationalShiftOp.coeff_neg, neg_mul] at h1
    rw [map_neg]
    linear_combination -h1
  have hev := hs.2 Q (fun τ ↦ -P τ) hQ hP' z
  simp only [Pi.neg_apply, mul_neg, RationalShiftOp.support_neg]
  simp only [map_neg, neg_mul, Finset.sum_neg_distrib] at hev
  linear_combination -hev

theorem HasEntireApplication.neg {n : ℕ} {D : RationalShiftOp n} {p : (Fin n → ℂ) → ℂ}
    (h : HasEntireApplication D p) : HasEntireApplication (-D) p :=
  ⟨-applyEntire D p, isEntireExtension_neg_aux (applyEntire_spec h)⟩

theorem applyEntire_neg {n : ℕ} {D : RationalShiftOp n} {p : (Fin n → ℂ) → ℂ}
    (h : HasEntireApplication D p) : applyEntire (-D) p = -applyEntire D p :=
  (isEntireExtension_neg_aux (applyEntire_spec h)).applyEntire_eq

theorem HasEntireApplication.sub {n : ℕ} {D₁ D₂ : RationalShiftOp n} {p : (Fin n → ℂ) → ℂ}
    (hp : Continuous p) (h₁ : HasEntireApplication D₁ p) (h₂ : HasEntireApplication D₂ p) :
    HasEntireApplication (D₁ - D₂) p := by
  rw [sub_eq_add_neg]; exact h₁.add hp h₂.neg

theorem applyEntire_sub {n : ℕ} {D₁ D₂ : RationalShiftOp n} {p : (Fin n → ℂ) → ℂ}
    (hp : Continuous p) (h₁ : HasEntireApplication D₁ p) (h₂ : HasEntireApplication D₂ p) :
    applyEntire (D₁ - D₂) p = applyEntire D₁ p - applyEntire D₂ p := by
  rw [sub_eq_add_neg, applyEntire_add hp h₁ h₂.neg, applyEntire_neg h₂, sub_eq_add_neg]

private lemma isEntireExtension_mul_aux {n : ℕ} {D₁ D₂ : RationalShiftOp n}
    {p q₂ q₁ : (Fin n → ℂ) → ℂ} (hp : Continuous p)
    (h₂ : IsEntireExtension D₂ p q₂) (h₁ : IsEntireExtension D₁ q₂ q₁) :
    IsEntireExtension (D₁ * D₂) p q₁ := by
  classical
  obtain ⟨Q₁, P₁, hQ₁, hc₁⟩ := exists_commonDenom D₁
  obtain ⟨Q₂, P₂, hQ₂, hc₂⟩ := exists_commonDenom D₂
  let R_shift : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun τ ↦
    ∏ μ ∈ D₁.support.erase τ, MvPolynomial.taylor μ Q₂
  let Q_prod : MvPolynomial (Fin n) ℂ :=
    Q₁ * ∏ μ ∈ D₁.support, MvPolynomial.taylor μ Q₂
  have hQ₂_shift_ne : ∀ μ, MvPolynomial.taylor μ Q₂ ≠ 0 := fun μ h0 ↦ by
    rw [← taylorAlgEquiv_apply] at h0
    exact hQ₂ ((map_eq_zero_iff _ (taylorAlgEquiv μ).injective).mp h0)
  have hQ_prod_ne : Q_prod ≠ 0 :=
    mul_ne_zero hQ₁ (Finset.prod_ne_zero_iff.mpr fun μ _ ↦ hQ₂_shift_ne μ)
  let P_prod : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun ν ↦
    ∑ τ ∈ D₁.support, ∑ σ ∈ D₂.support with τ + σ = ν,
      P₁ τ * MvPolynomial.taylor τ (P₂ σ) * R_shift τ
  have hclear_prod : ∀ ν : Fin n → ℂ,
      (D₁ * D₂).coeff ν * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q_prod =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P_prod ν) := fun ν ↦ by
    rw [RationalShiftOp.coeff_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsplit : (∏ μ ∈ D₁.support, MvPolynomial.taylor μ Q₂) =
        MvPolynomial.taylor τ Q₂ * R_shift τ :=
      (Finset.mul_prod_erase D₁.support (fun μ ↦ MvPolynomial.taylor μ Q₂) hτ).symm
    have hshift_c₂ : shiftRatFunc τ (D₂.coeff σ) *
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.taylor τ Q₂) =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.taylor τ (P₂ σ)) := by
      rw [← shiftRatFunc_algebraMap, ← map_mul, hc₂ σ, shiftRatFunc_algebraMap]
    dsimp only [Q_prod]
    rw [hsplit, map_mul, map_mul, map_mul, map_mul]
    calc D₁.coeff τ * shiftRatFunc τ (D₂.coeff σ) *
          (algebraMap _ _ Q₁ *
            (algebraMap _ _ (MvPolynomial.taylor τ Q₂) * algebraMap _ _ (R_shift τ)))
        = (D₁.coeff τ * algebraMap _ _ Q₁) *
            (shiftRatFunc τ (D₂.coeff σ) * algebraMap _ _ (MvPolynomial.taylor τ Q₂)) *
            algebraMap _ _ (R_shift τ) := by ring
      _ = algebraMap _ _ (P₁ τ) * algebraMap _ _ (MvPolynomial.taylor τ (P₂ σ)) *
            algebraMap _ _ (R_shift τ) := by rw [hc₁ τ, hshift_c₂]
  rw [isEntireExtension_iff_exists hp]
  refine ⟨h₁.1, Q_prod, P_prod, hQ_prod_ne, fun ν _ ↦ hclear_prod ν, fun z ↦ ?_⟩
  have hev₁ := h₁.2 Q₁ P₁ hQ₁ (fun τ _ ↦ hc₁ τ) z
  let K : ℂ := ∏ μ ∈ D₁.support, MvPolynomial.eval z (MvPolynomial.taylor μ Q₂)
  have hlhs : MvPolynomial.eval z Q_prod * q₁ z = K * (MvPolynomial.eval z Q₁ * q₁ z) := by
    simp only [Q_prod, K, map_mul, map_prod]; ring
  rw [hlhs, hev₁, Finset.mul_sum]
  have hstep₁ : ∑ τ ∈ D₁.support, K * (MvPolynomial.eval z (P₁ τ) * q₂ (z + τ)) =
      ∑ τ ∈ D₁.support, ∑ σ ∈ D₂.support,
        MvPolynomial.eval z (P₁ τ * MvPolynomial.taylor τ (P₂ σ) * R_shift τ) *
          p (z + (τ + σ)) := by
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hK_split : K = MvPolynomial.eval (z + τ) Q₂ * MvPolynomial.eval z (R_shift τ) := by
      dsimp only [K, R_shift]
      rw [← Finset.mul_prod_erase D₁.support _ hτ, MvPolynomial.eval_taylor, map_prod]
    have hev₂ := h₂.2 Q₂ P₂ hQ₂ (fun σ _ ↦ hc₂ σ) (z + τ)
    calc K * (MvPolynomial.eval z (P₁ τ) * q₂ (z + τ))
        = MvPolynomial.eval z (P₁ τ) * MvPolynomial.eval z (R_shift τ) *
            (MvPolynomial.eval (z + τ) Q₂ * q₂ (z + τ)) := by rw [hK_split]; ring
      _ = MvPolynomial.eval z (P₁ τ) * MvPolynomial.eval z (R_shift τ) *
            ∑ σ ∈ D₂.support, MvPolynomial.eval (z + τ) (P₂ σ) * p (z + τ + σ) := by rw [hev₂]
      _ = ∑ σ ∈ D₂.support,
            MvPolynomial.eval z (P₁ τ * MvPolynomial.taylor τ (P₂ σ) * R_shift τ) *
              p (z + (τ + σ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [map_mul, MvPolynomial.eval_taylor, add_assoc]; ring
  rw [hstep₁]
  let U := D₁.support.biUnion fun τ ↦ D₂.support.image fun σ ↦ τ + σ
  have hsup_sub : (D₁ * D₂).support ⊆ U := fun ν hν ↦ by
    rw [RationalShiftOp.mem_support_iff, RationalShiftOp.coeff_mul] at hν
    by_contra hn
    refine hν (Finset.sum_eq_zero fun τ hτ ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_)
    rw [Finset.mem_filter] at hσ
    exact (hn (Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_image.mpr ⟨σ, hσ.1, hσ.2⟩⟩)).elim
  have hrhs_U : ∑ ν ∈ (D₁ * D₂).support, MvPolynomial.eval z (P_prod ν) * p (z + ν) =
      ∑ ν ∈ U, MvPolynomial.eval z (P_prod ν) * p (z + ν) :=
    Finset.sum_subset hsup_sub fun ν _ hν ↦ by
      have hP0 : P_prod ν = 0 := IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n) (by
        rw [← hclear_prod ν, (D₁ * D₂).coeff_eq_zero_of_notMem_support hν, zero_mul, map_zero])
      simp [hP0]
  rw [hrhs_U]
  simp only [P_prod, map_sum, Finset.sum_mul, Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hmem : τ + σ ∈ U :=
    Finset.mem_biUnion.mpr ⟨τ, hτ, Finset.mem_image.mpr ⟨σ, hσ, rfl⟩⟩
  rw [Finset.sum_eq_single (τ + σ)]
  · simp [MvPolynomial.eval_taylor]
  · intro ν _ hν; simp [hν.symm]
  · intro h; exact (h hmem).elim

/-- Composition of `HasEntireApplication`: if `D₂ p` is entire and `D₁ (D₂ p)` is entire, then
`(D₁ * D₂) p` is entire. -/
theorem HasEntireApplication.mul {n : ℕ} {D₁ D₂ : RationalShiftOp n} {p : (Fin n → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ) (h₂ : HasEntireApplication D₂ p)
    (h₁ : HasEntireApplication D₁ (applyEntire D₂ p)) :
    HasEntireApplication (D₁ * D₂) p :=
  ⟨applyEntire D₁ (applyEntire D₂ p),
    isEntireExtension_mul_aux (continuous_of_analytic hp) (applyEntire_spec h₂)
      (applyEntire_spec h₁)⟩

/-- Composition formula `applyEntire (D₁ * D₂) p = applyEntire D₁ (applyEntire D₂ p)`. -/
theorem applyEntire_mul {n : ℕ} {D₁ D₂ : RationalShiftOp n} {p : (Fin n → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ) (h₂ : HasEntireApplication D₂ p)
    (h₁ : HasEntireApplication D₁ (applyEntire D₂ p)) :
    applyEntire (D₁ * D₂) p = applyEntire D₁ (applyEntire D₂ p) :=
  (isEntireExtension_mul_aux (continuous_of_analytic hp) (applyEntire_spec h₂)
    (applyEntire_spec h₁)).applyEntire_eq

/-- Iterated power action when `D` preserves a family `R_set` of entire functions. -/
theorem applyEntire_pow_of_preserves {n : ℕ} {D : RationalShiftOp n}
    {R_set : Set ((Fin n → ℂ) → ℂ)}
    (hR_entire : ∀ f ∈ R_set, AnalyticOnNhd ℂ f Set.univ)
    (hpres : ∀ f ∈ R_set, HasEntireApplication D f ∧ applyEntire D f ∈ R_set)
    (k : ℕ) {p : (Fin n → ℂ) → ℂ} (hp : p ∈ R_set) :
    HasEntireApplication (D ^ k) p ∧
      applyEntire (D ^ k) p = (applyEntire D)^[k] p ∧
      (applyEntire D)^[k] p ∈ R_set := by
  induction k with
  | zero =>
    exact ⟨hasEntireApplication_one (hR_entire p hp), applyEntire_one_op (hR_entire p hp), hp⟩
  | succ k ih =>
    obtain ⟨hk_app, hk_eq, hk_mem⟩ := ih
    obtain ⟨hD_app, hD_mem⟩ := hpres _ hk_mem
    rw [← hk_eq] at hD_app hD_mem
    have hmul_app := HasEntireApplication.mul (hR_entire p hp) hk_app hD_app
    have hmul_eq := applyEntire_mul (hR_entire p hp) hk_app hD_app
    rw [pow_succ']
    refine ⟨hmul_app, ?_, ?_⟩
    · rw [hmul_eq, hk_eq, Function.iterate_succ_apply']
    · rwa [Function.iterate_succ_apply', ← hk_eq]

theorem applyEntire_smul {n : ℕ} (c : ℂ) {D : RationalShiftOp n} {p : (Fin n → ℂ) → ℂ}
    (hp : AnalyticOnNhd ℂ p Set.univ) (hD : HasEntireApplication D p) :
    HasEntireApplication (c • D) p ∧
      applyEntire (c • D) p = fun z ↦ c * applyEntire D p z := by
  rw [Algebra.smul_def]
  have hc_app : HasEntireApplication (algebraMap ℂ (RationalShiftOp n) c) (applyEntire D p) :=
    hasEntireApplication_algebraMap c (analyticOnNhd_applyEntire D p)
  refine ⟨HasEntireApplication.mul hp hD hc_app, ?_⟩
  rw [applyEntire_mul hp hD hc_app, applyEntire_algebraMap c (analyticOnNhd_applyEntire D p)]

end AnalyticAction

/-! ### 4. Hyperplane Non-Singularity, Iterated `hypDiv`, and Polynomiality Bridge -/

section HyperplaneAndPolynomialBridge

/-- `IsNonSingularAtHyperplane α a D p` states that after clearing at most a simple pole along
$\langle \alpha, z \rangle = a$ and poles away from $\langle \alpha, z \rangle = a$, the numerator
of $(D p)(z)$ vanishes identically on $\langle \alpha, z \rangle = a$. -/
def IsNonSingularAtHyperplane {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (D : RationalShiftOp n)
    (p : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ (Q : MvPolynomial (Fin n) ℂ) (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ),
    ¬ (affineLinearForm α a ∣ Q) ∧
    (∀ τ ∈ D.support,
      D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a * Q) =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P τ)) ∧
    ∀ z : Fin n → ℂ, bilinPair α z = a →
      ∑ τ ∈ D.support, MvPolynomial.eval z (P τ) * p (z + τ) = 0

theorem isNonSingularAtHyperplane_iff {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (D : RationalShiftOp n)
    (p : (Fin n → ℂ) → ℂ) :
    IsNonSingularAtHyperplane α a D p ↔
      ∃ (Q : MvPolynomial (Fin n) ℂ) (P : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ),
        ¬ (affineLinearForm α a ∣ Q) ∧
        (∀ τ ∈ D.support,
          D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (affineLinearForm α a * Q) =
            algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P τ)) ∧
        ∀ z : Fin n → ℂ, bilinPair α z = a →
          ∑ τ ∈ D.support, MvPolynomial.eval z (P τ) * p (z + τ) = 0 := by rfl

private lemma exists_entire_div_finset_hyperplanes {n : ℕ}
    (H : Finset ((Fin n → ℂ) × ℂ)) (hH0 : ∀ q ∈ H, q.1 ≠ 0)
    (hpair : (H : Set ((Fin n → ℂ) × ℂ)).Pairwise fun q₁ q₂ ↦
      ¬ Associated (affineLinearForm q₁.1 q₁.2) (affineLinearForm q₂.1 q₂.2))
    {F : (Fin n → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ)
    (hvan : ∀ q ∈ H, ∀ z : Fin n → ℂ, bilinPair q.1 z = q.2 → F z = 0) :
    ∃ G : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ G Set.univ ∧
      ∀ z : Fin n → ℂ,
        F z = MvPolynomial.eval z (∏ q ∈ H, affineLinearForm q.1 q.2) * G z := by
  classical
  induction H using Finset.induction_on generalizing F with
  | empty => exact ⟨F, hF, fun z ↦ by simp⟩
  | insert q₀ H' hq₀ ih =>
    have hq₀_ne : q₀.1 ≠ 0 := hH0 q₀ (Finset.mem_insert_self q₀ H')
    let F₁ := hypDiv q₀.1 q₀.2 F
    have hF₁ : AnalyticOnNhd ℂ F₁ Set.univ := analyticOnNhd_hypDiv q₀.1 q₀.2 hF
    have hmul₁ : ∀ z : Fin n → ℂ, (bilinPair q₀.1 z - q₀.2) * F₁ z = F z :=
      mul_hypDiv_eq_of_vanish hq₀_ne q₀.2 hF (hvan q₀ (Finset.mem_insert_self q₀ H'))
    have hvan₁ : ∀ r ∈ H', ∀ z : Fin n → ℂ, bilinPair r.1 z = r.2 → F₁ z = 0 := by
      intro r hr
      have hr_ne : r.1 ≠ 0 := hH0 r (Finset.mem_insert_of_mem hr)
      have hndvd : ¬ (affineLinearForm r.1 r.2 ∣ affineLinearForm q₀.1 q₀.2) := by
        intro hdvd
        have hassoc := (prime_affineLinearForm hr_ne r.2).irreducible.associated_of_dvd
          (prime_affineLinearForm hq₀_ne q₀.2).irreducible hdvd
        exact hpair (Finset.mem_insert_of_mem hr) (Finset.mem_insert_self q₀ H')
          (fun heq ↦ hq₀ (heq ▸ hr)) hassoc
      exact eq_zero_on_hyperplane_of_eval_mul_eq_zero hr_ne r.2 hndvd (continuous_of_analytic hF₁)
        fun z hz ↦ by
          rw [eval_affineLinearForm, hmul₁ z]
          exact hvan r (Finset.mem_insert_of_mem hr) z hz
    obtain ⟨G, hG, hFG⟩ := ih (fun r hr ↦ hH0 r (Finset.mem_insert_of_mem hr))
      (hpair.mono (Finset.subset_insert q₀ H')) hF₁ hvan₁
    refine ⟨G, hG, fun z ↦ ?_⟩
    rw [Finset.prod_insert hq₀, map_mul, eval_affineLinearForm, mul_assoc, ← hFG z, hmul₁ z]

/-- Global entire-application criterion via iterated `hypDiv`: if `p` is entire, all poles of `D`
are at most simple along a finite set `H` of pairwise non-associated hyperplanes, and
`IsNonSingularAtHyperplane q.1 q.2 D p` holds for all `q ∈ H`, then `HasEntireApplication D p`
holds. -/
theorem hasEntireApplication_of_forall_isNonSingular {n : ℕ} {D : RationalShiftOp n}
    {p : (Fin n → ℂ) → ℂ} (hp : AnalyticOnNhd ℂ p Set.univ)
    (H : Finset ((Fin n → ℂ) × ℂ)) (hH0 : ∀ q ∈ H, q.1 ≠ 0)
    (hpair : (H : Set ((Fin n → ℂ) × ℂ)).Pairwise fun q₁ q₂ ↦
      ¬ Associated (affineLinearForm q₁.1 q₁.2) (affineLinearForm q₂.1 q₂.2))
    (hclear : ∀ τ ∈ D.support, ∃ P : MvPolynomial (Fin n) ℂ,
      D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (∏ q ∈ H, affineLinearForm q.1 q.2) =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P)
    (hns : ∀ q ∈ H, IsNonSingularAtHyperplane q.1 q.2 D p) :
    HasEntireApplication D p := by
  classical
  let Q_H : MvPolynomial (Fin n) ℂ := ∏ q ∈ H, affineLinearForm q.1 q.2
  have hQ_H_ne : Q_H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦
    affineLinearForm_ne_zero (hH0 q hq) q.2
  let P_H : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun τ ↦
    if hτ : τ ∈ D.support then Classical.choose (hclear τ hτ) else 0
  have hP_H_spec : ∀ τ ∈ D.support,
      D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q_H =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P_H τ) := fun τ hτ ↦ by
    simp only [P_H, hτ, ↓reduceDIte]
    exact Classical.choose_spec (hclear τ hτ)
  let F₀ : (Fin n → ℂ) → ℂ := fun z ↦
    ∑ τ ∈ D.support, MvPolynomial.eval z (P_H τ) * p (z + τ)
  have hF₀_anal : AnalyticOnNhd ℂ F₀ Set.univ :=
    analyticOnNhd_sum_finset D.support
      (fun τ z ↦ MvPolynomial.eval z (P_H τ) * p (z + τ)) fun τ _ z₀ _ ↦
      (analyticOnNhd_eval_poly (P_H τ) z₀ (mem_univ z₀)).mul
        ((hp (z₀ + τ) (mem_univ _)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
  have hvan : ∀ q ∈ H, ∀ z : Fin n → ℂ, bilinPair q.1 z = q.2 → F₀ z = 0 := by
    intro q hq
    obtain ⟨Q₁, P₁, hQ₁, hP₁, hvan₁⟩ := hns q hq
    let Q' : MvPolynomial (Fin n) ℂ := ∏ r ∈ H.erase q, affineLinearForm r.1 r.2
    have hsplit : Q_H = affineLinearForm q.1 q.2 * Q' :=
      (Finset.mul_prod_erase H (fun r ↦ affineLinearForm r.1 r.2) hq).symm
    have hrel : ∀ τ ∈ D.support, P_H τ * Q₁ = P₁ τ * Q' := fun τ hτ ↦ by
      apply IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n)
      have e₁ := hP_H_spec τ hτ
      have e₂ := hP₁ τ hτ
      rw [hsplit, map_mul] at e₁
      rw [map_mul] at e₂
      rw [map_mul, map_mul]
      linear_combination -algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q₁ * e₁ +
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q' * e₂
    exact eq_zero_on_hyperplane_of_eval_mul_eq_zero (hH0 q hq) q.2 hQ₁
      (continuous_of_analytic hF₀_anal) fun z hz ↦ by
        dsimp only [F₀]
        rw [Finset.mul_sum]
        have hsum_eq :
            ∑ τ ∈ D.support, MvPolynomial.eval z Q₁ * (MvPolynomial.eval z (P_H τ) * p (z + τ)) =
              MvPolynomial.eval z Q' *
                ∑ τ ∈ D.support, MvPolynomial.eval z (P₁ τ) * p (z + τ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          have hev := congrArg (MvPolynomial.eval z) (hrel τ hτ)
          simp only [map_mul] at hev
          linear_combination p (z + τ) * hev
        rw [hsum_eq, hvan₁ z hz, mul_zero]
  obtain ⟨G, hG, hFG⟩ := exists_entire_div_finset_hyperplanes H hH0 hpair hF₀_anal hvan
  exact ⟨G, (isEntireExtension_iff_exists (continuous_of_analytic hp)).mpr
    ⟨hG, Q_H, P_H, hQ_H_ne, hP_H_spec, fun z ↦ (hFG z).symm⟩⟩

/-- `HasLinearFactorDenominators D` states that all coefficients of `D` clear to polynomials upon
multiplying by a finite product of non-constant affine linear forms $\langle \alpha_i, z \rangle -
a_i$ ($\alpha_i \neq 0$). -/
def HasLinearFactorDenominators {n : ℕ} (D : RationalShiftOp n) : Prop :=
  ∃ L : List ((Fin n → ℂ) × ℂ),
    (∀ r ∈ L, r.1 ≠ 0) ∧
    ∀ τ ∈ D.support, ∃ P : MvPolynomial (Fin n) ℂ,
      D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (L.map fun r ↦ affineLinearForm r.1 r.2).prod =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P

theorem hasLinearFactorDenominators_zero {n : ℕ} :
    HasLinearFactorDenominators (0 : RationalShiftOp n) :=
  ⟨[], by simp, by simp⟩

theorem hasLinearFactorDenominators_algebraMap {n : ℕ} (c : ℂ) :
    HasLinearFactorDenominators (algebraMap ℂ (RationalShiftOp n) c) := by
  refine ⟨[], by simp, fun τ hτ ↦ ?_⟩
  rw [RationalShiftOp.algebraMap_eq] at hτ ⊢
  have hτ0 : τ = 0 := Finset.mem_singleton.mp (support_singleShift_subset _ _ hτ)
  subst hτ0
  exact ⟨MvPolynomial.C c, by
    simp [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n),
      MvPolynomial.algebraMap_eq]⟩

theorem hasLinearFactorDenominators_one {n : ℕ} :
    HasLinearFactorDenominators (1 : RationalShiftOp n) := by
  simpa using hasLinearFactorDenominators_algebraMap 1

theorem HasLinearFactorDenominators.add {n : ℕ} {D₁ D₂ : RationalShiftOp n}
    (h₁ : HasLinearFactorDenominators D₁) (h₂ : HasLinearFactorDenominators D₂) :
    HasLinearFactorDenominators (D₁ + D₂) := by
  obtain ⟨L₁, hL₁0, hc₁⟩ := h₁
  obtain ⟨L₂, hL₂0, hc₂⟩ := h₂
  refine ⟨L₁ ++ L₂, fun r hr ↦ ?_, fun τ _ ↦ ?_⟩
  · rcases List.mem_append.mp hr with hr₁ | hr₂
    · exact hL₁0 r hr₁
    · exact hL₂0 r hr₂
  · rw [List.map_append, List.prod_append, map_mul, RationalShiftOp.coeff_add, add_mul]
    obtain ⟨P₁, hP₁⟩ : ∃ P₁ : MvPolynomial (Fin n) ℂ,
        D₁.coeff τ * algebraMap _ _ (L₁.map fun r ↦ affineLinearForm r.1 r.2).prod =
          algebraMap _ _ P₁ := by
      by_cases hτ₁ : τ ∈ D₁.support
      · exact hc₁ τ hτ₁
      · exact ⟨0, by simp [D₁.coeff_eq_zero_of_notMem_support hτ₁]⟩
    obtain ⟨P₂, hP₂⟩ : ∃ P₂ : MvPolynomial (Fin n) ℂ,
        D₂.coeff τ * algebraMap _ _ (L₂.map fun r ↦ affineLinearForm r.1 r.2).prod =
          algebraMap _ _ P₂ := by
      by_cases hτ₂ : τ ∈ D₂.support
      · exact hc₂ τ hτ₂
      · exact ⟨0, by simp [D₂.coeff_eq_zero_of_notMem_support hτ₂]⟩
    refine ⟨P₁ * (L₂.map fun r ↦ affineLinearForm r.1 r.2).prod +
      P₂ * (L₁.map fun r ↦ affineLinearForm r.1 r.2).prod, ?_⟩
    rw [map_add, map_mul, map_mul, ← hP₁, ← hP₂]
    ring

theorem HasLinearFactorDenominators.neg {n : ℕ} {D : RationalShiftOp n}
    (h : HasLinearFactorDenominators D) : HasLinearFactorDenominators (-D) := by
  obtain ⟨L, hL0, hc⟩ := h
  refine ⟨L, hL0, fun τ hτ ↦ ?_⟩
  obtain ⟨P, hP⟩ := hc τ (by rwa [RationalShiftOp.support_neg] at hτ)
  exact ⟨-P, by rw [RationalShiftOp.coeff_neg, neg_mul, hP, map_neg]⟩

theorem HasLinearFactorDenominators.sub {n : ℕ} {D₁ D₂ : RationalShiftOp n}
    (h₁ : HasLinearFactorDenominators D₁) (h₂ : HasLinearFactorDenominators D₂) :
    HasLinearFactorDenominators (D₁ - D₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

private lemma taylor_list_prod_affineLinearForm {n : ℕ} (τ : Fin n → ℂ)
    (L : List ((Fin n → ℂ) × ℂ)) :
    MvPolynomial.taylor τ (L.map fun r ↦ affineLinearForm r.1 r.2).prod =
      ((L.map fun r ↦ (r.1, r.2 - bilinPair r.1 τ)).map fun r ↦
        affineLinearForm r.1 r.2).prod := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [taylor_affineLinearForm, ih]

theorem HasLinearFactorDenominators.mul {n : ℕ} {D₁ D₂ : RationalShiftOp n}
    (h₁ : HasLinearFactorDenominators D₁) (h₂ : HasLinearFactorDenominators D₂) :
    HasLinearFactorDenominators (D₁ * D₂) := by
  classical
  obtain ⟨L₁, hL₁0, hc₁⟩ := h₁
  obtain ⟨L₂, hL₂0, hc₂⟩ := h₂
  let shifts : List (Fin n → ℂ) := D₁.support.toList
  let L_prod : List ((Fin n → ℂ) × ℂ) :=
    L₁ ++ shifts.flatMap fun τ ↦ L₂.map fun r ↦ (r.1, r.2 - bilinPair r.1 τ)
  have hL_prod0 : ∀ r ∈ L_prod, r.1 ≠ 0 := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr₁ | hr₂
    · exact hL₁0 r hr₁
    · rw [List.mem_flatMap] at hr₂
      obtain ⟨τ, _, hr₂'⟩ := hr₂
      rw [List.mem_map] at hr₂'
      obtain ⟨s, hs, rfl⟩ := hr₂'
      exact hL₂0 s hs
  let f := fun r : (Fin n → ℂ) × ℂ ↦ affineLinearForm r.1 r.2
  have hdvd_shift : ∀ τ ∈ D₁.support,
      MvPolynomial.taylor τ (L₂.map f).prod ∣
        ((shifts.flatMap fun μ ↦ L₂.map fun r ↦ (r.1, r.2 - bilinPair r.1 μ)).map f).prod := by
    intro τ hτ
    have hmem : τ ∈ shifts := Finset.mem_toList.mpr hτ
    rw [taylor_list_prod_affineLinearForm]
    clear hmem
    -- General list flatMap divisibility:
    have hgen : ∀ (xs : List (Fin n → ℂ)), τ ∈ xs →
        ((L₂.map fun r ↦ (r.1, r.2 - bilinPair r.1 τ)).map f).prod ∣
          ((xs.flatMap fun μ ↦ L₂.map fun r ↦ (r.1, r.2 - bilinPair r.1 μ)).map f).prod := by
      intro xs hxs
      induction xs with
      | nil => cases hxs
      | cons hd tl ih =>
        rw [List.flatMap_cons, List.map_append, List.prod_append]
        rcases List.mem_cons.mp hxs with rfl | htl
        · exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right (ih htl) _
    exact hgen shifts (Finset.mem_toList.mpr hτ)
  refine ⟨L_prod, hL_prod0, fun ν _ ↦ ?_⟩
  have hQ_eq : (L_prod.map f).prod =
      (L₁.map f).prod *
        ((shifts.flatMap fun μ ↦ L₂.map fun r ↦ (r.1, r.2 - bilinPair r.1 μ)).map f).prod := by
    simp [L_prod, List.map_append, List.prod_append]
  rw [hQ_eq, RationalShiftOp.coeff_mul, Finset.sum_mul]
  have hterm : ∀ τ ∈ D₁.support, ∀ σ ∈ D₂.support, ∃ M : MvPolynomial (Fin n) ℂ,
      D₁.coeff τ * shiftRatFunc τ (D₂.coeff σ) *
        algebraMap _ _ ((L₁.map f).prod *
          ((shifts.flatMap fun μ ↦ L₂.map fun r ↦ (r.1, r.2 - bilinPair r.1 μ)).map f).prod) =
        algebraMap _ _ M := by
    intro τ hτ σ hσ
    obtain ⟨P₁, hP₁⟩ := hc₁ τ hτ
    obtain ⟨P₂, hP₂⟩ := hc₂ σ hσ
    obtain ⟨K, hK⟩ := hdvd_shift τ hτ
    refine ⟨P₁ * MvPolynomial.taylor τ P₂ * K, ?_⟩
    have hshift : shiftRatFunc τ (D₂.coeff σ) *
        algebraMap _ _ (MvPolynomial.taylor τ (L₂.map f).prod) =
        algebraMap _ _ (MvPolynomial.taylor τ P₂) := by
      rw [← shiftRatFunc_algebraMap, ← map_mul, hP₂, shiftRatFunc_algebraMap]
    rw [hK, map_mul, map_mul, map_mul, map_mul]
    calc D₁.coeff τ * shiftRatFunc τ (D₂.coeff σ) *
          (algebraMap _ _ (L₁.map f).prod *
            (algebraMap _ _ (MvPolynomial.taylor τ (L₂.map f).prod) * algebraMap _ _ K))
        = (D₁.coeff τ * algebraMap _ _ (L₁.map f).prod) *
            (shiftRatFunc τ (D₂.coeff σ) *
              algebraMap _ _ (MvPolynomial.taylor τ (L₂.map f).prod)) *
            algebraMap _ _ K := by ring
      _ = algebraMap _ _ P₁ * algebraMap _ _ (MvPolynomial.taylor τ P₂) *
            algebraMap _ _ K := by rw [hP₁, hshift]
  choose M hM using hterm
  refine ⟨∑ τ ∈ D₁.support.attach, ∑ σ ∈ (D₂.support.filter (fun s ↦ τ.1 + s = ν)).attach,
    M τ.1 τ.2 σ.1 (Finset.mem_filter.mp σ.2).1, ?_⟩
  rw [map_sum, ← Finset.sum_attach D₁.support]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.sum_mul, map_sum, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun σ _ ↦ hM τ.1 τ.2 σ.1 (Finset.mem_filter.mp σ.2).1

theorem HasLinearFactorDenominators.pow {n : ℕ} {D : RationalShiftOp n}
    (h : HasLinearFactorDenominators D) (k : ℕ) : HasLinearFactorDenominators (D ^ k) := by
  induction k with
  | zero => exact hasLinearFactorDenominators_one
  | succ k ih => rw [pow_succ']; exact h.mul ih

theorem hasLinearFactorDenominators_of_finset_prod {n : ℕ} {D : RationalShiftOp n}
    (H : Finset ((Fin n → ℂ) × ℂ)) (hH0 : ∀ q ∈ H, q.1 ≠ 0)
    (hclear : ∀ τ ∈ D.support, ∃ P : MvPolynomial (Fin n) ℂ,
      D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
        (∏ q ∈ H, affineLinearForm q.1 q.2) =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) :
    HasLinearFactorDenominators D := by
  classical
  refine ⟨H.toList, fun r hr ↦ hH0 r (Finset.mem_toList.mp hr), fun τ hτ ↦ ?_⟩
  rw [Finset.prod_map_toList]
  exact hclear τ hτ

private lemma list_prod_affineLinearForm_dvd_of_entire_exp {n : ℕ}
    (L : List ((Fin n → ℂ) × ℂ)) (hL0 : ∀ r ∈ L, r.1 ≠ 0)
    {q : (Fin n → ℂ) → ℂ} (hq : Continuous q) (x : Fin n → ℂ)
    {N : MvPolynomial (Fin n) ℂ}
    (heq : ∀ z : Fin n → ℂ,
      MvPolynomial.eval z (L.map fun r ↦ affineLinearForm r.1 r.2).prod * q z =
        MvPolynomial.eval z N * Complex.exp (bilinPair z x)) :
    (L.map fun r ↦ affineLinearForm r.1 r.2).prod ∣ N := by
  induction L generalizing N with
  | nil => simp
  | cons hd tl ih =>
    have hhd0 : hd.1 ≠ 0 := hL0 hd List.mem_cons_self
    have hdvd_hd : affineLinearForm hd.1 hd.2 ∣ N := by
      rw [affineLinearForm_dvd_iff_forall_eval_eq_zero hhd0 hd.2]
      intro z hz
      have h0 := heq z
      rw [List.map_cons, List.prod_cons, map_mul, eval_affineLinearForm, hz, sub_self, zero_mul,
         zero_mul, eq_comm, mul_eq_zero] at h0
      exact h0.resolve_right (Complex.exp_ne_zero _)
    obtain ⟨N', rfl⟩ := hdvd_hd
    let Q_tl := (tl.map fun r ↦ affineLinearForm r.1 r.2).prod
    have hexp_cont : Continuous fun z : Fin n → ℂ ↦ Complex.exp (bilinPair z x) :=
      Complex.continuous_exp.comp (bilinPairLeftCLM x).continuous
    have hrem_cont : Continuous fun z : Fin n → ℂ ↦
        MvPolynomial.eval z Q_tl * q z - MvPolynomial.eval z N' * Complex.exp (bilinPair z x) :=
      ((continuous_eval_poly Q_tl).mul hq).sub ((continuous_eval_poly N').mul hexp_cont)
    have hrem_zero := eq_zero_of_eval_mul_eq_zero (affineLinearForm_ne_zero hhd0 hd.2) hrem_cont
      fun z ↦ by
        have hz := heq z
        rw [List.map_cons, List.prod_cons, map_mul, map_mul] at hz
        linear_combination hz
    have htl_dvd := ih (fun r hr ↦ hL0 r (List.mem_cons_of_mem hd hr)) fun z ↦
      sub_eq_zero.mp (congrFun hrem_zero z)
    rw [List.map_cons, List.prod_cons]
    exact mul_dvd_mul_left _ htl_dvd

/-- Polynomiality bridge: if `D` has linear-factor denominators and `(D [P₀(z) exp⟨z, x⟩])`
extends to an entire function on `ℂⁿ`, then `applyRatExp D x (algebraMap P₀)` is a genuine
polynomial `P₁` and `applyEntire D (P₀ exp⟨·, x⟩) z = P₁(z) exp⟨z, x⟩` everywhere. -/
theorem exists_mvPolynomial_of_entire_ratExp {n : ℕ} {D : RationalShiftOp n}
    (hD : HasLinearFactorDenominators D) (P₀ : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ)
    (hent : HasEntireApplication D (fun z ↦ MvPolynomial.eval z P₀ * Complex.exp (bilinPair z x))) :
    ∃ P₁ : MvPolynomial (Fin n) ℂ,
      applyRatExp D x (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P₀) =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P₁ ∧
      ∀ z : Fin n → ℂ,
        applyEntire D (fun w ↦ MvPolynomial.eval w P₀ * Complex.exp (bilinPair w x)) z =
          MvPolynomial.eval z P₁ * Complex.exp (bilinPair z x) := by
  classical
  obtain ⟨L, hL0, hc⟩ := hD
  let Q_L : MvPolynomial (Fin n) ℂ := (L.map fun r ↦ affineLinearForm r.1 r.2).prod
  have hQ_L_ne : Q_L ≠ 0 := by
    change (L.map fun r ↦ affineLinearForm r.1 r.2).prod ≠ 0
    clear hc Q_L
    induction L with
    | nil => exact one_ne_zero
    | cons hd tl ih =>
      rw [List.map_cons, List.prod_cons]
      exact mul_ne_zero (affineLinearForm_ne_zero (hL0 hd List.mem_cons_self) hd.2)
        (ih fun r hr ↦ hL0 r (List.mem_cons_of_mem hd hr))
  let P_D : (Fin n → ℂ) → MvPolynomial (Fin n) ℂ := fun τ ↦
    if hτ : τ ∈ D.support then Classical.choose (hc τ hτ) else 0
  have hP_D_spec : ∀ τ ∈ D.support,
      D.coeff τ * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q_L =
        algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (P_D τ) := fun τ hτ ↦ by
    simp only [P_D, hτ, ↓reduceDIte]
    exact Classical.choose_spec (hc τ hτ)
  let ψ₀ : (Fin n → ℂ) → ℂ := fun z ↦ MvPolynomial.eval z P₀ * Complex.exp (bilinPair z x)
  have hspec := applyEntire_spec hent
  have hev := hspec.2 Q_L P_D hQ_L_ne hP_D_spec
  let N : MvPolynomial (Fin n) ℂ :=
    ∑ τ ∈ D.support,
      MvPolynomial.C (Complex.exp (bilinPair τ x)) * P_D τ * MvPolynomial.taylor τ P₀
  have hN_eval : ∀ z : Fin n → ℂ,
      MvPolynomial.eval z Q_L * applyEntire D ψ₀ z =
        MvPolynomial.eval z N * Complex.exp (bilinPair z x) := fun z ↦ by
    rw [hev z]
    simp only [N, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_taylor, bilinPair_add_left,
      Complex.exp_add]
    ring
  obtain ⟨P₁, hN_eq⟩ := list_prod_affineLinearForm_dvd_of_entire_exp L hL0
    (continuous_of_analytic hspec.1) x hN_eval
  refine ⟨P₁, ?_, ?_⟩
  · have hQ_map_ne : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q_L ≠ 0 :=
      (map_ne_zero_iff _
        (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n))).mpr hQ_L_ne
    apply mul_right_cancel₀ hQ_map_ne
    rw [applyRatExp_def, Finset.sum_mul, ← map_mul, mul_comm P₁ Q_L, ← hN_eq]
    dsimp only [N]
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [shiftRatFunc_algebraMap, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n), ← hP_D_spec τ hτ]
    ring
  · have hexp_cont : Continuous fun z : Fin n → ℂ ↦ Complex.exp (bilinPair z x) :=
      Complex.continuous_exp.comp (bilinPairLeftCLM x).continuous
    have hdiff_cont : Continuous fun z : Fin n → ℂ ↦
        applyEntire D ψ₀ z - MvPolynomial.eval z P₁ * Complex.exp (bilinPair z x) :=
      (continuous_of_analytic hspec.1).sub ((continuous_eval_poly P₁).mul hexp_cont)
    have hzero := eq_zero_of_eval_mul_eq_zero hQ_L_ne hdiff_cont fun z ↦ by
      rw [mul_sub, hN_eval z, hN_eq, map_mul]
      ring
    intro z
    exact sub_eq_zero.mp (congrFun hzero z)

end HyperplaneAndPolynomialBridge

end Papers.arxiv_2204_03677
