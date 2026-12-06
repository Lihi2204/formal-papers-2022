module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundara Rajan Srinivasavaradhan, Pavlos
   Nikolopoulos, Christina Fragouli, Suhas Diggavi, "Improving Group Testing via Gradient
   Descent", arXiv:2201.12325 (v1), https://arxiv.org/abs/2201.12325. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.HolleyInequality
public import Papers.arxiv_2201_12325.CombinatorialRelaxation
public import Papers.arxiv_2201_12325.DNDModel

/-!
# FKG Lower Bound on Expected DND Errors and Its Closed-Form Continuous Relaxation

This module formalizes the FKG lower bound on expected Definite Non-Defectives (DND) decoding
errors, its combinatorial-to-continuous relaxation, and the exact closed-form relaxation objective
from Srinivasavaradhan, Nikolopoulos, Fragouli, and Diggavi, *"Improving Group Testing via Gradient
Descent"* (`arXiv:2201.12325v1`), under standard Lean axioms:

1. **FKG product inequality for Bernoulli product measures**:
   `isLogSupermodularMeasure_bernoulliProdMeasure` establishes log-supermodularity of
   `ProbabilityTheory.bernoulliProdMeasure` on `ι → Bool`; `fkg_integral_mul_le` specializes
   `ProbabilityTheory.IsLogSupermodularMeasure.integral_mul_integral_le` to probability measures;
   `fkg_integral_prod_ge_prod_integral` and `fkg_integral_prod_univ_ge_prod_integral` deduce the
   multi-factor FKG inequality $\prod_t \mathbb{E}_\mu[f_t] \le \mathbb{E}_\mu[\prod_t f_t]$ for
   nonnegative monotone observables by `Finset.induction`.
2. **Monotonicity, nonnegativity, and expectation of $\gamma_{t,i}$**: Under any unit-box matrix
   $G \in [0, 1]^{T \times N}$, `gammaTerm_nonneg_of_isUnitBoxMatrix` and `gammaTerm_monotone` show
   that each leave-one-out factor $\gamma_{t,i}(u)$ is nonnegative and monotone on
   $\{j : \iota \mid j \ne i\} \to \mathrm{Bool}$, while `integral_gammaTerm_eq` computes its
   exact expectation $1 - G_{ti} \prod_{j \ne i} (1 - G_{tj} p_j)$.
3. **Expected-error lower bound**: `errorsLB` defines
   $\mathcal{E}_{LB}(G) = \sum_i (1 - p_i) \prod_t (1 - G_{ti} \prod_{j \ne i} (1 - G_{tj} p_j))$,
   and `errorsLB_le_expectedErrors` proves $\mathcal{E}_{LB}(G) \le \mathcal{E}(G)$ for every
   binary testing matrix $G$ and prior profile $p$.
4. **Continuous relaxation and closed-form equivalence**: `errorsLBRelObj` embeds the binary
   optimization of $\mathcal{E}_{LB}$ into the unit-box Bernoulli relaxation via
   `bernoulliRelObjReal`, transferring minimum attainment, optimal-value equivalence, consistent
   rounding, and almost-sure optimal sampling. `closedFormObj` defines the polynomial-time
   closed-form expression
   $f(Q) = \sum_i (1 - p_i) \prod_t (1 - Q_{ti} \prod_{j \ne i} (1 - Q_{tj} p_j))$, and
   `errorsLBRelObj_eq_closedFormObj` proves unconditionally for all real matrices $Q$ that
   `errorsLBRelObj p Q = closedFormObj p Q`.
5. **Strict-gap witness**: `exists_lowerBound_strict_gap_witness` constructs a concrete
   $2 \times 3$ binary matrix with strictly interior heterogeneous priors where
   $0 < \mathcal{E}_{LB}(G) < \mathcal{E}(G)$.

## Main declarations

- `Papers.arxiv_2201_12325.isLogSupermodularMeasure_bernoulliProdMeasure`,
  `Papers.arxiv_2201_12325.fkg_integral_mul_le`,
  `Papers.arxiv_2201_12325.fkg_integral_prod_ge_prod_integral`,
  `Papers.arxiv_2201_12325.fkg_integral_prod_univ_ge_prod_integral`: FKG product inequalities.
- `Papers.arxiv_2201_12325.gammaTerm_nonneg_of_isUnitBoxMatrix`,
  `Papers.arxiv_2201_12325.gammaTerm_monotone`,
  `Papers.arxiv_2201_12325.integral_gammaTerm_eq`: properties and expectation of `gammaTerm`.
- `Papers.arxiv_2201_12325.errorsLB`, `Papers.arxiv_2201_12325.errorsLB_nonneg`,
  `Papers.arxiv_2201_12325.errorsLB_le_expectedErrors`: lower bound $\mathcal{E}_{LB}(G)$ and
  dominance $\mathcal{E}_{LB}(G) \le \mathcal{E}(G)$.
- `Papers.arxiv_2201_12325.errorsLBRelObj`,
  `Papers.arxiv_2201_12325.errorsLBRelObj_eq_integral_of_isUnitBoxMatrix`,
  `Papers.arxiv_2201_12325.errorsLBRelObj_boolMatToRealMat`,
  `Papers.arxiv_2201_12325.exists_isMinOn_errorsLB`,
  `Papers.arxiv_2201_12325.le_errorsLBRelObj_of_isMinOn`,
  `Papers.arxiv_2201_12325.isMinOn_errorsLBRelObj_of_binary`,
  `Papers.arxiv_2201_12325.isLeast_errorsLBRelObj_iff_isLeast_errorsLB`,
  `Papers.arxiv_2201_12325.sInf_image_errorsLBRelObj_eq_sInf_image_errorsLB`,
  `Papers.arxiv_2201_12325.isMinOn_round_of_isMinOn_errorsLBRelObj`,
  `Papers.arxiv_2201_12325.ae_isMinOn_errorsLB_of_isMinOn_errorsLBRelObj`: unit-box relaxation of
  $\mathcal{E}_{LB}$ and recovery of optimal binary matrices.
- `Papers.arxiv_2201_12325.closedFormObj`, `Papers.arxiv_2201_12325.closedFormObj_eq_errorsLB`,
  `Papers.arxiv_2201_12325.closedFormObj_nonneg`,
  `Papers.arxiv_2201_12325.errorsLBRelObj_eq_closedFormObj`,
  `Papers.arxiv_2201_12325.isLeast_closedFormObj_iff_isLeast_errorsLB`,
  `Papers.arxiv_2201_12325.sInf_image_closedFormObj_eq_sInf_image_errorsLB`,
  `Papers.arxiv_2201_12325.isMinOn_closedFormObj_of_binary`,
  `Papers.arxiv_2201_12325.isMinOn_round_of_isMinOn_closedFormObj`,
  `Papers.arxiv_2201_12325.ae_isMinOn_errorsLB_of_isMinOn_closedFormObj`: closed-form relaxation
  objective and relaxation bridges.
- `Papers.arxiv_2201_12325.exists_lowerBound_strict_gap_witness`: concrete $2 \times 3$ strict
  separation witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.12325v1`):

- Appendix B (Lemma 2 and Eq. (15), `main.tex:522–540`):
  `isLogSupermodularMeasure_bernoulliProdMeasure`, `fkg_integral_mul_le`,
  `fkg_integral_prod_ge_prod_integral`, `fkg_integral_prod_univ_ge_prod_integral`,
  `gammaTerm_nonneg_of_isUnitBoxMatrix`, `gammaTerm_monotone`, `integral_gammaTerm_eq`.
- Section 3.1 (Theorem 1, `main.tex:260–283`): `errorsLB`, `errorsLB_def`, `errorsLB_apply`,
  `errorsLB_nonneg`, `errorsLB_le_expectedErrors`.
- Section 3.2 (Corollary 1 and Eqs. (8)–(11), `main.tex:297–338`): `errorsLBRelObj`,
  `errorsLBRelObj_def`, `errorsLBRelObj_apply`,
  `errorsLBRelObj_eq_integral_of_isUnitBoxMatrix`, `errorsLBRelObj_boolMatToRealMat`,
  `exists_isMinOn_errorsLB`, `le_errorsLBRelObj_of_isMinOn`, `isMinOn_errorsLBRelObj_of_binary`,
  `isLeast_errorsLBRelObj_iff_isLeast_errorsLB`,
  `sInf_image_errorsLBRelObj_eq_sInf_image_errorsLB`,
  `isMinOn_round_of_isMinOn_errorsLBRelObj`, `ae_isMinOn_errorsLB_of_isMinOn_errorsLBRelObj`.
- Section 3.3 (Eq. (12), `main.tex:342–358`):
  `closedFormObj`, `closedFormObj_def`, `closedFormObj_apply`, `closedFormObj_eq_errorsLB`,
  `closedFormObj_nonneg`, `errorsLBRelObj_eq_closedFormObj`,
  `isLeast_closedFormObj_iff_isLeast_errorsLB`,
  `sInf_image_closedFormObj_eq_sInf_image_errorsLB`, `isMinOn_closedFormObj_of_binary`,
  `isMinOn_round_of_isMinOn_closedFormObj`, `ae_isMinOn_errorsLB_of_isMinOn_closedFormObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12325

open MeasureTheory Finset Set PaperLib
open scoped BigOperators unitInterval

/-! ### FKG Product Inequality and Properties of `gammaTerm` -/

section FKGAndGamma

/-- Any inhomogeneous Bernoulli product measure `ProbabilityTheory.bernoulliProdMeasure p` on a
finite Boolean hypercube `ι → Bool` is log-supermodular. -/
theorem isLogSupermodularMeasure_bernoulliProdMeasure {ι : Type*} [Finite ι]
    (p : ι → unitInterval) :
    ProbabilityTheory.IsLogSupermodularMeasure (ProbabilityTheory.bernoulliProdMeasure p) := by
  let _ := Fintype.ofFinite ι
  rw [ProbabilityTheory.bernoulliProdMeasure_eq_pi]
  exact ProbabilityTheory.isLogSupermodularMeasure_pi
    (fun i ↦ ProbabilityTheory.bernoulliMeasure true false (p i))
    fun i ↦ ProbabilityTheory.isLogSupermodularMeasure_of_linearOrder _

/-- Probability-measure specialization of
`IsLogSupermodularMeasure.integral_mul_integral_le`: two monotone real functions on a finite
distributive lattice are nonnegatively correlated. -/
theorem fkg_integral_mul_le {L : Type*} [DistribLattice L] [Finite L] [MeasurableSpace L]
    [MeasurableSingletonClass L] {μ : Measure L} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsLogSupermodularMeasure μ) {f g : L → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have h := hμ.integral_mul_integral_le hf hg
  rw [probReal_univ, one_mul] at h
  exact h

private lemma prod_le_prod_of_nonneg {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun b hb ↦ hf b (mem_insert_of_mem hb)) (fun b hb ↦ hfg b (mem_insert_of_mem hb)))
      (Finset.prod_nonneg fun b hb ↦ hf b (mem_insert_of_mem hb))
      (le_trans (hf a (mem_insert_self a s)) (hfg a (mem_insert_self a s)))

/-- Multi-factor FKG inequality: for any finite family of nonnegative monotone functions on a finite
distributive lattice `L` under a log-supermodular probability measure `μ`, the product of integrals
is bounded above by the integral of the product. -/
theorem fkg_integral_prod_ge_prod_integral {κ L : Type*} [DistribLattice L] [Finite L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {μ : Measure L} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsLogSupermodularMeasure μ) (s : Finset κ) (f : κ → L → ℝ)
    (hf_nonneg : ∀ t ∈ s, ∀ x : L, 0 ≤ f t x) (hf_mono : ∀ t ∈ s, Monotone (f t)) :
    ∏ t ∈ s, ∫ x, f t x ∂μ ≤ ∫ x, (∏ t ∈ s, f t x) ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hf_nonneg_s : ∀ t ∈ s, ∀ x : L, 0 ≤ f t x := fun t ht ↦ hf_nonneg t (mem_insert_of_mem ht)
    have hf_mono_s : ∀ t ∈ s, Monotone (f t) := fun t ht ↦ hf_mono t (mem_insert_of_mem ht)
    have ih' := ih hf_nonneg_s hf_mono_s
    have ha_int_nonneg : 0 ≤ ∫ x, f a x ∂μ :=
      integral_nonneg fun x ↦ hf_nonneg a (mem_insert_self a s) x
    have hprod_mono : Monotone fun x : L ↦ ∏ t ∈ s, f t x := fun x y hxy ↦
      prod_le_prod_of_nonneg s (fun t ht ↦ hf_nonneg_s t ht x) fun t ht ↦ hf_mono_s t ht hxy
    have hpair := fkg_integral_mul_le hμ (hf_mono a (mem_insert_self a s)) hprod_mono
    have hmul : (∫ x, f a x ∂μ) * ∏ t ∈ s, ∫ x, f t x ∂μ ≤
        (∫ x, f a x ∂μ) * ∫ x, (∏ t ∈ s, f t x) ∂μ :=
      mul_le_mul_of_nonneg_left ih' ha_int_nonneg
    calc
      ∏ t ∈ insert a s, ∫ x, f t x ∂μ
          = (∫ x, f a x ∂μ) * ∏ t ∈ s, ∫ x, f t x ∂μ := Finset.prod_insert ha
      _ ≤ (∫ x, f a x ∂μ) * ∫ x, (∏ t ∈ s, f t x) ∂μ := hmul
      _ ≤ ∫ x, f a x * ∏ t ∈ s, f t x ∂μ := hpair
      _ = ∫ x, (∏ t ∈ insert a s, f t x) ∂μ := by simp_rw [Finset.prod_insert ha]

/-- Full-index specialization of `fkg_integral_prod_ge_prod_integral` over `Finset.univ`. -/
theorem fkg_integral_prod_univ_ge_prod_integral {κ L : Type*} [Fintype κ] [DistribLattice L]
    [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L] {μ : Measure L}
    [IsProbabilityMeasure μ] (hμ : ProbabilityTheory.IsLogSupermodularMeasure μ)
    (f : κ → L → ℝ) (hf_nonneg : ∀ t : κ, ∀ x : L, 0 ≤ f t x)
    (hf_mono : ∀ t : κ, Monotone (f t)) :
    ∏ t : κ, ∫ x, f t x ∂μ ≤ ∫ x, (∏ t : κ, f t x) ∂μ :=
  fkg_integral_prod_ge_prod_integral hμ Finset.univ f (fun t _ ↦ hf_nonneg t) (fun t _ ↦ hf_mono t)

private lemma one_sub_mul_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : 1 - a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)),
    sub_le_self 1 (mul_nonneg ha.1 hb.1)⟩

private lemma prod_one_sub_mul_mem_Icc {α : Type*} (s : Finset α) {a b : α → ℝ}
    (ha : ∀ j ∈ s, a j ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ j ∈ s, b j ∈ Set.Icc (0 : ℝ) 1) :
    (∏ j ∈ s, (1 - a j * b j)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun j hj ↦ (one_sub_mul_mem_Icc (ha j hj) (hb j hj)).1,
    Finset.prod_le_one₀ (fun j hj ↦ (one_sub_mul_mem_Icc (ha j hj) (hb j hj)).1)
      fun j hj ↦ (one_sub_mul_mem_Icc (ha j hj) (hb j hj)).2⟩

/-- Under any unit-box testing matrix $G \in [0, 1]^{T \times N}$, each leave-one-out factor
`gammaTerm G t i u` is nonnegative. -/
theorem gammaTerm_nonneg_of_isUnitBoxMatrix {τ ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix τ ι ℝ} (hG : UnitCommitment.IsUnitBoxMatrix G) (t : τ) (i : ι)
    (u : {j : ι // j ≠ i} → Bool) :
    0 ≤ gammaTerm G t i u := by
  rw [gammaTerm_apply]
  have hprod := prod_one_sub_mul_mem_Icc (Finset.univ : Finset {j : ι // j ≠ i})
    (a := fun j ↦ G t j.1) (b := fun j ↦ (u j).toReal)
    (fun j _ ↦ hG t j.1) (fun j _ ↦ by cases u j <;> simp)
  exact (one_sub_mul_mem_Icc (hG t i) hprod).1

/-- Under any unit-box testing matrix $G \in [0, 1]^{T \times N}$, each leave-one-out factor
`gammaTerm G t i` is monotone with respect to the coordinatewise order on
`{j : ι // j ≠ i} → Bool`. -/
theorem gammaTerm_monotone {τ ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsUnitBoxMatrix G) (t : τ) (i : ι) :
    Monotone (gammaTerm G t i) := by
  intro u v huv
  rw [gammaTerm_apply, gammaTerm_apply]
  have hprod_le :
      ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (v j).toReal) ≤
        ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (u j).toReal) := by
    refine prod_le_prod_of_nonneg Finset.univ ?_ ?_
    · intro j _
      exact (one_sub_mul_mem_Icc (hG t j.1) (by cases v j <;> simp)).1
    · intro j _
      have hbool : (u j).toReal ≤ (v j).toReal := by
        have hle := huv j
        cases hu : u j <;> cases hv : v j
        · simp
        · simp
        · rw [hu, hv] at hle
          have hfalse : ¬ ((true : Bool) ≤ false) := by decide
          exact absurd hle hfalse
        · simp
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hbool (hG t j.1).1) 1
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hprod_le (hG t i).1) 1

/-- Exact expectation of `gammaTerm G t i` under the leave-one-out Bernoulli product measure:
$\mathbb{E}_{U_{-i}}[\gamma_{t,i}(U_{-i})] = 1 - G_{ti} \prod_{j \ne i} (1 - G_{tj} p_j)$. -/
theorem integral_gammaTerm_eq {τ ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (G : Matrix τ ι ℝ) (t : τ) (i : ι) :
    ∫ u : {j : ι // j ≠ i} → Bool, gammaTerm G t i u
        ∂(ProbabilityTheory.bernoulliProdMeasure fun j ↦ p j.1) =
      1 - G t i * ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (p j.1 : ℝ)) := by
  let q : {j : ι // j ≠ i} → unitInterval := fun j ↦ p j.1
  let μ : Measure ({j : ι // j ≠ i} → Bool) := ProbabilityTheory.bernoulliProdMeasure q
  have hprod :
      ∫ u : {j : ι // j ≠ i} → Bool,
          (∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (u j).toReal)) ∂μ =
        ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (p j.1 : ℝ)) := by
    rw [ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
    have hmul :
        (∑ u : {j : ι // j ≠ i} → Bool,
          (∏ j : {j : ι // j ≠ i}, if u j then (q j : ℝ) else 1 - (q j : ℝ)) *
            (∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (u j).toReal))) =
          ∑ u : {j : ι // j ≠ i} → Bool,
            ∏ j : {j : ι // j ≠ i},
              (if u j then (q j : ℝ) else 1 - (q j : ℝ)) * (1 - G t j.1 * (u j).toReal) :=
      Finset.sum_congr rfl fun u _ ↦ (Finset.prod_mul_distrib).symm
    have hps := (Fintype.prod_sum fun (j : {j : ι // j ≠ i}) (b : Bool) ↦
      (if b then (q j : ℝ) else 1 - (q j : ℝ)) * (1 - G t j.1 * b.toReal)).symm
    rw [hmul, hps]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.toReal_true, mul_one, Bool.false_eq_true, Bool.toReal_false,
      mul_zero, sub_zero, q]
    ring
  have hsub :
      ∫ u : {j : ι // j ≠ i} → Bool, gammaTerm G t i u ∂μ =
        (∫ _ : {j : ι // j ≠ i} → Bool, (1 : ℝ) ∂μ) -
          G t i * ∫ u : {j : ι // j ≠ i} → Bool,
            (∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (u j).toReal)) ∂μ := by
    simp_rw [gammaTerm_apply]
    rw [integral_sub (integrable_const _) (Integrable.const_mul Integrable.of_finite _),
      integral_const_mul]
  rw [hsub, integral_const, probReal_univ, smul_eq_mul, mul_one, hprod]

end FKGAndGamma

/-! ### Lower Bound on Expected Errors -/

section LowerBoundSection

variable {τ ι : Type*}

/-- Lower bound $\mathcal{E}_{LB}(G) = \sum_{i} (1 - p_i) \prod_{t} \left(1 - G_{ti}
\prod_{j \ne i} (1 - G_{tj} p_j)\right)$ on the expected number of DND errors. -/
@[expose, nolint defsWithUnderscore]
def errorsLB [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (G : Matrix τ ι ℝ) : ℝ :=
  ∑ i : ι, (1 - p i) * ∏ t : τ, (1 - G t i * ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * p j.1))

/-- Functional unfolding formula for `errorsLB`. -/
theorem errorsLB_def [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    errorsLB (τ := τ) p = fun G ↦
      ∑ i : ι, (1 - p i) * ∏ t : τ, (1 - G t i * ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * p j.1)) :=
  rfl

/-- Pointwise evaluation formula for `errorsLB`. -/
@[simp, grind =]
theorem errorsLB_apply [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (G : Matrix τ ι ℝ) :
    errorsLB p G =
      ∑ i : ι, (1 - p i) * ∏ t : τ, (1 - G t i * ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * p j.1)) :=
  rfl

/-- For any prior vector $p \in [0, 1]^N$ and unit-box matrix $G \in [0, 1]^{T \times N}$, the
lower bound `errorsLB p G` is nonnegative. -/
theorem errorsLB_nonneg [Fintype τ] [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : UnitCommitment.IsUnitBoxVec p) {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsUnitBoxMatrix G) :
    0 ≤ errorsLB p G := by
  rw [errorsLB_apply]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hp i).2) ?_
  refine Finset.prod_nonneg fun t _ ↦ ?_
  have hprod := prod_one_sub_mul_mem_Icc (Finset.univ : Finset {j : ι // j ≠ i})
    (a := fun j ↦ G t j.1) (b := fun j ↦ p j.1)
    (fun j _ ↦ hG t j.1) (fun j _ ↦ hp j.1)
  exact (one_sub_mul_mem_Icc (hG t i) hprod).1

/-- Under any binary testing matrix $G$ and independent Bernoulli priors
$U_i \sim \mathrm{Ber}(p_i)$, the expected number of DND errors `expectedErrors p G` is bounded
below by `errorsLB`. -/
theorem errorsLB_le_expectedErrors [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) {G : Matrix τ ι ℝ} (hG : UnitCommitment.IsBinaryMatrix G) :
    errorsLB (fun i ↦ (p i : ℝ)) G ≤ expectedErrors p G := by
  rw [expectedErrors_eq_sum_expectation_gamma p hG, errorsLB_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (p i).2.2)
  let μ : Measure ({j : ι // j ≠ i} → Bool) :=
    ProbabilityTheory.bernoulliProdMeasure fun j ↦ p j.1
  have hfkg := fkg_integral_prod_univ_ge_prod_integral (κ := τ)
    (isLogSupermodularMeasure_bernoulliProdMeasure fun j ↦ p j.1)
    (fun t ↦ gammaTerm G t i)
    (fun t u ↦ gammaTerm_nonneg_of_isUnitBoxMatrix hG.isUnitBoxMatrix t i u)
    (fun t ↦ gammaTerm_monotone hG.isUnitBoxMatrix t i)
  have hprod :
      ∏ t : τ, (1 - G t i * ∏ j : {j : ι // j ≠ i}, (1 - G t j.1 * (p j.1 : ℝ))) =
        ∏ t : τ, ∫ u : {j : ι // j ≠ i} → Bool, gammaTerm G t i u ∂μ :=
    Finset.prod_congr rfl fun t _ ↦ (integral_gammaTerm_eq p G t i).symm
  rw [hprod]
  exact hfkg

end LowerBoundSection

/-! ### Continuous Relaxation of the Lower Bound -/

section LowerBoundRelaxation

variable {τ ι : Type*}

/-- Continuous relaxation objective $f(Q) = \mathbb{E}_{G \sim Q}[\mathcal{E}_{LB}(G)]$ on
$T \times N$ matrices $Q$, defined via `bernoulliRelObjReal`. -/
@[expose, nolint defsWithUnderscore]
def errorsLBRelObj [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) : ℝ :=
  bernoulliRelObjReal
    (fun G : τ × ι → Bool ↦ errorsLB p (boolMatToRealMat (Function.curry G)))
    (Function.uncurry Q)

/-- Functional unfolding formula for `errorsLBRelObj`. -/
theorem errorsLBRelObj_def [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι] (p : ι → ℝ) :
    errorsLBRelObj (τ := τ) p = fun Q ↦
      bernoulliRelObjReal
        (fun G : τ × ι → Bool ↦ errorsLB p (boolMatToRealMat (Function.curry G)))
        (Function.uncurry Q) :=
  rfl

/-- Pointwise evaluation formula for `errorsLBRelObj`. -/
@[simp, grind =]
theorem errorsLBRelObj_apply [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    errorsLBRelObj p Q =
      bernoulliRelObjReal
        (fun G : τ × ι → Bool ↦ errorsLB p (boolMatToRealMat (Function.curry G)))
        (Function.uncurry Q) :=
  rfl

/-- For any unit-box matrix $Q \in [0, 1]^{T \times N}$, `errorsLBRelObj p Q` equals the integral of
`errorsLB p` under the product Bernoulli measure `ProbabilityTheory.bernoulliProdMeasure` with
entrywise probabilities $Q_{ti}$. -/
theorem errorsLBRelObj_eq_integral_of_isUnitBoxMatrix [Fintype τ] [Fintype ι] [DecidableEq τ]
    [DecidableEq ι] (p : ι → ℝ) {Q : Matrix τ ι ℝ} (hQ : UnitCommitment.IsUnitBoxMatrix Q) :
    errorsLBRelObj p Q =
      ∫ G : τ × ι → Bool, errorsLB p (boolMatToRealMat (Function.curry G))
        ∂(ProbabilityTheory.bernoulliProdMeasure
          fun k : τ × ι ↦ ⟨Q k.1 k.2, (hQ k.1 k.2).1, (hQ k.1 k.2).2⟩) := by
  rw [errorsLBRelObj_apply, bernoulliRelObjReal_eq_bernoulliRelObj_of_isUnitBoxVec _
    ((isUnitBoxMatrix_iff_isUnitBoxVec_uncurry Q).mp hQ), bernoulliRelObj_apply]
  rfl

/-- Evaluating the continuous relaxation `errorsLBRelObj p` at a deterministic binary matrix
`boolMatToRealMat G` recovers `errorsLB p (boolMatToRealMat G)`. -/
theorem errorsLBRelObj_boolMatToRealMat [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (G : τ → ι → Bool) :
    errorsLBRelObj p (boolMatToRealMat G) = errorsLB p (boolMatToRealMat G) := by
  rw [errorsLBRelObj_apply, uncurry_boolMatToRealMat, bernoulliRelObjReal_boolVecToRealVec]
  rfl

private lemma exists_boolMat_of_isBinaryMatrix {G : Matrix τ ι ℝ}
    (hG : UnitCommitment.IsBinaryMatrix G) :
    ∃ B : τ → ι → Bool, boolMatToRealMat B = G := by
  obtain ⟨x, hx⟩ := exists_boolVecToRealVec_of_isBinaryVec
    ((isBinaryMatrix_iff_isBinaryVec_uncurry G).mp hG)
  refine ⟨Function.curry x, ?_⟩
  ext t i
  have hti := congrFun hx (t, i)
  rw [boolMatToRealMat_apply]
  exact (boolVecToRealVec_apply x (t, i)).symm.trans hti

private lemma errorsLBRelObj_eq_of_isBinaryMatrix [Fintype τ] [Fintype ι] [DecidableEq τ]
    [DecidableEq ι] (p : ι → ℝ) {G : Matrix τ ι ℝ} (hG : UnitCommitment.IsBinaryMatrix G) :
    errorsLBRelObj p G = errorsLB p G := by
  obtain ⟨B, rfl⟩ := exists_boolMat_of_isBinaryMatrix hG
  exact errorsLBRelObj_boolMatToRealMat p B

private lemma image_errorsLBRelObj_unitBox_eq [Fintype τ] [Fintype ι] [DecidableEq τ]
    [DecidableEq ι] (p : ι → ℝ) :
    errorsLBRelObj p '' {Q : Matrix τ ι ℝ | UnitCommitment.IsUnitBoxMatrix Q} =
      bernoulliRelObjReal
          (fun G : τ × ι → Bool ↦ errorsLB p (boolMatToRealMat (Function.curry G))) ''
        {q : τ × ι → ℝ | UnitCommitment.IsUnitBoxVec q} := by
  ext r
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Function.uncurry Q, (isUnitBoxMatrix_iff_isUnitBoxVec_uncurry Q).mp hQ, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨Matrix.of (Function.curry q), ?_, rfl⟩
    exact (isUnitBoxMatrix_iff_isUnitBoxVec_uncurry (Matrix.of (Function.curry q))).mpr hq

private lemma image_errorsLB_binary_eq_range [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    errorsLB p '' {G : Matrix τ ι ℝ | UnitCommitment.IsBinaryMatrix G} =
      Set.range fun G : τ × ι → Bool ↦ errorsLB p (boolMatToRealMat (Function.curry G)) := by
  ext r
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨B, rfl⟩ := exists_boolMat_of_isBinaryMatrix hG
    exact ⟨Function.uncurry B, rfl⟩
  · rintro ⟨G, rfl⟩
    exact ⟨boolMatToRealMat (Function.curry G), isBinaryMatrix_boolMatToRealMat _, rfl⟩

private lemma isMinOn_hypercube_of_isMinOn_errorsLB [Fintype τ] [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} {GStar : Matrix τ ι ℝ} (hGBin : UnitCommitment.IsBinaryMatrix GStar)
    (hGMin : IsMinOn (errorsLB p) {G | UnitCommitment.IsBinaryMatrix G} GStar) :
    ∃ xStar : τ × ι → Bool,
      boolMatToRealMat (Function.curry xStar) = GStar ∧
      IsMinOn (fun G : τ × ι → Bool ↦ errorsLB p (boolMatToRealMat (Function.curry G)))
        Set.univ xStar := by
  obtain ⟨B, hB⟩ := exists_boolMat_of_isBinaryMatrix hGBin
  refine ⟨Function.uncurry B, by rw [Function.curry_uncurry, hB], fun y _ ↦ ?_⟩
  change errorsLB p (boolMatToRealMat (Function.curry (Function.uncurry B))) ≤
    errorsLB p (boolMatToRealMat (Function.curry y))
  rw [Function.curry_uncurry, hB]
  exact hGMin (isBinaryMatrix_boolMatToRealMat _)

private lemma isMinOn_errorsLB_of_isMinOn_hypercube [Fintype τ] [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} {x : τ × ι → Bool}
    (hx : IsMinOn (fun G : τ × ι → Bool ↦ errorsLB p (boolMatToRealMat (Function.curry G)))
      Set.univ x) :
    IsMinOn (errorsLB p) {A | UnitCommitment.IsBinaryMatrix A}
      (boolMatToRealMat (Function.curry x)) := by
  intro A hA
  obtain ⟨B, rfl⟩ := exists_boolMat_of_isBinaryMatrix hA
  have hle := hx (Set.mem_univ (Function.uncurry B))
  change errorsLB p (boolMatToRealMat (Function.curry x)) ≤
    errorsLB p (boolMatToRealMat (Function.curry (Function.uncurry B))) at hle
  rwa [Function.curry_uncurry] at hle

/-- Existence of a globally optimal binary testing matrix minimizing `errorsLB p` over all binary
matrices in `{0, 1}^{T × N}`. -/
theorem exists_isMinOn_errorsLB [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∃ GOpt : Matrix τ ι ℝ, UnitCommitment.IsBinaryMatrix GOpt ∧
      IsMinOn (errorsLB p) {G | UnitCommitment.IsBinaryMatrix G} GOpt := by
  have hfin : {G : Matrix τ ι ℝ | UnitCommitment.IsBinaryMatrix G}.Finite :=
    UnitCommitment.finite_isBinaryMatrix
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨0, UnitCommitment.IsBinaryMatrix.zero⟩
  obtain ⟨GOpt, hGOptMem, hmin⟩ := Finset.exists_min_image hfin.toFinset (errorsLB p) hne
  exact ⟨GOpt, hfin.mem_toFinset.mp hGOptMem, fun G hG ↦ hmin G (hfin.mem_toFinset.mpr hG)⟩

/-- Lower bound across the relaxation: for any binary minimizer `GStar` of `errorsLB p` and any
unit-box matrix $Q \in [0, 1]^{T \times N}$, `errorsLB p GStar ≤ errorsLBRelObj p Q`. -/
theorem le_errorsLBRelObj_of_isMinOn [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    {p : ι → ℝ} {GStar : Matrix τ ι ℝ} (hGBin : UnitCommitment.IsBinaryMatrix GStar)
    (hGMin : IsMinOn (errorsLB p) {G | UnitCommitment.IsBinaryMatrix G} GStar)
    {Q : Matrix τ ι ℝ} (hQ : UnitCommitment.IsUnitBoxMatrix Q) :
    errorsLB p GStar ≤ errorsLBRelObj p Q := by
  obtain ⟨xStar, hxEq, hxMin⟩ := isMinOn_hypercube_of_isMinOn_errorsLB hGBin hGMin
  rw [← hxEq, errorsLBRelObj_apply]
  have hle := le_bernoulliRelObjReal_of_isMinOn hxMin
    ((isUnitBoxMatrix_iff_isUnitBoxVec_uncurry Q).mp hQ)
  exact hle

/-- Every binary minimizer `GStar` of `errorsLB p` is also a global minimizer of the continuous
relaxation `errorsLBRelObj p` over the matrix unit box with identical objective value. -/
theorem isMinOn_errorsLBRelObj_of_binary [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    {p : ι → ℝ} {GStar : Matrix τ ι ℝ} (hGBin : UnitCommitment.IsBinaryMatrix GStar)
    (hGMin : IsMinOn (errorsLB p) {G | UnitCommitment.IsBinaryMatrix G} GStar) :
    IsMinOn (errorsLBRelObj p) {Q | UnitCommitment.IsUnitBoxMatrix Q} GStar ∧
      errorsLBRelObj p GStar = errorsLB p GStar := by
  have heq := errorsLBRelObj_eq_of_isBinaryMatrix p hGBin
  refine ⟨fun Q hQ ↦ ?_, heq⟩
  change errorsLBRelObj p GStar ≤ errorsLBRelObj p Q
  rw [heq]
  exact le_errorsLBRelObj_of_isMinOn hGBin hGMin hQ

/-- A real number `m` is the least value of the continuous relaxation `errorsLBRelObj p` over the
unit box `[0, 1]^{T × N}` iff it is the least value of `errorsLB p` over binary matrices. -/
theorem isLeast_errorsLBRelObj_iff_isLeast_errorsLB [Fintype τ] [Fintype ι] [DecidableEq τ]
    [DecidableEq ι] (p : ι → ℝ) (m : ℝ) :
    IsLeast (errorsLBRelObj p '' {Q : Matrix τ ι ℝ | UnitCommitment.IsUnitBoxMatrix Q}) m ↔
      IsLeast (errorsLB p '' {G : Matrix τ ι ℝ | UnitCommitment.IsBinaryMatrix G}) m := by
  rw [image_errorsLBRelObj_unitBox_eq, image_errorsLB_binary_eq_range]
  exact isLeast_bernoulliRelObjReal_unitBox_iff
    (fun G : τ × ι → Bool ↦ errorsLB p (boolMatToRealMat (Function.curry G))) m

/-- Exact equality of the infimum of `errorsLBRelObj p` over the matrix unit box and the minimum of
`errorsLB p` over binary matrices. -/
theorem sInf_image_errorsLBRelObj_eq_sInf_image_errorsLB [Fintype τ] [Fintype ι] [DecidableEq τ]
    [DecidableEq ι] (p : ι → ℝ) :
    sInf (errorsLBRelObj p '' {Q : Matrix τ ι ℝ | UnitCommitment.IsUnitBoxMatrix Q}) =
      sInf (errorsLB p '' {G : Matrix τ ι ℝ | UnitCommitment.IsBinaryMatrix G}) := by
  rw [image_errorsLBRelObj_unitBox_eq, image_errorsLB_binary_eq_range]
  exact sInf_image_bernoulliRelObjReal_unitBox_eq_sInf_range
    (fun G : τ × ι → Bool ↦ errorsLB p (boolMatToRealMat (Function.curry G)))

/-- Consistent rounding recovery for `errorsLBRelObj`: any binary matrix `G` agreeing with every
deterministic `0`/`1` entry of a unit-box minimizer `QStar` of `errorsLBRelObj p` minimizes
`errorsLB p` over binary matrices. -/
theorem isMinOn_round_of_isMinOn_errorsLBRelObj [Fintype τ] [Fintype ι] [DecidableEq τ]
    [DecidableEq ι] {p : ι → ℝ} {QStar : Matrix τ ι ℝ}
    (hQBox : UnitCommitment.IsUnitBoxMatrix QStar)
    (hQMin : IsMinOn (errorsLBRelObj p) {Q | UnitCommitment.IsUnitBoxMatrix Q} QStar)
    {G : Matrix τ ι ℝ} (hGBin : UnitCommitment.IsBinaryMatrix G)
    (hcons : ∀ t i, (QStar t i = 0 → G t i = 0) ∧ (QStar t i = 1 → G t i = 1)) :
    IsMinOn (errorsLB p) {A | UnitCommitment.IsBinaryMatrix A} G := by
  obtain ⟨B, rfl⟩ := exists_boolMat_of_isBinaryMatrix hGBin
  let g : (τ × ι → Bool) → ℝ := fun H ↦ errorsLB p (boolMatToRealMat (Function.curry H))
  have hqMin :
      IsMinOn (bernoulliRelObjReal g) {q : τ × ι → ℝ | UnitCommitment.IsUnitBoxVec q}
        (Function.uncurry QStar) := by
    intro q hq
    change bernoulliRelObjReal g (Function.uncurry QStar) ≤ bernoulliRelObjReal g q
    have hq_eq : q = Function.uncurry (Matrix.of (Function.curry q)) := by
      ext ⟨t, i⟩; rfl
    dsimp only [g]
    rw [← errorsLBRelObj_apply, hq_eq, ← errorsLBRelObj_apply]
    exact hQMin ((isUnitBoxMatrix_iff_isUnitBoxVec_uncurry (Matrix.of (Function.curry q))).mpr hq)
  have hBmin := isMinOn_round_of_isMinOn_bernoulliRelObjReal_unitBox
    ((isUnitBoxMatrix_iff_isUnitBoxVec_uncurry QStar).mp hQBox) hqMin (x := Function.uncurry B)
    fun ⟨t, i⟩ ↦ ⟨fun h0 ↦ by
      have hG0 := (hcons t i).1 h0
      rw [boolMatToRealMat_apply] at hG0
      cases hB : B t i
      · exact hB
      · simp [hB] at hG0,
      fun h1 ↦ by
      have hG1 := (hcons t i).2 h1
      rw [boolMatToRealMat_apply] at hG1
      cases hB : B t i
      · simp [hB] at hG1
      · exact hB⟩
  have hBmin' : IsMinOn (fun H : τ × ι → Bool ↦ errorsLB p (boolMatToRealMat (Function.curry H)))
      Set.univ (Function.uncurry B) := hBmin
  have hmin := isMinOn_errorsLB_of_isMinOn_hypercube hBmin'
  simpa only [Function.curry_uncurry] using hmin

/-- Almost-everywhere recovery for `errorsLBRelObj`: a random binary matrix sampled from the
product Bernoulli law of any unit-box minimizer `QStar` minimizes `errorsLB p` almost surely. -/
theorem ae_isMinOn_errorsLB_of_isMinOn_errorsLBRelObj [Fintype τ] [Fintype ι] [DecidableEq τ]
    [DecidableEq ι] {p : ι → ℝ} {QStar : Matrix τ ι ℝ}
    (hQBox : UnitCommitment.IsUnitBoxMatrix QStar)
    (hQMin : IsMinOn (errorsLBRelObj p) {Q | UnitCommitment.IsUnitBoxMatrix Q} QStar) :
    ∀ᵐ G : τ × ι → Bool ∂(ProbabilityTheory.bernoulliProdMeasure
      fun k : τ × ι ↦ ⟨QStar k.1 k.2, (hQBox k.1 k.2).1, (hQBox k.1 k.2).2⟩),
      IsMinOn (errorsLB p) {A | UnitCommitment.IsBinaryMatrix A}
        (boolMatToRealMat (Function.curry G)) := by
  let g : (τ × ι → Bool) → ℝ := fun G ↦ errorsLB p (boolMatToRealMat (Function.curry G))
  let qU : τ × ι → unitInterval :=
    fun k ↦ ⟨QStar k.1 k.2, (hQBox k.1 k.2).1, (hQBox k.1 k.2).2⟩
  have hqUMin : IsMinOn (bernoulliRelObj g) Set.univ qU := by
    intro q _
    change bernoulliRelObj g qU ≤ bernoulliRelObj g q
    have hq_eq : (fun k ↦ (q k : ℝ)) =
        Function.uncurry (Matrix.of (Function.curry fun k ↦ (q k : ℝ))) := by
      ext ⟨t, i⟩; rfl
    have hqU_eq : (fun k ↦ (qU k : ℝ)) = Function.uncurry QStar := rfl
    rw [← bernoulliRelObjReal_eq_bernoulliRelObj g qU,
      ← bernoulliRelObjReal_eq_bernoulliRelObj g q, hqU_eq, hq_eq,
      ← errorsLBRelObj_apply, ← errorsLBRelObj_apply]
    exact hQMin fun t i ↦ (q (t, i)).2
  exact (ae_isMinOn_of_isMinOn_bernoulliRelObj hqUMin).mono fun G hG ↦
    isMinOn_errorsLB_of_isMinOn_hypercube hG

end LowerBoundRelaxation

/-! ### Closed-Form Expression for the Relaxed Objective -/

section ClosedFormRelaxation

variable {τ ι : Type*}

/-- Closed-form polynomial relaxation objective
$f(Q) = \sum_{i} (1 - p_i) \prod_{t} \left(1 - Q_{ti} \prod_{j \ne i} (1 - Q_{tj} p_j)\right)$.
-/
@[expose, nolint defsWithUnderscore]
def closedFormObj [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (Q : Matrix τ ι ℝ) : ℝ :=
  ∑ i : ι, (1 - p i) * ∏ t : τ, (1 - Q t i * ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j))

/-- Functional unfolding formula for `closedFormObj`. -/
theorem closedFormObj_def [Fintype τ] [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    closedFormObj (τ := τ) p = fun Q ↦
      ∑ i : ι, (1 - p i) * ∏ t : τ, (1 - Q t i * ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j)) :=
  rfl

/-- Pointwise evaluation formula for `closedFormObj`. -/
@[simp, grind =]
theorem closedFormObj_apply [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    closedFormObj p Q =
      ∑ i : ι, (1 - p i) * ∏ t : τ, (1 - Q t i * ∏ j ∈ Finset.univ.erase i, (1 - Q t j * p j)) :=
  rfl

/-- Syntactic coincidence of `closedFormObj p Q` and `errorsLB p Q` for all matrices `Q`. -/
theorem closedFormObj_eq_errorsLB [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    closedFormObj p Q = errorsLB p Q := by
  rw [closedFormObj_apply, errorsLB_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  congr 2
  exact Finset.prod_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (by simp)
    fun j ↦ 1 - Q t j * p j

/-- Nonnegativity of `closedFormObj p Q` for unit-box priors `p` and unit-box matrices `Q`. -/
theorem closedFormObj_nonneg [Fintype τ] [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : UnitCommitment.IsUnitBoxVec p) {Q : Matrix τ ι ℝ}
    (hQ : UnitCommitment.IsUnitBoxMatrix Q) :
    0 ≤ closedFormObj p Q := by
  rw [closedFormObj_eq_errorsLB]
  exact errorsLB_nonneg hp hQ

private lemma sum_bernoulliProdWeight_rowTerm [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (q : ι → ℝ) (i : ι) :
    ∑ r : ι → Bool, Optimization.CrossEntropy.bernoulliProdWeight q r *
        (1 - (if r i then (1 : ℝ) else 0) *
          ∏ j ∈ Finset.univ.erase i, (1 - (if r j then (1 : ℝ) else 0) * p j)) =
      1 - q i * ∏ j ∈ Finset.univ.erase i, (1 - q j * p j) := by
  let g : ι → Bool → ℝ := fun j b ↦
    if j = i then (if b then q i else 0)
    else (if b then q j else 1 - q j) * (1 - (if b then (1 : ℝ) else 0) * p j)
  have hterm (r : ι → Bool) :
      Optimization.CrossEntropy.bernoulliProdWeight q r *
          ((if r i then (1 : ℝ) else 0) *
            ∏ j ∈ Finset.univ.erase i, (1 - (if r j then (1 : ℝ) else 0) * p j)) =
        ∏ j : ι, g j (r j) := by
    rw [Optimization.CrossEntropy.bernoulliProdWeight_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ if r j then q j else 1 - q j)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (r j)) (Finset.mem_univ i)]
    have hi :
        (if r i then q i else 1 - q i) * (if r i then (1 : ℝ) else 0) = g i (r i) := by
      cases r i <;> simp [g]
    have hrest :
        (∏ j ∈ Finset.univ.erase i, (if r j then q j else 1 - q j)) *
            (∏ j ∈ Finset.univ.erase i, (1 - (if r j then (1 : ℝ) else 0) * p j)) =
          ∏ j ∈ Finset.univ.erase i, g j (r j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [g, hne]
    calc
      ((if r i then q i else 1 - q i) *
            ∏ j ∈ Finset.univ.erase i, (if r j then q j else 1 - q j)) *
          ((if r i then (1 : ℝ) else 0) *
            ∏ j ∈ Finset.univ.erase i, (1 - (if r j then (1 : ℝ) else 0) * p j))
          = ((if r i then q i else 1 - q i) * (if r i then (1 : ℝ) else 0)) *
              ((∏ j ∈ Finset.univ.erase i, (if r j then q j else 1 - q j)) *
                ∏ j ∈ Finset.univ.erase i, (1 - (if r j then (1 : ℝ) else 0) * p j)) := by ring
      _ = g i (r i) * ∏ j ∈ Finset.univ.erase i, g j (r j) := by rw [hi, hrest]
  have hsum_split :
      ∑ r : ι → Bool, Optimization.CrossEntropy.bernoulliProdWeight q r *
          (1 - (if r i then (1 : ℝ) else 0) *
            ∏ j ∈ Finset.univ.erase i, (1 - (if r j then (1 : ℝ) else 0) * p j)) =
        (∑ r : ι → Bool, Optimization.CrossEntropy.bernoulliProdWeight q r) -
          ∑ r : ι → Bool, ∏ j : ι, g j (r j) := by
    simp_rw [mul_sub, mul_one, hterm, Finset.sum_sub_distrib]
  rw [hsum_split, Optimization.CrossEntropy.sum_bernoulliProdWeight_eq_one, ← Fintype.prod_sum g,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ b : Bool, g j b) (Finset.mem_univ i)]
  have hgi : (∑ b : Bool, g i b) = q i := by
    rw [Fintype.sum_bool]
    simp [g]
  have hgrest :
      ∏ j ∈ Finset.univ.erase i, (∑ b : Bool, g j b) =
        ∏ j ∈ Finset.univ.erase i, (1 - q j * p j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Fintype.sum_bool]
    simp [g, hne]
    ring
  rw [hgi, hgrest]

/-- Unconditional closed-form identity: for every prior vector `p : ι → ℝ` and every real matrix
`Q : Matrix τ ι ℝ` (without box constraints), the multilinear relaxation `errorsLBRelObj p Q`
coincides with `closedFormObj p Q`. -/
theorem errorsLBRelObj_eq_closedFormObj [Fintype τ] [Fintype ι] [DecidableEq τ] [DecidableEq ι]
    (p : ι → ℝ) (Q : Matrix τ ι ℝ) :
    errorsLBRelObj p Q = closedFormObj p Q := by
  rw [errorsLBRelObj_apply, bernoulliRelObjReal_apply, closedFormObj_apply]
  let e : (τ × ι → Bool) ≃ (τ → ι → Bool) := Equiv.curry τ ι Bool
  have hw (G : τ × ι → Bool) :
      Optimization.CrossEntropy.bernoulliProdWeight (Function.uncurry Q) G =
        ∏ t : τ, Optimization.CrossEntropy.bernoulliProdWeight (Q t) (e G t) := by
    rw [Optimization.CrossEntropy.bernoulliProdWeight_apply, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [Optimization.CrossEntropy.bernoulliProdWeight_apply]
    rfl
  rw [Fintype.sum_equiv e _ (fun H : τ → ι → Bool ↦
      (∏ t : τ, Optimization.CrossEntropy.bernoulliProdWeight (Q t) (H t)) *
        errorsLB p (boolMatToRealMat H)) fun G ↦ by rw [hw G]; rfl]
  have hinner (H : τ → ι → Bool) :
      (∏ t : τ, Optimization.CrossEntropy.bernoulliProdWeight (Q t) (H t)) *
          errorsLB p (boolMatToRealMat H) =
        ∑ i : ι, (1 - p i) * ∏ t : τ,
          (Optimization.CrossEntropy.bernoulliProdWeight (Q t) (H t) *
            (1 - (if H t i then (1 : ℝ) else 0) *
              ∏ j ∈ Finset.univ.erase i, (1 - (if H t j then (1 : ℝ) else 0) * p j))) := by
    rw [← closedFormObj_eq_errorsLB, closedFormObj_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_left_comm, ← Finset.prod_mul_distrib]
    simp only [boolMatToRealMat_apply]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, ← Fintype.prod_sum fun t (r : ι → Bool) ↦
    Optimization.CrossEntropy.bernoulliProdWeight (Q t) r *
      (1 - (if r i then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.erase i, (1 - (if r j then (1 : ℝ) else 0) * p j))]
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ sum_bernoulliProdWeight_rowTerm p (Q t) i

/-- A real number `m` is the least value of the closed-form relaxation `closedFormObj p` over the
unit box `[0, 1]^{T × N}` iff it is the least value of `errorsLB p` over binary matrices. -/
theorem isLeast_closedFormObj_iff_isLeast_errorsLB [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (m : ℝ) :
    IsLeast (closedFormObj p '' {Q : Matrix τ ι ℝ | UnitCommitment.IsUnitBoxMatrix Q}) m ↔
      IsLeast (errorsLB p '' {G : Matrix τ ι ℝ | UnitCommitment.IsBinaryMatrix G}) m := by
  classical
  have himg : closedFormObj p '' {Q : Matrix τ ι ℝ | UnitCommitment.IsUnitBoxMatrix Q} =
      errorsLBRelObj p '' {Q : Matrix τ ι ℝ | UnitCommitment.IsUnitBoxMatrix Q} := by
    ext r
    simp only [Set.mem_image]
    constructor <;> rintro ⟨Q, hQ, rfl⟩
    · exact ⟨Q, hQ, errorsLBRelObj_eq_closedFormObj p Q⟩
    · exact ⟨Q, hQ, (errorsLBRelObj_eq_closedFormObj p Q).symm⟩
  rw [himg]
  exact isLeast_errorsLBRelObj_iff_isLeast_errorsLB p m

/-- Exact equality of the infimum of `closedFormObj p` over the matrix unit box and the minimum of
`errorsLB p` over binary matrices. -/
theorem sInf_image_closedFormObj_eq_sInf_image_errorsLB [Fintype τ] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) :
    sInf (closedFormObj p '' {Q : Matrix τ ι ℝ | UnitCommitment.IsUnitBoxMatrix Q}) =
      sInf (errorsLB p '' {G : Matrix τ ι ℝ | UnitCommitment.IsBinaryMatrix G}) := by
  classical
  have himg : closedFormObj p '' {Q : Matrix τ ι ℝ | UnitCommitment.IsUnitBoxMatrix Q} =
      errorsLBRelObj p '' {Q : Matrix τ ι ℝ | UnitCommitment.IsUnitBoxMatrix Q} := by
    ext r
    simp only [Set.mem_image]
    constructor <;> rintro ⟨Q, hQ, rfl⟩
    · exact ⟨Q, hQ, errorsLBRelObj_eq_closedFormObj p Q⟩
    · exact ⟨Q, hQ, (errorsLBRelObj_eq_closedFormObj p Q).symm⟩
  rw [himg]
  exact sInf_image_errorsLBRelObj_eq_sInf_image_errorsLB p

/-- Every binary minimizer `GStar` of `errorsLB p` is also a global minimizer of `closedFormObj p`
over the matrix unit box with identical objective value. -/
theorem isMinOn_closedFormObj_of_binary [Fintype τ] [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} {GStar : Matrix τ ι ℝ} (hGBin : UnitCommitment.IsBinaryMatrix GStar)
    (hGMin : IsMinOn (errorsLB p) {G | UnitCommitment.IsBinaryMatrix G} GStar) :
    IsMinOn (closedFormObj p) {Q | UnitCommitment.IsUnitBoxMatrix Q} GStar ∧
      closedFormObj p GStar = errorsLB p GStar := by
  classical
  obtain ⟨hmin, heq⟩ := isMinOn_errorsLBRelObj_of_binary hGBin hGMin
  refine ⟨fun Q hQ ↦ ?_, ?_⟩
  · change closedFormObj p GStar ≤ closedFormObj p Q
    rw [← errorsLBRelObj_eq_closedFormObj p GStar, ← errorsLBRelObj_eq_closedFormObj p Q]
    exact hmin hQ
  · rw [← errorsLBRelObj_eq_closedFormObj p GStar]
    exact heq

/-- Consistent rounding recovery for `closedFormObj`: any binary matrix `G` agreeing with every
deterministic `0`/`1` entry of a unit-box minimizer `QStar` of `closedFormObj p` minimizes
`errorsLB p` over binary matrices. -/
theorem isMinOn_round_of_isMinOn_closedFormObj [Fintype τ] [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} {QStar : Matrix τ ι ℝ} (hQBox : UnitCommitment.IsUnitBoxMatrix QStar)
    (hQMin : IsMinOn (closedFormObj p) {Q | UnitCommitment.IsUnitBoxMatrix Q} QStar)
    {G : Matrix τ ι ℝ} (hGBin : UnitCommitment.IsBinaryMatrix G)
    (hcons : ∀ t i, (QStar t i = 0 → G t i = 0) ∧ (QStar t i = 1 → G t i = 1)) :
    IsMinOn (errorsLB p) {A | UnitCommitment.IsBinaryMatrix A} G := by
  classical
  have hrel : IsMinOn (errorsLBRelObj p) {Q | UnitCommitment.IsUnitBoxMatrix Q} QStar := by
    intro Q hQ
    change errorsLBRelObj p QStar ≤ errorsLBRelObj p Q
    rw [errorsLBRelObj_eq_closedFormObj p QStar, errorsLBRelObj_eq_closedFormObj p Q]
    exact hQMin hQ
  exact isMinOn_round_of_isMinOn_errorsLBRelObj hQBox hrel hGBin hcons

/-- Almost-everywhere recovery for `closedFormObj`: a random binary matrix sampled from the product
Bernoulli law of any unit-box minimizer `QStar` of `closedFormObj p` minimizes `errorsLB p` almost
surely. -/
theorem ae_isMinOn_errorsLB_of_isMinOn_closedFormObj [Fintype τ] [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} {QStar : Matrix τ ι ℝ} (hQBox : UnitCommitment.IsUnitBoxMatrix QStar)
    (hQMin : IsMinOn (closedFormObj p) {Q | UnitCommitment.IsUnitBoxMatrix Q} QStar) :
    ∀ᵐ G : τ × ι → Bool ∂(ProbabilityTheory.bernoulliProdMeasure
      fun k : τ × ι ↦ ⟨QStar k.1 k.2, (hQBox k.1 k.2).1, (hQBox k.1 k.2).2⟩),
      IsMinOn (errorsLB p) {A | UnitCommitment.IsBinaryMatrix A}
        (boolMatToRealMat (Function.curry G)) := by
  classical
  have hrel : IsMinOn (errorsLBRelObj p) {Q | UnitCommitment.IsUnitBoxMatrix Q} QStar := by
    intro Q hQ
    change errorsLBRelObj p QStar ≤ errorsLBRelObj p Q
    rw [errorsLBRelObj_eq_closedFormObj p QStar, errorsLBRelObj_eq_closedFormObj p Q]
    exact hQMin hQ
  exact ae_isMinOn_errorsLB_of_isMinOn_errorsLBRelObj hQBox hrel

end ClosedFormRelaxation

/-! ### Strict-Gap Separation Witness -/

section Witness

private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun U := (U 0, U 1, U 2)
  invFun b := ![b.1, b.2.1, b.2.2]
  left_inv U := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma sum_fin3_bool (F : (Fin 3 → Bool) → ℝ) :
    ∑ U : Fin 3 → Bool, F U =
      F ![false, false, false] + F ![false, false, true] +
      F ![false, true, false] + F ![false, true, true] +
      F ![true, false, false] + F ![true, false, true] +
      F ![true, true, false] + F ![true, true, true] := by
  rw [Fintype.sum_equiv fin3BoolEquiv _ (fun b ↦ F ![b.1, b.2.1, b.2.2]) fun U ↦ ?_]
  · simp [Fintype.sum_prod_type]
    ring
  · have hU : U = ![U 0, U 1, U 2] := by ext i; fin_cases i <;> rfl
    nth_rw 1 [hU]
    rfl

private lemma errorCount_witness_eval (U : Fin 3 → Bool) :
    errorCount (Matrix.of ![![(1 : ℝ), 1, 0], ![1, 1, 1]]) U =
      (if !U 0 && U 1 then (1 : ℝ) else 0) +
      (if !U 1 && U 0 then (1 : ℝ) else 0) +
      (if !U 2 && (U 0 || U 1) then (1 : ℝ) else 0) := by
  let G : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![1, 1, 1]]
  have hG : UnitCommitment.IsBinaryMatrix G := by
    intro t i
    fin_cases t <;> fin_cases i <;> simp [G]
  change errorCount G U = _
  rw [errorCount_eq_sum_false_dndEstimate hG U, Fin.sum_univ_three]
  have hd0 : dndEstimate G U 0 = if U 0 || U 1 then 1 else 0 := by
    cases h0 : U 0 <;> cases h1 : U 1 <;> cases h2 : U 2 <;>
      simp [G, dndEstimate_apply, testResult_apply, Fin.prod_univ_two, Fin.prod_univ_three,
        h0, h1, h2]
  have hd1 : dndEstimate G U 1 = if U 0 || U 1 then 1 else 0 := by
    cases h0 : U 0 <;> cases h1 : U 1 <;> cases h2 : U 2 <;>
      simp [G, dndEstimate_apply, testResult_apply, Fin.prod_univ_two, Fin.prod_univ_three,
        h0, h1, h2]
  have hd2 : dndEstimate G U 2 = if U 0 || U 1 || U 2 then 1 else 0 := by
    cases h0 : U 0 <;> cases h1 : U 1 <;> cases h2 : U 2 <;>
      simp [G, dndEstimate_apply, testResult_apply, Fin.prod_univ_two, Fin.prod_univ_three,
        h0, h1, h2]
  rw [hd0, hd1, hd2]
  cases h0 : U 0 <;> cases h1 : U 1 <;> cases h2 : U 2 <;> simp

/-- Concrete separation witness on `Fin 2 × Fin 3`: with strictly interior heterogeneous priors
$p = (1/4, 1/2, 3/4)$ and binary testing matrix `Matrix.of ![![1, 1, 0], ![1, 1, 1]]`, the FKG
lower bound satisfies $0 < \mathcal{E}_{LB}(G) = 75/128 < 21/32 = \mathcal{E}(G)$, demonstrating
that the lower bound can be strictly positive and strictly tighter than the true expected errors. -/
theorem exists_lowerBound_strict_gap_witness :
    ∃ (p : Fin 3 → unitInterval) (G : Matrix (Fin 2) (Fin 3) ℝ),
      (∀ i : Fin 3, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      Function.Injective p ∧
      UnitCommitment.IsBinaryMatrix G ∧
      0 < errorsLB (fun i ↦ (p i : ℝ)) G ∧
      errorsLB (fun i ↦ (p i : ℝ)) G < expectedErrors p G := by
  let p : Fin 3 → unitInterval :=
    ![⟨1 / 4, by norm_num, by norm_num⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨3 / 4, by norm_num, by norm_num⟩]
  let G : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![1, 1, 1]]
  have hp_int : ∀ i : Fin 3, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> simp [p] <;> norm_num
  have hp_inj : Function.Injective p := by
    intro i j hij
    have hij' := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij' <;> norm_num at hij' <;> rfl
  have hG : UnitCommitment.IsBinaryMatrix G := by
    intro t i
    fin_cases t <;> fin_cases i <;> simp [G]
  have hLB : errorsLB (fun i ↦ (p i : ℝ)) G = 75 / 128 := by
    rw [← closedFormObj_eq_errorsLB, closedFormObj_apply, Fin.sum_univ_three]
    have he0 : (Finset.univ.erase (0 : Fin 3)) = ({1, 2} : Finset (Fin 3)) := by decide
    have he1 : (Finset.univ.erase (1 : Fin 3)) = ({0, 2} : Finset (Fin 3)) := by decide
    have he2 : (Finset.univ.erase (2 : Fin 3)) = ({0, 1} : Finset (Fin 3)) := by decide
    simp only [Fin.prod_univ_two, he0, he1, he2,
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.prod_singleton, G, p]
    norm_num
  have hExp : expectedErrors p G = 21 / 32 := by
    rw [expectedErrors_def, ProbabilityTheory.integral_bernoulliProdMeasure_fintype, tsum_fintype]
    dsimp only [G]
    simp_rw [errorCount_witness_eval]
    rw [sum_fin3_bool]
    simp only [Fin.prod_univ_three]
    norm_num [p]
  refine ⟨p, G, hp_int, hp_inj, hG, ?_, ?_⟩
  · rw [hLB]; norm_num
  · rw [hLB, hExp]; norm_num

end Witness

end Papers.arxiv_2201_12325
