module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat S. Mukhametzhanov, "High Precision
   Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed
   Neural Networks", arXiv:2210.00518 (2022-10-02), https://arxiv.org/abs/2210.00518v2. Original
   paper copyright (c) 2022 Marat S. Mukhametzhanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original author is implied. See README.md. -/

public import PaperLib.RingTheory.Polynomial.TruncatedPolynomial.Basic
public import PaperLib.RingTheory.Polynomial.TruncatedPolynomial.PowerSeries
public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Infinitesimal Algebra: Grossnumbers, Levi-Civita Field, and Tensor Power Series

This module formalizes the infinitesimal algebraic foundations of Marat S. Mukhametzhanov,
*High Precision Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by
Physics-Informed Neural Networks* (`arXiv:2210.00518v2`, Sections 1–2, lines 51–100):

1. **Finite grossnumbers, multi-axis monomials, and the Levi-Civita field**
   (`Eq. (2)`, `Eq. (3)`, `Eq. (4)`, line 75):
   Finite-support Infinity Computer expressions with real grosspowers live in
   `AddMonoidAlgebra ℝ ℝ` (`grossMonomial`, `grossRadix`), $k$-axis infinitesimal / hyper-dual
   monomials $c \cdot \varepsilon_1^{q_1} \cdots \varepsilon_k^{q_k}$ with total order
   $p = \sum_{i=1}^k q_i$ live in `AddMonoidAlgebra ℝ (Fin k → ℝ)` (`multiAxisMonomial`,
   `multiAxisTotalOrder`), and real-exponent Levi-Civita series live in `HahnSeries ℝ ℝ`
   (`leviCivitaMonomial`, `leviCivitaEps`). The injective `ℝ`-algebra homomorphism
   `grossToLeviCivita` sends $\omega^p \mapsto \varepsilon^{-p}$, mapping `grossRadix` ($\omega$)
   to $\varepsilon^{-1}$ and $\omega^{-1}$ to $\varepsilon$, reversing strictly decreasing
   grosspowers to strictly increasing Levi-Civita exponents, and preserving supports and leading
   valuations (`leviCivitaMonomial_eval_strictMono`, `grossToLeviCivita_canonical_grossnumber`).
2. **Tensor Levi-Civita and simplified truncated power-series algebra**
   (`Eq. (5)`, lines 77–99):
   Tensor-valued Levi-Civita series in `HahnSeries ℝ (ι → ℝ)` (`tensorLeviCivitaMonomial`,
   `tensorLeviCivita_coord_decomp`) and simplified truncated power series
   `TensorSeries ι n := TruncatedPolynomial (ι → ℝ) n` and
   `ScalarSeries n := TruncatedPolynomial ℝ n` are bridged by `tensorSeriesEquiv` between
   tensor-of-series and series-of-tensors representations, alongside coordinate vectors
   (`scalarCoeffVecEquiv`, `tensorCoeffVecEquiv`), finite-tensor embedding (`ofFiniteTensor`),
   addition and subtraction (`coeff_add`, `coeff_sub`), elementwise Cauchy multiplication
   (`coeff_tensorMul_eq_sum_range`), unit division (`tensorDivOfUnit`,
   `coeff_tensorDivOfUnit_succ`, `scalarDivOfUnit`), infinitesimal shifts (`mulEpsPow`,
   `divEpsPowTrunc`) with exact truncation-loss criteria, and the cancellation example
   $g(x) = (3x^2 / 2x^4) / x^{-4}$ (`rationalCancelExample`).
3. **Truncated multiplication vs. untruncated trailing entry** (`pde_diff.tex` lines 94–95):
   Formalizes the Cauchy convolution formula (`repairedProductFormula`,
   `repairedProductFormula_last`) for the truncated $n$-th component vs. the untruncated
   degree-$2n$ final entry $A_n \times B_n$ (`printedMulLastCoeff`) displayed before truncation on
   line 94, giving a separation witness for every `n ≥ 1`
   (`uncorrectedProductFormula_counterexample`) and coincidence at `n = 0`.

## Main declarations

- `Papers.arxiv_2210_00518.grossMonomial`, `Papers.arxiv_2210_00518.grossRadix`,
  `Papers.arxiv_2210_00518.multiAxisMonomial`,
  `Papers.arxiv_2210_00518.multiAxisTotalOrder`,
  `Papers.arxiv_2210_00518.coeff_multiAxisMonomial`,
  `Papers.arxiv_2210_00518.multiAxisMonomial_mul`,
  `Papers.arxiv_2210_00518.multiAxisTotalOrder_add`,
  `Papers.arxiv_2210_00518.multiAxisTotalOrder_finOne`,
  `Papers.arxiv_2210_00518.leviCivitaMonomial`, `Papers.arxiv_2210_00518.leviCivitaEps`,
  `Papers.arxiv_2210_00518.grossToLeviCivita`,
  `Papers.arxiv_2210_00518.grossToLeviCivita_injective`,
  `Papers.arxiv_2210_00518.grossToLeviCivita_grossRadix`,
  `Papers.arxiv_2210_00518.strictMono_neg_of_strictAnti`,
  `Papers.arxiv_2210_00518.leviCivitaMonomial_eval_strictMono`,
  `Papers.arxiv_2210_00518.grossToLeviCivita_canonical_grossnumber`
- `Papers.arxiv_2210_00518.rationalCancelExample`,
  `Papers.arxiv_2210_00518.rationalCancelExample_intermediate`,
  `Papers.arxiv_2210_00518.rationalCancelExample_eq`
- `Papers.arxiv_2210_00518.ScalarSeries`, `Papers.arxiv_2210_00518.TensorSeries`,
  `Papers.arxiv_2210_00518.tensorSeriesEquiv`,
  `Papers.arxiv_2210_00518.tensorLeviCivitaMonomial`,
  `Papers.arxiv_2210_00518.tensorLeviCivitaEvalAt`,
  `Papers.arxiv_2210_00518.tensorLeviCivita_coord_decomp`,
  `Papers.arxiv_2210_00518.tensorLeviCivita_eval_strictMono`,
  `Papers.arxiv_2210_00518.scalarCoeffVecEquiv`,
  `Papers.arxiv_2210_00518.tensorCoeffVecEquiv`,
  `Papers.arxiv_2210_00518.tensorSeries_eq_sum_coeff_mul_eps_pow`
- `Papers.arxiv_2210_00518.ofFiniteTensor`, `Papers.arxiv_2210_00518.coeff_add`,
  `Papers.arxiv_2210_00518.coeff_sub`,
  `Papers.arxiv_2210_00518.coeff_tensorMul_eq_sum_range`,
  `Papers.arxiv_2210_00518.tensorDivOfUnit`,
  `Papers.arxiv_2210_00518.coeff_tensorDivOfUnit_succ`,
  `Papers.arxiv_2210_00518.scalarDivOfUnit`, `Papers.arxiv_2210_00518.mulEpsPow`,
  `Papers.arxiv_2210_00518.divEpsPowTrunc`,
  `Papers.arxiv_2210_00518.divEpsPowTrunc_mulEpsPow_eq_self_iff`,
  `Papers.arxiv_2210_00518.mulEpsPow_divEpsPowTrunc_eq_self_iff`,
  `Papers.arxiv_2210_00518.shift_truncation_loss_witness`
- `Papers.arxiv_2210_00518.printedMulLastCoeff`,
  `Papers.arxiv_2210_00518.repairedProductFormula`,
  `Papers.arxiv_2210_00518.repairedProductFormula_last`,
  `Papers.arxiv_2210_00518.uncorrectedProductFormula_counterexample`,
  `Papers.arxiv_2210_00518.uncorrectedProductFormula_tensor_counterexample`,
  `Papers.arxiv_2210_00518.printedMulLastCoeff_eq_of_zero`

## Source correspondence

- `pde_diff.tex` (`arXiv:2210.00518v2`, Sections 1–2,
  lines 51–100):
  - Eq. (2) (lines 52–56), Eq. (4) (lines 71–75), line 75:
    `grossMonomial`, `grossRadix`, `leviCivitaMonomial`, `grossToLeviCivita`,
    `strictMono_neg_of_strictAnti`, `leviCivitaMonomial_eval_strictMono`.
  - Eq. (3) (lines 67–70):
    `multiAxisMonomial`, `multiAxisTotalOrder`, `coeff_multiAxisMonomial`,
    `multiAxisMonomial_mul`, `multiAxisTotalOrder_add`, `multiAxisTotalOrder_finOne`.
  - Eq. (5) (lines 77–82):
    `TensorSeries`, `tensorSeriesEquiv`, `tensorLeviCivitaMonomial`,
    `tensorLeviCivita_coord_decomp`, `tensorLeviCivita_eval_strictMono`.
  - Eq. (6) (lines 84–99):
    `ScalarSeries`, `ofFiniteTensor`, `coeff_add`, `coeff_sub`, `coeff_tensorMul_eq_sum_range`,
    `tensorDivOfUnit`, `coeff_tensorDivOfUnit_succ`, `mulEpsPow`, `divEpsPowTrunc`,
    `rationalCancelExample`.

## Formalization notes

- **Lines 94–95 (truncated product vs. untruncated display)**: In `pde_diff.tex`
  (`arXiv:2210.00518v2`, Section 2, lines 94–95), line 94 displays the untruncated
  $(2n+1)$-entry product vector ending at the $\varepsilon^{2n}$ term $A_n \times B_n$
  (`printedMulLastCoeff`), and line 95 specifies truncating after the $n$-th element (retaining
  degrees $0, \dots, n$). In the truncated algebra `TruncatedPolynomial R n`, the $n$-th
  component is therefore the Cauchy convolution $\sum_{j=0}^n A_j \times B_{n-j}$
  (`repairedProductFormula`), whereas taking the untruncated trailing entry $A_n \times B_n$ as
  the truncated $n$-th component fails for every `n ≥ 1` (`uncorrectedProductFormula_counterexample`
  on `A = 1`, `B = ε^n`, giving `1 ≠ 0`) and agrees only at `n = 0`.
-/

public section

namespace Papers.arxiv_2210_00518

open PaperLib

section GrossAndLeviCivita

/-- A grossmonomial $c \cdot \omega^p$ in `AddMonoidAlgebra ℝ ℝ`. -/
@[expose] noncomputable def grossMonomial (c p : ℝ) : AddMonoidAlgebra ℝ ℝ :=
  AddMonoidAlgebra.single p c

/-- Definitional characterization of `Papers.arxiv_2210_00518.grossMonomial`. -/
theorem grossMonomial_def (c p : ℝ) : grossMonomial c p = AddMonoidAlgebra.single p c := rfl

@[simp, grind =]
theorem coeff_grossMonomial (c p q : ℝ) :
    (grossMonomial c p).coeff q = if p = q then c else 0 := by
  classical
  rw [grossMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp, grind =]
theorem grossMonomial_zero_coeff (p : ℝ) : grossMonomial 0 p = 0 := by
  rw [grossMonomial_def, AddMonoidAlgebra.single_zero]

@[simp]
theorem grossMonomial_mul_grossMonomial (c₁ p₁ c₂ p₂ : ℝ) :
    grossMonomial c₁ p₁ * grossMonomial c₂ p₂ = grossMonomial (c₁ * c₂) (p₁ + p₂) := by
  rw [grossMonomial_def, grossMonomial_def, grossMonomial_def, AddMonoidAlgebra.single_mul_single]

@[simp]
theorem grossMonomial_pow (c p : ℝ) (k : ℕ) :
    grossMonomial c p ^ k = grossMonomial (c ^ k) (k • p) := by
  rw [grossMonomial_def, grossMonomial_def, AddMonoidAlgebra.single_pow]

/-- The Infinity Computer infinite radix $\omega = \omega^1$ in `AddMonoidAlgebra ℝ ℝ`. -/
@[expose] noncomputable def grossRadix : AddMonoidAlgebra ℝ ℝ := grossMonomial 1 1

/-- Definitional characterization of `Papers.arxiv_2210_00518.grossRadix`. -/
theorem grossRadix_def : grossRadix = grossMonomial 1 1 := rfl

/-- Multiplying `grossRadix` ($\omega$) by `grossMonomial 1 (-1)` ($\omega^{-1}$) yields `1`. -/
theorem grossRadix_mul_inv : grossRadix * grossMonomial 1 (-1) = 1 := by
  rw [grossRadix_def, grossMonomial_mul_grossMonomial, one_mul, add_neg_cancel,
    grossMonomial_def, ← AddMonoidAlgebra.one_def]

/-- A $k$-axis infinitesimal / hyper-dual monomial
$c \cdot H_q = c \cdot \varepsilon_1^{q_1} \cdots \varepsilon_k^{q_k}$ in
`AddMonoidAlgebra ℝ (Fin k → ℝ)`. -/
@[expose] noncomputable def multiAxisMonomial {k : ℕ} (c : ℝ) (q : Fin k → ℝ) :
    AddMonoidAlgebra ℝ (Fin k → ℝ) :=
  AddMonoidAlgebra.single q c

/-- Definitional characterization of `Papers.arxiv_2210_00518.multiAxisMonomial`. -/
theorem multiAxisMonomial_def {k : ℕ} (c : ℝ) (q : Fin k → ℝ) :
    multiAxisMonomial c q = AddMonoidAlgebra.single q c := rfl

@[simp, grind =]
theorem coeff_multiAxisMonomial {k : ℕ} (c : ℝ) (q r : Fin k → ℝ) :
    (multiAxisMonomial c q).coeff r = if q = r then c else 0 := by
  classical
  rw [multiAxisMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp]
theorem multiAxisMonomial_mul {k : ℕ} (c₁ : ℝ) (q₁ : Fin k → ℝ) (c₂ : ℝ) (q₂ : Fin k → ℝ) :
    multiAxisMonomial c₁ q₁ * multiAxisMonomial c₂ q₂ =
      multiAxisMonomial (c₁ * c₂) (q₁ + q₂) := by
  rw [multiAxisMonomial_def, multiAxisMonomial_def, multiAxisMonomial_def,
    AddMonoidAlgebra.single_mul_single]

/-- Total infinitesimal order $p = q_1 + \dots + q_k$ of a $k$-axis exponent tuple
`q : Fin k → ℝ`. -/
@[expose] noncomputable def multiAxisTotalOrder {k : ℕ} (q : Fin k → ℝ) : ℝ := ∑ i, q i

/-- Definitional characterization of `Papers.arxiv_2210_00518.multiAxisTotalOrder`. -/
theorem multiAxisTotalOrder_def {k : ℕ} (q : Fin k → ℝ) :
    multiAxisTotalOrder q = ∑ i, q i := rfl

/-- Additivity of `multiAxisTotalOrder` under exponent addition (`q₁ + q₂`). -/
theorem multiAxisTotalOrder_add {k : ℕ} (q₁ q₂ : Fin k → ℝ) :
    multiAxisTotalOrder (q₁ + q₂) = multiAxisTotalOrder q₁ + multiAxisTotalOrder q₂ := by
  simp only [multiAxisTotalOrder_def, Pi.add_apply, Finset.sum_add_distrib]

/-- For a single axis (`k = 1`), `multiAxisTotalOrder (fun _ : Fin 1 ↦ p)` equals `p`. -/
theorem multiAxisTotalOrder_finOne (p : ℝ) :
    multiAxisTotalOrder (fun _ : Fin 1 ↦ p) = p := by
  simp [multiAxisTotalOrder_def]

/-- A Levi-Civita monomial $c \cdot \varepsilon^p$ in `HahnSeries ℝ ℝ`. -/
@[expose] noncomputable def leviCivitaMonomial (c p : ℝ) : HahnSeries ℝ ℝ := HahnSeries.single p c

/-- Definitional characterization of `Papers.arxiv_2210_00518.leviCivitaMonomial`. -/
theorem leviCivitaMonomial_def (c p : ℝ) : leviCivitaMonomial c p = HahnSeries.single p c := rfl

@[simp, grind =]
theorem coeff_leviCivitaMonomial (c p q : ℝ) :
    (leviCivitaMonomial c p).coeff q = if q = p then c else 0 := by
  rw [leviCivitaMonomial_def, HahnSeries.coeff_single]

@[simp, grind =]
theorem leviCivitaMonomial_zero_coeff (p : ℝ) : leviCivitaMonomial 0 p = 0 := by
  rw [leviCivitaMonomial_def, HahnSeries.single_eq_zero]

@[simp]
theorem leviCivitaMonomial_mul_leviCivitaMonomial (c₁ p₁ c₂ p₂ : ℝ) :
    leviCivitaMonomial c₁ p₁ * leviCivitaMonomial c₂ p₂ =
      leviCivitaMonomial (c₁ * c₂) (p₁ + p₂) := by
  rw [leviCivitaMonomial_def, leviCivitaMonomial_def, leviCivitaMonomial_def,
    HahnSeries.single_mul_single]

@[simp]
theorem leviCivitaMonomial_div_leviCivitaMonomial (c₁ p₁ c₂ p₂ : ℝ) :
    leviCivitaMonomial c₁ p₁ / leviCivitaMonomial c₂ p₂ =
      leviCivitaMonomial (c₁ / c₂) (p₁ - p₂) := by
  rw [leviCivitaMonomial_def, leviCivitaMonomial_def, leviCivitaMonomial_def,
    HahnSeries.single_div_single]

@[simp]
theorem leviCivitaMonomial_inv (c p : ℝ) :
    (leviCivitaMonomial c p)⁻¹ = leviCivitaMonomial c⁻¹ (-p) := by
  rw [leviCivitaMonomial_def, leviCivitaMonomial_def, HahnSeries.inv_single]

@[simp]
theorem leviCivitaMonomial_pow (c p : ℝ) (k : ℕ) :
    leviCivitaMonomial c p ^ k = leviCivitaMonomial (c ^ k) (k • p) := by
  rw [leviCivitaMonomial_def, leviCivitaMonomial_def, HahnSeries.single_pow]

@[simp]
theorem support_leviCivitaMonomial {c : ℝ} (hc : c ≠ 0) (p : ℝ) :
    (leviCivitaMonomial c p).support = {p} := by
  rw [leviCivitaMonomial_def, HahnSeries.support_single_of_ne hc]

@[simp]
theorem orderTop_leviCivitaMonomial {c : ℝ} (hc : c ≠ 0) (p : ℝ) :
    (leviCivitaMonomial c p).orderTop = (p : WithTop ℝ) := by
  rw [leviCivitaMonomial_def, HahnSeries.orderTop_single hc]

/-- The canonical infinitesimal unit $\varepsilon = \varepsilon^1$ in `HahnSeries ℝ ℝ`. -/
@[expose] noncomputable def leviCivitaEps : HahnSeries ℝ ℝ := leviCivitaMonomial 1 1

/-- Definitional characterization of `Papers.arxiv_2210_00518.leviCivitaEps`. -/
theorem leviCivitaEps_def : leviCivitaEps = leviCivitaMonomial 1 1 := rfl

/-- `leviCivitaEps` is nonzero in `HahnSeries ℝ ℝ`. -/
theorem leviCivitaEps_ne_zero : leviCivitaEps ≠ 0 := by
  rw [leviCivitaEps_def, leviCivitaMonomial_def]
  exact HahnSeries.single_ne_zero one_ne_zero

@[simp]
theorem orderTop_leviCivitaEps : leviCivitaEps.orderTop = (1 : WithTop ℝ) := by
  rw [leviCivitaEps_def, orderTop_leviCivitaMonomial one_ne_zero]; rfl

@[simp]
theorem leviCivitaEps_zpow (z : ℤ) : leviCivitaEps ^ z = leviCivitaMonomial 1 (z : ℝ) := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, leviCivitaEps_def, leviCivitaMonomial_pow, one_pow,
      nsmul_eq_mul, mul_one, Int.cast_natCast]
  | negSucc n =>
    rw [zpow_negSucc, leviCivitaEps_def, leviCivitaMonomial_pow, one_pow, nsmul_eq_mul, mul_one,
      leviCivitaMonomial_inv, inv_one, Int.cast_negSucc, Nat.cast_add, Nat.cast_one, neg_add]

/-- The canonical `ℝ`-algebra embedding of finite-support grossnumbers into the Levi-Civita
field `HahnSeries ℝ ℝ`, fixing $\varepsilon = \omega^{-1}$ ($\omega^p \mapsto \varepsilon^{-p}$).
-/
@[expose] noncomputable def grossToLeviCivita : AddMonoidAlgebra ℝ ℝ →ₐ[ℝ] HahnSeries ℝ ℝ :=
  (TruncatedPolynomial.addMonoidAlgebraToHahnSeries ℝ ℝ).comp
    (TruncatedPolynomial.negExponentAlgEquiv ℝ ℝ).toAlgHom

/-- Definitional characterization of `Papers.arxiv_2210_00518.grossToLeviCivita`. -/
theorem grossToLeviCivita_def :
    grossToLeviCivita =
      (TruncatedPolynomial.addMonoidAlgebraToHahnSeries ℝ ℝ).comp
        (TruncatedPolynomial.negExponentAlgEquiv ℝ ℝ).toAlgHom := rfl

@[simp, grind =]
theorem coeff_grossToLeviCivita (x : AddMonoidAlgebra ℝ ℝ) (r : ℝ) :
    (grossToLeviCivita x).coeff r = x.coeff (-r) := by
  rw [grossToLeviCivita_def, AlgHom.comp_apply]
  change (TruncatedPolynomial.addMonoidAlgebraToHahnSeries ℝ ℝ
    (TruncatedPolynomial.negExponentAlgEquiv ℝ ℝ x)).coeff r = x.coeff (-r)
  rw [TruncatedPolynomial.coeff_addMonoidAlgebraToHahnSeries,
    TruncatedPolynomial.coeff_negExponentAlgEquiv]

@[simp, grind =]
theorem grossToLeviCivita_single (p c : ℝ) :
    grossToLeviCivita (AddMonoidAlgebra.single p c) = leviCivitaMonomial c (-p) := by
  rw [grossToLeviCivita_def, AlgHom.comp_apply]
  change TruncatedPolynomial.addMonoidAlgebraToHahnSeries ℝ ℝ
    (TruncatedPolynomial.negExponentAlgEquiv ℝ ℝ (AddMonoidAlgebra.single p c)) =
      leviCivitaMonomial c (-p)
  rw [TruncatedPolynomial.negExponentAlgEquiv_single,
    TruncatedPolynomial.addMonoidAlgebraToHahnSeries_single, leviCivitaMonomial_def]

@[simp, grind =]
theorem grossToLeviCivita_grossMonomial (c p : ℝ) :
    grossToLeviCivita (grossMonomial c p) = leviCivitaMonomial c (-p) := by
  rw [grossMonomial_def, grossToLeviCivita_single]

/-- The embedding `grossToLeviCivita : AddMonoidAlgebra ℝ ℝ →ₐ[ℝ] HahnSeries ℝ ℝ` is
injective. -/
theorem grossToLeviCivita_injective : Function.Injective grossToLeviCivita := by
  rw [grossToLeviCivita_def]
  exact (TruncatedPolynomial.addMonoidAlgebraToHahnSeries_injective ℝ ℝ).comp
    (TruncatedPolynomial.negExponentAlgEquiv ℝ ℝ).injective

/-- `grossToLeviCivita` maps $\omega$ (`grossRadix`) to $\varepsilon^{-1}$ (`leviCivitaEps⁻¹`)
and $\omega^{-1}$ (`grossMonomial 1 (-1)`) to $\varepsilon$ (`leviCivitaEps`). -/
theorem grossToLeviCivita_grossRadix :
    grossToLeviCivita grossRadix = leviCivitaEps⁻¹ ∧
      grossToLeviCivita (grossMonomial 1 (-1)) = leviCivitaEps := by
  refine ⟨?_, ?_⟩
  · rw [grossRadix_def, grossToLeviCivita_grossMonomial, leviCivitaEps_def,
      leviCivitaMonomial_inv, inv_one]
  · rw [grossToLeviCivita_grossMonomial, neg_neg, leviCivitaEps_def]

/-- Order reversal: strictly decreasing exponents `p` negate to strictly increasing exponents
`-p`. -/
theorem strictMono_neg_of_strictAnti {α β : Type*} [Preorder α] [AddGroup β] [PartialOrder β]
    [AddLeftStrictMono β] [AddRightStrictMono β] {p : α → β} (hp : StrictAnti p) :
    StrictMono (fun i ↦ -p i) := hp.neg

private theorem hahnSeries_sum_single_eval {R : Type*} [AddCommMonoid R] {n : ℕ}
    {p : Fin (n + 1) → ℝ} {c : Fin (n + 1) → R} (hp : StrictMono p) (hc : ∀ i, c i ≠ 0) :
    (∑ i : Fin (n + 1), HahnSeries.single (p i) (c i)).support = Set.range p ∧
      (∑ i : Fin (n + 1), HahnSeries.single (p i) (c i)).orderTop = (p 0 : WithTop ℝ) ∧
      (∑ i : Fin (n + 1), HahnSeries.single (p i) (c i)).leadingCoeff = c 0 ∧
      (∀ j, (∑ i : Fin (n + 1), HahnSeries.single (p i) (c i)).coeff (p j) = c j) := by
  set x : HahnSeries ℝ R := ∑ i : Fin (n + 1), HahnSeries.single (p i) (c i)
  have hcoeff : ∀ j, x.coeff (p j) = c j := fun j ↦ by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single j]
    · exact HahnSeries.coeff_single_same _ _
    · intro i _ hij
      exact HahnSeries.coeff_single_of_ne (fun h ↦ hij (hp.injective h.symm))
    · exact fun hmem ↦ absurd (Finset.mem_univ j) hmem
  have hsupp : x.support = Set.range p := by
    ext r
    rw [HahnSeries.mem_support]
    refine ⟨fun hr ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ (hcoeff j).symm ▸ hc j⟩
    by_contra hnot
    apply hr
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i _ ↦ HahnSeries.coeff_single_of_ne (fun h ↦ hnot ⟨i, h.symm⟩)
  have hord : x.orderTop = (p 0 : WithTop ℝ) := by
    refine HahnSeries.orderTop_eq_of_le (by rw [hsupp]; exact ⟨0, rfl⟩) fun g hg ↦ ?_
    obtain ⟨j, rfl⟩ := hsupp ▸ hg
    exact hp.monotone (Fin.zero_le j)
  have hne : x ≠ 0 := (HahnSeries.support_nonempty_iff).mp ⟨p 0, hsupp.symm ▸ ⟨0, rfl⟩⟩
  have hlead : x.leadingCoeff = c 0 := by
    rw [HahnSeries.leadingCoeff_eq]
    have hord' : x.order = p 0 := by
      rw [← WithTop.coe_inj, HahnSeries.order_eq_orderTop_of_ne_zero hne, hord]
    rw [hord', hcoeff 0]
  exact ⟨hsupp, hord, hlead, hcoeff⟩

/-- Canonical Levi-Civita representation: a finite sum
`∑ i : Fin (n + 1), leviCivitaMonomial (c i) (p i)` with `StrictMono p` and `∀ i, c i ≠ 0` has
support `Set.range p`, leading valuation `p 0`, leading coefficient `c 0`, and evaluates to
`c j` at `p j`. -/
theorem leviCivitaMonomial_eval_strictMono {n : ℕ} {p c : Fin (n + 1) → ℝ}
    (hp : StrictMono p) (hc : ∀ i, c i ≠ 0) :
    (∑ i : Fin (n + 1), leviCivitaMonomial (c i) (p i)).support = Set.range p ∧
      (∑ i : Fin (n + 1), leviCivitaMonomial (c i) (p i)).orderTop = (p 0 : WithTop ℝ) ∧
      (∑ i : Fin (n + 1), leviCivitaMonomial (c i) (p i)).leadingCoeff = c 0 ∧
      (∀ j, (∑ i : Fin (n + 1), leviCivitaMonomial (c i) (p i)).coeff (p j) = c j) := by
  simpa only [leviCivitaMonomial_def] using hahnSeries_sum_single_eval hp hc

/-- Canonical Infinity Computer grossnumbers $\sum_{i=0}^n c_i \omega^{p_i}$ with strictly
decreasing grosspowers `p` and nonzero grossdigits `c` embed injectively under `grossToLeviCivita`
as canonical Levi-Civita series with strictly increasing exponents `-p`, support
`Set.range (fun i ↦ -p i)`, leading valuation `-p 0`, and leading coefficient `c 0`. -/
theorem grossToLeviCivita_canonical_grossnumber {n : ℕ} {p c : Fin (n + 1) → ℝ}
    (hp : StrictAnti p) (hc : ∀ i, c i ≠ 0) :
    grossToLeviCivita (∑ i : Fin (n + 1), grossMonomial (c i) (p i)) =
        ∑ i : Fin (n + 1), leviCivitaMonomial (c i) (-p i) ∧
      StrictMono (fun i ↦ -p i) ∧
      (grossToLeviCivita (∑ i : Fin (n + 1), grossMonomial (c i) (p i))).support =
        Set.range (fun i ↦ -p i) ∧
      (grossToLeviCivita (∑ i : Fin (n + 1), grossMonomial (c i) (p i))).orderTop =
        ((-p 0 : ℝ) : WithTop ℝ) ∧
      (grossToLeviCivita (∑ i : Fin (n + 1), grossMonomial (c i) (p i))).leadingCoeff = c 0 := by
  have himg : grossToLeviCivita (∑ i : Fin (n + 1), grossMonomial (c i) (p i)) =
      ∑ i : Fin (n + 1), leviCivitaMonomial (c i) (-p i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ grossToLeviCivita_grossMonomial (c i) (p i)
  have hmono : StrictMono (fun i ↦ -p i) := strictMono_neg_of_strictAnti hp
  obtain ⟨hsupp, hord, hlead, _⟩ := leviCivitaMonomial_eval_strictMono hmono hc
  refine ⟨himg, hmono, by rw [himg, hsupp], by rw [himg, hord], by rw [himg, hlead]⟩

/-- Cancellation test function $g(x) = (3x^2 / 2x^4) / x^{-4}$ in `HahnSeries ℝ ℝ`. -/
@[expose] noncomputable def rationalCancelExample (x : HahnSeries ℝ ℝ) : HahnSeries ℝ ℝ :=
  ((3 : HahnSeries ℝ ℝ) * x ^ 2 / ((2 : HahnSeries ℝ ℝ) * x ^ 4)) / x ^ (-4 : ℤ)

/-- Definitional characterization of `Papers.arxiv_2210_00518.rationalCancelExample`. -/
theorem rationalCancelExample_def (x : HahnSeries ℝ ℝ) :
    rationalCancelExample x =
      ((3 : HahnSeries ℝ ℝ) * x ^ 2 / ((2 : HahnSeries ℝ ℝ) * x ^ 4)) / x ^ (-4 : ℤ) := rfl

private lemma ofNat_mul_eps_pow (k m : ℕ) [k.AtLeastTwo] :
    (OfNat.ofNat k : HahnSeries ℝ ℝ) * leviCivitaEps ^ m =
      leviCivitaMonomial (OfNat.ofNat k) m := by
  rw [← HahnSeries.single_zero_ofNat k, ← leviCivitaMonomial_def, leviCivitaEps_def,
    leviCivitaMonomial_pow, leviCivitaMonomial_mul_leviCivitaMonomial, one_pow, nsmul_eq_mul,
    mul_one, zero_add, mul_one]

/-- Evaluating the intermediate subexpression $3\varepsilon^2 / (2\varepsilon^4)$ produces the
infinite Levi-Civita value $\frac{3}{2}\varepsilon^{-2}$ of valuation `-2`. -/
theorem rationalCancelExample_intermediate :
    (3 : HahnSeries ℝ ℝ) * leviCivitaEps ^ 2 / ((2 : HahnSeries ℝ ℝ) * leviCivitaEps ^ 4) =
        leviCivitaMonomial (3 / 2) (-2) ∧
      ((3 : HahnSeries ℝ ℝ) * leviCivitaEps ^ 2 /
          ((2 : HahnSeries ℝ ℝ) * leviCivitaEps ^ 4)).orderTop =
        ((-2 : ℝ) : WithTop ℝ) := by
  have hdiv : (3 : HahnSeries ℝ ℝ) * leviCivitaEps ^ 2 /
      ((2 : HahnSeries ℝ ℝ) * leviCivitaEps ^ 4) = leviCivitaMonomial (3 / 2) (-2) := by
    rw [ofNat_mul_eps_pow 3 2, ofNat_mul_eps_pow 2 4, leviCivitaMonomial_div_leviCivitaMonomial]
    norm_num
  exact ⟨hdiv, by rw [hdiv, orderTop_leviCivitaMonomial (by norm_num)]⟩

/-- Exact cancellation of intermediate infinite powers in `HahnSeries ℝ ℝ`:
`rationalCancelExample leviCivitaEps = (3 / 2) * leviCivitaEps ^ 2 = leviCivitaMonomial (3 / 2) 2`.
-/
theorem rationalCancelExample_eq :
    rationalCancelExample leviCivitaEps = (3 / 2 : HahnSeries ℝ ℝ) * leviCivitaEps ^ 2 ∧
      rationalCancelExample leviCivitaEps = leviCivitaMonomial (3 / 2) 2 := by
  have hz : leviCivitaEps ^ (-4 : ℤ) = leviCivitaMonomial 1 (-4) := by
    rw [leviCivitaEps_zpow]; norm_num
  have hres : rationalCancelExample leviCivitaEps = leviCivitaMonomial (3 / 2) 2 := by
    rw [rationalCancelExample_def, rationalCancelExample_intermediate.1, hz,
      leviCivitaMonomial_div_leviCivitaMonomial]
    norm_num
  have h32 : (3 / 2 : HahnSeries ℝ ℝ) = leviCivitaMonomial (3 / 2) 0 := by
    rw [← HahnSeries.single_zero_ofNat 3, ← HahnSeries.single_zero_ofNat 2,
      ← leviCivitaMonomial_def, ← leviCivitaMonomial_def,
      leviCivitaMonomial_div_leviCivitaMonomial, sub_self]
  have hrhs : (3 / 2 : HahnSeries ℝ ℝ) * leviCivitaEps ^ 2 = leviCivitaMonomial (3 / 2) 2 := by
    rw [h32, leviCivitaEps_def, leviCivitaMonomial_pow, leviCivitaMonomial_mul_leviCivitaMonomial,
      one_pow, nsmul_eq_mul, mul_one, Nat.cast_ofNat, zero_add, mul_one]
  exact ⟨hres.trans hrhs.symm, hres⟩

end GrossAndLeviCivita

section TensorAndSimplifiedAlgebra

/-- Scalar truncated power series $C_0 \varepsilon^0 + C_1 \varepsilon^1 + \dots + C_n
\varepsilon^n$ in $\mathbb{R}[\varepsilon]/(\varepsilon^{n+1})$. -/
abbrev ScalarSeries (n : ℕ) := TruncatedPolynomial ℝ n

/-- Tensor-valued truncated power series $C_0 \varepsilon^0 + C_1 \varepsilon^1 + \dots + C_n
\varepsilon^n$ with tensor coefficients in `ι → ℝ`. -/
abbrev TensorSeries (ι : Type*) (n : ℕ) := TruncatedPolynomial (ι → ℝ) n

/-- Canonical `ℝ`-algebra isomorphism between tensors of scalar series `ι → ScalarSeries n`
and truncated power series of tensors `TensorSeries ι n`. -/
@[expose] noncomputable def tensorSeriesEquiv (ι : Type*) (n : ℕ) :
    (ι → ScalarSeries n) ≃ₐ[ℝ] TensorSeries ι n :=
  TruncatedPolynomial.piAlgEquiv (R := ℝ) (n := n) ι

/-- Definitional characterization of `Papers.arxiv_2210_00518.tensorSeriesEquiv`. -/
theorem tensorSeriesEquiv_def (ι : Type*) (n : ℕ) :
    tensorSeriesEquiv ι n = TruncatedPolynomial.piAlgEquiv (R := ℝ) (n := n) ι := rfl

@[simp, grind =]
theorem coeff_tensorSeriesEquiv {ι : Type*} {n : ℕ} (f : ι → ScalarSeries n) (k : ℕ) (x : ι) :
    TruncatedPolynomial.coeff k (tensorSeriesEquiv ι n f) x = TruncatedPolynomial.coeff k (f x) :=
  by rw [tensorSeriesEquiv_def, TruncatedPolynomial.coeff_piAlgEquiv]

@[simp, grind =]
theorem coeff_tensorSeriesEquiv_symm {ι : Type*} {n : ℕ} (A : TensorSeries ι n) (x : ι) (k : ℕ) :
    TruncatedPolynomial.coeff k ((tensorSeriesEquiv ι n).symm A x) =
      TruncatedPolynomial.coeff k A x := by
  rw [tensorSeriesEquiv_def, TruncatedPolynomial.coeff_piAlgEquiv_symm]

@[simp]
theorem tensorSeriesEquiv_eps_const (ι : Type*) (n : ℕ) :
    tensorSeriesEquiv ι n (fun _ ↦ TruncatedPolynomial.eps ℝ n) =
      TruncatedPolynomial.eps (ι → ℝ) n := by
  rw [tensorSeriesEquiv_def, TruncatedPolynomial.piAlgEquiv_eps_const]

@[simp]
theorem tensorSeriesEquiv_symm_eps (ι : Type*) (n : ℕ) :
    (tensorSeriesEquiv ι n).symm (TruncatedPolynomial.eps (ι → ℝ) n) =
      fun _ ↦ TruncatedPolynomial.eps ℝ n := by
  rw [tensorSeriesEquiv_def, TruncatedPolynomial.piAlgEquiv_symm_eps]

/-- A tensor-valued Levi-Civita monomial $G \cdot \varepsilon^p$ in `HahnSeries ℝ (ι → ℝ)`. -/
@[expose] noncomputable def tensorLeviCivitaMonomial {ι : Type*} (G : ι → ℝ) (p : ℝ) :
    HahnSeries ℝ (ι → ℝ) := HahnSeries.single p G

/-- Definitional characterization of `Papers.arxiv_2210_00518.tensorLeviCivitaMonomial`. -/
theorem tensorLeviCivitaMonomial_def {ι : Type*} (G : ι → ℝ) (p : ℝ) :
    tensorLeviCivitaMonomial G p = HahnSeries.single p G := rfl

/-- Evaluating a tensor Levi-Civita series `HahnSeries ℝ (ι → ℝ)` at coordinate `x : ι` as an
`ℝ`-algebra homomorphism into `HahnSeries ℝ ℝ`. -/
@[expose] noncomputable def tensorLeviCivitaEvalAt {ι : Type*} (x : ι) :
    HahnSeries ℝ (ι → ℝ) →ₐ[ℝ] HahnSeries ℝ ℝ where
  toFun S := S.map (Pi.evalRingHom (fun _ : ι ↦ ℝ) x)
  map_one' := HahnSeries.map_one (Pi.evalRingHom (fun _ : ι ↦ ℝ) x).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (Pi.evalRingHom (fun _ : ι ↦ ℝ) x).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (Pi.evalRingHom (fun _ : ι ↦ ℝ) x).toZeroHom
  map_add' _ _ := HahnSeries.map_add (Pi.evalRingHom (fun _ : ι ↦ ℝ) x).toAddMonoidHom
  commutes' r := by ext p; by_cases hp : p = 0 <;> simp [hp, HahnSeries.algebraMap_apply]

/-- Definitional characterization of `Papers.arxiv_2210_00518.tensorLeviCivitaEvalAt`. -/
theorem tensorLeviCivitaEvalAt_def {ι : Type*} (x : ι) (S : HahnSeries ℝ (ι → ℝ)) :
    tensorLeviCivitaEvalAt x S = S.map (Pi.evalRingHom (fun _ : ι ↦ ℝ) x) := rfl

@[simp, grind =]
theorem coeff_tensorLeviCivitaEvalAt {ι : Type*} (x : ι) (S : HahnSeries ℝ (ι → ℝ)) (p : ℝ) :
    (tensorLeviCivitaEvalAt x S).coeff p = S.coeff p x := rfl

@[simp, grind =]
theorem tensorLeviCivitaEvalAt_monomial {ι : Type*} (x : ι) (G : ι → ℝ) (p : ℝ) :
    tensorLeviCivitaEvalAt x (tensorLeviCivitaMonomial G p) = leviCivitaMonomial (G x) p := by
  ext q; by_cases hq : q = p <;> simp [hq, tensorLeviCivitaMonomial_def, leviCivitaMonomial_def]

/-- Coordinate-wise tensor-of-Levi-Civita decomposition (Eq. (5), lines 80–82): at every
exponent `p : ℝ`, the tensor coefficient `S.coeff p : ι → ℝ` decomposes as the sum of coordinate
basis tensors `Pi.single x ((tensorLeviCivitaEvalAt x S).coeff p)` of the scalar Levi-Civita
series `tensorLeviCivitaEvalAt x S`. -/
theorem tensorLeviCivita_coord_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : HahnSeries ℝ (ι → ℝ)) (p : ℝ) :
    S.coeff p = ∑ x : ι, Pi.single x ((tensorLeviCivitaEvalAt x S).coeff p) := by
  ext y
  rw [Finset.sum_apply, Finset.sum_eq_single y]
  · rw [Pi.single_eq_same, coeff_tensorLeviCivitaEvalAt]
  · intro x _ hxy
    exact Pi.single_eq_of_ne hxy.symm _
  · exact fun hy ↦ absurd (Finset.mem_univ y) hy

/-- Canonical tensor Levi-Civita representation: for `StrictMono p` and nonzero tensors
`∀ i, G i ≠ 0`, `∑ i, tensorLeviCivitaMonomial (G i) (p i)` has support `Set.range p`, leading
valuation `p 0`, leading tensor `G 0`, and coordinate evaluation
`∑ i, leviCivitaMonomial (G i x) (p i)` at every `x : ι`. -/
theorem tensorLeviCivita_eval_strictMono {ι : Type*} {n : ℕ} {p : Fin (n + 1) → ℝ}
    {G : Fin (n + 1) → ι → ℝ} (hp : StrictMono p) (hG : ∀ i, G i ≠ 0) :
    (∑ i : Fin (n + 1), tensorLeviCivitaMonomial (G i) (p i)).support = Set.range p ∧
      (∑ i : Fin (n + 1), tensorLeviCivitaMonomial (G i) (p i)).orderTop = (p 0 : WithTop ℝ) ∧
      (∑ i : Fin (n + 1), tensorLeviCivitaMonomial (G i) (p i)).leadingCoeff = G 0 ∧
      (∀ x : ι, tensorLeviCivitaEvalAt x
          (∑ i : Fin (n + 1), tensorLeviCivitaMonomial (G i) (p i)) =
        ∑ i : Fin (n + 1), leviCivitaMonomial (G i x) (p i)) := by
  obtain ⟨hsupp, hord, hlead, _⟩ := hahnSeries_sum_single_eval hp hG
  simp only [← tensorLeviCivitaMonomial_def] at hsupp hord hlead
  refine ⟨hsupp, hord, hlead, fun x ↦ ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ tensorLeviCivitaEvalAt_monomial x (G i) (p i)

/-- Coordinate-vector isomorphism `[C₀, C₁, ..., Cₙ]` for `ScalarSeries n`. -/
@[expose] noncomputable def scalarCoeffVecEquiv (n : ℕ) : ScalarSeries n ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  TruncatedPolynomial.coeffVecEquiv

/-- Definitional characterization of `Papers.arxiv_2210_00518.scalarCoeffVecEquiv`. -/
theorem scalarCoeffVecEquiv_def (n : ℕ) :
    scalarCoeffVecEquiv n = TruncatedPolynomial.coeffVecEquiv := rfl

@[simp, grind =]
theorem scalarCoeffVecEquiv_apply (n : ℕ) (C : ScalarSeries n) (i : Fin (n + 1)) :
    scalarCoeffVecEquiv n C i = TruncatedPolynomial.coeff (i : ℕ) C := by
  rw [scalarCoeffVecEquiv_def, TruncatedPolynomial.coeffVecEquiv_apply]

/-- Coordinate-vector isomorphism `[C₀, C₁, ..., Cₙ]` for `TensorSeries ι n`. -/
@[expose] noncomputable def tensorCoeffVecEquiv (ι : Type*) (n : ℕ) :
    TensorSeries ι n ≃ₗ[ι → ℝ] (Fin (n + 1) → (ι → ℝ)) := TruncatedPolynomial.coeffVecEquiv

/-- Definitional characterization of `Papers.arxiv_2210_00518.tensorCoeffVecEquiv`. -/
theorem tensorCoeffVecEquiv_def (ι : Type*) (n : ℕ) :
    tensorCoeffVecEquiv ι n = TruncatedPolynomial.coeffVecEquiv := rfl

@[simp, grind =]
theorem tensorCoeffVecEquiv_apply (ι : Type*) (n : ℕ) (C : TensorSeries ι n) (i : Fin (n + 1)) :
    tensorCoeffVecEquiv ι n C i = TruncatedPolynomial.coeff (i : ℕ) C := by
  rw [tensorCoeffVecEquiv_def, TruncatedPolynomial.coeffVecEquiv_apply]

/-- Finite-tensor embedding `[C_finite, 0, ..., 0]` in `TensorSeries ι n`. -/
@[expose] noncomputable def ofFiniteTensor {ι : Type*} {n : ℕ} (c : ι → ℝ) : TensorSeries ι n :=
  algebraMap (ι → ℝ) (TensorSeries ι n) c

/-- Definitional characterization of `Papers.arxiv_2210_00518.ofFiniteTensor`. -/
theorem ofFiniteTensor_def {ι : Type*} {n : ℕ} (c : ι → ℝ) :
    ofFiniteTensor c = algebraMap (ι → ℝ) (TensorSeries ι n) c := rfl

@[simp, grind =]
theorem coeff_ofFiniteTensor {ι : Type*} {n : ℕ} (k : ℕ) (c : ι → ℝ) :
    TruncatedPolynomial.coeff k (ofFiniteTensor (n := n) c) = if k = 0 then c else 0 := by
  rw [ofFiniteTensor_def, TruncatedPolynomial.coeff_algebraMap]

@[simp]
theorem ofFiniteTensor_add {ι : Type*} {n : ℕ} (c₁ c₂ : ι → ℝ) :
    ofFiniteTensor (n := n) (c₁ + c₂) = ofFiniteTensor c₁ + ofFiniteTensor c₂ := by
  rw [ofFiniteTensor_def, map_add]; rfl

@[simp]
theorem ofFiniteTensor_sub {ι : Type*} {n : ℕ} (c₁ c₂ : ι → ℝ) :
    ofFiniteTensor (n := n) (c₁ - c₂) = ofFiniteTensor c₁ - ofFiniteTensor c₂ := by
  rw [ofFiniteTensor_def, map_sub]; rfl

@[simp]
theorem ofFiniteTensor_mul {ι : Type*} {n : ℕ} (c₁ c₂ : ι → ℝ) :
    ofFiniteTensor (n := n) (c₁ * c₂) = ofFiniteTensor c₁ * ofFiniteTensor c₂ := by
  rw [ofFiniteTensor_def, map_mul]; rfl

/-- `ofFiniteTensor` is injective on `ι → ℝ`. -/
theorem ofFiniteTensor_injective {ι : Type*} {n : ℕ} :
    Function.Injective (ofFiniteTensor (ι := ι) (n := n)) := fun _ _ h ↦ by
  simpa using congrArg (TruncatedPolynomial.coeff 0) h

/-- Every element `C : TensorSeries ι n` expands uniquely as
`∑ i : Fin (n + 1), ofFiniteTensor (coeff i C) * eps (ι → ℝ) n ^ i`. -/
theorem tensorSeries_eq_sum_coeff_mul_eps_pow {ι : Type*} {n : ℕ} (C : TensorSeries ι n) :
    C = ∑ i : Fin (n + 1), ofFiniteTensor (TruncatedPolynomial.coeff (i : ℕ) C) *
      TruncatedPolynomial.eps (ι → ℝ) n ^ (i : ℕ) :=
  TruncatedPolynomial.eq_sum_coeff_mul_eps_pow C

/-- Addition in `TensorSeries ι n` adds coefficients tensor-wise: `[A₀ + B₀, ..., Aₙ + Bₙ]`. -/
theorem coeff_add {ι : Type*} {n : ℕ} (k : ℕ) (A B : TensorSeries ι n) :
    TruncatedPolynomial.coeff k (A + B) =
      TruncatedPolynomial.coeff k A + TruncatedPolynomial.coeff k B :=
  TruncatedPolynomial.coeff_add k A B

/-- Pointwise tensor-component addition formula in `TensorSeries ι n`. -/
theorem coeff_add_apply {ι : Type*} {n : ℕ} (k : ℕ) (A B : TensorSeries ι n) (x : ι) :
    TruncatedPolynomial.coeff k (A + B) x =
      TruncatedPolynomial.coeff k A x + TruncatedPolynomial.coeff k B x := by
  rw [coeff_add, Pi.add_apply]

/-- Subtraction in `TensorSeries ι n` subtracts coefficients tensor-wise:
`[A₀ - B₀, ..., Aₙ - Bₙ]`. -/
theorem coeff_sub {ι : Type*} {n : ℕ} (k : ℕ) (A B : TensorSeries ι n) :
    TruncatedPolynomial.coeff k (A - B) =
      TruncatedPolynomial.coeff k A - TruncatedPolynomial.coeff k B :=
  TruncatedPolynomial.coeff_sub k A B

/-- Pointwise tensor-component subtraction formula in `TensorSeries ι n`. -/
theorem coeff_sub_apply {ι : Type*} {n : ℕ} (k : ℕ) (A B : TensorSeries ι n) (x : ι) :
    TruncatedPolynomial.coeff k (A - B) x =
      TruncatedPolynomial.coeff k A x - TruncatedPolynomial.coeff k B x := by
  rw [coeff_sub, Pi.sub_apply]

/-- Elementwise-tensor Cauchy multiplication formula in `TensorSeries ι n` for `k ≤ n`:
the `k`-th coefficient of `A * B` equals `∑ j ∈ Finset.range (k + 1), A_j * B_{k - j}`. -/
theorem coeff_tensorMul_eq_sum_range {ι : Type*} {n k : ℕ} (hk : k ≤ n) (A B : TensorSeries ι n) :
    TruncatedPolynomial.coeff k (A * B) = ∑ j ∈ Finset.range (k + 1),
      TruncatedPolynomial.coeff j A * TruncatedPolynomial.coeff (k - j) B :=
  TruncatedPolynomial.coeff_mul_eq_sum_range hk A B

/-- Pointwise Cauchy multiplication formula at coordinate `x : ι` in `TensorSeries ι n`
for `k ≤ n`. -/
theorem coeff_tensorMul_apply_eq_sum_range {ι : Type*} {n k : ℕ} (hk : k ≤ n)
    (A B : TensorSeries ι n) (x : ι) :
    TruncatedPolynomial.coeff k (A * B) x = ∑ j ∈ Finset.range (k + 1),
      TruncatedPolynomial.coeff j A x * TruncatedPolynomial.coeff (k - j) B x := by
  rw [coeff_tensorMul_eq_sum_range hk, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- An everywhere-nonzero tensor `coeff 0 B : ι → ℝ` is a unit in `ι → ℝ`. -/
theorem isUnit_coeff_zero_of_ne_zero {ι : Type*} {n : ℕ} (B : TensorSeries ι n)
    (hB : ∀ x : ι, TruncatedPolynomial.coeff 0 B x ≠ 0) : IsUnit (TruncatedPolynomial.coeff 0 B) :=
  isUnit_iff_exists_inv.mpr
    ⟨fun x ↦ (TruncatedPolynomial.coeff 0 B x)⁻¹, funext fun x ↦ mul_inv_cancel₀ (hB x)⟩

/-- Division `A / B` of tensor series in `TensorSeries ι n` when the leading tensor coefficient
`coeff 0 B` is everywhere nonzero (`∀ x, coeff 0 B x ≠ 0`). -/
@[expose] noncomputable def tensorDivOfUnit {ι : Type*} {n : ℕ} (A B : TensorSeries ι n)
    (hB : ∀ x : ι, TruncatedPolynomial.coeff 0 B x ≠ 0) : TensorSeries ι n :=
  TruncatedPolynomial.divOfUnit A B (isUnit_coeff_zero_of_ne_zero B hB)

/-- Definitional characterization of `Papers.arxiv_2210_00518.tensorDivOfUnit`. -/
theorem tensorDivOfUnit_def {ι : Type*} {n : ℕ} (A B : TensorSeries ι n)
    (hB : ∀ x : ι, TruncatedPolynomial.coeff 0 B x ≠ 0) :
    tensorDivOfUnit A B hB =
      TruncatedPolynomial.divOfUnit A B (isUnit_coeff_zero_of_ne_zero B hB) := rfl

@[simp]
theorem tensorDivOfUnit_mul_eq {ι : Type*} {n : ℕ} (A B : TensorSeries ι n)
    (hB : ∀ x : ι, TruncatedPolynomial.coeff 0 B x ≠ 0) : tensorDivOfUnit A B hB * B = A := by
  rw [tensorDivOfUnit_def, TruncatedPolynomial.divOfUnit_mul_eq]

@[simp]
theorem mul_tensorDivOfUnit_eq {ι : Type*} {n : ℕ} (A B : TensorSeries ι n)
    (hB : ∀ x : ι, TruncatedPolynomial.coeff 0 B x ≠ 0) : B * tensorDivOfUnit A B hB = A := by
  rw [tensorDivOfUnit_def, TruncatedPolynomial.mul_divOfUnit_eq]

@[simp, grind =]
theorem coeff_tensorDivOfUnit_zero {ι : Type*} {n : ℕ} (A B : TensorSeries ι n)
    (hB : ∀ x : ι, TruncatedPolynomial.coeff 0 B x ≠ 0) (x : ι) :
    TruncatedPolynomial.coeff 0 (tensorDivOfUnit A B hB) x =
      TruncatedPolynomial.coeff 0 A x / TruncatedPolynomial.coeff 0 B x := by
  rw [tensorDivOfUnit_def, TruncatedPolynomial.coeff_divOfUnit_zero, Pi.mul_apply, div_eq_mul_inv]
  congr 1
  have hux := congrFun (isUnit_coeff_zero_of_ne_zero B hB).unit.mul_inv x
  rw [Pi.mul_apply, Pi.one_apply, IsUnit.unit_spec] at hux
  exact eq_inv_of_mul_eq_one_right hux

/-- Cauchy recurrence satisfied by the coefficients of `tensorDivOfUnit A B hB` for `k ≤ n`. -/
theorem coeff_tensorDivOfUnit_mul_sum {ι : Type*} {n k : ℕ} (hk : k ≤ n) (A B : TensorSeries ι n)
    (hB : ∀ x : ι, TruncatedPolynomial.coeff 0 B x ≠ 0) (x : ι) :
    ∑ j ∈ Finset.range (k + 1), TruncatedPolynomial.coeff j (tensorDivOfUnit A B hB) x *
      TruncatedPolynomial.coeff (k - j) B x = TruncatedPolynomial.coeff k A x := by
  rw [← coeff_tensorMul_apply_eq_sum_range hk, tensorDivOfUnit_mul_eq]

/-- Explicit truncated tensor division recurrence (line 95): for `k + 1 ≤ n`, the `(k + 1)`-th
coefficient of `tensorDivOfUnit A B hB` at coordinate `x` satisfies
`Q_{k+1}(x) = (A_{k+1}(x) - ∑ j ∈ Finset.range (k + 1), Q_j(x) * B_{k+1-j}(x)) / B_0(x)`. -/
theorem coeff_tensorDivOfUnit_succ {ι : Type*} {n k : ℕ} (hk : k + 1 ≤ n)
    (A B : TensorSeries ι n) (hB : ∀ x : ι, TruncatedPolynomial.coeff 0 B x ≠ 0) (x : ι) :
    TruncatedPolynomial.coeff (k + 1) (tensorDivOfUnit A B hB) x =
      (TruncatedPolynomial.coeff (k + 1) A x -
        ∑ j ∈ Finset.range (k + 1), TruncatedPolynomial.coeff j (tensorDivOfUnit A B hB) x *
          TruncatedPolynomial.coeff (k + 1 - j) B x) / TruncatedPolynomial.coeff 0 B x := by
  have hsum := coeff_tensorDivOfUnit_mul_sum hk A B hB x
  rw [Finset.sum_range_succ, Nat.sub_self] at hsum
  exact eq_div_of_mul_eq (hB x) (eq_sub_of_add_eq' hsum)

/-- `tensorDivOfUnit` agrees componentwise with scalar division in `ScalarSeries n` under
`(tensorSeriesEquiv ι n).symm`. -/
theorem tensorSeriesEquiv_symm_tensorDivOfUnit {ι : Type*} {n : ℕ} (A B : TensorSeries ι n)
    (hB : ∀ x : ι, TruncatedPolynomial.coeff 0 B x ≠ 0) (x : ι) :
    (tensorSeriesEquiv ι n).symm (tensorDivOfUnit A B hB) x =
      TruncatedPolynomial.divOfUnit ((tensorSeriesEquiv ι n).symm A x)
        ((tensorSeriesEquiv ι n).symm B x) (by simpa using (hB x).isUnit) := by
  have hmul : (tensorSeriesEquiv ι n).symm (tensorDivOfUnit A B hB) x *
      (tensorSeriesEquiv ι n).symm B x = (tensorSeriesEquiv ι n).symm A x := by
    rw [← Pi.mul_apply, ← map_mul, tensorDivOfUnit_mul_eq]
  rw [TruncatedPolynomial.divOfUnit_def, ← hmul, mul_assoc,
    TruncatedPolynomial.mul_invOfUnit_eq_one, mul_one]

/-- Scalar unit division in `ScalarSeries n` when `TruncatedPolynomial.coeff 0 B ≠ 0`. -/
@[expose] noncomputable def scalarDivOfUnit {n : ℕ} (A B : ScalarSeries n)
    (hB : TruncatedPolynomial.coeff 0 B ≠ 0) : ScalarSeries n :=
  TruncatedPolynomial.divOfUnit A B hB.isUnit

/-- Definitional characterization of `Papers.arxiv_2210_00518.scalarDivOfUnit`. -/
theorem scalarDivOfUnit_def {n : ℕ} (A B : ScalarSeries n)
    (hB : TruncatedPolynomial.coeff 0 B ≠ 0) :
    scalarDivOfUnit A B hB = TruncatedPolynomial.divOfUnit A B hB.isUnit := rfl

@[simp]
theorem scalarDivOfUnit_mul_eq {n : ℕ} (A B : ScalarSeries n)
    (hB : TruncatedPolynomial.coeff 0 B ≠ 0) : scalarDivOfUnit A B hB * B = A := by
  rw [scalarDivOfUnit_def, TruncatedPolynomial.divOfUnit_mul_eq]

@[simp, grind =]
theorem coeff_scalarDivOfUnit_zero {n : ℕ} (A B : ScalarSeries n)
    (hB : TruncatedPolynomial.coeff 0 B ≠ 0) :
    TruncatedPolynomial.coeff 0 (scalarDivOfUnit A B hB) =
      TruncatedPolynomial.coeff 0 A / TruncatedPolynomial.coeff 0 B := by
  rw [scalarDivOfUnit_def, TruncatedPolynomial.coeff_divOfUnit_zero, div_eq_mul_inv]
  congr 1; exact eq_inv_of_mul_eq_one_right hB.isUnit.unit.mul_inv

/-- Infinitesimal multiplication by $\varepsilon^k$ (right shift `[0, ..., 0, A₀, ..., A_{n-k}]`)
on `TruncatedPolynomial R n` (including `ScalarSeries n` and `TensorSeries ι n`). -/
@[expose] noncomputable def mulEpsPow {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A : TruncatedPolynomial R n) : TruncatedPolynomial R n := TruncatedPolynomial.rightShift k A

/-- Definitional characterization of `Papers.arxiv_2210_00518.mulEpsPow`. -/
theorem mulEpsPow_def {R : Type*} [CommRing R] {n : ℕ} (k : ℕ) (A : TruncatedPolynomial R n) :
    mulEpsPow k A = TruncatedPolynomial.rightShift k A := rfl

/-- `mulEpsPow k A` equals `A * eps R n ^ k`. -/
theorem mulEpsPow_eq_mul_eps_pow {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A : TruncatedPolynomial R n) : mulEpsPow k A = A * TruncatedPolynomial.eps R n ^ k := by
  rw [mulEpsPow_def, TruncatedPolynomial.rightShift_def, mul_comm]

@[simp, grind =]
theorem coeff_mulEpsPow {R : Type*} [CommRing R] {n : ℕ} (k j : ℕ) (A : TruncatedPolynomial R n) :
    TruncatedPolynomial.coeff j (mulEpsPow k A) =
      if k ≤ j ∧ j ≤ n then TruncatedPolynomial.coeff (j - k) A else 0 := by
  rw [mulEpsPow_def, TruncatedPolynomial.coeff_rightShift]

/-- The first `k` coefficients of `mulEpsPow k A` vanish. -/
theorem coeff_mulEpsPow_lt {R : Type*} [CommRing R] {n : ℕ} {k j : ℕ} (hj : j < k)
    (A : TruncatedPolynomial R n) : TruncatedPolynomial.coeff j (mulEpsPow k A) = 0 := by
  rw [coeff_mulEpsPow, ite_eq_right (fun h ↦ absurd h.1 (not_le_of_gt hj))]

/-- For `k + j ≤ n`, `mulEpsPow k A` shifts `coeff j A` to index `k + j`. -/
theorem coeff_mulEpsPow_add {R : Type*} [CommRing R] {n : ℕ} {k j : ℕ} (hkj : k + j ≤ n)
    (A : TruncatedPolynomial R n) :
    TruncatedPolynomial.coeff (k + j) (mulEpsPow k A) = TruncatedPolynomial.coeff j A := by
  rw [coeff_mulEpsPow, ite_eq_left ⟨Nat.le_add_right k j, hkj⟩, Nat.add_sub_cancel_left]

@[simp]
theorem mulEpsPow_zero {R : Type*} [CommRing R] {n : ℕ} (A : TruncatedPolynomial R n) :
    mulEpsPow 0 A = A := by rw [mulEpsPow_def, TruncatedPolynomial.rightShift_zero]

/-- Truncated infinitesimal division by $\varepsilon^k$ (left shift
`[A_k, A_{k+1}, ..., A_n, 0, ..., 0]`) on `TruncatedPolynomial R n`. -/
@[expose] noncomputable def divEpsPowTrunc {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A : TruncatedPolynomial R n) : TruncatedPolynomial R n := TruncatedPolynomial.leftShift k A

/-- Definitional characterization of `Papers.arxiv_2210_00518.divEpsPowTrunc`. -/
theorem divEpsPowTrunc_def {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A : TruncatedPolynomial R n) : divEpsPowTrunc k A = TruncatedPolynomial.leftShift k A := rfl

@[simp, grind =]
theorem coeff_divEpsPowTrunc {R : Type*} [CommRing R] {n : ℕ} (k j : ℕ)
    (A : TruncatedPolynomial R n) :
    TruncatedPolynomial.coeff j (divEpsPowTrunc k A) =
      if j + k ≤ n then TruncatedPolynomial.coeff (j + k) A else 0 := by
  rw [divEpsPowTrunc_def, TruncatedPolynomial.coeff_leftShift]

/-- For `j + k ≤ n`, `divEpsPowTrunc k A` places `coeff (j + k) A` at degree `j`. -/
theorem coeff_divEpsPowTrunc_of_le {R : Type*} [CommRing R] {n : ℕ} {k j : ℕ} (hjk : j + k ≤ n)
    (A : TruncatedPolynomial R n) :
    TruncatedPolynomial.coeff j (divEpsPowTrunc k A) = TruncatedPolynomial.coeff (j + k) A := by
  rw [coeff_divEpsPowTrunc, ite_eq_left hjk]

/-- The last `k` coefficients (where `n < j + k`) of `divEpsPowTrunc k A` are zero-padded. -/
theorem coeff_divEpsPowTrunc_of_lt {R : Type*} [CommRing R] {n : ℕ} {k j : ℕ} (hjk : n < j + k)
    (A : TruncatedPolynomial R n) : TruncatedPolynomial.coeff j (divEpsPowTrunc k A) = 0 := by
  rw [coeff_divEpsPowTrunc, ite_eq_right (not_le_of_gt hjk)]

@[simp]
theorem divEpsPowTrunc_zero {R : Type*} [CommRing R] {n : ℕ} (A : TruncatedPolynomial R n) :
    divEpsPowTrunc 0 A = A := by rw [divEpsPowTrunc_def, TruncatedPolynomial.leftShift_zero]

/-- Truncation-loss characterization for right-then-left shift: `(A * ε^k) / ε^k = A` if and
only if all coefficients of degree strictly greater than `n - k` vanish in `A`. -/
theorem divEpsPowTrunc_mulEpsPow_eq_self_iff {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A : TruncatedPolynomial R n) :
    divEpsPowTrunc k (mulEpsPow k A) = A ↔
      ∀ j ≤ n, n < j + k → TruncatedPolynomial.coeff j A = 0 := by
  rw [divEpsPowTrunc_def, mulEpsPow_def, TruncatedPolynomial.leftShift_rightShift_eq_self_iff]

/-- Truncation-loss characterization for left-then-right shift: `(A / ε^k) * ε^k = A` if and
only if all coefficients of degree strictly less than `k` vanish in `A`. -/
theorem mulEpsPow_divEpsPowTrunc_eq_self_iff {R : Type*} [CommRing R] {n : ℕ} (k : ℕ)
    (A : TruncatedPolynomial R n) :
    mulEpsPow k (divEpsPowTrunc k A) = A ↔ ∀ j < k, TruncatedPolynomial.coeff j A = 0 := by
  rw [divEpsPowTrunc_def, mulEpsPow_def, TruncatedPolynomial.rightShift_leftShift_eq_iff]

/-- `mulEpsPow` commutes with coordinatewise evaluation of `TensorSeries ι n`. -/
theorem tensorSeriesEquiv_symm_mulEpsPow {ι : Type*} {n : ℕ} (k : ℕ) (A : TensorSeries ι n)
    (x : ι) :
    (tensorSeriesEquiv ι n).symm (mulEpsPow k A) x =
      mulEpsPow k ((tensorSeriesEquiv ι n).symm A x) := by
  apply TruncatedPolynomial.ext; intro j _
  rw [coeff_tensorSeriesEquiv_symm, coeff_mulEpsPow, coeff_mulEpsPow]; split_ifs <;> simp

/-- `divEpsPowTrunc` commutes with coordinatewise evaluation of `TensorSeries ι n`. -/
theorem tensorSeriesEquiv_symm_divEpsPowTrunc {ι : Type*} {n : ℕ} (k : ℕ) (A : TensorSeries ι n)
    (x : ι) :
    (tensorSeriesEquiv ι n).symm (divEpsPowTrunc k A) x =
      divEpsPowTrunc k ((tensorSeriesEquiv ι n).symm A x) := by
  apply TruncatedPolynomial.ext; intro j _
  rw [coeff_tensorSeriesEquiv_symm, coeff_divEpsPowTrunc, coeff_divEpsPowTrunc]; split_ifs <;> simp

/-- Explicit truncation-loss witness for `ScalarSeries 1`: shifting `ε` right then left drops
its degree-1 component (`divEpsPowTrunc 1 (mulEpsPow 1 ε) = 0 ≠ ε`), and shifting `1` left then
right drops its constant term (`mulEpsPow 1 (divEpsPowTrunc 1 1) = 0 ≠ 1`). -/
theorem shift_truncation_loss_witness :
    divEpsPowTrunc 1 (mulEpsPow 1 (TruncatedPolynomial.eps ℝ 1)) = 0 ∧
      divEpsPowTrunc 1 (mulEpsPow 1 (TruncatedPolynomial.eps ℝ 1)) ≠
        TruncatedPolynomial.eps ℝ 1 ∧
      mulEpsPow 1 (divEpsPowTrunc 1 (1 : ScalarSeries 1)) = 0 ∧
      mulEpsPow 1 (divEpsPowTrunc 1 (1 : ScalarSeries 1)) ≠ (1 : ScalarSeries 1) := by
  have h1 : divEpsPowTrunc 1 (mulEpsPow 1 (TruncatedPolynomial.eps ℝ 1)) = 0 := by
    apply TruncatedPolynomial.ext; intro j hj
    rw [coeff_divEpsPowTrunc, TruncatedPolynomial.coeff_zero]
    split_ifs with h
    · obtain rfl : j = 0 := by omega
      rw [zero_add, ← Nat.add_zero 1, coeff_mulEpsPow_add (le_refl 1),
        TruncatedPolynomial.coeff_eps, ite_eq_right (fun hc ↦ by cases hc.1)]
    · rfl
  have h3 : mulEpsPow 1 (divEpsPowTrunc 1 (1 : ScalarSeries 1)) = 0 := by
    apply TruncatedPolynomial.ext; intro j hj
    rw [coeff_mulEpsPow, TruncatedPolynomial.coeff_zero]
    split_ifs with h
    · obtain rfl : j = 1 := by omega
      rw [Nat.sub_self, coeff_divEpsPowTrunc_of_le (le_refl 1), zero_add,
        TruncatedPolynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero 0)]
    · rfl
  refine ⟨h1, ?_, h3, ?_⟩
  · rw [h1]; intro heq
    have hc := congrArg (TruncatedPolynomial.coeff 1) heq
    rw [TruncatedPolynomial.coeff_zero, TruncatedPolynomial.coeff_eps_of_pos Nat.one_pos] at hc
    exact zero_ne_one hc
  · rw [h3]; intro heq
    have hc := congrArg (TruncatedPolynomial.coeff 0) heq
    rw [TruncatedPolynomial.coeff_zero, TruncatedPolynomial.coeff_one, ite_eq_left rfl] at hc
    exact zero_ne_one hc

end TensorAndSimplifiedAlgebra

section MultiplicationDiscrepancy

/-- The trailing entry `A_n * B_n` from the untruncated product vector displayed on line 94 of
`pde_diff.tex` (before the line-95 truncation after the `n`-th element). -/
@[expose] noncomputable def printedMulLastCoeff {R : Type*} [CommRing R] {n : ℕ}
    (A B : TruncatedPolynomial R n) : R :=
  TruncatedPolynomial.coeff n A * TruncatedPolynomial.coeff n B

/-- Definitional characterization of `Papers.arxiv_2210_00518.printedMulLastCoeff`. -/
theorem printedMulLastCoeff_def {R : Type*} [CommRing R] {n : ℕ}
    (A B : TruncatedPolynomial R n) :
    printedMulLastCoeff A B = TruncatedPolynomial.coeff n A * TruncatedPolynomial.coeff n B := rfl

/-- Cauchy-product formula for every degree `k ≤ n` in `TruncatedPolynomial R n`
(including `ScalarSeries n` and `TensorSeries ι n`): the `k`-th coefficient of `A * B` is the
convolution sum `∑ j ∈ Finset.range (k + 1), coeff j A * coeff (k - j) B`. -/
theorem repairedProductFormula {R : Type*} [CommRing R] {n k : ℕ} (hk : k ≤ n)
    (A B : TruncatedPolynomial R n) :
    TruncatedPolynomial.coeff k (A * B) =
      ∑ j ∈ Finset.range (k + 1),
        TruncatedPolynomial.coeff j A * TruncatedPolynomial.coeff (k - j) B :=
  TruncatedPolynomial.coeff_mul_eq_sum_range hk A B

/-- Truncated `n`-th component formula for multiplication in `TruncatedPolynomial R n`
(following the truncation rule at `pde_diff.tex` line 95). -/
theorem repairedProductFormula_last {R : Type*} [CommRing R] (n : ℕ)
    (A B : TruncatedPolynomial R n) :
    TruncatedPolynomial.coeff n (A * B) =
      ∑ j ∈ Finset.range (n + 1),
        TruncatedPolynomial.coeff j A * TruncatedPolynomial.coeff (n - j) B :=
  repairedProductFormula (le_refl n) A B

private theorem counterexample_aux {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    TruncatedPolynomial.coeff n
        ((1 : TruncatedPolynomial R n) * TruncatedPolynomial.eps R n ^ n) = 1 ∧
      printedMulLastCoeff (1 : TruncatedPolynomial R n) (TruncatedPolynomial.eps R n ^ n) = 0 ∧
      printedMulLastCoeff (1 : TruncatedPolynomial R n) (TruncatedPolynomial.eps R n ^ n) ≠
        TruncatedPolynomial.coeff n
          ((1 : TruncatedPolynomial R n) * TruncatedPolynomial.eps R n ^ n) := by
  have htrue :
      TruncatedPolynomial.coeff n
          ((1 : TruncatedPolynomial R n) * TruncatedPolynomial.eps R n ^ n) = 1 := by
    rw [one_mul, TruncatedPolynomial.coeff_eps_pow_self (le_refl n)]
  have hprinted :
      printedMulLastCoeff (1 : TruncatedPolynomial R n) (TruncatedPolynomial.eps R n ^ n) = 0 := by
    rw [printedMulLastCoeff_def, TruncatedPolynomial.coeff_one,
      ite_eq_right (Nat.ne_of_gt hn), zero_mul]
  exact ⟨htrue, hprinted, by rw [htrue, hprinted]; exact zero_ne_one⟩

/-- Separation witness showing `printedMulLastCoeff` (`A_n * B_n`) differs from the truncated
`n`-th coefficient of `A * B` for every `n ≥ 1`: taking `A = 1` (`[1, 0, ..., 0]`) and
`B = ε^n` (`[0, ..., 0, 1]`) in `ScalarSeries n`, the true `n`-th coefficient of `A * B` is `1`,
whereas `printedMulLastCoeff A B = 0 ≠ 1`. -/
theorem uncorrectedProductFormula_counterexample {n : ℕ} (hn : 1 ≤ n) :
    TruncatedPolynomial.coeff n ((1 : ScalarSeries n) * TruncatedPolynomial.eps ℝ n ^ n) = 1 ∧
      printedMulLastCoeff (1 : ScalarSeries n) (TruncatedPolynomial.eps ℝ n ^ n) = 0 ∧
      printedMulLastCoeff (1 : ScalarSeries n) (TruncatedPolynomial.eps ℝ n ^ n) ≠
        TruncatedPolynomial.coeff n ((1 : ScalarSeries n) * TruncatedPolynomial.eps ℝ n ^ n) :=
  counterexample_aux hn

/-- Tensor-series separation witness showing `printedMulLastCoeff` differs from the truncated
`n`-th coefficient for every nonempty index type `ι` and every `n ≥ 1`, using `A = 1` and
`B = ε^n` in `TensorSeries ι n`. -/
theorem uncorrectedProductFormula_tensor_counterexample {ι : Type*} [Nonempty ι] {n : ℕ}
    (hn : 1 ≤ n) :
    TruncatedPolynomial.coeff n
        ((1 : TensorSeries ι n) * TruncatedPolynomial.eps (ι → ℝ) n ^ n) = 1 ∧
      printedMulLastCoeff (1 : TensorSeries ι n) (TruncatedPolynomial.eps (ι → ℝ) n ^ n) = 0 ∧
      printedMulLastCoeff (1 : TensorSeries ι n) (TruncatedPolynomial.eps (ι → ℝ) n ^ n) ≠
        TruncatedPolynomial.coeff n
          ((1 : TensorSeries ι n) * TruncatedPolynomial.eps (ι → ℝ) n ^ n) :=
  counterexample_aux hn

/-- Coincidence at `n = 0`: `printedMulLastCoeff` agrees with the truncated `0`-th product
coefficient `coeff 0 (A * B)` in the order-`0` case `n = 0`. -/
theorem printedMulLastCoeff_eq_of_zero {R : Type*} [CommRing R]
    (A B : TruncatedPolynomial R 0) :
    printedMulLastCoeff A B = TruncatedPolynomial.coeff 0 (A * B) := by
  rw [printedMulLastCoeff_def, repairedProductFormula_last 0 A B, Finset.sum_range_one,
    Nat.sub_zero]

end MultiplicationDiscrepancy

end Papers.arxiv_2210_00518
