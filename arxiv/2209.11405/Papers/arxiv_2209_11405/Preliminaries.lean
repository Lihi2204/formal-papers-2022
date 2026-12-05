module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Cross, Zhiyang He, Anand Natarajan,
   Mario Szegedy, Guanyu Zhu, "Quantum Locally Testable Code with Constant Soundness",
   arXiv:2209.11405 (v3), https://arxiv.org/abs/2209.11405, DOI:
   https://doi.org/10.22331/q-2024-10-18-1501. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11405.CSSDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

import Mathlib.Tactic.FinCases

/-!
# Preliminaries: Fattening Distance Operator, Quantum Local Testability, and Lemma 2.5

This module completes Section 2 (*Preliminaries*, lines 273–295) of Andrew Cross, Zhiyang He,
Anand Natarajan, Mario Szegedy, and Guanyu Zhu, *Quantum Locally Testable Code with Constant
Soundness* (`arXiv:2209.11405v3`), under standard Lean axioms, building on
`Papers.arxiv_2209_11405.CSSDefs`:

1. **Tensor-product operators, `t`-fattening, and orthogonal projections (Definition 2.4,
   lines 273–280)**: `tensorOp`, `opSupportWeight`, `CSSCode.fattening`,
   `CSSCode.fattening_eq_span_pauli`, `orthProj`, `CSSCode.fatteningProj` ($\Pi_{Q_t}$), and
   `CSSCode.distOperator` ($D_Q = \sum_{t=1}^n t (\Pi_{Q_t} - \Pi_{Q_{t-1}})$) with expectation
   `CSSCode.distExpectation`.
2. **Syndrome eigenspace decomposition and Eldar–Harrow Fact 17 inequalities**:
   `CSSCode.projZSyndrome`, `CSSCode.projXSyndrome`, `CSSCode.syndromeProj`, spectral
   decomposition of `CSSCode.fatteningProj` and `CSSCode.distOperator`,
   `CSSCode.distExpectation_le_cssDistExpectation`,
   `CSSCode.max_distExpectationX_distExpectationZ_le_distExpectation`,
   `CSSCode.distExpectation_cosetState`, and `CSSCode.distExpectation_walshHadamard`.
3. **Quantum locally testable codes and Lemma 2.5 (`\label{lem:fact17}`, lines 283–293)**:
   `CSSCode.HasOperatorSoundness`, `CSSCode.hasOperatorSoundness_iff_div`,
   `CSSCode.hasOperatorSoundness_iff_cssDistExpectation`, `CSSCode.IsQLTC`, `CSSCode.IsLDPCQLTC`,
   componentwise `CSSCode.HasSoundness`, forward and converse quantitative reductions,
   `errata_lemma_fact17_counterexample`, and the strict-separation witness
   `errataCounterexampleCSS_distExpectation_lt_cssDistExpectation` on `bellPsiMinus`.

## Formalization Notes
* **Lemma 2.5 (`\label{lem:fact17}`, `main.tex:291`, `arXiv:2209.11405v3`)**: Under
  Definition 2.4's normalization by the total number of stabilizer generators $m = m_X + m_Z$,
  averaging $m_X$ $X$-checks of classical soundness $\rho$ and $m_Z$ $Z$-checks of classical
  soundness $\rho$ yields quantum operator soundness $\frac{\min(m_X, m_Z)}{m_X + m_Z}\rho$
  (equal to $\rho / 2$ when $m_X = m_Z$), whereas the converse yields classical soundness
  $\frac{m_X + m_Z}{m_X}\rho \ge \rho$ and $\frac{m_X + m_Z}{m_Z}\rho \ge \rho$ (so in particular
  $\ge \rho / 2$). In `arXiv:2209.11405v3`, the factor of $1/2$ from Eldar–Harrow Fact 17 is
  stated on the converse direction rather than the forward total-check average. See
  `errata_lemma_fact17_counterexample` and `Papers/arxiv_2209_11405/README.md`.
-/

public section
noncomputable section
open Finset Function Matrix Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2209_11405

/-! ### Section 1: Tensor-Product Operators, Fattening, and Orthogonal Projections -/

section TensorAndProj
variable {ρX ρZ ι : Type*}

private lemma neg_one_pow_val_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℂ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_val_add, ih]

/-- Arbitrary tensor product $\bigotimes_{i \in \iota} A_i$ of single-qubit operators
`A : ι → Matrix (ZMod 2) (ZMod 2) ℂ` acting on `QubitSpace ι`. -/
def tensorOp [Fintype ι] (A : ι → Matrix (ZMod 2) (ZMod 2) ℂ) :
    QubitSpace ι →ₗ[ℂ] QubitSpace ι where
  toFun ψ x := by
    classical exact ∑ y : ι → ZMod 2, (∏ i : ι, A i (x i) (y i)) * ψ y
  map_add' _ _ := by classical ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by classical ext x; simp [Finset.mul_sum, mul_left_comm]

/-- Pointwise sum formula for `tensorOp`. -/
theorem tensorOp_apply [Fintype ι] [DecidableEq ι] (A : ι → Matrix (ZMod 2) (ZMod 2) ℂ)
    (ψ : QubitSpace ι) (x : ι → ZMod 2) :
    tensorOp A ψ x = ∑ y : ι → ZMod 2, (∏ i : ι, A i (x i) (y i)) * ψ y := by
  unfold tensorOp; dsimp; convert rfl

/-- The support weight $\#\{i \in \iota : A_i \ne I\}$ of a tensor-product operator. -/
def opSupportWeight [Fintype ι] (A : ι → Matrix (ZMod 2) (ZMod 2) ℂ) : ℕ := by
  classical exact (Finset.univ.filter fun i : ι ↦ A i ≠ 1).card

/-- Definitional expansion of `opSupportWeight`. -/
theorem opSupportWeight_eq [Fintype ι] (A : ι → Matrix (ZMod 2) (ZMod 2) ℂ)
    [DecidablePred fun i : ι ↦ A i ≠ 1] :
    opSupportWeight A = (Finset.univ.filter fun i : ι ↦ A i ≠ 1).card := by
  unfold opSupportWeight; convert rfl

private def singlePauli (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun x y ↦ if y = x + a then (-1 : ℂ) ^ (b * y).val else 0

private lemma singlePauli_zero_zero : singlePauli 0 0 = (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
  ext x y; simp [singlePauli, Matrix.one_apply, eq_comm]

private def pauliCoeff (M : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : ZMod 2) : ℂ :=
  if a = 0 then
    if b = 0 then (M 0 0 + M 1 1) / 2 else (M 0 0 - M 1 1) / 2
  else
    if b = 0 then (M 0 1 + M 1 0) / 2 else (M 1 0 - M 0 1) / 2

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma sum_zmod2 (f : ZMod 2 → ℂ) : (∑ z : ZMod 2, f z) = f 0 + f 1 :=
  Fintype.sum_eq_add (0 : ZMod 2) (1 : ZMod 2) (by decide) fun z hz ↦ by
    rcases zmod2_cases z with rfl | rfl <;> simp at hz

private lemma singlePauli_decomp (M : Matrix (ZMod 2) (ZMod 2) ℂ) (x y : ZMod 2) :
    M x y = ∑ p : ZMod 2 × ZMod 2, pauliCoeff M p.1 p.2 * singlePauli p.1 p.2 x y := by
  rw [Fintype.sum_prod_type]; simp_rw [sum_zmod2]
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [pauliCoeff, singlePauli, CharTwo.add_self_eq_zero, ZMod.val_one] <;> ring

private lemma pauliCoeff_one_eq_zero {a b : ZMod 2} (h : a ≠ 0 ∨ b ≠ 0) :
    pauliCoeff (1 : Matrix (ZMod 2) (ZMod 2) ℂ) a b = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [pauliCoeff] at h ⊢

private lemma tensorOp_singlePauli [Fintype ι] (u v : ι → ZMod 2) (ψ : QubitSpace ι) :
    tensorOp (fun i ↦ singlePauli (u i) (v i)) ψ = pauliX u (pauliZ v ψ) := by
  classical
  ext x; rw [tensorOp_apply, pauliX_apply, pauliZ_apply]
  have hterm : ∀ y : ι → ZMod 2,
      (∏ i : ι, singlePauli (u i) (v i) (x i) (y i)) * ψ y =
        if y = x + u then (-1 : ℂ) ^ (v ⬝ᵥ (x + u)).val * ψ (x + u) else 0 := fun y ↦ by
    by_cases hy : y = x + u
    · subst hy; simp only [↓reduceIte, singlePauli, Pi.add_apply]
      congr 1; rw [dotProduct, neg_one_pow_val_sum]; rfl
    · simp only [hy, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, y i₀ ≠ x i₀ + u i₀ := by
        by_contra h; push Not at h; exact hy (funext h)
      have h0 : singlePauli (u i₀) (v i₀) (x i₀) (y i₀) = 0 := by simp [singlePauli, hi₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, zero_mul]
  simp_rw [hterm]; simp

private lemma opSupportWeight_singlePauli_le [Fintype ι] (u v : ι → ZMod 2) :
    opSupportWeight (fun i ↦ singlePauli (u i) (v i)) ≤ pauliWeight u v := by
  classical
  rw [opSupportWeight_eq, pauliWeight_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra h; push Not at h; exact hi (by rw [h.1, h.2, singlePauli_zero_zero])

private lemma innerProduct_eq_euclideanInner [Fintype ι] [DecidableEq ι] (φ ψ : QubitSpace ι) :
    innerProduct φ ψ =
      ⟪(EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm φ,
        (EuclideanSpace.equiv (ι → ZMod 2) ℂ).symm ψ⟫_ℂ := by
  rw [innerProduct_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm]; rfl

/-- The genuine orthogonal projection onto a complex subspace `K : Submodule ℂ (QubitSpace ι)`,
defined via `EuclideanSpace ℂ (ι → ZMod 2)` and `Submodule.starProjection`. -/
def orthProj [Fintype ι] (K : Submodule ℂ (QubitSpace ι)) : QubitSpace ι →ₗ[ℂ] QubitSpace ι := by
  classical
  let e : EuclideanSpace ℂ (ι → ZMod 2) ≃ₗ[ℂ] QubitSpace ι :=
    (EuclideanSpace.equiv (ι → ZMod 2) ℂ).toLinearEquiv
  let K' : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)) := K.comap e.toLinearMap
  exact e.toLinearMap.comp ((K'.starProjection : _ →ₗ[ℂ] _).comp e.symm.toLinearMap)

/-- The image of `orthProj K` lies in `K`. -/
theorem orthProj_mem [Fintype ι] (K : Submodule ℂ (QubitSpace ι)) (ψ : QubitSpace ι) :
    orthProj K ψ ∈ K := by
  classical
  let e : EuclideanSpace ℂ (ι → ZMod 2) ≃ₗ[ℂ] QubitSpace ι :=
    (EuclideanSpace.equiv (ι → ZMod 2) ℂ).toLinearEquiv
  let K' : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)) := K.comap e.toLinearMap
  change e (K'.starProjection (e.symm ψ)) ∈ K; exact Submodule.starProjection_apply_mem K' _

/-- `orthProj K` acts as the identity on every vector `ψ ∈ K`. -/
theorem orthProj_eq_self_of_mem [Fintype ι] {K : Submodule ℂ (QubitSpace ι)} {ψ : QubitSpace ι}
    (hψ : ψ ∈ K) : orthProj K ψ = ψ := by
  classical
  let e : EuclideanSpace ℂ (ι → ZMod 2) ≃ₗ[ℂ] QubitSpace ι :=
    (EuclideanSpace.equiv (ι → ZMod 2) ℂ).toLinearEquiv
  let K' : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)) := K.comap e.toLinearMap
  change e (K'.starProjection (e.symm ψ)) = ψ
  have hmem : e.symm ψ ∈ K' := by change e (e.symm ψ) ∈ K; rw [e.apply_symm_apply]; exact hψ
  rw [Submodule.starProjection_eq_self_iff.mpr hmem, e.apply_symm_apply]

/-- The residual `ψ - orthProj K ψ` is orthogonal to every `φ ∈ K`. -/
theorem innerProduct_sub_orthProj_eq_zero [Fintype ι] (K : Submodule ℂ (QubitSpace ι))
    (ψ : QubitSpace ι) {φ : QubitSpace ι} (hφ : φ ∈ K) :
    innerProduct (ψ - orthProj K ψ) φ = 0 := by
  classical
  rw [innerProduct_eq_euclideanInner]
  let e : EuclideanSpace ℂ (ι → ZMod 2) ≃ₗ[ℂ] QubitSpace ι :=
    (EuclideanSpace.equiv (ι → ZMod 2) ℂ).toLinearEquiv
  let K' : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2)) := K.comap e.toLinearMap
  have hsub : e.symm (ψ - orthProj K ψ) = e.symm ψ - K'.starProjection (e.symm ψ) := by
    rw [map_sub]; exact congrArg (e.symm ψ - ·) (e.symm_apply_apply (K'.starProjection (e.symm ψ)))
  have hφ' : e.symm φ ∈ K' := by change e (e.symm φ) ∈ K; rw [e.apply_symm_apply]; exact hφ
  change ⟪e.symm (ψ - orthProj K ψ), e.symm φ⟫_ℂ = 0; rw [hsub]
  exact Submodule.starProjection_inner_eq_zero (e.symm ψ) (e.symm φ) hφ'

/-- Uniqueness of the orthogonal projection: any linear operator `P` landing in `K` whose residual
`ψ - P ψ` is orthogonal to `K` equals `orthProj K`. -/
theorem orthProj_unique [Fintype ι] {K : Submodule ℂ (QubitSpace ι)}
    {P : QubitSpace ι →ₗ[ℂ] QubitSpace ι} (hmem : ∀ ψ, P ψ ∈ K)
    (hortho : ∀ ψ, ∀ φ ∈ K, innerProduct (ψ - P ψ) φ = 0) : P = orthProj K := by
  apply LinearMap.ext; intro ψ
  have hw_mem : orthProj K ψ - P ψ ∈ K := K.sub_mem (orthProj_mem K ψ) (hmem ψ)
  have h0 : innerProduct (orthProj K ψ - P ψ) (orthProj K ψ - P ψ) = 0 := by
    have hstep : innerProduct (orthProj K ψ - P ψ) (orthProj K ψ - P ψ) =
        innerProduct (ψ - P ψ) (orthProj K ψ - P ψ) -
          innerProduct (ψ - orthProj K ψ) (orthProj K ψ - P ψ) := by
      rw [← innerProduct_sub_left]; congr 1; abel
    rw [hstep, hortho ψ _ hw_mem, innerProduct_sub_orthProj_eq_zero K ψ hw_mem, sub_self]
  exact (sub_eq_zero.mp (eq_zero_of_innerProduct_self_eq_zero h0)).symm

/-- For any subspace `K`, `expectation (orthProj K) ψ = stateNormSq (orthProj K ψ)`. -/
theorem expectation_orthProj [Fintype ι] (K : Submodule ℂ (QubitSpace ι)) (ψ : QubitSpace ι) :
    expectation (orthProj K) ψ = stateNormSq (orthProj K ψ) := by
  rw [expectation_eq_re_innerProduct]
  have hdecomp : innerProduct ψ (orthProj K ψ) = innerProduct (ψ - orthProj K ψ) (orthProj K ψ) +
      innerProduct (orthProj K ψ) (orthProj K ψ) := by
    rw [← innerProduct_add_left, sub_add_cancel]
  rw [hdecomp, innerProduct_sub_orthProj_eq_zero K ψ (orthProj_mem K ψ), zero_add,
    re_innerProduct_self]

variable [Fintype ρX] [Fintype ρZ] [Fintype ι]
namespace CSSCode

/-- **Definition 2.4 (`main.tex:275`)**: the `t`-fattening $Q_t$ of the CSS codespace,
spanned by $(A_1 \otimes \cdots \otimes A_n)|\psi\rangle$ with $|\psi\rangle \in Q$ and
$\#\{i : A_i \ne I\} \le t$. -/
def fattening (Q : CSSCode ρX ρZ ι) (t : ℕ) : Submodule ℂ (QubitSpace ι) :=
  Submodule.span ℂ {φ : QubitSpace ι | ∃ ψ ∈ Q.codeSpace,
    ∃ A : ι → Matrix (ZMod 2) (ZMod 2) ℂ, opSupportWeight A ≤ t ∧ φ = tensorOp A ψ}

/-- **Pauli-basis equivalence for `t`-fattening**: `Q.fattening t` equals the span of all Pauli
translations $X^u Z^v |\psi\rangle$ with $|\psi\rangle \in Q.\mathrm{codeSpace}$ and
`pauliWeight u v ≤ t`. -/
theorem fattening_eq_span_pauli (Q : CSSCode ρX ρZ ι) (t : ℕ) :
    Q.fattening t = Submodule.span ℂ {φ : QubitSpace ι |
        ∃ ψ ∈ Q.codeSpace, ∃ u v : ι →
          ZMod 2, pauliWeight u v ≤ t ∧ φ = pauliX u (pauliZ v ψ)} := by
  classical
  apply le_antisymm
  · rw [fattening, Submodule.span_le]; rintro _ ⟨ψ, hψ, A, hwt, rfl⟩
    have hexpand : tensorOp A ψ = ∑ f : ι → ZMod 2 × ZMod 2,
        (∏ i : ι, pauliCoeff (A i) (f i).1 (f i).2) •
          pauliX (fun i ↦ (f i).1) (pauliZ (fun i ↦ (f i).2) ψ) := by
      ext x; rw [tensorOp_apply, Finset.sum_apply]
      have hprod : ∀ y : ι → ZMod 2, (∏ i : ι, A i (x i) (y i)) = ∑ f : ι → ZMod 2 × ZMod 2,
          (∏ i : ι, pauliCoeff (A i) (f i).1 (f i).2) *
            (∏ i : ι, singlePauli (f i).1 (f i).2 (x i) (y i)) := fun y ↦ by
        have hpt : ∀ i : ι, A i (x i) (y i) = ∑ p : ZMod 2 × ZMod 2,
            pauliCoeff (A i) p.1 p.2 * singlePauli p.1 p.2 (x i) (y i) :=
          fun i ↦ singlePauli_decomp (A i) (x i) (y i)
        simp_rw [hpt, Fintype.prod_sum, Finset.prod_mul_distrib]
      simp_rw [hprod, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [← tensorOp_singlePauli, Pi.smul_apply, smul_eq_mul, tensorOp_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hexpand]; refine Submodule.sum_mem _ fun f _ ↦ ?_
    by_cases hc : (∏ i : ι, pauliCoeff (A i) (f i).1 (f i).2) = 0
    · simp [hc]
    · refine Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨ψ, hψ, fun i ↦ (f i).1, fun i ↦ (f i).2, le_trans ?_ hwt, rfl⟩)
      rw [pauliWeight_def, opSupportWeight_eq]; refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro hAi
      exact hc (Finset.prod_eq_zero (Finset.mem_univ i) (hAi ▸ pauliCoeff_one_eq_zero hi))
  · rw [Submodule.span_le]; rintro _ ⟨ψ, hψ, u, v, hwt, rfl⟩
    exact Submodule.subset_span ⟨ψ, hψ, fun i ↦ singlePauli (u i) (v i),
      (opSupportWeight_singlePauli_le u v).trans hwt, (tensorOp_singlePauli u v ψ).symm⟩

/-- At radius `0`, the `0`-fattening `Q.fattening 0` equals `Q.codeSpace`. -/
@[simp] theorem fattening_zero (Q : CSSCode ρX ρZ ι) : Q.fattening 0 = Q.codeSpace := by
  rw [Q.fattening_eq_span_pauli]; apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨ψ, hψ, u, v, hw, rfl⟩
    obtain ⟨rfl, rfl⟩ := pauliWeight_eq_zero_iff.mp (Nat.le_zero.mp hw); simpa using hψ
  · intro ψ hψ; exact Submodule.subset_span ⟨ψ, hψ, 0, 0, by simp, by simp⟩

/-- The `t`-fattening filtration `Q.fattening` is monotone in `t`. -/
theorem fattening_mono (Q : CSSCode ρX ρZ ι) : Monotone Q.fattening := fun _ _ ht ↦
  Submodule.span_mono fun _ ⟨ψ, hψ, A, hw, hφ⟩ ↦ ⟨ψ, hψ, A, hw.trans ht, hφ⟩

/-- At radius `t ≥ Fintype.card ι`, the `t`-fattening fills the entire qubit space. -/
theorem fattening_eq_top_of_card_le (Q : CSSCode ρX ρZ ι) {t : ℕ} (ht : Fintype.card ι ≤ t) :
    Q.fattening t = ⊤ := by
  classical
  rw [eq_top_iff]; intro φ _
  have hrecon : φ = ∑ x₀ : ι → ZMod 2, φ x₀ • Pi.single x₀ (1 : ℂ) := by
    ext x; simp [Finset.sum_apply, Pi.single_apply]
  rw [hrecon]; refine Submodule.sum_mem _ fun x₀ _ ↦ Submodule.smul_mem _ _ ?_
  let ψ₀ : QubitSpace ι := cosetState Q 0
  have hψ₀_mem : ψ₀ ∈ Q.codeSpace := Q.cosetState_mem_codeSpace Q.cZ.zero_mem
  have hψ₀_ne : ψ₀ 0 ≠ 0 := by
    have hsqrt : (0 : ℝ) < Real.sqrt (Nat.card Q.cXDual) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
    have hval : ψ₀ 0 = (1 / Real.sqrt (Nat.card Q.cXDual) : ℂ) := by
      simp [ψ₀, cosetState_apply, Q.cXDual.zero_mem]
    rw [hval]; exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt.ne')
  let A : ι → Matrix (ZMod 2) (ZMod 2) ℂ := fun i a b ↦ if a = x₀ i ∧ b = 0 then 1 else 0
  have hwt : opSupportWeight A ≤ t := by
    rw [opSupportWeight_eq]; exact (Finset.card_filter_le _ _).trans (by simpa using ht)
  have hAψ₀ : tensorOp A ψ₀ = ψ₀ 0 • Pi.single x₀ (1 : ℂ) := by
    ext x; rw [tensorOp_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have hterm : ∀ y : ι → ZMod 2,
        (∏ i : ι, A i (x i) (y i)) * ψ₀ y = if y = 0 ∧ x = x₀ then ψ₀ 0 else 0 := fun y ↦ by
      by_cases hyx : y = 0 ∧ x = x₀
      · rcases hyx with ⟨rfl, rfl⟩; simp [A]
      · simp only [hyx, ↓reduceIte]
        obtain ⟨i, hi⟩ : ∃ i : ι, ¬(x i = x₀ i ∧ y i = 0) := by
          by_contra h; push Not at h; exact hyx ⟨funext fun i ↦ (h i).2, funext fun i ↦ (h i).1⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [A, hi] : A i (x i) (y i) = 0),
          zero_mul]
    simp_rw [hterm]; by_cases hx : x = x₀
    · subst hx; simp
    · simp [hx]
  have hsingle : Pi.single x₀ (1 : ℂ) = (ψ₀ 0)⁻¹ • tensorOp A ψ₀ := by
    rw [hAψ₀, smul_smul, inv_mul_cancel₀ hψ₀_ne, one_smul]
  rw [hsingle]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ψ₀, hψ₀_mem, A, hwt, rfl⟩)

/-- The orthogonal projector $\Pi_{Q_t}$ onto the `t`-fattening `Q.fattening t`. -/
def fatteningProj (Q : CSSCode ρX ρZ ι) (t : ℕ) : QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  orthProj (Q.fattening t)
/-- **Definition 2.4 (`main.tex:279`)**: the true distance operator
$D_Q = \sum_{t=1}^n t (\Pi_{Q_t} - \Pi_{Q_{t-1}})$. -/
def distOperator (Q : CSSCode ρX ρZ ι) : QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  ∑ t ∈ Finset.Icc 1 (Fintype.card ι), (t : ℂ) • (Q.fatteningProj t - Q.fatteningProj (t - 1))
/-- The true quantum distance expectation $\langle \psi, D_Q \psi \rangle$. -/
def distExpectation (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) : ℝ := expectation Q.distOperator ψ

end CSSCode
end TensorAndProj

/-! ### Section 2: Syndrome Eigenspace Decomposition and Eldar–Harrow Fact 17 Inequalities -/

section SyndromeDecomposition
variable {ρX ρZ ι : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ι]

private lemma pauliWeight_comm (u v : ι → ZMod 2) : pauliWeight u v = pauliWeight v u := by
  simp only [pauliWeight_def, or_comm]

namespace CSSCode

/-- The `Z`-syndrome projector onto computational basis states with $H_Z x = s_Z$. -/
def projZSyndrome (Q : CSSCode ρX ρZ ι) (sZ : ρZ → ZMod 2) : QubitSpace ι →ₗ[ℂ] QubitSpace ι where
  toFun ψ x := by classical exact if Q.hZ *ᵥ x = sZ then ψ x else 0
  map_add' φ ψ := by classical ext x; by_cases h : Q.hZ *ᵥ x = sZ <;> simp [h]
  map_smul' c ψ := by classical ext x; by_cases h : Q.hZ *ᵥ x = sZ <;> simp [h]

/-- Pointwise evaluation of `projZSyndrome`. -/
theorem projZSyndrome_apply (Q : CSSCode ρX ρZ ι) (sZ : ρZ → ZMod 2) (ψ : QubitSpace ι)
    (x : ι → ZMod 2) :
    Q.projZSyndrome sZ ψ x = by classical exact if Q.hZ *ᵥ x = sZ then ψ x else 0 := by rfl

/-- `projZSyndrome` forms a family of pairwise orthogonal idempotents. -/
theorem projZSyndrome_comp (Q : CSSCode ρX ρZ ι) (sZ sZ' : ρZ → ZMod 2) (ψ : QubitSpace ι) :
    Q.projZSyndrome sZ (Q.projZSyndrome sZ' ψ) = if sZ = sZ' then Q.projZSyndrome sZ ψ else 0 := by
  classical ext x; by_cases heq : sZ = sZ'
  · subst heq; by_cases h : Q.hZ *ᵥ x = sZ <;> simp [projZSyndrome_apply, h]
  · by_cases h1 : Q.hZ *ᵥ x = sZ <;> simp [projZSyndrome_apply, heq, h1]
/-- Resolution of the identity for `projZSyndrome`. -/
theorem sum_projZSyndrome [DecidableEq ρZ] (Q : CSSCode ρX ρZ ι) :
    ∑ sZ : ρZ → ZMod 2, Q.projZSyndrome sZ = LinearMap.id := by
  classical apply LinearMap.ext; intro ψ; ext x
  rw [LinearMap.sum_apply, Finset.sum_apply, LinearMap.id_apply]
  simp_rw [projZSyndrome_apply]; rw [Finset.sum_ite_eq Finset.univ (Q.hZ *ᵥ x)]; simp
/-- `projZSyndrome` is self-adjoint with respect to `innerProduct`. -/
theorem innerProduct_projZSyndrome_left (Q : CSSCode ρX ρZ ι) (sZ : ρZ → ZMod 2)
    (φ ψ : QubitSpace ι) :
    innerProduct (Q.projZSyndrome sZ φ) ψ = innerProduct φ (Q.projZSyndrome sZ ψ) := by
  classical rw [innerProduct_eq, innerProduct_eq]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [projZSyndrome_apply]; by_cases h : Q.hZ *ᵥ x = sZ <;> simp [h]
/-- `projZSyndrome` commutes with `pauliZ v`. -/
theorem projZSyndrome_pauliZ (Q : CSSCode ρX ρZ ι) (sZ : ρZ → ZMod 2) (v : ι → ZMod 2)
    (ψ : QubitSpace ι) : Q.projZSyndrome sZ (pauliZ v ψ) = pauliZ v (Q.projZSyndrome sZ ψ) := by
  classical ext x; simp only [projZSyndrome_apply, pauliZ_apply]
  by_cases h : Q.hZ *ᵥ x = sZ <;> simp [h]
/-- Equivariance of `projZSyndrome` under `pauliX u`. -/
theorem projZSyndrome_pauliX (Q : CSSCode ρX ρZ ι) (sZ : ρZ → ZMod 2) (u : ι → ZMod 2)
    (ψ : QubitSpace ι) :
    Q.projZSyndrome sZ (pauliX u ψ) = pauliX u (Q.projZSyndrome (sZ + Q.hZ *ᵥ u) ψ) := by
  classical ext x; simp only [projZSyndrome_apply, pauliX_apply, Matrix.mulVec_add]
  by_cases h : Q.hZ *ᵥ x = sZ
  · simp [h]
  · have h' : Q.hZ *ᵥ x + Q.hZ *ᵥ u ≠ sZ + Q.hZ *ᵥ u := fun heq ↦ h (add_right_cancel heq)
    simp [h, h']

/-- The `X`-syndrome projector obtained by Walsh–Hadamard conjugation of `Q.dual.projZSyndrome`. -/
def projXSyndrome (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2) : QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  walshHadamard.comp ((Q.dual.projZSyndrome sX).comp walshHadamard)
/-- `projXSyndrome` forms a family of pairwise orthogonal idempotents. -/
theorem projXSyndrome_comp (Q : CSSCode ρX ρZ ι) (sX sX' : ρX → ZMod 2) (ψ : QubitSpace ι) :
    Q.projXSyndrome sX (Q.projXSyndrome sX' ψ) = if sX = sX' then Q.projXSyndrome sX ψ else 0 := by
  simp only [projXSyndrome, LinearMap.comp_apply, walshHadamard_walshHadamard,
    Q.dual.projZSyndrome_comp]; split_ifs <;> simp
/-- Resolution of the identity for `projXSyndrome`. -/
theorem sum_projXSyndrome [DecidableEq ρX] (Q : CSSCode ρX ρZ ι) :
    ∑ sX : ρX → ZMod 2, Q.projXSyndrome sX = LinearMap.id := by
  apply LinearMap.ext; intro ψ; rw [LinearMap.sum_apply, LinearMap.id_apply]
  have hsum : (∑ sX : ρX → ZMod 2, Q.projXSyndrome sX ψ) =
      walshHadamard ((∑ sX : ρX → ZMod 2, Q.dual.projZSyndrome sX) (walshHadamard ψ)) := by
    rw [LinearMap.sum_apply, map_sum]; rfl
  rw [hsum, Q.dual.sum_projZSyndrome, LinearMap.id_apply, walshHadamard_walshHadamard]
/-- `projXSyndrome` is self-adjoint with respect to `innerProduct`. -/
theorem innerProduct_projXSyndrome_left (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2)
    (φ ψ : QubitSpace ι) :
    innerProduct (Q.projXSyndrome sX φ) ψ = innerProduct φ (Q.projXSyndrome sX ψ) := by
  simp only [projXSyndrome, LinearMap.comp_apply]
  rw [innerProduct_walshHadamard_left, Q.dual.innerProduct_projZSyndrome_left,
    ← innerProduct_walshHadamard_left]
/-- `projXSyndrome` commutes with `pauliX u`. -/
theorem projXSyndrome_pauliX (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2) (u : ι → ZMod 2)
    (ψ : QubitSpace ι) : Q.projXSyndrome sX (pauliX u ψ) = pauliX u (Q.projXSyndrome sX ψ) := by
  simp only [projXSyndrome, LinearMap.comp_apply, walshHadamard_pauliX,
    Q.dual.projZSyndrome_pauliZ, walshHadamard_pauliZ]
/-- Equivariance of `projXSyndrome` under `pauliZ v`. -/
theorem projXSyndrome_pauliZ (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2) (v : ι → ZMod 2)
    (ψ : QubitSpace ι) :
    Q.projXSyndrome sX (pauliZ v ψ) = pauliZ v (Q.projXSyndrome (sX + Q.hX *ᵥ v) ψ) := by
  simp only [projXSyndrome, LinearMap.comp_apply, walshHadamard_pauliZ,
    Q.dual.projZSyndrome_pauliX, dual_hZ, walshHadamard_pauliX]

private lemma projXSyndrome_eq_avg_pauliX [DecidableEq ρX] (Q : CSSCode ρX ρZ ι)
    (sX : ρX → ZMod 2) (ψ : QubitSpace ι) :
    Q.projXSyndrome sX ψ = ((1 / ((2 : ℂ) ^ Fintype.card ρX)) •
        ∑ a : ρX → ZMod 2, (-1 : ℂ) ^ (a ⬝ᵥ sX).val • pauliX (a ᵥ* Q.hX) ψ) := by
  classical
  have hwh : Q.dual.projZSyndrome sX (walshHadamard ψ) = (1 / ((2 : ℂ) ^ Fintype.card ρX)) •
        ∑ a : ρX → ZMod 2, (-1 : ℂ) ^ (a ⬝ᵥ sX).val • pauliZ (a ᵥ* Q.hX) (walshHadamard ψ) := by
    ext u; rw [Q.dual.projZSyndrome_apply, dual_hZ, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hsum : (∑ a : ρX → ZMod 2,
          ((-1 : ℂ) ^ (a ⬝ᵥ sX).val • pauliZ (a ᵥ* Q.hX) (walshHadamard ψ)) u) =
        (∑ a : ρX → ZMod 2, (-1 : ℂ) ^ (a ⬝ᵥ (Q.hX *ᵥ u + sX)).val) * walshHadamard ψ u := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, pauliZ_apply]
      rw [dotProduct_add, neg_one_pow_val_add, Matrix.dotProduct_mulVec]; ring
    rw [hsum, sum_neg_one_pow_dotProduct]
    have hiff : Q.hX *ᵥ u + sX = 0 ↔ Q.hX *ᵥ u = sX :=
      ⟨fun h ↦ funext fun r ↦ CharTwo.add_eq_zero.mp (congrFun h r),
        fun h ↦ by rw [h, bitvec_add_self]⟩
    simp only [hiff]; split_ifs
    · have hne : (2 : ℂ) ^ Fintype.card ρX ≠ 0 := pow_ne_zero _ two_ne_zero; field_simp [hne]
    · simp
  have hact := congrArg walshHadamard hwh
  simp only [map_smul, map_sum, walshHadamard_pauliZ, walshHadamard_walshHadamard] at hact
  exact hact
/-- `projXSyndrome sX` and `projZSyndrome sZ` commute for all `sX, sZ`. -/
theorem projXSyndrome_comm_projZSyndrome (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2)
    (sZ : ρZ → ZMod 2) (ψ : QubitSpace ι) :
    Q.projXSyndrome sX (Q.projZSyndrome sZ ψ) = Q.projZSyndrome sZ (Q.projXSyndrome sX ψ) := by
  classical
  rw [Q.projXSyndrome_eq_avg_pauliX, Q.projXSyndrome_eq_avg_pauliX, map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [map_smul]; congr 1
  have hc : a ᵥ* Q.hX ∈ Q.cZ :=
    Q.cXDual_le_cZ (by rw [cXDual_def]; exact Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩)
  rw [cZ_def] at hc; rw [Q.projZSyndrome_pauliX, Matrix.mem_checkedBy_iff.mp hc, add_zero]
/-- The joint CSS syndrome eigenspace projector $P_{s_X, s_Z} = P^X_{s_X} P^Z_{s_Z}$. -/
def syndromeProj (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2) (sZ : ρZ → ZMod 2) :
    QubitSpace ι →ₗ[ℂ] QubitSpace ι := (Q.projXSyndrome sX).comp (Q.projZSyndrome sZ)
/-- Joint syndrome projectors form pairwise orthogonal idempotents. -/
theorem syndromeProj_comp (Q : CSSCode ρX ρZ ι) (sX sX' : ρX → ZMod 2) (sZ sZ' : ρZ → ZMod 2)
    (ψ : QubitSpace ι) :
    Q.syndromeProj sX sZ (Q.syndromeProj sX' sZ' ψ) =
      if sX = sX' ∧ sZ = sZ' then Q.syndromeProj sX sZ ψ else 0 := by
  simp only [syndromeProj, LinearMap.comp_apply]
  rw [← Q.projXSyndrome_comm_projZSyndrome sX' sZ, Q.projXSyndrome_comp sX sX']
  by_cases hX : sX = sX'
  · subst hX; simp only [↓reduceIte, true_and]
    rw [Q.projXSyndrome_comm_projZSyndrome sX sZ, ← Q.projXSyndrome_comm_projZSyndrome sX sZ,
      Q.projZSyndrome_comp sZ sZ']; split_ifs <;> simp
  · simp [hX]
/-- Resolution of the identity for `syndromeProj`. -/
theorem sum_syndromeProj [DecidableEq ρX] [DecidableEq ρZ] (Q : CSSCode ρX ρZ ι) :
    ∑ sX : ρX → ZMod 2, ∑ sZ : ρZ → ZMod 2, Q.syndromeProj sX sZ = LinearMap.id := by
  apply LinearMap.ext; intro ψ; rw [LinearMap.sum_apply, LinearMap.id_apply]
  calc (∑ sX : ρX → ZMod 2, (∑ sZ : ρZ → ZMod 2, Q.syndromeProj sX sZ) ψ)
      = ∑ sX : ρX → ZMod 2, Q.projXSyndrome sX ((∑ sZ : ρZ → ZMod 2, Q.projZSyndrome sZ) ψ) := by
        refine Finset.sum_congr rfl fun sX _ ↦ ?_
        rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]; rfl
    _ = (∑ sX : ρX → ZMod 2, Q.projXSyndrome sX) ψ := by
        rw [Q.sum_projZSyndrome, LinearMap.id_apply, LinearMap.sum_apply]
    _ = ψ := by rw [Q.sum_projXSyndrome, LinearMap.id_apply]
/-- `syndromeProj` is self-adjoint with respect to `innerProduct`. -/
theorem innerProduct_syndromeProj_left (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2)
    (sZ : ρZ → ZMod 2) (φ ψ : QubitSpace ι) :
    innerProduct (Q.syndromeProj sX sZ φ) ψ = innerProduct φ (Q.syndromeProj sX sZ ψ) := by
  simp only [syndromeProj, LinearMap.comp_apply]
  rw [Q.innerProduct_projXSyndrome_left, Q.innerProduct_projZSyndrome_left,
    Q.projXSyndrome_comm_projZSyndrome]
/-- Equivariance of `syndromeProj` under `pauliX u (pauliZ v ·)`. -/
theorem syndromeProj_pauliXZ (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2) (sZ : ρZ → ZMod 2)
    (u v : ι → ZMod 2) (ψ : QubitSpace ι) :
    Q.syndromeProj sX sZ (pauliX u (pauliZ v ψ)) =
      pauliX u (pauliZ v (Q.syndromeProj (sX + Q.hX *ᵥ v) (sZ + Q.hZ *ᵥ u) ψ)) := by
  simp only [syndromeProj, LinearMap.comp_apply]
  rw [Q.projZSyndrome_pauliX, Q.projZSyndrome_pauliZ, Q.projXSyndrome_pauliX,
    Q.projXSyndrome_pauliZ]

/-- `Q.syndromeProj 0 0 ψ ∈ Q.codeSpace` for every state `ψ`. -/
theorem syndromeProj_zero_mem_codeSpace (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.syndromeProj 0 0 ψ ∈ Q.codeSpace := by
  classical
  rw [mem_codeSpace_iff]; refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
  · have hpx : pauliX (Q.hX.row r) (Q.syndromeProj 0 0 ψ) = Q.syndromeProj 0 0 ψ := by
      have hwh : walshHadamard (pauliX (Q.hX.row r) (Q.syndromeProj 0 0 ψ)) =
          walshHadamard (Q.syndromeProj 0 0 ψ) := by
        rw [walshHadamard_pauliX]; ext u
        simp only [syndromeProj, projXSyndrome, LinearMap.comp_apply, walshHadamard_walshHadamard,
          pauliZ_apply, Q.dual.projZSyndrome_apply, dual_hZ]
        split_ifs with hu
        · have hrow : Q.hX.row r ⬝ᵥ u = (Q.hX *ᵥ u) r := rfl; rw [hrow, hu]; simp
        · simp
      simpa using congrArg walshHadamard hwh
    simp [projX_def, hpx]
  · ext x; rw [Q.projZ_apply]
    simp only [syndromeProj, LinearMap.comp_apply, Q.projXSyndrome_comm_projZSyndrome,
      Q.projZSyndrome_apply]
    split_ifs with hs h0
    · exact absurd (by simp [h0]) hs
    all_goals simp
/-- `Q.syndromeProj 0 0` fixes every codeword `ψ ∈ Q.codeSpace`. -/
theorem syndromeProj_zero_of_mem_codeSpace (Q : CSSCode ρX ρZ ι) {ψ : QubitSpace ι}
    (hψ : ψ ∈ Q.codeSpace) : Q.syndromeProj 0 0 ψ = ψ := by
  classical
  have hZ : Q.projZSyndrome 0 ψ = ψ := by
    ext x; rw [Q.projZSyndrome_apply]; split_ifs with hx
    · rfl
    · exact (Q.eq_zero_of_notMem_cZ_of_mem_codeSpace hψ fun h ↦ by
        rw [cZ_def] at h; exact hx (Matrix.mem_checkedBy_iff.mp h)).symm
  have hX : Q.projXSyndrome 0 ψ = ψ := by
    rw [Q.projXSyndrome_eq_avg_pauliX]
    have hterm : ∀ a : ρX → ZMod 2,
        (-1 : ℂ) ^ (a ⬝ᵥ (0 : ρX → ZMod 2)).val • pauliX (a ᵥ* Q.hX) ψ = ψ := fun a ↦ by
      simp only [dotProduct_zero, ZMod.val_zero, pow_zero, one_smul]
      exact Q.pauliX_eq_self_of_mem_codeSpace hψ
        (by rw [cXDual_def]; exact Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, ZMod.card]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hne : (2 : ℂ) ^ Fintype.card ρX ≠ 0 := pow_ne_zero _ two_ne_zero
    have hmul : (1 / (2 : ℂ) ^ Fintype.card ρX) * ((2 ^ Fintype.card ρX : ℕ) : ℂ) = 1 := by
      push_cast; field_simp [hne]
    rw [hmul, one_smul]
  simp [syndromeProj, hZ, hX]
/-- For a codeword `ψ ∈ Q.codeSpace`, `Q.syndromeProj sX sZ ψ` vanishes unless `sX = 0 ∧ sZ = 0`. -/
theorem syndromeProj_of_mem_codeSpace (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2)
    (sZ : ρZ → ZMod 2) {ψ : QubitSpace ι} (hψ : ψ ∈ Q.codeSpace) :
    Q.syndromeProj sX sZ ψ = if sX = 0 ∧ sZ = 0 then ψ else 0 := by
  have h0 := Q.syndromeProj_zero_of_mem_codeSpace hψ; conv_lhs => rw [← h0]
  rw [Q.syndromeProj_comp]; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact h0
  · rfl

/-- Exact syndrome-projector decomposition of the `t`-fattening projector `Q.fatteningProj t`. -/
theorem fatteningProj_eq_sum_syndromeProj [DecidableEq ρX] [DecidableEq ρZ]
    (Q : CSSCode ρX ρZ ι) (t : ℕ) :
    Q.fatteningProj t = by
      classical
      exact ∑ p ∈ Finset.univ.filter (fun p : (ρX → ZMod 2) × (ρZ → ZMod 2) ↦
          ∃ u v : ι → ZMod 2, pauliWeight u v ≤ t ∧ Q.hX *ᵥ v = p.1 ∧ Q.hZ *ᵥ u = p.2),
        Q.syndromeProj p.1 p.2 := by
  classical
  let S : Finset ((ρX → ZMod 2) × (ρZ → ZMod 2)) := Finset.univ.filter fun p ↦
    ∃ u v : ι → ZMod 2, pauliWeight u v ≤ t ∧ Q.hX *ᵥ v = p.1 ∧ Q.hZ *ᵥ u = p.2
  let P : QubitSpace ι →ₗ[ℂ] QubitSpace ι := ∑ p ∈ S, Q.syndromeProj p.1 p.2
  symm; refine orthProj_unique (K := Q.fattening t) (P := P) ?_ ?_
  · intro ψ; rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun p hp ↦ ?_
    obtain ⟨u, v, hwt, hv, hu⟩ := (Finset.mem_filter.mp hp).2
    let φ := Q.syndromeProj p.1 p.2 ψ; let ψ₀ := pauliZ v (pauliX u φ)
    have hψ₀_mem : ψ₀ ∈ Q.codeSpace := by
      have hfix : Q.syndromeProj 0 0 ψ₀ = ψ₀ := by
        simp only [syndromeProj, LinearMap.comp_apply, ψ₀]
        rw [Q.projZSyndrome_pauliZ, Q.projZSyndrome_pauliX, zero_add, hu]
        have hZfix : Q.projZSyndrome p.2 φ = φ := by
          simp only [φ, syndromeProj, LinearMap.comp_apply]
          rw [← Q.projXSyndrome_comm_projZSyndrome, Q.projZSyndrome_comp]; simp
        rw [hZfix, Q.projXSyndrome_pauliZ, zero_add, hv, Q.projXSyndrome_pauliX]
        have hXfix : Q.projXSyndrome p.1 φ = φ := by
          simp only [φ, syndromeProj, LinearMap.comp_apply, Q.projXSyndrome_comp]; simp
        rw [hXfix]
      rw [← hfix]; exact Q.syndromeProj_zero_mem_codeSpace ψ₀
    rw [Q.fattening_eq_span_pauli]
    exact Submodule.subset_span ⟨ψ₀, hψ₀_mem, u, v, hwt, by simp [ψ₀, φ]⟩
  · have hfix : ∀ φ ∈ Q.fattening t, P φ = φ := by
      intro φ hφ; rw [Q.fattening_eq_span_pauli] at hφ
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy])
        (fun a x _ hx ↦ by rw [map_smul, hx]) hφ
      rintro _ ⟨ψ, hψ, u, v, hwt, rfl⟩; rw [LinearMap.sum_apply]
      have hp_mem : (Q.hX *ᵥ v, Q.hZ *ᵥ u) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hwt, rfl, rfl⟩
      have hterm : ∀ p : (ρX → ZMod 2) × (ρZ → ZMod 2),
          Q.syndromeProj p.1 p.2 (pauliX u (pauliZ v ψ)) =
            if p = (Q.hX *ᵥ v, Q.hZ *ᵥ u) then pauliX u (pauliZ v ψ) else 0 := fun p ↦ by
        rw [Q.syndromeProj_pauliXZ, Q.syndromeProj_of_mem_codeSpace _ _ hψ]
        have hiff : p.1 + Q.hX *ᵥ v = 0 ∧ p.2 + Q.hZ *ᵥ u = 0 ↔
            p = (Q.hX *ᵥ v, Q.hZ *ᵥ u) := by
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simp [bitvec_add_self]⟩
          ext r
          · exact CharTwo.add_eq_zero.mp (congrFun h1 r)
          · exact CharTwo.add_eq_zero.mp (congrFun h2 r)
        by_cases h1 : p.1 + Q.hX *ᵥ v = 0 ∧ p.2 + Q.hZ *ᵥ u = 0
        · simp [hiff.mp h1, bitvec_add_self]
        · simp [h1, mt hiff.mpr h1]
      simp_rw [hterm]; simp [hp_mem]
    intro ψ φ hφ
    have hsa : innerProduct (P ψ) φ = innerProduct ψ (P φ) := by
      simp only [P, LinearMap.sum_apply]; rw [innerProduct_sum_left, innerProduct_sum_right]
      exact Finset.sum_congr rfl fun p _ ↦ Q.innerProduct_syndromeProj_left p.1 p.2 ψ φ
    rw [innerProduct_sub_left, hsa, hfix φ hφ, sub_self]

private def jointSyndromeDist (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2) (sZ : ρZ → ZMod 2) : ℕ :=
  sInf {t : ℕ | ∃ u v : ι → ZMod 2, pauliWeight u v ≤ t ∧ Q.hX *ᵥ v = sX ∧ Q.hZ *ᵥ u = sZ}
private def zSyndromeDist (Q : CSSCode ρX ρZ ι) (sZ : ρZ → ZMod 2) : ℕ :=
  sInf {t : ℕ | ∃ u : ι → ZMod 2, hammingNorm u ≤ t ∧ Q.hZ *ᵥ u = sZ}
private lemma jointSyndromeDist_le_card (Q : CSSCode ρX ρZ ι) {sX : ρX → ZMod 2}
    {sZ : ρZ → ZMod 2} (hX : ∃ v : ι → ZMod 2, Q.hX *ᵥ v = sX)
    (hZ : ∃ u : ι → ZMod 2, Q.hZ *ᵥ u = sZ) : Q.jointSyndromeDist sX sZ ≤ Fintype.card ι := by
  obtain ⟨v, hv⟩ := hX; obtain ⟨u, hu⟩ := hZ
  refine Nat.sInf_le ⟨u, v, ?_, hv, hu⟩
  rw [pauliWeight_def]; exact (Finset.card_filter_le _ _).trans (by simp)
private lemma le_jointSyndromeDist_iff (Q : CSSCode ρX ρZ ι) {sX : ρX → ZMod 2}
    {sZ : ρZ → ZMod 2} (hX : ∃ v : ι → ZMod 2, Q.hX *ᵥ v = sX)
    (hZ : ∃ u : ι → ZMod 2, Q.hZ *ᵥ u = sZ) (t : ℕ) :
    Q.jointSyndromeDist sX sZ ≤ t ↔
      ∃ u v : ι → ZMod 2, pauliWeight u v ≤ t ∧ Q.hX *ᵥ v = sX ∧ Q.hZ *ᵥ u = sZ := by
  refine ⟨fun hle ↦ ?_, fun hex ↦ Nat.sInf_le hex⟩
  obtain ⟨v, hv⟩ := hX; obtain ⟨u, hu⟩ := hZ
  obtain ⟨u', v', hwt, hv', hu'⟩ := Nat.sInf_mem (⟨pauliWeight u v, u, v, le_rfl, hv, hu⟩ :
    {k : ℕ | ∃ u v : ι → ZMod 2, pauliWeight u v ≤ k ∧ Q.hX *ᵥ v = sX ∧ Q.hZ *ᵥ u = sZ}.Nonempty)
  exact ⟨u', v', hwt.trans hle, hv', hu'⟩

private lemma syndromeProj_eq_zero_of_unreach (Q : CSSCode ρX ρZ ι) {sX : ρX → ZMod 2}
    {sZ : ρZ → ZMod 2} (h : ¬((∃ v : ι → ZMod 2, Q.hX *ᵥ v = sX) ∧
      (∃ u : ι → ZMod 2, Q.hZ *ᵥ u = sZ))) :
    Q.syndromeProj sX sZ = 0 := by
  classical
  by_cases hZ : ∃ u : ι → ZMod 2, Q.hZ *ᵥ u = sZ
  · have hX : ¬∃ v : ι → ZMod 2, Q.hX *ᵥ v = sX := fun hx ↦ h ⟨hx, hZ⟩
    have hzero : Q.dual.projZSyndrome sX = 0 := by
      apply LinearMap.ext; intro φ; ext u; rw [Q.dual.projZSyndrome_apply, dual_hZ]
      have hne : Q.hX *ᵥ u ≠ sX := fun heq ↦ hX ⟨u, heq⟩
      simp [hne]
    apply LinearMap.ext; intro ψ; simp [syndromeProj, projXSyndrome, hzero]
  · have hzero : Q.projZSyndrome sZ = 0 := by
      apply LinearMap.ext; intro φ; ext y; rw [Q.projZSyndrome_apply]
      have hne : Q.hZ *ᵥ y ≠ sZ := fun heq ↦ hZ ⟨y, heq⟩
      simp [hne]
    apply LinearMap.ext; intro ψ; simp [syndromeProj, hzero]

private lemma expectation_syndromeProj (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2)
    (sZ : ρZ → ZMod 2) (ψ : QubitSpace ι) :
    expectation (Q.syndromeProj sX sZ) ψ = stateNormSq (Q.syndromeProj sX sZ ψ) := by
  rw [expectation_eq_re_innerProduct]
  have hidem : Q.syndromeProj sX sZ (Q.syndromeProj sX sZ ψ) = Q.syndromeProj sX sZ ψ := by
    rw [Q.syndromeProj_comp]; simp
  conv_lhs => rw [← hidem, ← Q.innerProduct_syndromeProj_left]
  exact re_innerProduct_self _

private lemma distExpectation_eq_sum_syndromeProj [DecidableEq ρX] [DecidableEq ρZ]
    (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.distExpectation ψ =
      ∑ p : (ρX → ZMod 2) × (ρZ → ZMod 2),
        (Q.jointSyndromeDist p.1 p.2 : ℝ) * stateNormSq (Q.syndromeProj p.1 p.2 ψ) := by
  classical
  let reach (p : (ρX → ZMod 2) × (ρZ → ZMod 2)) : Prop :=
    (∃ v : ι → ZMod 2, Q.hX *ᵥ v = p.1) ∧ (∃ u : ι → ZMod 2, Q.hZ *ᵥ u = p.2)
  have hdiff : ∀ t ∈ Finset.Icc 1 (Fintype.card ι),
      Q.fatteningProj t - Q.fatteningProj (t - 1) =
        ∑ p ∈ Finset.univ.filter (fun p : (ρX → ZMod 2) × (ρZ → ZMod 2) ↦
          reach p ∧ Q.jointSyndromeDist p.1 p.2 = t), Q.syndromeProj p.1 p.2 := fun t ht ↦ by
    rw [Q.fatteningProj_eq_sum_syndromeProj t, Q.fatteningProj_eq_sum_syndromeProj (t - 1)]
    have hsub :
        (Finset.univ.filter fun p : (ρX → ZMod 2) × (ρZ → ZMod 2) ↦
          ∃ u v : ι → ZMod 2, pauliWeight u v ≤ t - 1 ∧ Q.hX *ᵥ v = p.1 ∧ Q.hZ *ᵥ u = p.2) ⊆
        (Finset.univ.filter fun p : (ρX → ZMod 2) × (ρZ → ZMod 2) ↦
          ∃ u v : ι → ZMod 2, pauliWeight u v ≤ t ∧ Q.hX *ᵥ v = p.1 ∧ Q.hZ *ᵥ u = p.2) := by
      intro p hp; obtain ⟨u, v, hwt, hv, hu⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hwt.trans (Nat.sub_le t 1), hv, hu⟩
    rw [← Finset.sum_sdiff_eq_sub hsub]; congr 1; ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, v, hwt, hv, hu⟩, hnot⟩; have hr : reach p := ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
      refine ⟨hr, le_antisymm ((Q.le_jointSyndromeDist_iff hr.1 hr.2 t).mpr ⟨u, v, hwt, hv, hu⟩) ?_⟩
      by_contra hlt; push Not at hlt
      exact hnot ((Q.le_jointSyndromeDist_iff hr.1 hr.2 (t - 1)).mp (by omega))
    · rintro ⟨hr, heq⟩
      refine ⟨(Q.le_jointSyndromeDist_iff hr.1 hr.2 t).mp heq.le, fun hprev ↦ ?_⟩
      have hle' := (Q.le_jointSyndromeDist_iff hr.1 hr.2 (t - 1)).mpr hprev; omega
  have hop : Q.distOperator = ∑ p : (ρX → ZMod 2) × (ρZ → ZMod 2),
      (Q.jointSyndromeDist p.1 p.2 : ℂ) • Q.syndromeProj p.1 p.2 := by
    rw [distOperator, Finset.sum_congr rfl fun t ht ↦ by rw [hdiff t ht, Finset.smul_sum]]
    have hsum_eq :
        (∑ t ∈ Finset.Icc 1 (Fintype.card ι),
          ∑ p ∈ Finset.univ.filter (fun p : (ρX → ZMod 2) × (ρZ → ZMod 2) ↦
            reach p ∧ Q.jointSyndromeDist p.1 p.2 = t), (t : ℂ) • Q.syndromeProj p.1 p.2) =
        ∑ p ∈ Finset.univ.filter (fun p : (ρX → ZMod 2) × (ρZ → ZMod 2) ↦
            reach p ∧ 1 ≤ Q.jointSyndromeDist p.1 p.2),
          (Q.jointSyndromeDist p.1 p.2 : ℂ) • Q.syndromeProj p.1 p.2 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ ?_
      · intro ⟨t, p⟩ hx; simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢; exact ⟨hx.2.1, hx.2.2 ▸ hx.1.1⟩
      · intro ⟨t₁, p₁⟩ hx₁ ⟨t₂, p₂⟩ hx₂ hEq
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        dsimp at hEq; subst hEq; have ht : t₁ = t₂ := hx₁.2.2.symm.trans hx₂.2.2; subst ht; rfl
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨⟨Q.jointSyndromeDist p.1 p.2, p⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true]; exact ⟨⟨hp.2, Q.jointSyndromeDist_le_card hp.1.1 hp.1.2⟩, hp.1⟩
      · intro ⟨t, p⟩ hx; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx; rw [hx.2.2]
    rw [hsum_eq]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hnot
    by_cases hr : reach p
    · simp [Nat.lt_one_iff.mp (hnot hr)]
    · rw [Q.syndromeProj_eq_zero_of_unreach hr, smul_zero]
  rw [distExpectation, hop, expectation_eq]
  have hre : ∀ x : ι → ZMod 2,
      (starRingEnd ℂ (ψ x) * (∑ p : (ρX → ZMod 2) × (ρZ → ZMod 2),
          (Q.jointSyndromeDist p.1 p.2 : ℂ) • Q.syndromeProj p.1 p.2) ψ x).re =
        ∑ p : (ρX → ZMod 2) × (ρZ → ZMod 2), (Q.jointSyndromeDist p.1 p.2 : ℝ) *
          (starRingEnd ℂ (ψ x) * Q.syndromeProj p.1 p.2 ψ x).re := fun x ↦ by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hmul : starRingEnd ℂ (ψ x) * ((Q.jointSyndromeDist p.1 p.2 : ℂ) *
        Q.syndromeProj p.1 p.2 ψ x) = (Q.jointSyndromeDist p.1 p.2 : ℝ) *
        (starRingEnd ℂ (ψ x) * Q.syndromeProj p.1 p.2 ψ x) := by
      simp only [Complex.ofReal_natCast]; ring
    rw [hmul, Complex.re_ofReal_mul]
  simp_rw [hre]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ by
    rw [← Finset.mul_sum, ← expectation_eq, Q.expectation_syndromeProj]

/-- Nonnegativity of `Q.distExpectation ψ`. -/
theorem distExpectation_nonneg (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    0 ≤ Q.distExpectation ψ := by
  classical
  rw [Q.distExpectation_eq_sum_syndromeProj]
  refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  rw [stateNormSq_eq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma distExpectationZ_eq_sum_syndromeProj [DecidableEq ρX] [DecidableEq ρZ]
    (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.distExpectationZ ψ =
      ∑ p : (ρX → ZMod 2) × (ρZ → ZMod 2),
        (Q.zSyndromeDist p.2 : ℝ) * stateNormSq (Q.syndromeProj p.1 p.2 ψ) := by
  classical
  have hZ_on_syn : ∀ sZ : ρZ → ZMod 2, ∀ x : ι → ZMod 2, Q.hZ *ᵥ x = sZ →
      TauCeti.hammingDistInf x (Q.cZ : Set (ι → ZMod 2)) = Q.zSyndromeDist sZ := fun sZ x hx ↦ by
    apply le_antisymm
    · obtain ⟨u, hwt, hu⟩ := Nat.sInf_mem (⟨hammingNorm x, x, le_rfl, hx⟩ :
        {t : ℕ | ∃ u : ι → ZMod 2, hammingNorm u ≤ t ∧ Q.hZ *ᵥ u = sZ}.Nonempty)
      have hmem : x - u ∈ Q.cZ := by
        rw [cZ_def, Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, hx, hu, sub_self]
      refine (TauCeti.hammingDistInf_le hmem).trans ?_
      have hd : hammingDist x (x - u) = hammingNorm u := by
        simp only [hammingDist, hammingNorm, Pi.sub_apply]; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact not_congr ⟨fun (h : x i = x i - u i) ↦ sub_eq_self.mp h.symm,
          fun (h : u i = 0) ↦ (sub_eq_self.mpr h).symm⟩
      rw [hd]; exact hwt
    · obtain ⟨c, hc, hdist⟩ :=
        TauCeti.exists_mem_hammingDist_eq_hammingDistInf x ⟨0, Q.cZ.zero_mem⟩
      have hd : hammingNorm (x - c) = hammingDist x c := by
        simp only [hammingDist, hammingNorm, Pi.sub_apply]; congr 1; ext i; simp [sub_eq_zero]
      refine Nat.sInf_le ⟨x - c, (hd.trans hdist).le, ?_⟩
      rw [cZ_def] at hc; rw [Matrix.mulVec_sub, hx, Matrix.mem_checkedBy_iff.mp hc, sub_zero]
  have hsumZ : Q.distExpectationZ ψ =
      ∑ sZ : ρZ → ZMod 2, (Q.zSyndromeDist sZ : ℝ) * stateNormSq (Q.projZSyndrome sZ ψ) := by
    rw [Q.distExpectationZ_eq]
    have hsplit : ∀ sZ : ρZ → ZMod 2,
        (Q.zSyndromeDist sZ : ℝ) * stateNormSq (Q.projZSyndrome sZ ψ) =
          ∑ x : ι → ZMod 2, if Q.hZ *ᵥ x = sZ then
            (TauCeti.hammingDistInf x (Q.cZ : Set (ι → ZMod 2)) : ℝ) * ‖ψ x‖ ^ 2 else 0 :=
      fun sZ ↦ by
        rw [stateNormSq_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Q.projZSyndrome_apply]; split_ifs with hx
        · rw [hZ_on_syn sZ x hx]
        · simp
    simp_rw [hsplit]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_ite_eq Finset.univ (Q.hZ *ᵥ x)]; simp
  have hpyth : ∀ sZ : ρZ → ZMod 2, stateNormSq (Q.projZSyndrome sZ ψ) =
      ∑ sX : ρX → ZMod 2, stateNormSq (Q.syndromeProj sX sZ ψ) := fun sZ ↦ by
    have hdecomp : Q.projZSyndrome sZ ψ = ∑ sX : ρX → ZMod 2, Q.syndromeProj sX sZ ψ := by
      have hx := congrArg (fun T : QubitSpace ι →ₗ[ℂ] QubitSpace ι ↦ T (Q.projZSyndrome sZ ψ))
        Q.sum_projXSyndrome
      simpa [LinearMap.sum_apply, syndromeProj] using hx.symm
    have hinner : innerProduct (Q.projZSyndrome sZ ψ) (Q.projZSyndrome sZ ψ) =
        ∑ sX : ρX → ZMod 2, innerProduct (Q.syndromeProj sX sZ ψ) (Q.syndromeProj sX sZ ψ) := by
      conv_lhs => rw [hdecomp]
      rw [innerProduct_sum_left]; refine Finset.sum_congr rfl fun sX _ ↦ ?_
      rw [innerProduct_sum_right]
      have hterm : ∀ sX' : ρX → ZMod 2,
          innerProduct (Q.syndromeProj sX sZ ψ) (Q.syndromeProj sX' sZ ψ) =
            if sX' = sX then innerProduct (Q.syndromeProj sX sZ ψ) (Q.syndromeProj sX sZ ψ)
            else 0 := fun sX' ↦ by
        by_cases h : sX' = sX
        · subst h; simp
        · simp only [h, ↓reduceIte]; rw [Q.innerProduct_syndromeProj_left, Q.syndromeProj_comp]
          have hne : sX ≠ sX' := Ne.symm h; simp [hne, innerProduct_eq]
      rw [Finset.sum_congr rfl fun sX' _ ↦ hterm sX']; simp
    rw [← re_innerProduct_self, hinner, Complex.re_sum]
    exact Finset.sum_congr rfl fun sX _ ↦ re_innerProduct_self _
  rw [hsumZ, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun sZ _ ↦ by rw [hpyth sZ, Finset.mul_sum]

private lemma syndromeProj_walshHadamard (Q : CSSCode ρX ρZ ι) (sX : ρX → ZMod 2)
    (sZ : ρZ → ZMod 2) (ψ : QubitSpace ι) :
    Q.syndromeProj sX sZ (walshHadamard ψ) = walshHadamard (Q.dual.syndromeProj sZ sX ψ) := by
  have h1 : Q.projZSyndrome sZ (walshHadamard ψ) =
      walshHadamard (Q.dual.projXSyndrome sZ ψ) := by
    simp [projXSyndrome, dual_dual]
  have h2 : Q.projXSyndrome sX (walshHadamard (Q.dual.projXSyndrome sZ ψ)) =
      walshHadamard (Q.dual.projZSyndrome sX (Q.dual.projXSyndrome sZ ψ)) := by
    simp [projXSyndrome]
  simp only [syndromeProj, LinearMap.comp_apply]
  rw [h1, h2, Q.dual.projXSyndrome_comm_projZSyndrome]

/-- The true distance expectation is invariant under `walshHadamard` and dualizing `Q`. -/
theorem distExpectation_walshHadamard (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.distExpectation (walshHadamard ψ) = Q.dual.distExpectation ψ := by
  classical
  rw [Q.distExpectation_eq_sum_syndromeProj, Q.dual.distExpectation_eq_sum_syndromeProj]
  let e : ((ρX → ZMod 2) × (ρZ → ZMod 2)) ≃ ((ρZ → ZMod 2) × (ρX → ZMod 2)) := Equiv.prodComm _ _
  rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp [e]
  have hdist : Q.jointSyndromeDist p.2 p.1 = Q.dual.jointSyndromeDist p.1 p.2 := by
    unfold jointSyndromeDist; congr 1; ext t
    simp only [Set.mem_ofPred_eq, dual_hX, dual_hZ]
    constructor
    · rintro ⟨u, v, hwt, hv, hu⟩; exact ⟨v, u, (pauliWeight_comm v u).le.trans hwt, hu, hv⟩
    · rintro ⟨u, v, hwt, hv, hu⟩; exact ⟨v, u, (pauliWeight_comm v u).le.trans hwt, hu, hv⟩
  rw [hdist, Q.syndromeProj_walshHadamard, stateNormSq_walshHadamard]

/-- **Eldar–Harrow Fact 17 (Upper Bound)**: for every state `ψ : QubitSpace ι`, the true
fattening distance expectation is bounded above by the split CSS distance expectation:
$\langle \psi, D_Q \psi \rangle \le \langle \psi, (D_X + D_Z) \psi \rangle$. -/
theorem distExpectation_le_cssDistExpectation (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.distExpectation ψ ≤ Q.cssDistExpectation ψ := by
  classical
  have hX_sum : Q.distExpectationX ψ =
      ∑ p : (ρX → ZMod 2) × (ρZ → ZMod 2),
        (Q.dual.zSyndromeDist p.1 : ℝ) * stateNormSq (Q.syndromeProj p.1 p.2 ψ) := by
    rw [distExpectationX_def, Q.dual.distExpectationZ_eq_sum_syndromeProj]
    let e : ((ρZ → ZMod 2) × (ρX → ZMod 2)) ≃ ((ρX → ZMod 2) × (ρZ → ZMod 2)) :=
      Equiv.prodComm _ _
    rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp [e]
    rw [Q.dual.syndromeProj_walshHadamard, dual_dual, stateNormSq_walshHadamard]
  rw [Q.distExpectation_eq_sum_syndromeProj, cssDistExpectation_def, hX_sum,
    Q.distExpectationZ_eq_sum_syndromeProj, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_; rw [← add_mul]
  by_cases hr : (∃ v : ι → ZMod 2, Q.hX *ᵥ v = p.1) ∧ (∃ u : ι → ZMod 2, Q.hZ *ᵥ u = p.2)
  · have hnorm_nn : 0 ≤ stateNormSq (Q.syndromeProj p.1 p.2 ψ) := by
      rw [stateNormSq_eq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hnorm_nn; norm_cast
    obtain ⟨v0, hv0⟩ := hr.1; obtain ⟨u0, hu0⟩ := hr.2
    have hv0' : Q.dual.hZ *ᵥ v0 = p.1 := by rwa [dual_hZ]
    obtain ⟨v, hv_wt, hv_eq⟩ := Nat.sInf_mem (⟨hammingNorm v0, v0, le_rfl, hv0'⟩ :
      {t : ℕ | ∃ v : ι → ZMod 2, hammingNorm v ≤ t ∧ Q.dual.hZ *ᵥ v = p.1}.Nonempty)
    obtain ⟨u, hu_wt, hu_eq⟩ := Nat.sInf_mem (⟨hammingNorm u0, u0, le_rfl, hu0⟩ :
      {t : ℕ | ∃ u : ι → ZMod 2, hammingNorm u ≤ t ∧ Q.hZ *ᵥ u = p.2}.Nonempty)
    rw [dual_hZ] at hv_eq
    have hpw : pauliWeight u v ≤ hammingNorm u + hammingNorm v := by
      rw [pauliWeight_def, hammingNorm, hammingNorm]
      calc
        (Finset.univ.filter fun i : ι ↦ u i ≠ 0 ∨ v i ≠ 0).card
          = ((Finset.univ.filter fun i : ι ↦ u i ≠ 0) ∪
              (Finset.univ.filter fun i : ι ↦ v i ≠ 0)).card := by congr 1; ext i; simp
        _ ≤ (Finset.univ.filter fun i : ι ↦ u i ≠ 0).card +
              (Finset.univ.filter fun i : ι ↦ v i ≠ 0).card := Finset.card_union_le _ _
    have hwt : pauliWeight u v ≤ Q.dual.zSyndromeDist p.1 + Q.zSyndromeDist p.2 := by
      unfold zSyndromeDist; omega
    exact (Q.le_jointSyndromeDist_iff ⟨v0, hv0⟩ ⟨u0, hu0⟩ _).mpr ⟨u, v, hwt, hv_eq, hu_eq⟩
  · have h0 : Q.syndromeProj p.1 p.2 ψ = 0 := by rw [Q.syndromeProj_eq_zero_of_unreach hr]; rfl
    have hs0 : stateNormSq (Q.syndromeProj p.1 p.2 ψ) = 0 := by rw [h0, stateNormSq_eq]; simp
    rw [hs0, mul_zero, mul_zero]

private lemma distExpectationZ_le_distExpectation (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.distExpectationZ ψ ≤ Q.distExpectation ψ := by
  classical
  rw [Q.distExpectationZ_eq_sum_syndromeProj, Q.distExpectation_eq_sum_syndromeProj]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hr : (∃ v : ι → ZMod 2, Q.hX *ᵥ v = p.1) ∧ (∃ u : ι → ZMod 2, Q.hZ *ᵥ u = p.2)
  · have hnorm_nn : 0 ≤ stateNormSq (Q.syndromeProj p.1 p.2 ψ) := by
      rw [stateNormSq_eq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hnorm_nn; norm_cast
    obtain ⟨u, v, hwt, _, hu⟩ := (Q.le_jointSyndromeDist_iff hr.1 hr.2 _).mp le_rfl
    refine Nat.sInf_le ⟨u, le_trans ?_ hwt, hu⟩
    rw [hammingNorm, pauliWeight_def]
    exact Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact Or.inl hi
  · have h0 : Q.syndromeProj p.1 p.2 ψ = 0 := by rw [Q.syndromeProj_eq_zero_of_unreach hr]; rfl
    have hs0 : stateNormSq (Q.syndromeProj p.1 p.2 ψ) = 0 := by rw [h0, stateNormSq_eq]; simp
    rw [hs0, mul_zero, mul_zero]

/-- **Eldar–Harrow Fact 17 (Lower Bound)**: for every state `ψ : QubitSpace ι`, both the `X`- and
`Z`-sector distance expectations are bounded above by the true fattening distance expectation:
$\max(\langle \psi, D_X \psi \rangle, \langle \psi, D_Z \psi \rangle) \le
\langle \psi, D_Q \psi \rangle$. -/
theorem max_distExpectationX_distExpectationZ_le_distExpectation (Q : CSSCode ρX ρZ ι)
    (ψ : QubitSpace ι) :
    max (Q.distExpectationX ψ) (Q.distExpectationZ ψ) ≤ Q.distExpectation ψ := by
  refine max_le ?_ (Q.distExpectationZ_le_distExpectation ψ)
  rw [distExpectationX_def]
  have h := Q.dual.distExpectationZ_le_distExpectation (walshHadamard ψ)
  rwa [Q.dual.distExpectation_walshHadamard, dual_dual] at h

/-- On `cosetState Q x`, the true fattening distance expectation equals
$d_{\mathrm{H}}(x, C_Z) \cdot \|\mathrm{cosetState}\ Q\ x\|^2$. -/
theorem distExpectation_cosetState (Q : CSSCode ρX ρZ ι) (x : ι → ZMod 2) :
    Q.distExpectation (cosetState Q x) =
      (TauCeti.hammingDistInf x (Q.cZ : Set (ι → ZMod 2)) : ℝ) * stateNormSq (cosetState Q x) := by
  have hlo : Q.distExpectationZ (cosetState Q x) ≤ Q.distExpectation (cosetState Q x) :=
    (le_max_right _ _).trans (Q.max_distExpectationX_distExpectationZ_le_distExpectation _)
  have hhi : Q.distExpectation (cosetState Q x) ≤ Q.distExpectationZ (cosetState Q x) := by
    have h := Q.distExpectation_le_cssDistExpectation (cosetState Q x)
    rwa [cssDistExpectation_def, Q.distExpectationX_cosetState, zero_add] at h
  rw [le_antisymm hhi hlo, Q.distExpectationZ_cosetState]

end CSSCode
end SyndromeDecomposition

/-! ### Section 3: Quantum Locally Testable Codes (Definition 2.4) and Lemma 2.5 -/

section QuantumLTC
variable {ρX ρZ ι : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ι]

namespace CSSCode

/-- **Definition 2.4 (`main.tex:286`)**: operator-level quantum soundness `r` for the true
fattening distance operator $D_Q$ in cleared-denominator form:
$r \cdot (|\rho_X| + |\rho_Z|) \cdot \langle \psi, D_Q \psi \rangle \le
 |\iota| \cdot \sum_i \langle \psi, \Pi_i \psi \rangle$. -/
def HasOperatorSoundness (Q : CSSCode ρX ρZ ι) (r : ℝ) : Prop :=
  ∀ ψ : QubitSpace ι,
    r * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) * Q.distExpectation ψ ≤
      (Fintype.card ι : ℝ) * Q.totalCheckExpectation ψ
/-- Definitional expansion of `CSSCode.HasOperatorSoundness`. -/
theorem hasOperatorSoundness_def (Q : CSSCode ρX ρZ ι) (r : ℝ) :
    Q.HasOperatorSoundness r = (∀ ψ : QubitSpace ι,
      r * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) * Q.distExpectation ψ ≤
        (Fintype.card ι : ℝ) * Q.totalCheckExpectation ψ) := by rfl
/-- Equivalence characterization of `CSSCode.HasOperatorSoundness`. -/
@[simp, grind =] theorem hasOperatorSoundness_iff {Q : CSSCode ρX ρZ ι} {r : ℝ} :
    Q.HasOperatorSoundness r ↔ ∀ ψ : QubitSpace ι,
      r * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) * Q.distExpectation ψ ≤
        (Fintype.card ι : ℝ) * Q.totalCheckExpectation ψ := by rfl

/-- **Normalized fraction form of Definition 2.4 (`main.tex:286`)**: when `0 < |ρX| + |ρZ|` and
`0 < |ι|`, `Q.HasOperatorSoundness r` is equivalent to
$\frac{r}{|\iota|} \langle \psi, D_Q \psi \rangle \le
 \frac{1}{|\rho_X| + |\rho_Z|} \sum_i \langle \psi, \Pi_i \psi \rangle$ for all $\psi$. -/
theorem hasOperatorSoundness_iff_div {Q : CSSCode ρX ρZ ι} {r : ℝ}
    (hm : 0 < Fintype.card ρX + Fintype.card ρZ) (hι : 0 < Fintype.card ι) :
    Q.HasOperatorSoundness r ↔ ∀ ψ : QubitSpace ι,
      (r / (Fintype.card ι : ℝ)) * Q.distExpectation ψ ≤
        Q.totalCheckExpectation ψ / ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) := by
  have hm' : (0 : ℝ) < ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) := Nat.cast_pos.mpr hm
  have hι' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  rw [hasOperatorSoundness_iff]; refine forall_congr' fun ψ ↦ ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hι' hm']; ring_nf

/-- Monotonicity of `CSSCode.HasOperatorSoundness` in the soundness parameter `r`. -/
theorem HasOperatorSoundness.mono {Q : CSSCode ρX ρZ ι} {r₁ r₂ : ℝ}
    (h : Q.HasOperatorSoundness r₂) (hr : r₁ ≤ r₂) : Q.HasOperatorSoundness r₁ := fun ψ ↦
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
    (Q.distExpectation_nonneg ψ)).trans (h ψ)

/-- Quantum operator soundness is preserved under `Q.dual` via `walshHadamard`. -/
theorem HasOperatorSoundness.dual {Q : CSSCode ρX ρZ ι} {r : ℝ}
    (hOp : Q.HasOperatorSoundness r) : Q.dual.HasOperatorSoundness r := by
  intro ψ; have hψ := hOp (walshHadamard ψ)
  rw [Q.distExpectation_walshHadamard, Q.totalCheckExpectation_walshHadamard,
    add_comm (Fintype.card ρX) (Fintype.card ρZ)] at hψ
  exact hψ

/-- **Equivalence with split CSS operator soundness for `0 ≤ r`**: universally over all states `ψ`,
Definition 2.4 operator soundness with respect to $D_Q$ is equivalent to operator soundness with
respect to $D_X + D_Z$, even though $\langle \psi, D_Q \psi \rangle <
\langle \psi, (D_X + D_Z)\psi \rangle$ strictly on mixed $Y$-error states. -/
theorem hasOperatorSoundness_iff_cssDistExpectation {Q : CSSCode ρX ρZ ι} {r : ℝ} (hr : 0 ≤ r) :
    Q.HasOperatorSoundness r ↔ ∀ ψ : QubitSpace ι,
      r * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) * Q.cssDistExpectation ψ ≤
        (Fintype.card ι : ℝ) * Q.totalCheckExpectation ψ := by
  refine ⟨fun hOp ψ ↦ ?_, fun hCss ψ ↦ (mul_le_mul_of_nonneg_left
    (Q.distExpectation_le_cssDistExpectation ψ) (mul_nonneg hr (Nat.cast_nonneg _))).trans (hCss ψ)⟩
  have hZ_pt : ∀ x : ι → ZMod 2, r * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) *
      (TauCeti.hammingDistInf x (Q.cZ : Set (ι → ZMod 2)) : ℝ) ≤
      (Fintype.card ι : ℝ) * (hammingNorm (Q.hZ *ᵥ x) : ℝ) := fun x ↦ by
    have hψ := hOp (cosetState Q x)
    rw [Q.distExpectation_cosetState, totalCheckExpectation_def, Q.checkExpectationX_cosetState,
      zero_add, Q.checkExpectationZ_cosetState] at hψ
    exact le_of_mul_le_mul_right (by linarith) (Q.stateNormSq_cosetState_pos x)
  have hX_pt : ∀ u : ι → ZMod 2, r * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) *
      (TauCeti.hammingDistInf u (Q.cX : Set (ι → ZMod 2)) : ℝ) ≤
      (Fintype.card ι : ℝ) * (hammingNorm (Q.hX *ᵥ u) : ℝ) := fun u ↦ by
    have hψ := hOp.dual (cosetState Q.dual u)
    rw [Q.dual.distExpectation_cosetState, totalCheckExpectation_def,
      Q.dual.checkExpectationX_cosetState, zero_add, Q.dual.checkExpectationZ_cosetState,
      dual_cZ, dual_hZ, add_comm (Fintype.card ρZ) (Fintype.card ρX)] at hψ
    exact le_of_mul_le_mul_right (by linarith) (Q.dual.stateNormSq_cosetState_pos u)
  classical
  have hZ_sum : r * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) * Q.distExpectationZ ψ ≤
      (Fintype.card ι : ℝ) * Q.checkExpectationZ ψ := by
    rw [Q.distExpectationZ_eq, Q.checkExpectationZ_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (hZ_pt x) (sq_nonneg ‖ψ x‖); linarith
  have hX_sum : r * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) * Q.distExpectationX ψ ≤
      (Fintype.card ι : ℝ) * Q.checkExpectationX ψ := by
    rw [Q.distExpectationX_eq, Q.checkExpectationX_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (hX_pt u) (sq_nonneg ‖walshHadamard ψ u‖); linarith
  rw [cssDistExpectation_def, totalCheckExpectation_def]; linarith

/-- Componentwise CSS soundness `r`: both classical parity-check matrices $H_X$ and $H_Z$ have
classical soundness `r`. Unlike `CSSCode.HasOperatorSoundness` (Definition 2.4), this tests the
classical component codes separately rather than averaging $X$- and $Z$-checks. -/
def HasSoundness (Q : CSSCode ρX ρZ ι) (r : ℝ) : Prop :=
  Papers.arxiv_2209_11405.HasSoundness Q.hX r ∧ Papers.arxiv_2209_11405.HasSoundness Q.hZ r
/-- Definitional expansion of `CSSCode.HasSoundness`. -/
theorem hasSoundness_def (Q : CSSCode ρX ρZ ι) (r : ℝ) : Q.HasSoundness r =
    (Papers.arxiv_2209_11405.HasSoundness Q.hX r ∧
      Papers.arxiv_2209_11405.HasSoundness Q.hZ r) :=
  by rfl
/-- Equivalence characterization of `CSSCode.HasSoundness`. -/
@[simp, grind =] theorem hasSoundness_iff {Q : CSSCode ρX ρZ ι} {r : ℝ} : Q.HasSoundness r ↔
    Papers.arxiv_2209_11405.HasSoundness Q.hX r ∧ Papers.arxiv_2209_11405.HasSoundness Q.hZ r :=
  by rfl
/-- Both parity-check matrices $H_X$ and $H_Z$ of `Q` have row weights at most `w`. -/
def HasRowWeightLe (Q : CSSCode ρX ρZ ι) (w : ℕ) : Prop :=
  Papers.arxiv_2209_11405.HasRowWeightLe Q.hX w ∧ Papers.arxiv_2209_11405.HasRowWeightLe Q.hZ w
/-- Definitional expansion of `CSSCode.HasRowWeightLe`. -/
theorem hasRowWeightLe_def (Q : CSSCode ρX ρZ ι) (w : ℕ) : Q.HasRowWeightLe w =
    (Papers.arxiv_2209_11405.HasRowWeightLe Q.hX w ∧
      Papers.arxiv_2209_11405.HasRowWeightLe Q.hZ w) := by rfl
/-- Equivalence characterization of `CSSCode.HasRowWeightLe`. -/
@[simp, grind =] theorem hasRowWeightLe_iff {Q : CSSCode ρX ρZ ι} {w : ℕ} : Q.HasRowWeightLe w ↔
    Papers.arxiv_2209_11405.HasRowWeightLe Q.hX w ∧
      Papers.arxiv_2209_11405.HasRowWeightLe Q.hZ w := by rfl
/-- Both parity-check matrices $H_X$ and $H_Z$ of `Q` have locality at most `w`. -/
def HasLocalityLe (Q : CSSCode ρX ρZ ι) (w : ℕ) : Prop :=
  Papers.arxiv_2209_11405.HasLocalityLe Q.hX w ∧ Papers.arxiv_2209_11405.HasLocalityLe Q.hZ w
/-- Definitional expansion of `CSSCode.HasLocalityLe`. -/
theorem hasLocalityLe_def (Q : CSSCode ρX ρZ ι) (w : ℕ) : Q.HasLocalityLe w =
    (Papers.arxiv_2209_11405.HasLocalityLe Q.hX w ∧
      Papers.arxiv_2209_11405.HasLocalityLe Q.hZ w) := by rfl
/-- Equivalence characterization of `CSSCode.HasLocalityLe`. -/
@[simp, grind =] theorem hasLocalityLe_iff {Q : CSSCode ρX ρZ ι} {w : ℕ} : Q.HasLocalityLe w ↔
    Papers.arxiv_2209_11405.HasLocalityLe Q.hX w ∧
      Papers.arxiv_2209_11405.HasLocalityLe Q.hZ w := by rfl

/-- **Definition 2.4 (`main.tex:283–288`)**: a CSS quantum code `Q` is a quantum locally testable
code (QLTC) with soundness `r` and check weight `w` if all stabilizer generators have weight at
most `w` and `Q` has operator soundness `r` with respect to the true distance operator $D_Q$. -/
def IsQLTC (Q : CSSCode ρX ρZ ι) (r : ℝ) (w : ℕ) : Prop :=
  Q.HasRowWeightLe w ∧ Q.HasOperatorSoundness r
/-- Definitional expansion of `CSSCode.IsQLTC`. -/
theorem isQLTC_def (Q : CSSCode ρX ρZ ι) (r : ℝ) (w : ℕ) :
    Q.IsQLTC r w = (Q.HasRowWeightLe w ∧ Q.HasOperatorSoundness r) := by rfl
/-- Equivalence characterization of `CSSCode.IsQLTC`. -/
@[simp, grind =] theorem isQLTC_iff {Q : CSSCode ρX ρZ ι} {r : ℝ} {w : ℕ} :
    Q.IsQLTC r w ↔ Q.HasRowWeightLe w ∧ Q.HasOperatorSoundness r := by rfl
/-- **Definition 2.4 (LDPC variant)**: a CSS quantum code `Q` is an LDPC quantum locally testable
code with soundness `r` and locality `w` if both parity-check matrices have locality at most `w`
and `Q` has operator soundness `r` with respect to $D_Q$. -/
def IsLDPCQLTC (Q : CSSCode ρX ρZ ι) (r : ℝ) (w : ℕ) : Prop :=
  Q.HasLocalityLe w ∧ Q.HasOperatorSoundness r
/-- Definitional expansion of `CSSCode.IsLDPCQLTC`. -/
theorem isLDPCQLTC_def (Q : CSSCode ρX ρZ ι) (r : ℝ) (w : ℕ) :
    Q.IsLDPCQLTC r w = (Q.HasLocalityLe w ∧ Q.HasOperatorSoundness r) := by rfl
/-- Equivalence characterization of `CSSCode.IsLDPCQLTC`. -/
@[simp, grind =] theorem isLDPCQLTC_iff {Q : CSSCode ρX ρZ ι} {r : ℝ} {w : ℕ} :
    Q.IsLDPCQLTC r w ↔ Q.HasLocalityLe w ∧ Q.HasOperatorSoundness r := by rfl
/-- Every LDPC QLTC is a QLTC. -/
theorem IsLDPCQLTC.isQLTC {Q : CSSCode ρX ρZ ι} {r : ℝ} {w : ℕ} (h : Q.IsLDPCQLTC r w) :
    Q.IsQLTC r w := ⟨⟨(Papers.arxiv_2209_11405.hasLocalityLe_iff.mp h.1.1).1,
  (Papers.arxiv_2209_11405.hasLocalityLe_iff.mp h.1.2).1⟩, h.2⟩

/-- **Lemma 2.5 (Forward direction, general check counts)**: if `Q.hX` has classical soundness `rX`
and `Q.hZ` has classical soundness `rZ`, then for any `c` satisfying
$c (|\rho_X| + |\rho_Z|) \le \min(r_X |\rho_X|, r_Z |\rho_Z|)$, `Q` has quantum operator soundness
`c` with respect to the true distance operator $D_Q$. -/
theorem hasOperatorSoundness_of_hasSoundness {Q : CSSCode ρX ρZ ι} {rX rZ c : ℝ}
    (hX : Papers.arxiv_2209_11405.HasSoundness Q.hX rX)
    (hZ : Papers.arxiv_2209_11405.HasSoundness Q.hZ rZ)
    (hcX : c * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) ≤ rX * (Fintype.card ρX : ℝ))
    (hcZ : c * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) ≤ rZ * (Fintype.card ρZ : ℝ)) :
    Q.HasOperatorSoundness c := by
  intro ψ; by_cases hc : 0 ≤ c
  · have hstep := mul_le_mul_of_nonneg_left (Q.distExpectation_le_cssDistExpectation ψ)
      (mul_nonneg hc (Nat.cast_nonneg (Fintype.card ρX + Fintype.card ρZ)))
    have h1 := (mul_le_mul_of_nonneg_right hcX (Q.distExpectationX_nonneg ψ)).trans
      (Q.distExpectationX_le_checkExpectationX hX ψ)
    have h2 := (mul_le_mul_of_nonneg_right hcZ (Q.distExpectationZ_nonneg ψ)).trans
      (Q.distExpectationZ_le_checkExpectationZ hZ ψ)
    rw [cssDistExpectation_def] at hstep; rw [totalCheckExpectation_def]; linarith
  · have hneg : c * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) * Q.distExpectation ψ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc)
        (Nat.cast_nonneg _)) (Q.distExpectation_nonneg ψ)
    exact hneg.trans (mul_nonneg (Nat.cast_nonneg _) (Q.totalCheckExpectation_nonneg ψ))

/-- **Lemma 2.5 (Forward direction, equal check counts)**: if $|\rho_X| = |\rho_Z|$ and `Q` has
componentwise classical soundness `r`, then `Q` has quantum operator soundness `r / 2` with respect
to $D_Q$. -/
theorem hasOperatorSoundness_half_of_hasSoundness {Q : CSSCode ρX ρZ ι} {r : ℝ}
    (hcard : Fintype.card ρX = Fintype.card ρZ) (h : Q.HasSoundness r) :
    Q.HasOperatorSoundness (r / 2) := by
  refine Q.hasOperatorSoundness_of_hasSoundness h.1 h.2 ?_ ?_ <;> (push_cast; rw [hcard]; linarith)

/-- **Lemma 2.5 (Converse for $H_Z$)**: if `Q` has quantum operator soundness `r ≥ 0` with respect
to $D_Q$, then `Q.hZ` has classical soundness `r` (and hence also `r / 2`). -/
theorem hasSoundness_hZ_of_hasOperatorSoundness {Q : CSSCode ρX ρZ ι} {r : ℝ} (hr : 0 ≤ r)
    (hOp : Q.HasOperatorSoundness r) : Papers.arxiv_2209_11405.HasSoundness Q.hZ r := by
  rw [Papers.arxiv_2209_11405.hasSoundness_iff]; intro x
  have hψ := hOp (cosetState Q x)
  rw [Q.distExpectation_cosetState, totalCheckExpectation_def, Q.checkExpectationX_cosetState,
    zero_add, Q.checkExpectationZ_cosetState] at hψ
  have hcancel : r * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) *
      (TauCeti.hammingDistInf x (Q.cZ : Set (ι → ZMod 2)) : ℝ) ≤
      (Fintype.card ι : ℝ) * (hammingNorm (Q.hZ *ᵥ x) : ℝ) :=
    le_of_mul_le_mul_right (by linarith) (Q.stateNormSq_cosetState_pos x)
  have hcard : (Fintype.card ρZ : ℝ) ≤ ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left (Fintype.card ρZ) (Fintype.card ρX)
  have hle : r * (Fintype.card ρZ : ℝ) * (TauCeti.hammingDistInf x (Q.hZ.checkedBy :
      Set (ι → ZMod 2)) : ℝ) ≤ r * ((Fintype.card ρX + Fintype.card ρZ : ℕ) : ℝ) *
      (TauCeti.hammingDistInf x (Q.cZ : Set (ι → ZMod 2)) : ℝ) := by
    rw [cZ_def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hr) (Nat.cast_nonneg _)
  exact hle.trans hcancel

/-- **Lemma 2.5 (Converse for $H_X$)**: if `Q` has quantum operator soundness `r ≥ 0` with respect
to $D_Q$, then `Q.hX` has classical soundness `r` (and hence also `r / 2`). -/
theorem hasSoundness_hX_of_hasOperatorSoundness {Q : CSSCode ρX ρZ ι} {r : ℝ} (hr : 0 ≤ r)
    (hOp : Q.HasOperatorSoundness r) : Papers.arxiv_2209_11405.HasSoundness Q.hX r := by
  simpa [dual_hZ] using Q.dual.hasSoundness_hZ_of_hasOperatorSoundness hr hOp.dual

/-- **Lemma 2.5 (Combined converse)**: if `Q` has quantum operator soundness `r ≥ 0` with respect
to $D_Q$, then `Q` has componentwise classical soundness `r` and `r / 2`. -/
theorem hasSoundness_of_hasOperatorSoundness {Q : CSSCode ρX ρZ ι} {r : ℝ} (hr : 0 ≤ r)
    (hOp : Q.HasOperatorSoundness r) : Q.HasSoundness r ∧ Q.HasSoundness (r / 2) := by
  have hX := Q.hasSoundness_hX_of_hasOperatorSoundness hr hOp
  have hZ := Q.hasSoundness_hZ_of_hasOperatorSoundness hr hOp
  have hhalf : r / 2 ≤ r := by linarith
  exact ⟨⟨hX, hZ⟩, ⟨hX.mono hhalf, hZ.mono hhalf⟩⟩

end CSSCode

/-! #### Counterexample for Lemma 2.5 and Strict Separation of $D_Q$ -/

/-- The `2`-qubit CSS code $\mathrm{CSS}(H_0, H_0)$ with $H_X = H_Z = [1, 1]$. -/
def errataCounterexampleCSS : CSSCode (Fin 1) (Fin 1) (Fin 2) :=
  ⟨rep2ParityCheck, rep2ParityCheck, rep2ParityCheck_mul_transpose⟩
/-- The Bell-basis test state $|\psi^+\rangle = |01\rangle + |10\rangle$ on `Fin 2`. -/
def errataCounterexampleState : QubitSpace (Fin 2) := fun x ↦ if x 0 ≠ x 1 then 1 else 0
/-- The squared norm of `errataCounterexampleState` is `2`. -/
theorem stateNormSq_errataCounterexampleState : stateNormSq errataCounterexampleState = 2 := by
  rw [stateNormSq_eq]
  have h1 : ∀ x : Fin 2 → ZMod 2,
      ‖errataCounterexampleState x‖ ^ 2 = ((if x 0 ≠ x 1 then (1 : ℕ) else 0 : ℕ) : ℝ) :=
    fun x ↦ by unfold errataCounterexampleState; split_ifs <;> simp
  simp_rw [h1, ← Nat.cast_sum]
  have h2 : (∑ x : Fin 2 → ZMod 2, if x 0 ≠ x 1 then (1 : ℕ) else 0) = 2 := by decide
  rw [h2]; norm_num
/-- On `errataCounterexampleState`, the `Z`-check violation expectation is `2`. -/
theorem checkExpectationZ_errataCounterexampleState :
    errataCounterexampleCSS.checkExpectationZ errataCounterexampleState = 2 := by
  rw [errataCounterexampleCSS.checkExpectationZ_eq, ← stateNormSq_errataCounterexampleState,
    stateNormSq_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change (hammingNorm (rep2ParityCheck *ᵥ x) : ℝ) * ‖errataCounterexampleState x‖ ^ 2 =
    ‖errataCounterexampleState x‖ ^ 2
  rw [hammingNorm_rep2ParityCheck_mulVec]; unfold errataCounterexampleState
  by_cases h : x 0 = x 1 <;> simp [h]

/-- On `errataCounterexampleState`, the `Z`-sector distance expectation is `2`. -/
theorem distExpectationZ_errataCounterexampleState :
    errataCounterexampleCSS.distExpectationZ errataCounterexampleState = 2 := by
  rw [errataCounterexampleCSS.distExpectationZ_eq, ← stateNormSq_errataCounterexampleState,
    stateNormSq_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [CSSCode.cZ_def]
  change (TauCeti.hammingDistInf x (rep2ParityCheck.checkedBy : Set (Fin 2 → ZMod 2)) : ℝ) *
    ‖errataCounterexampleState x‖ ^ 2 = ‖errataCounterexampleState x‖ ^ 2
  rw [hammingDistInf_checkedBy_rep2ParityCheck]; unfold errataCounterexampleState
  by_cases h : x 0 = x 1 <;> simp [h]

/-- `pauliX (fun _ ↦ 1)` stabilizes `errataCounterexampleState = |01⟩ + |10⟩`. -/
theorem pauliX_one_errataCounterexampleState :
    pauliX (fun _ : Fin 2 ↦ (1 : ZMod 2)) errataCounterexampleState =
      errataCounterexampleState := by
  ext x; simp only [pauliX_apply, errataCounterexampleState]
  have h : x 0 + 1 ≠ x 1 + 1 ↔ x 0 ≠ x 1 := not_congr (add_left_inj (1 : ZMod 2)); simp [h]

/-- Outside `errataCounterexampleCSS.cX`, `walshHadamard errataCounterexampleState` vanishes. -/
theorem walshHadamard_errataCounterexampleState_eq_zero {u : Fin 2 → ZMod 2}
    (hu : u ∉ errataCounterexampleCSS.cX) : walshHadamard errataCounterexampleState u = 0 := by
  rw [CSSCode.cX_def] at hu
  have hu' : u 0 ≠ u 1 := fun h ↦ hu ((mem_checkedBy_rep2ParityCheck_iff u).mpr h)
  have hwh := congrFun (congrArg walshHadamard pauliX_one_errataCounterexampleState) u
  rw [walshHadamard_pauliX, pauliZ_apply] at hwh
  have hdot : ∀ v : Fin 2 → ZMod 2, v 0 ≠ v 1 →
      ((fun _ : Fin 2 ↦ (1 : ZMod 2)) ⬝ᵥ v).val = 1 := by decide
  rw [hdot u hu', pow_one, neg_one_mul] at hwh; exact CharZero.eq_neg_self_iff.mp hwh.symm

/-- On `errataCounterexampleState`, the `X`-check violation expectation is `0`. -/
theorem checkExpectationX_errataCounterexampleState :
    errataCounterexampleCSS.checkExpectationX errataCounterexampleState = 0 := by
  rw [errataCounterexampleCSS.checkExpectationX_eq]; refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : u ∈ errataCounterexampleCSS.cX
  · rw [CSSCode.cX_def] at hu
    have hu0 : errataCounterexampleCSS.hX *ᵥ u = 0 := Matrix.mem_checkedBy_iff.mp hu; simp [hu0]
  · simp [walshHadamard_errataCounterexampleState_eq_zero hu]

/-- On `errataCounterexampleState`, the `X`-sector distance expectation is `0`. -/
theorem distExpectationX_errataCounterexampleState :
    errataCounterexampleCSS.distExpectationX errataCounterexampleState = 0 := by
  rw [errataCounterexampleCSS.distExpectationX_eq]; refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : u ∈ errataCounterexampleCSS.cX
  · simp [TauCeti.hammingDistInf_eq_zero_of_mem hu]
  · simp [walshHadamard_errataCounterexampleState_eq_zero hu]

/-- On `errataCounterexampleState`, the true fattening distance expectation is `2`. -/
theorem distExpectation_errataCounterexampleState :
    errataCounterexampleCSS.distExpectation errataCounterexampleState = 2 := by
  have hlo : errataCounterexampleCSS.distExpectationZ errataCounterexampleState ≤
      errataCounterexampleCSS.distExpectation errataCounterexampleState :=
    (le_max_right _ _).trans
      (errataCounterexampleCSS.max_distExpectationX_distExpectationZ_le_distExpectation _)
  have hhi : errataCounterexampleCSS.distExpectation errataCounterexampleState ≤
      errataCounterexampleCSS.cssDistExpectation errataCounterexampleState :=
    errataCounterexampleCSS.distExpectation_le_cssDistExpectation _
  rw [CSSCode.cssDistExpectation_def, distExpectationX_errataCounterexampleState,
    distExpectationZ_errataCounterexampleState, zero_add] at hhi
  rw [distExpectationZ_errataCounterexampleState] at hlo; exact le_antisymm hhi hlo

/-- **Counterexample for Lemma 2.5**:
On `ι = Fin 2`, `ρX = ρZ = Fin 1`, with `H_X = H_Z = [1, 1]`, we have $H_X H_Z^T = 0$ and both
$H_X$ and $H_Z$ have classical soundness `2`, yet for $|\psi^+\rangle = |01\rangle + |10\rangle$,
the normalized total-check average is `1 / 2` while the normalized true distance expectation
$\langle \psi^+, D_Q \psi^+ \rangle / \|\psi^+\|^2$ is `1`, so `errataCounterexampleCSS`
satisfies the sharp quantum operator soundness bound `2 / 2 = 1` and strictly refutes unhalved
quantum operator soundness `2`. -/
theorem errata_lemma_fact17_counterexample :
    rep2ParityCheck * rep2ParityCheckᵀ = 0 ∧
      errataCounterexampleCSS.HasSoundness 2 ∧
      errataCounterexampleCSS.HasOperatorSoundness (2 / 2) ∧
      (1 / 2 : ℝ) *
          errataCounterexampleCSS.totalCheckExpectation errataCounterexampleState /
          stateNormSq errataCounterexampleState = 1 / 2 ∧
      errataCounterexampleCSS.distExpectation errataCounterexampleState /
          stateNormSq errataCounterexampleState = 1 ∧
      ¬ errataCounterexampleCSS.HasOperatorSoundness 2 := by
  have hsound : errataCounterexampleCSS.HasSoundness 2 :=
    ⟨hasSoundness_rep2ParityCheck, hasSoundness_rep2ParityCheck⟩
  have htot : errataCounterexampleCSS.totalCheckExpectation errataCounterexampleState = 2 := by
    simp [CSSCode.totalCheckExpectation_def, checkExpectationX_errataCounterexampleState,
      checkExpectationZ_errataCounterexampleState]
  have hdist : errataCounterexampleCSS.distExpectation errataCounterexampleState = 2 :=
    distExpectation_errataCounterexampleState
  refine ⟨errataCounterexampleCSS.comm, hsound,
    errataCounterexampleCSS.hasOperatorSoundness_half_of_hasSoundness rfl hsound, ?_, ?_, ?_⟩
  · rw [htot, stateNormSq_errataCounterexampleState]; norm_num
  · rw [hdist, stateNormSq_errataCounterexampleState]; norm_num
  · intro hOp; have hψ := hOp errataCounterexampleState; rw [hdist, htot] at hψ; norm_num at hψ

/-- The singlet Bell state $|\Psi^-\rangle = |01\rangle - |10\rangle$ on `Fin 2`, obtained by
applying a weight-`1` Pauli $Y$-error ($X_0 Z_0$) to the codespace state $|00\rangle + |11\rangle$
of `errataCounterexampleCSS`. -/
def bellPsiMinus : QubitSpace (Fin 2) :=
  fun x ↦ if x 0 ≠ x 1 then (if x 0 = 0 then 1 else -1) else 0

/-- **Strict separation witness**: on the weight-`1` $Y$-error Bell state `bellPsiMinus`, the true
fattening distance expectation $\langle \Psi^-, D_Q \Psi^- \rangle = 2$ is strictly smaller than
the split CSS distance expectation $\langle \Psi^-, (D_X + D_Z) \Psi^- \rangle = 4$. -/
theorem errataCounterexampleCSS_distExpectation_lt_cssDistExpectation :
    errataCounterexampleCSS.distExpectation bellPsiMinus = 2 ∧
      errataCounterexampleCSS.cssDistExpectation bellPsiMinus = 4 ∧
      errataCounterexampleCSS.distExpectation bellPsiMinus <
        errataCounterexampleCSS.cssDistExpectation bellPsiMinus := by
  have hnorm : stateNormSq bellPsiMinus = 2 := by
    rw [stateNormSq_eq]
    have h1 : ∀ x : Fin 2 → ZMod 2,
        ‖bellPsiMinus x‖ ^ 2 = ((if x 0 ≠ x 1 then (1 : ℕ) else 0 : ℕ) : ℝ) := fun x ↦ by
      unfold bellPsiMinus; split_ifs <;> simp
    simp_rw [h1, ← Nat.cast_sum]
    have h2 : (∑ x : Fin 2 → ZMod 2, if x 0 ≠ x 1 then (1 : ℕ) else 0) = 2 := by decide
    rw [h2]; norm_num
  have hwh : walshHadamard bellPsiMinus = -bellPsiMinus := by
    ext u; rw [walshHadamard_apply, Pi.neg_apply]
    have hsqrt : (Real.sqrt (2 ^ Fintype.card (Fin 2)) : ℂ) = 2 := by
      rw [Fintype.card_fin, Real.sqrt_sq (by norm_num)]; norm_num
    rw [hsqrt]
    have huniv : (Finset.univ : Finset (Fin 2 → ZMod 2)) =
        {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
    have hsum : (∑ x : Fin 2 → ZMod 2, (-1 : ℂ) ^ (u ⬝ᵥ x).val * bellPsiMinus x) =
        (-1 : ℂ) ^ (u 1).val - (-1 : ℂ) ^ (u 0).val := by
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h00 : bellPsiMinus ![0, 0] = 0 := by unfold bellPsiMinus; simp
      have h11 : bellPsiMinus ![1, 1] = 0 := by unfold bellPsiMinus; simp
      have h01 : bellPsiMinus ![0, 1] = 1 := by unfold bellPsiMinus; simp
      have h10 : bellPsiMinus ![1, 0] = -1 := by unfold bellPsiMinus; simp
      have hd01 : u ⬝ᵥ ![0, 1] = u 1 := by simp [dotProduct, Fin.sum_univ_two]
      have hd10 : u ⬝ᵥ ![1, 0] = u 0 := by simp [dotProduct, Fin.sum_univ_two]
      rw [h00, h11, h01, h10, hd01, hd10]; ring
    rw [hsum]
    rcases zmod2_cases (u 0) with h0 | h0 <;> rcases zmod2_cases (u 1) with h1 | h1 <;>
      simp [bellPsiMinus, h0, h1, ZMod.val_one] <;> norm_num
  have hdistZ : errataCounterexampleCSS.distExpectationZ bellPsiMinus = 2 := by
    rw [errataCounterexampleCSS.distExpectationZ_eq, ← hnorm, stateNormSq_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [CSSCode.cZ_def]
    change (TauCeti.hammingDistInf x (rep2ParityCheck.checkedBy : Set (Fin 2 → ZMod 2)) : ℝ) *
      ‖bellPsiMinus x‖ ^ 2 = ‖bellPsiMinus x‖ ^ 2
    rw [hammingDistInf_checkedBy_rep2ParityCheck]; unfold bellPsiMinus
    by_cases h : x 0 = x 1 <;> simp [h]
  have hcss : errataCounterexampleCSS.cssDistExpectation bellPsiMinus = 4 := by
    have hdistX : errataCounterexampleCSS.distExpectationX bellPsiMinus = 2 := by
      rw [errataCounterexampleCSS.distExpectationX_eq, hwh]
      have heq : (∑ u : Fin 2 → ZMod 2, (TauCeti.hammingDistInf u (errataCounterexampleCSS.cX :
          Set (Fin 2 → ZMod 2)) : ℝ) * ‖(-bellPsiMinus) u‖ ^ 2) =
          errataCounterexampleCSS.distExpectationZ bellPsiMinus := by
        rw [errataCounterexampleCSS.distExpectationZ_eq]
        exact Finset.sum_congr rfl fun u _ ↦ by
          simp [Pi.neg_apply, errataCounterexampleCSS, CSSCode.cX_def, CSSCode.cZ_def]
      rw [heq, hdistZ]
    rw [CSSCode.cssDistExpectation_def, hdistX, hdistZ]; norm_num
  have hmem1 : bellPsiMinus ∈ errataCounterexampleCSS.fattening 1 := by
    rw [errataCounterexampleCSS.fattening_eq_span_pauli]
    let ψ₀ : QubitSpace (Fin 2) := fun x ↦ if x 0 = x 1 then -1 else 0
    have hψ₀_mem : ψ₀ ∈ errataCounterexampleCSS.codeSpace := by
      rw [CSSCode.mem_codeSpace_iff]; refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
      · ext x; simp only [CSSCode.projX_def, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.id_apply, Pi.smul_apply, Pi.sub_apply, pauliX_apply, Pi.zero_apply,
          smul_eq_zero]
        right; rw [sub_eq_zero]
        have hrow : errataCounterexampleCSS.hX.row r = fun _ ↦ 1 := by
          ext i; simp [errataCounterexampleCSS, Matrix.row_apply]
        rw [hrow]; simp only [ψ₀, Pi.add_apply]
        have hiff : x 0 + 1 = x 1 + 1 ↔ x 0 = x 1 := add_left_inj (1 : ZMod 2)
        simp [hiff]
      · ext x; rw [errataCounterexampleCSS.projZ_apply]
        have hm : (errataCounterexampleCSS.hZ *ᵥ x) s = x 0 + x 1 := by
          simp [errataCounterexampleCSS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hm]; by_cases hx : x 0 = x 1
        · simp [hx, CharTwo.add_self_eq_zero]
        · simp [ψ₀, hx]
    let u0 : Fin 2 → ZMod 2 := ![1, 0]
    have hwt : pauliWeight u0 u0 ≤ 1 := by rw [pauliWeight_def]; decide
    have heq : bellPsiMinus = pauliX u0 (pauliZ u0 ψ₀) := by
      ext x; rw [pauliX_apply, pauliZ_apply]
      have hdot : u0 ⬝ᵥ (x + u0) = x 0 + 1 := by simp [u0, dotProduct, Fin.sum_univ_two]
      have hu0_0 : u0 0 = 1 := rfl; have hu0_1 : u0 1 = 0 := rfl
      rw [hdot]; simp only [bellPsiMinus, ψ₀, Pi.add_apply, hu0_0, hu0_1, add_zero]
      rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;>
        simp [h0, h1, ZMod.val_one, CharTwo.add_self_eq_zero]
    exact Submodule.subset_span ⟨ψ₀, hψ₀_mem, u0, u0, hwt, heq⟩
  have horth0 : errataCounterexampleCSS.fatteningProj 0 bellPsiMinus = 0 := by
    let p0 := errataCounterexampleCSS.fatteningProj 0 bellPsiMinus
    have hmem0 : p0 ∈ errataCounterexampleCSS.codeSpace := by
      rw [← errataCounterexampleCSS.fattening_zero]; exact orthProj_mem _ _
    have hzero_ip : innerProduct bellPsiMinus p0 = 0 := by
      rw [innerProduct_eq]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x 0 = x 1
      · simp [bellPsiMinus, hx]
      · have hx_not : x ∉ errataCounterexampleCSS.cZ := fun h ↦ by
          rw [CSSCode.cZ_def] at h; exact hx ((mem_checkedBy_rep2ParityCheck_iff x).mp h)
        rw [errataCounterexampleCSS.eq_zero_of_notMem_cZ_of_mem_codeSpace hmem0 hx_not, mul_zero]
    have hdecomp : innerProduct bellPsiMinus p0 =
        innerProduct (bellPsiMinus - p0) p0 + innerProduct p0 p0 := by
      rw [← innerProduct_add_left, sub_add_cancel]
    have hsub0 : innerProduct (bellPsiMinus - p0) p0 = 0 :=
      innerProduct_sub_orthProj_eq_zero _ _ (orthProj_mem _ _)
    rw [hdecomp, hsub0, zero_add] at hzero_ip
    exact eq_zero_of_innerProduct_self_eq_zero hzero_ip
  have hproj1 : errataCounterexampleCSS.fatteningProj 1 bellPsiMinus = bellPsiMinus :=
    orthProj_eq_self_of_mem hmem1
  have hproj2 : errataCounterexampleCSS.fatteningProj 2 bellPsiMinus = bellPsiMinus :=
    orthProj_eq_self_of_mem (errataCounterexampleCSS.fattening_mono (by norm_num : 1 ≤ 2) hmem1)
  have hdistOp : errataCounterexampleCSS.distOperator bellPsiMinus = bellPsiMinus := by
    rw [CSSCode.distOperator, Fintype.card_fin]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc]; simp [horth0, hproj1, hproj2]
  have hdist : errataCounterexampleCSS.distExpectation bellPsiMinus = 2 := by
    rw [CSSCode.distExpectation, expectation_eq_re_innerProduct, hdistOp, re_innerProduct_self,
      hnorm]
  exact ⟨hdist, hcss, by linarith⟩

end QuantumLTC

end Papers.arxiv_2209_11405
