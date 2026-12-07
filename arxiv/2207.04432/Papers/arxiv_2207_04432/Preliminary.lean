/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Zhou, Yilan Tan, Limeng Xia, "Simple
   weight modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$", arXiv:2207.04432,
   https://arxiv.org/abs/2207.04432, DOI: https://doi.org/10.1142/s0219498824502347. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Gl2Eval
public import PaperLib.Algebra.QuantumGroup.Yangian.Representation
public import PaperLib.Algebra.QuantumGroup.Yangian.Sl2Coproduct
public import PaperLib.Algebra.QuantumGroup.Yangian.Sl2Eval
public import PaperLib.Algebra.QuantumGroup.Yangian.Sl2Weight
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.Lie.Sl2.Embedding

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Preliminaries on $\mathrm{Y}(\mathfrak{sl}_{2})$ and Its Weight Modules

This module formalizes Section 2 of Zhou, Tan, and Xia,
*"Simple weight modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$"* (`arXiv:2207.04432`)
on top of the canonical `Yangian` library:

- Definition 2.1 (`def2_1_relations`): Drinfeld generators `sl2E`, `sl2F`, `sl2H` and defining
  relations of $\mathrm{Y}(\mathfrak{sl}_{2})$ over $\mathbb{C}$.
- Lemma 2.2 (`lemma2_2_coproduct`): Low-degree coproduct formulas for `sl2Coproduct` on
  $H_0, H_1, X_0^{\pm}, X_1^{\pm}$.
- Corollary 2.3 (`corollary2_3_sl2Triple`, `corollary23Sl2Equiv`): The standard
  $\mathfrak{sl}_{2}$-triple $(H_0, X_0^+, X_0^-)$ and Lie algebra isomorphism
  $\mathfrak{sl}_2(\mathbb{C}) \simeq_{\mathrm{Lie}} \langle H_0, X_0^+, X_0^- \rangle$.
- Lemma 2.4 (`lemma2_4_step_xPlus`, `lemma2_4_step_xMinus`, `lemma2_4_h_eq`,
  `lemma2_4_adjoin_lowGenerators`): Generation of $\mathrm{Y}(\mathfrak{sl}_{2})$ by
  $X_0^{\pm}, H_0, H_1$.
- Definition 2.5 (`IsHighestWeightModule`, `IsLowestWeightModule`, `vermaGen_sl2_ne_zero`,
  `vermaHomSl2`, `vermaHom_sl2_surjective`): Highest/lowest weight modules and Verma modules
  $M(\mu(u))$.
- Lemma 2.6 (`lemma2_6_fundEvalModule`) & Corollary 2.7 (`corollary2_7_w1a`): Evaluation modules
  $W_m(a)$ (`Sl2EvalModule m a`) and $W_1(a)$.
- Definition 2.8 & Lemma 2.9 (`lemma2_9_h_mem`, `lemma2_9_xPlus_mem`, `lemma2_9_xMinus_mem`):
  Weight modules `IsSl2WeightModule` and weight-space shifts along `sl2WeightSpace`.
- Section 2–5 shared helpers: `aCoeff`, `sl2Casimir`, and `IsSl2DenseBasis` (for Lemma 2.10).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2207_04432

open Yangian

/-- Associative-ring commutator `[a, b] = a * b - b * a`. -/
def bracket {A : Type*} [Ring A] (a b : A) : A :=
  a * b - b * a

theorem bracket_def {A : Type*} [Ring A] (a b : A) : bracket a b = a * b - b * a := by rfl

section Section2Basics

/-- **Definition 2.1**: Defining Drinfeld relations of $\mathrm{Y}(\mathfrak{sl}_{2})$
over $\mathbb{C}$. -/
theorem def2_1_relations (k l : ℕ) :
    bracket (sl2H k) (sl2H l) = 0 ∧
    bracket (sl2H 0) (sl2E k) = (2 : ℂ) • sl2E k ∧
    bracket (sl2H 0) (sl2F k) = -((2 : ℂ) • sl2F k) ∧
    bracket (sl2E k) (sl2F l) = sl2H (k + l) ∧
    bracket (sl2H (k + 1)) (sl2E l) - bracket (sl2H k) (sl2E (l + 1)) =
      sl2H k * sl2E l + sl2E l * sl2H k ∧
    bracket (sl2H (k + 1)) (sl2F l) - bracket (sl2H k) (sl2F (l + 1)) =
      -(sl2H k * sl2F l + sl2F l * sl2H k) ∧
    bracket (sl2E (k + 1)) (sl2E l) - bracket (sl2E k) (sl2E (l + 1)) =
      sl2E k * sl2E l + sl2E l * sl2E k ∧
    bracket (sl2F (k + 1)) (sl2F l) - bracket (sl2F k) (sl2F (l + 1)) =
      -(sl2F k * sl2F l + sl2F l * sl2F k) := by
  refine ⟨sub_eq_zero.mpr (sl2H_comm k l), sl2H_zero_comm_sl2E k, ?_, sl2E_comm_sl2F k l,
    sl2H_succ_comm_sl2E k l, sl2H_succ_comm_sl2F k l, sl2E_succ_comm_sl2E k l,
    sl2F_succ_comm_sl2F k l⟩
  rw [bracket_def, sl2H_zero_comm_sl2F k, neg_smul]

/-- **Lemma 2.2** (Chari–Pressley): Coproduct $\Delta$ of $\mathrm{Y}(\mathfrak{sl}_{2})$
on the low-degree generators $H_0, H_1, X_0^+, X_1^+, X_0^-, X_1^-$. -/
theorem lemma2_2_coproduct :
    sl2Coproduct (sl2H 0) = sl2H 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2H 0 ∧
    sl2Coproduct (sl2H 1) =
      sl2H 1 ⊗ₜ[ℂ] 1 + sl2H 0 ⊗ₜ[ℂ] sl2H 0 + 1 ⊗ₜ[ℂ] sl2H 1 -
        (2 : ℂ) • (sl2F 0 ⊗ₜ[ℂ] sl2E 0) ∧
    sl2Coproduct (sl2E 0) = sl2E 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2E 0 ∧
    sl2Coproduct (sl2E 1) =
      sl2E 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2E 1 + sl2H 0 ⊗ₜ[ℂ] sl2E 0 ∧
    sl2Coproduct (sl2F 0) = sl2F 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2F 0 ∧
    sl2Coproduct (sl2F 1) =
      sl2F 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] sl2F 1 + sl2F 0 ⊗ₜ[ℂ] sl2H 0 :=
  ⟨sl2Coproduct_sl2H_zero, sl2Coproduct_sl2H_one, sl2Coproduct_sl2E_zero,
   sl2Coproduct_sl2E_one, sl2Coproduct_sl2F_zero, sl2Coproduct_sl2F_one⟩

section Sl2Embedding
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- **Corollary 2.3**: The generators $H_0, X_0^+, X_0^-$ form a canonical
$\mathfrak{sl}_{2}$-triple in $\mathrm{Y}(\mathfrak{sl}_{2})$. -/
theorem corollary2_3_sl2Triple : IsSl2Triple (sl2H 0) (sl2E 0) (sl2F 0) :=
  isSl2Triple_sl2

/-- **Corollary 2.3**: The Lie subalgebra of $\mathrm{Y}(\mathfrak{sl}_{2})$ generated by
$X_0^{\pm}$ and $H_0$ is isomorphic to $\mathfrak{sl}_2(\mathbb{C})$. -/
noncomputable def corollary23Sl2Equiv :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ isSl2Triple_sl2.toLieSubalgebra ℂ :=
  isSl2Triple_sl2.toLieSubalgebraEquiv ℂ

end Sl2Embedding

/-- **Lemma 2.4** (`main.tex:165–177`, Equation `(2.3)`): Recursive raising step
$X_{l+1}^+ = \frac{1}{2}[H_1 - \frac{1}{2}H_0^2, X_l^+]$. -/
theorem lemma2_4_step_xPlus (l : ℕ) :
    sl2E (l + 1) =
      ((1 : ℂ) / 2) • bracket (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) (sl2E l) :=
  sl2E_succ_eq l

/-- **Lemma 2.4** (`main.tex:165–177`, Equation `(2.3)`): Recursive lowering step
$X_{l+1}^- = -\frac{1}{2}[H_1 - \frac{1}{2}H_0^2, X_l^-]$. -/
theorem lemma2_4_step_xMinus (l : ℕ) :
    sl2F (l + 1) =
      -(((1 : ℂ) / 2) • bracket (sl2H 1 - ((1 : ℂ) / 2) • (sl2H 0 ^ 2)) (sl2F l)) :=
  sl2F_succ_eq l

/-- **Lemma 2.4**: Cartan generator recovery $H_r = [X_r^+, X_0^-]$. -/
theorem lemma2_4_h_eq (r : ℕ) : sl2H r = bracket (sl2E r) (sl2F 0) :=
  sl2H_eq_sl2E_comm_sl2F r

/-- **Lemma 2.4** (`main.tex:165–167`, Guay–Levendorskii): $\mathrm{Y}(\mathfrak{sl}_{2})$ is
generated as a $\mathbb{C}$-algebra by $X_0^+, X_0^-, H_0, H_1$. -/
theorem lemma2_4_adjoin_lowGenerators :
    Algebra.adjoin ℂ ({sl2E 0, sl2F 0, sl2H 0, sl2H 1} : Set YangianSl2) = ⊤ :=
  adjoin_sl2_lowGenerators

end Section2Basics

section WeightAndHighestWeight

/-- **Definition 2.5**: Highest weight $\mathrm{Y}(\mathfrak{sl}_{2})$-module. -/
def IsHighestWeightModule (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module YangianSl2 V] : Prop :=
  ∃ μ : Unit → ℕ → ℂ, Yangian.IsHighestWeightModule sl2Cartan sl2Symm V μ

theorem isHighestWeightModule_iff (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module YangianSl2 V] :
    IsHighestWeightModule V ↔
      ∃ μ : Unit → ℕ → ℂ, Yangian.IsHighestWeightModule sl2Cartan sl2Symm V μ := by rfl

theorem isHighestWeightModule_iff_sl2 (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module YangianSl2 V] :
    IsHighestWeightModule V ↔
      ∃ (v : V) (μ : ℕ → ℂ), v ≠ 0 ∧ Submodule.span YangianSl2 {v} = ⊤ ∧
        (∀ k, sl2E k • v = 0) ∧ (∀ k, sl2H k • v = μ k • v) := by
  rw [isHighestWeightModule_iff]
  simp only [Yangian.isHighestWeightModule_iff, Yangian.isHighestWeightVector_iff,
    Yangian.isPrimitiveVector_iff]
  constructor
  · rintro ⟨μ, v, ⟨⟨hv0, hh, hp⟩, hgen⟩⟩
    refine ⟨v, fun k ↦ μ () k, hv0, hgen, ?_, ?_⟩
    · intro k; simpa [sl2E_def] using hp () k
    · intro k; simpa [sl2H_def] using hh () k
  · rintro ⟨v, μ, hv0, hgen, hp, hh⟩
    refine ⟨fun _ ↦ μ, v, ⟨⟨hv0, ?_, ?_⟩, hgen⟩⟩
    · intro i k; cases i; simpa [sl2H_def] using hh k
    · intro i k; cases i; simpa [sl2E_def] using hp k

/-- **Definition 2.5**: Lowest weight $\mathrm{Y}(\mathfrak{sl}_{2})$-module. -/
def IsLowestWeightModule (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module YangianSl2 V] : Prop :=
  ∃ ν : ℕ → ℂ, IsSl2LowestWeightModule V ν

theorem isLowestWeightModule_iff (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module YangianSl2 V] :
    IsLowestWeightModule V ↔ ∃ ν : ℕ → ℂ, IsSl2LowestWeightModule V ν := by rfl

/-- Finite-dimensional simple $\mathrm{Y}(\mathfrak{sl}_{2})$-module. -/
def IsFiniteDimSimpleModule (V : Type*) [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V] :
    Prop :=
  Module.Finite ℂ V ∧ IsSimpleModule YangianSl2 V

theorem isFiniteDimSimpleModule_iff (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module YangianSl2 V] :
    IsFiniteDimSimpleModule V ↔ Module.Finite ℂ V ∧ IsSimpleModule YangianSl2 V := by rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
  [IsScalarTower ℂ YangianSl2 V]

/-- **Lemma 2.9**: Weight-space action of $H_i$, $X_i^+$, and $X_i^-$. -/
theorem lemma2_9_h_mem {μ : ℂ} {v : V} (hv : v ∈ sl2WeightSpace V μ) (i : ℕ) :
    sl2H i • v ∈ sl2WeightSpace V μ :=
  sl2H_mem_sl2WeightSpace hv i

theorem lemma2_9_xPlus_mem {μ : ℂ} {v : V} (hv : v ∈ sl2WeightSpace V μ) (i : ℕ) :
    sl2E i • v ∈ sl2WeightSpace V (μ + 2) :=
  sl2E_mem_sl2WeightSpace hv i

theorem lemma2_9_xMinus_mem {μ : ℂ} {v : V} (hv : v ∈ sl2WeightSpace V μ) (i : ℕ) :
    sl2F i • v ∈ sl2WeightSpace V (μ - 2) :=
  sl2F_mem_sl2WeightSpace hv i

theorem vermaGen_sl2_xPlus (μ : ℕ → ℂ) (k : ℕ) :
    sl2E k • vermaGen sl2Cartan sl2Symm (fun _ ↦ μ) = 0 := by
  rw [sl2E_def]
  exact xPos_smul_vermaGen sl2Cartan sl2Symm (fun _ ↦ μ) () k

theorem vermaGen_sl2_h (μ : ℕ → ℂ) (k : ℕ) :
    sl2H k • vermaGen sl2Cartan sl2Symm (fun _ ↦ μ) =
      μ k • vermaGen sl2Cartan sl2Symm (fun _ ↦ μ) := by
  rw [sl2H_def]
  exact hGen_smul_vermaGen sl2Cartan sl2Symm (fun _ ↦ μ) () k

/-- **Definition 2.5**: Nontriviality of the Verma generator $1_{\mu(u)} \in M(\mu(u))$,
certified unconditionally via `Yangian.one_notMem_sl2VermaIdeal`. -/
theorem vermaGen_sl2_ne_zero (μ : ℕ → ℂ) :
    vermaGen sl2Cartan sl2Symm (fun _ ↦ μ) ≠ 0 := by
  intro h0
  rw [vermaGen_def] at h0
  change (Submodule.Quotient.mk (1 : YangianSl2) :
    YangianSl2 ⧸ vermaLeftIdeal sl2Cartan sl2Symm (fun _ ↦ μ)) = 0 at h0
  rw [Submodule.Quotient.mk_eq_zero] at h0
  have hid : vermaLeftIdeal sl2Cartan sl2Symm (fun _ ↦ μ) =
      Submodule.span YangianSl2
        (Set.range sl2E ∪ Set.range (fun r ↦ sl2H r - algebraMap ℂ YangianSl2 (μ r))) := by
    rw [vermaLeftIdeal_def]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_range, sl2E_def, sl2H_def]
    constructor
    · rintro (⟨i, r, rfl⟩ | ⟨i, r, rfl⟩)
      · exact Or.inl ⟨r, by cases i; rfl⟩
      · exact Or.inr ⟨r, by cases i; rfl⟩
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · exact Or.inl ⟨(), r, rfl⟩
      · exact Or.inr ⟨(), r, rfl⟩
  rw [hid] at h0
  exact one_notMem_sl2VermaIdeal μ h0

/-- Every Verma module $M(\mu(u))$ for $\mathrm{Y}(\mathfrak{sl}_{2})$ is a highest weight
module. -/
theorem vermaModule_isHighestWeightModule (μ : ℕ → ℂ) :
    IsHighestWeightModule (VermaModule sl2Cartan sl2Symm (fun _ ↦ μ)) := by
  rw [isHighestWeightModule_iff]
  refine ⟨fun _ ↦ μ, ?_⟩
  rw [Yangian.isHighestWeightModule_iff]
  exact ⟨vermaGen sl2Cartan sl2Symm (fun _ ↦ μ),
    isHighestWeightVector_vermaGen (vermaGen_sl2_ne_zero μ)⟩

/-- **Definition 2.5**: Universal property of the Verma module $M(\mu(u)) \to V(\mu(u))$. -/
def vermaHomSl2 (μ : ℕ → ℂ) (v : V) (hxp : ∀ k, sl2E k • v = 0)
    (hh : ∀ k, sl2H k • v = μ k • v) :
    VermaModule sl2Cartan sl2Symm (fun _ ↦ μ) →ₗ[YangianSl2] V :=
  vermaLift v
    (fun i r ↦ by cases i; simpa [sl2H_def] using hh r)
    (fun i r ↦ by cases i; simpa [sl2E_def] using hxp r)

theorem vermaHom_sl2_apply_gen (μ : ℕ → ℂ) (v : V) (hxp : ∀ k, sl2E k • v = 0)
    (hh : ∀ k, sl2H k • v = μ k • v) :
    vermaHomSl2 μ v hxp hh (vermaGen sl2Cartan sl2Symm (fun _ ↦ μ)) = v :=
  vermaLift_vermaGen v _ _

theorem vermaHom_sl2_surjective (μ : ℕ → ℂ) (v : V)
    (hgen : Submodule.span YangianSl2 {v} = ⊤) (hxp : ∀ k, sl2E k • v = 0)
    (hh : ∀ k, sl2H k • v = μ k • v) :
    Function.Surjective (vermaHomSl2 μ v hxp hh) :=
  vermaLift_surjective _ _ hgen

/-- **Lemma 2.6** (`main.tex:196–204`, Chari–Pressley Proposition 3.5): Explicit basis
`Sl2EvalModule.stdBasis` and action formulas on the evaluation module $W_m(a)$ ($m \ge 1$). -/
theorem lemma2_6_fundEvalModule (m : ℕ) (_hm : 1 ≤ m) (a : ℂ) (k : ℕ) (s : Fin (m + 1)) :
    let B : Module.Basis (Fin (m + 1)) ℂ (Sl2EvalModule m a) := Sl2EvalModule.stdBasis
    sl2E k • B s =
      (if hs : s.1 + 1 < m + 1 then
        (((s.1 : ℂ) + a) ^ k * ((s.1 : ℂ) + 1)) • B ⟨s.1 + 1, hs⟩
      else 0) ∧
    sl2F k • B s =
      (if hs : 0 < s.1 then
        (((s.1 : ℂ) + a - 1) ^ k * ((m : ℂ) - (s.1 : ℂ) + 1)) • B ⟨s.1 - 1, by omega⟩
      else 0) ∧
    sl2H k • B s =
      (((s.1 : ℂ) + a - 1) ^ k * (s.1 : ℂ) * ((m : ℂ) - (s.1 : ℂ) + 1) -
        ((s.1 : ℂ) + a) ^ k * ((s.1 : ℂ) + 1) * ((m : ℂ) - (s.1 : ℂ))) • B s := by
  intro B
  simp only [B, Sl2EvalModule.stdBasis_apply]
  exact ⟨Sl2EvalModule.sl2E_smul_basis k s,
    Sl2EvalModule.sl2F_smul_basis k s,
    Sl2EvalModule.sl2H_smul_basis k s⟩

/-- **Corollary 2.7** (`main.tex:206–211`, Equation `(2.4)`): Action of $H_k, X_k^-, X_k^+$
on the 2-dimensional evaluation module $W_1(a)$. -/
theorem corollary2_7_w1a (a : ℂ) (k : ℕ) :
    sl2H k • Sl2EvalModule.basis 1 a 1 = (a ^ k) • Sl2EvalModule.basis 1 a 1 ∧
    sl2F k • Sl2EvalModule.basis 1 a 1 = (a ^ k) • Sl2EvalModule.basis 1 a 0 ∧
    sl2E k • Sl2EvalModule.basis 1 a 0 = (a ^ k) • Sl2EvalModule.basis 1 a 1 ∧
    sl2H k • Sl2EvalModule.basis 1 a 0 = (-a ^ k) • Sl2EvalModule.basis 1 a 0 :=
  ⟨Sl2EvalModule.sl2H_one_basis_one k,
   Sl2EvalModule.sl2F_one_basis_one k,
   Sl2EvalModule.sl2E_one_basis_zero k,
   Sl2EvalModule.sl2H_one_basis_zero k⟩

end WeightAndHighestWeight

section CasimirAndDenseSl2

/-- The structure constant $a_z = \frac{1}{4}(\tau - (z + 1)^2)$ appearing in Lemma 2.10
and throughout Sections 3–5. -/
noncomputable def aCoeff (τ z : ℂ) : ℂ :=
  ((1 : ℂ) / 4) * (τ - (z + 1) ^ 2)

theorem aCoeff_def (τ z : ℂ) : aCoeff τ z = ((1 : ℂ) / 4) * (τ - (z + 1) ^ 2) := by rfl

theorem aCoeff_shift (τ z : ℂ) : aCoeff τ (z - 2) = aCoeff τ z + z := by
  simp only [aCoeff_def]
  ring

theorem aCoeff_shift_two (τ z : ℂ) : aCoeff τ z = aCoeff τ (z + 2) + (z + 2) := by
  have h := aCoeff_shift τ (z + 2)
  simpa using h

/-- The $\mathfrak{sl}_2$ Casimir operator
$\Omega = 4 X_0^- X_0^+ + H_0^2 + 2 H_0 \in \mathrm{Y}(\mathfrak{sl}_{2})$. -/
noncomputable def sl2Casimir : YangianSl2 :=
  (4 : ℂ) • (sl2F 0 * sl2E 0) + sl2H 0 ^ 2 + (2 : ℂ) • sl2H 0

theorem sl2Casimir_def :
    sl2Casimir = (4 : ℂ) • (sl2F 0 * sl2E 0) + sl2H 0 ^ 2 + (2 : ℂ) • sl2H 0 := by rfl

private lemma bracket_mul_right (a b c : YangianSl2) :
    bracket a (b * c) = bracket a b * c + b * bracket a c := by
  simp only [bracket_def]
  noncomm_ring

private lemma bracket_add_right (a b c : YangianSl2) :
    bracket a (b + c) = bracket a b + bracket a c := by
  simp only [bracket_def]
  noncomm_ring

private lemma bracket_smul_right (r : ℂ) (a b : YangianSl2) :
    bracket a (r • b) = r • bracket a b := by
  simp only [bracket_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

theorem sl2Casimir_comm_h0 : bracket (sl2H 0) sl2Casimir = 0 := by
  have hxm : bracket (sl2H 0) (sl2F 0) = -((2 : ℂ) • sl2F 0) := by
    rw [bracket_def, sl2H_zero_comm_sl2F 0, neg_smul]
  have hxp : bracket (sl2H 0) (sl2E 0) = (2 : ℂ) • sl2E 0 := sl2H_zero_comm_sl2E 0
  have h1 : bracket (sl2H 0) (sl2F 0 * sl2E 0) = 0 := by
    rw [bracket_mul_right, hxm, hxp]
    simp only [neg_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, neg_add_cancel]
  have h2 : bracket (sl2H 0) (sl2H 0 ^ 2) = 0 := by
    simp only [bracket_def, sq]; noncomm_ring
  have h3 : bracket (sl2H 0) (sl2H 0) = 0 := sub_self _
  rw [sl2Casimir_def, bracket_add_right, bracket_add_right, bracket_smul_right,
    bracket_smul_right, h1, h2, h3, smul_zero, smul_zero, add_zero, add_zero]

theorem sl2Casimir_comm_xPlus0 : bracket (sl2E 0) sl2Casimir = 0 := by
  have hpm : bracket (sl2E 0) (sl2F 0) = sl2H 0 := sl2E_comm_sl2F 0 0
  have h1 : bracket (sl2E 0) (sl2F 0 * sl2E 0) = sl2H 0 * sl2E 0 := by
    have hs : bracket (sl2E 0) (sl2E 0) = 0 := sub_self _
    rw [bracket_mul_right, hpm, hs, mul_zero, add_zero]
  have h2 : bracket (sl2H 0) (sl2E 0) = (2 : ℂ) • sl2E 0 := sl2H_zero_comm_sl2E 0
  have h2' : sl2E 0 * sl2H 0 = sl2H 0 * sl2E 0 - (2 : ℂ) • sl2E 0 := by
    calc sl2E 0 * sl2H 0 = sl2H 0 * sl2E 0 - bracket (sl2H 0) (sl2E 0) := by
          simp only [bracket_def]; abel
      _ = sl2H 0 * sl2E 0 - (2 : ℂ) • sl2E 0 := by rw [h2]
  have h3 : bracket (sl2E 0) (sl2H 0 ^ 2) =
      -((4 : ℂ) • (sl2H 0 * sl2E 0)) + (4 : ℂ) • sl2E 0 := by
    calc bracket (sl2E 0) (sl2H 0 ^ 2)
        = (sl2E 0 * sl2H 0) * sl2H 0 - sl2H 0 * (sl2H 0 * sl2E 0) := by
            simp only [bracket_def, sq]; noncomm_ring
      _ = (sl2H 0 * sl2E 0 - (2 : ℂ) • sl2E 0) * sl2H 0 - sl2H 0 * (sl2H 0 * sl2E 0) := by
            rw [h2']
      _ = sl2H 0 * (sl2E 0 * sl2H 0) - (2 : ℂ) • (sl2E 0 * sl2H 0) -
            sl2H 0 * (sl2H 0 * sl2E 0) := by
            simp only [sub_mul, Algebra.smul_mul_assoc]; noncomm_ring
      _ = sl2H 0 * (sl2H 0 * sl2E 0 - (2 : ℂ) • sl2E 0) -
            (2 : ℂ) • (sl2H 0 * sl2E 0 - (2 : ℂ) • sl2E 0) - sl2H 0 * (sl2H 0 * sl2E 0) := by
            rw [h2']
      _ = -((4 : ℂ) • (sl2H 0 * sl2E 0)) + (4 : ℂ) • sl2E 0 := by
            simp only [mul_sub, smul_sub, Algebra.mul_smul_comm, smul_smul]
            norm_num
            have h4 : (4 : ℂ) • (sl2H 0 * sl2E 0) =
                (2 : ℂ) • (sl2H 0 * sl2E 0) + (2 : ℂ) • (sl2H 0 * sl2E 0) := by
              rw [← add_smul]; norm_num
            rw [h4]; abel
  have h4 : bracket (sl2E 0) (sl2H 0) = -((2 : ℂ) • sl2E 0) := by
    calc bracket (sl2E 0) (sl2H 0) = -bracket (sl2H 0) (sl2E 0) := by
          simp only [bracket_def]; abel
      _ = -((2 : ℂ) • sl2E 0) := by rw [h2]
  rw [sl2Casimir_def, bracket_add_right, bracket_add_right, bracket_smul_right,
    bracket_smul_right, h1, h3, h4]
  have h4' : (4 : ℂ) • (sl2H 0 * sl2E 0) =
      (2 : ℂ) • (sl2H 0 * sl2E 0) + (2 : ℂ) • (sl2H 0 * sl2E 0) := by
    rw [← add_smul]; norm_num
  have h2s : (2 : ℂ) • (-((2 : ℂ) • sl2E 0)) = -((4 : ℂ) • sl2E 0) := by
    rw [smul_neg, smul_smul]; norm_num
  rw [h4', h2s]
  abel

theorem sl2Casimir_comm_xMinus0 : bracket (sl2F 0) sl2Casimir = 0 := by
  have hpm : bracket (sl2E 0) (sl2F 0) = sl2H 0 := sl2E_comm_sl2F 0 0
  have h1 : bracket (sl2F 0) (sl2F 0 * sl2E 0) = -(sl2F 0 * sl2H 0) := by
    have hs : bracket (sl2F 0) (sl2F 0) = 0 := sub_self _
    have hxm : bracket (sl2F 0) (sl2E 0) = -sl2H 0 := by
      calc bracket (sl2F 0) (sl2E 0) = -bracket (sl2E 0) (sl2F 0) := by
            simp only [bracket_def]; abel
        _ = -sl2H 0 := by rw [hpm]
    rw [bracket_mul_right, hs, zero_mul, zero_add, hxm, mul_neg]
  have h2 : bracket (sl2H 0) (sl2F 0) = -((2 : ℂ) • sl2F 0) := by
    rw [bracket_def, sl2H_zero_comm_sl2F 0, neg_smul]
  have h2' : sl2F 0 * sl2H 0 = sl2H 0 * sl2F 0 + (2 : ℂ) • sl2F 0 := by
    calc sl2F 0 * sl2H 0 = sl2H 0 * sl2F 0 - bracket (sl2H 0) (sl2F 0) := by
          simp only [bracket_def]; abel
      _ = sl2H 0 * sl2F 0 - (-((2 : ℂ) • sl2F 0)) := by rw [h2]
      _ = sl2H 0 * sl2F 0 + (2 : ℂ) • sl2F 0 := sub_neg_eq_add _ _
  have h4 : bracket (sl2F 0) (sl2H 0) = (2 : ℂ) • sl2F 0 := by
    calc bracket (sl2F 0) (sl2H 0) = -bracket (sl2H 0) (sl2F 0) := by
          simp only [bracket_def]; abel
      _ = (2 : ℂ) • sl2F 0 := by rw [h2, neg_neg]
  have h3 : bracket (sl2F 0) (sl2H 0 ^ 2) =
      (4 : ℂ) • (sl2F 0 * sl2H 0) - (4 : ℂ) • sl2F 0 := by
    have h2'' : sl2H 0 * sl2F 0 = sl2F 0 * sl2H 0 - (2 : ℂ) • sl2F 0 :=
      eq_sub_of_add_eq h2'.symm
    rw [sq, bracket_mul_right, h4, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h2'']
    simp only [smul_sub, smul_smul]; norm_num
    have h4a : (4 : ℂ) • (sl2F 0 * sl2H 0) =
        (2 : ℂ) • (sl2F 0 * sl2H 0) + (2 : ℂ) • (sl2F 0 * sl2H 0) := by
      rw [← add_smul]; norm_num
    rw [h4a]; abel
  rw [sl2Casimir_def, bracket_add_right, bracket_add_right, bracket_smul_right,
    bracket_smul_right, h1, h3, h4]
  have h4' : (4 : ℂ) • (sl2F 0 * sl2H 0) =
      (2 : ℂ) • (sl2F 0 * sl2H 0) + (2 : ℂ) • (sl2F 0 * sl2H 0) := by
    rw [← add_smul]; norm_num
  have h2s : (2 : ℂ) • ((2 : ℂ) • sl2F 0) = (4 : ℂ) • sl2F 0 := by
    rw [smul_smul]; norm_num
  rw [smul_neg, h4', h2s]
  abel

/-- **Lemma 2.10** (`main.tex:224–232`, Mazorchuk Theorem 3.4.1): Predicate asserting that
a $\mathbb{C}$-basis $\{v_{\mu + 2k} \mid k \in \mathbb{Z}\}$ of $V$ realizes the standard
dense $\mathfrak{sl}_{2}$-module relations with parameters $\mu, \tau \in \mathbb{C}$. -/
def IsSl2DenseBasis {V : Type*} [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
    (μ τ : ℂ) (B : Module.Basis ℤ ℂ V) : Prop :=
  (∀ k : ℤ, sl2F 0 • B k = B (k - 1)) ∧
  (∀ k : ℤ, sl2E 0 • B k = aCoeff τ (μ + 2 * (k : ℂ)) • B (k + 1)) ∧
  (∀ k : ℤ, sl2H 0 • B k = (μ + 2 * (k : ℂ)) • B k) ∧
  (∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0)

theorem isSl2DenseBasis_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
    (μ τ : ℂ) (B : Module.Basis ℤ ℂ V) :
    IsSl2DenseBasis μ τ B ↔
      (∀ k : ℤ, sl2F 0 • B k = B (k - 1)) ∧
      (∀ k : ℤ, sl2E 0 • B k = aCoeff τ (μ + 2 * (k : ℂ)) • B (k + 1)) ∧
      (∀ k : ℤ, sl2H 0 • B k = (μ + 2 * (k : ℂ)) • B k) ∧
      (∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0) := by rfl

end CasimirAndDenseSl2

end Papers.arxiv_2207_04432
