module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaffey, Alberto Padoan, "Circuit
   Model Reduction with Scaled Relative Graphs", arXiv:2204.01434 (v2),
   https://arxiv.org/abs/2204.01434. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ScaledRelativeGraph.Basic
public import PaperLib.Optimization.ScaledRelativeGraph.Classes
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Canonical $L_2$ Signal Space, One-Port Relations, and Incremental Positivity

Formalization of Section II (eq. ), Section III-A (Definition 1), and the four
Hilbert-space closure lemmas from the proof of Proposition 1
of Thomas Chaffey and Alberto Padoan, *"Circuit Model Reduction with Scaled Relative Graphs"*
(`arXiv:2204.01434v2`):

- Canonical $L_2([0, \infty), \mathbb{R})$ signal space (`L2Signal`), unit pulse
  (`unitPulseL2Signal`), and nontriviality (`nontrivial_l2Signal`).
- Relational inverse, composition, and zero-relation open/short-circuit elements (`zeroRelation`),
  including agreement with functional inverse and non-invertibility in general
  (`exists_opComp_opInv_self_ne_id_l2Signal`).
- Incremental positivity, $\mu$-input strict incremental positivity ($\mu$-coercivity),
  $1/\gamma$-output strict incremental positivity ($1/\gamma$-cocoercivity / incremental secant gain
  $\gamma$), incremental gain bounds, and scalar/Hilbert incremental sector bounds.
- Closure of regular, input-strict, and output-strict incremental positivity under relational sum
  and relational inversion.

## Main declarations
- `L2Signal`, `unitPulseL2Signal`, `nontrivial_l2Signal`, `zeroRelation`,
  `opInv_ofFun_eq_ofFun_inv`, `opComp_opInv_ofFun_self`, `exists_opComp_opInv_self_ne_id_l2Signal`
- `HasIncrementalGainBound`, `IsIncrementallyPositive`, `IsInputStrictlyIncrementallyPositive`,
  `IsStrictlyInputPositive`, `IsOutputStrictlyIncrementallyPositive`, `IsStrictlyOutputPositive`
- `SatisfiesScalarSectorBound`, `SatisfiesHilbertSectorBound`,
  `satisfiesScalarSectorBound_iff_hilbertSectorBound`
- `IsIncrementallyPositive.opAdd`, `IsIncrementallyPositive.opInv`,
  `IsInputStrictlyIncrementallyPositive.opAdd`, `IsStrictlyInputPositive.opAdd`,
  `IsOutputStrictlyIncrementallyPositive.opAdd`, `IsStrictlyOutputPositive.opAdd`,
  `IsInputStrictlyIncrementallyPositive.opInv`, `IsOutputStrictlyIncrementallyPositive.opInv`,
  `IsStrictlyInputPositive.opInv`, `IsStrictlyOutputPositive.opInv`

## Source correspondence
- Section II (, eq. ): `SatisfiesScalarSectorBound`,
  `SatisfiesHilbertSectorBound`, `satisfiesScalarSectorBound_iff_hilbertSectorBound`.
- Section III-A (, Definition 1): `L2Signal`, `zeroRelation`,
  `HasIncrementalGainBound`, `IsIncrementallyPositive`, `IsInputStrictlyIncrementallyPositive`,
  `IsOutputStrictlyIncrementallyPositive`,
  `IsOutputStrictlyIncrementallyPositive.hasIncrementalGainBound`.
- Section III-C (Proposition 1  proof, items 1–4):
  `IsStrictlyInputPositive.opAdd`, `IsStrictlyOutputPositive.opAdd`,
  `IsInputStrictlyIncrementallyPositive.opInv`, `IsOutputStrictlyIncrementallyPositive.opInv`.

## Formalization Notes
None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2204_01434

/-! ### Canonical $L_2([0, \infty), \mathbb{R})$ Signal Space -/

/-- The Lebesgue measure restricted to the half-line $[0, \infty) \subseteq \mathbb{R}$. -/
noncomputable abbrev halfLineMeasure : Measure ℝ := MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))
/-- The Hilbert space $L_2([0, \infty), \mathbb{R})$ of finite-energy real signals. -/
abbrev L2Signal : Type := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)))
private lemma halfLineMeasure_Ico_zero_one_lt_top : halfLineMeasure (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by
  rw [Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ici, max_self, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_ne_top
/-- The unit rectangular pulse on $[0, 1) \subseteq [0, \infty)$ as an element of `L2Signal`. -/
noncomputable def unitPulseL2Signal : L2Signal :=
  MeasureTheory.indicatorConstLp 2 (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
    (by exact halfLineMeasure_Ico_zero_one_lt_top) (1 : ℝ)
/-- Definitional expansion of `unitPulseL2Signal`. -/
theorem unitPulseL2Signal_def :
    unitPulseL2Signal = MeasureTheory.indicatorConstLp 2 (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
      (by exact halfLineMeasure_Ico_zero_one_lt_top) (1 : ℝ) := rfl
/-- The unit rectangular pulse in `L2Signal` has $L_2$ norm equal to `1`. -/
@[simp] theorem norm_unitPulseL2Signal : ‖unitPulseL2Signal‖ = 1 := by
  rw [unitPulseL2Signal_def, MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num)]; simp
/-- The unit rectangular pulse in `L2Signal` is nonzero. -/
theorem unitPulseL2Signal_ne_zero : unitPulseL2Signal ≠ 0 := by
  intro h; have hnorm : ‖unitPulseL2Signal‖ = 0 := by simp [h]
  linarith [norm_unitPulseL2Signal]
/-- The signal space `L2Signal` is nontrivial. -/
theorem nontrivial_l2Signal : Nontrivial L2Signal :=
  ⟨⟨unitPulseL2Signal, 0, unitPulseL2Signal_ne_zero⟩⟩
/-- Scoped nontriviality instance for `L2Signal`. -/
scoped instance instNontrivialL2Signal : Nontrivial L2Signal := nontrivial_l2Signal

/-! ### One-Port Relations, Relational Operations, and Special Elements -/

section RelationalOperations
variable {α β H : Type*}
/-- For `f` with two-sided inverse `g`, the relational inverse of `ofFun f` is `ofFun g`. -/
theorem opInv_ofFun_eq_ofFun_inv {f : α → β} {g : β → α}
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f) :
    MonotoneOperator.opInv (MonotoneOperator.ofFun f) = MonotoneOperator.ofFun g := by
  funext y; ext x; simp only [MonotoneOperator.mem_opInv_iff, MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun h ↦ by rw [h, hleft x], fun h ↦ by rw [h, hright y]⟩
/-- For an equivalence `e : α ≃ β`, the relational inverse of `ofFun e` is `ofFun e.symm`. -/
theorem opInv_ofFun_equiv (e : α ≃ β) :
    MonotoneOperator.opInv (MonotoneOperator.ofFun e) = MonotoneOperator.ofFun e.symm :=
  opInv_ofFun_eq_ofFun_inv e.left_inv e.right_inv
/-- For `f : α → β` with two-sided inverse `g`, `(ofFun f)⁻¹ ∘ ofFun f = ofFun id`. -/
theorem opComp_opInv_ofFun_self {f : α → β} {g : β → α}
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f) :
    MonotoneOperator.opComp (MonotoneOperator.opInv (MonotoneOperator.ofFun f))
      (MonotoneOperator.ofFun f) = MonotoneOperator.ofFun id := by
  rw [opInv_ofFun_eq_ofFun_inv hleft hright, MonotoneOperator.opComp_ofFun]
  congr 1; funext x; exact hleft x
/-- For `f : α → β` with two-sided inverse `g`, `ofFun f ∘ (ofFun f)⁻¹ = ofFun id`. -/
theorem opComp_ofFun_opInv_self {f : α → β} {g : β → α}
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f) :
    MonotoneOperator.opComp (MonotoneOperator.ofFun f)
      (MonotoneOperator.opInv (MonotoneOperator.ofFun f)) = MonotoneOperator.ofFun id := by
  rw [opInv_ofFun_eq_ofFun_inv hleft hright, MonotoneOperator.opComp_ofFun]
  congr 1; funext y; exact hright y
/-- The zero relation `u ↦ {0}` modeling open-circuit admittances or short-circuit impedances. -/
def zeroRelation (H : Type*) [Zero H] : H → Set H := MonotoneOperator.ofFun (fun _ ↦ (0 : H))
/-- Definitional expansion of `zeroRelation`. -/
theorem zeroRelation_def (H : Type*) [Zero H] :
    zeroRelation H = MonotoneOperator.ofFun (fun _ ↦ (0 : H)) := rfl
/-- Evaluation of `zeroRelation H` at `u`. -/
theorem zeroRelation_apply [Zero H] (u : H) : zeroRelation H u = {0} := rfl
/-- Membership characterization for `zeroRelation H u`. -/
@[simp, grind =] theorem mem_zeroRelation_iff [Zero H] {u y : H} :
    y ∈ zeroRelation H u ↔ y = 0 := Iff.rfl
/-- Adding `zeroRelation H` on the right leaves any relation `R : H → Set H` unchanged. -/
@[simp] theorem opAdd_zeroRelation [AddZeroClass H] (R : H → Set H) :
    MonotoneOperator.opAdd R (zeroRelation H) = R := by
  funext u; ext y; simp [MonotoneOperator.mem_opAdd_iff]
/-- Adding `zeroRelation H` on the left leaves any relation `R : H → Set H` unchanged. -/
@[simp] theorem zeroRelation_opAdd [AddZeroClass H] (R : H → Set H) :
    MonotoneOperator.opAdd (zeroRelation H) R = R := by
  funext u; ext y; simp [MonotoneOperator.mem_opAdd_iff]
/-- The effective domain of `zeroRelation H` is `Set.univ`. -/
@[simp] theorem effectiveDomain_zeroRelation (H : Type*) [Zero H] :
    MonotoneOperator.effectiveDomain (zeroRelation H) = Set.univ :=
  MonotoneOperator.effectiveDomain_ofFun _
/-- For `R = zeroRelation H`, the relational composition $R^{-1} R$ is `u ↦ Set.univ`. -/
@[simp] theorem opComp_opInv_zeroRelation_self (H : Type*) [Zero H] :
    MonotoneOperator.opComp (MonotoneOperator.opInv (zeroRelation H)) (zeroRelation H) =
      fun _ ↦ Set.univ := by funext u; ext z; simp
/-- On any nontrivial space with zero, `R = zeroRelation H` satisfies $R^{-1} R \neq I$. -/
theorem opComp_opInv_zeroRelation_self_ne_id (H : Type*) [Zero H] [Nontrivial H] :
    MonotoneOperator.opComp (MonotoneOperator.opInv (zeroRelation H)) (zeroRelation H) ≠
      MonotoneOperator.ofFun id := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : H); have hmem : v ∈ MonotoneOperator.opComp
      (MonotoneOperator.opInv (zeroRelation H)) (zeroRelation H) 0 := by simp
  rw [h, MonotoneOperator.mem_ofFun_iff, id_eq] at hmem; exact hv hmem
/-- On any nontrivial space with zero, there exists `R : H → Set H` with $R^{-1} R \neq I$. -/
theorem exists_opComp_opInv_self_ne_id (H : Type*) [Zero H] [Nontrivial H] : ∃ R : H → Set H,
      MonotoneOperator.opComp (MonotoneOperator.opInv R) R ≠ MonotoneOperator.ofFun id :=
  ⟨zeroRelation H, opComp_opInv_zeroRelation_self_ne_id H⟩
/-- On `L2Signal`, there exists a one-port relation `R` such that $R^{-1} R \neq I$. -/
theorem exists_opComp_opInv_self_ne_id_l2Signal : ∃ R : L2Signal → Set L2Signal,
      MonotoneOperator.opComp (MonotoneOperator.opInv R) R ≠ MonotoneOperator.ofFun id :=
  exists_opComp_opInv_self_ne_id L2Signal
end RelationalOperations

/-! ### Incremental Positivity, Secant Gain, Gain Bounds, and Sector Bounds -/

section GainBounds
variable {H : Type*} [NormedAddCommGroup H]
/-- Incremental gain bound $\|y_1 - y_2\| \le \lambda \|u_1 - u_2\|$ for $y_i \in R(u_i)$. -/
def HasIncrementalGainBound (lam : ℝ) (R : H → Set H) : Prop :=
  ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ → ‖y₁ - y₂‖ ≤ lam * ‖u₁ - u₂‖
/-- Definitional expansion of `HasIncrementalGainBound`. -/
theorem hasIncrementalGainBound_def (lam : ℝ) (R : H → Set H) : HasIncrementalGainBound lam R =
      ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ → ‖y₁ - y₂‖ ≤ lam * ‖u₁ - u₂‖ := rfl
/-- Characterization of `HasIncrementalGainBound`. -/
@[simp, grind =] theorem hasIncrementalGainBound_iff {lam : ℝ} {R : H → Set H} :
    HasIncrementalGainBound lam R ↔
      ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ → ‖y₁ - y₂‖ ≤ lam * ‖u₁ - u₂‖ := Iff.rfl
/-- `HasIncrementalGainBound lam` coincides with `MonotoneOperator.IsSetLipschitz lam`. -/
theorem hasIncrementalGainBound_iff_isSetLipschitz {lam : ℝ} {R : H → Set H} :
    HasIncrementalGainBound lam R ↔ MonotoneOperator.IsSetLipschitz lam R := Iff.rfl
/-- Monotonicity of `HasIncrementalGainBound` with respect to increasing $\lambda$. -/
theorem HasIncrementalGainBound.mono {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) {R : H → Set H}
    (hR : HasIncrementalGainBound lam₁ R) : HasIncrementalGainBound lam₂ R :=
  fun _ _ _ _ hy₁ hy₂ ↦ (hR hy₁ hy₂).trans (mul_le_mul_of_nonneg_right hlam (norm_nonneg _))
/-- Every relation with a finite incremental gain bound is at most single-valued. -/
theorem HasIncrementalGainBound.isAtMostSingleValued {lam : ℝ} {R : H → Set H}
    (hR : HasIncrementalGainBound lam R) : MonotoneOperator.IsAtMostSingleValued R :=
  MonotoneOperator.IsSetLipschitz.isAtMostSingleValued hR
/-- Sum of relations with gain bounds $\lambda_A, \lambda_B$ has bound $\lambda_A + \lambda_B$. -/
theorem HasIncrementalGainBound.opAdd {lamA lamB : ℝ} {A B : H → Set H}
    (hA : HasIncrementalGainBound lamA A) (hB : HasIncrementalGainBound lamB B) :
    HasIncrementalGainBound (lamA + lamB) (MonotoneOperator.opAdd A B) := by
  rintro u₁ u₂ _ _ ⟨y₁, hy₁, z₁, hz₁, rfl⟩ ⟨y₂, hy₂, z₂, hz₂, rfl⟩
  rw [show (y₁ + z₁) - (y₂ + z₂) = (y₁ - y₂) + (z₁ - z₂) by abel, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA hy₁ hy₂) (hB hz₁ hz₂))
/-- `zeroRelation H` has incremental gain bound $\lambda$ for every $\lambda \ge 0$. -/
theorem HasIncrementalGainBound.zeroRelation {lam : ℝ} (hlam : 0 ≤ lam) :
    HasIncrementalGainBound lam (zeroRelation H) := by
  intro u₁ u₂ y₁ y₂ hy₁ hy₂
  rw [mem_zeroRelation_iff.mp hy₁, mem_zeroRelation_iff.mp hy₂, sub_self, norm_zero]
  exact mul_nonneg hlam (norm_nonneg _)
end GainBounds

section IncrementalProperties
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Incremental positivity $\langle u_1 - u_2, y_1 - y_2 \rangle \ge 0$ for $y_i \in R(u_i)$. -/
def IsIncrementallyPositive (R : H → Set H) : Prop :=
  ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ → 0 ≤ ⟪u₁ - u₂, y₁ - y₂⟫_ℝ
/-- Definitional expansion of `IsIncrementallyPositive`. -/
theorem isIncrementallyPositive_def (R : H → Set H) : IsIncrementallyPositive R =
      ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ → 0 ≤ ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := rfl
/-- Characterization of `IsIncrementallyPositive`. -/
@[simp, grind =] theorem isIncrementallyPositive_iff {R : H → Set H} : IsIncrementallyPositive R ↔
      ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ → 0 ≤ ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := Iff.rfl
/-- `IsIncrementallyPositive` coincides with `MonotoneOperator.IsSetMonotone`. -/
theorem isIncrementallyPositive_iff_isSetMonotone {R : H → Set H} :
    IsIncrementallyPositive R ↔ MonotoneOperator.IsSetMonotone R := Iff.rfl
/-- $\mu$-input strict positivity $\langle u_1 - u_2, y_1 - y_2 \rangle \ge \mu \|u_1 - u_2\|^2$. -/
def IsInputStrictlyIncrementallyPositive (μ : ℝ) (R : H → Set H) : Prop :=
  ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ → μ * ‖u₁ - u₂‖ ^ 2 ≤ ⟪u₁ - u₂, y₁ - y₂⟫_ℝ
/-- Definitional expansion of `IsInputStrictlyIncrementallyPositive`. -/
theorem isInputStrictlyIncrementallyPositive_def (μ : ℝ) (R : H → Set H) :
    IsInputStrictlyIncrementallyPositive μ R = ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
        μ * ‖u₁ - u₂‖ ^ 2 ≤ ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := rfl
/-- Characterization of `IsInputStrictlyIncrementallyPositive`. -/
@[simp, grind =] theorem isInputStrictlyIncrementallyPositive_iff {μ : ℝ} {R : H → Set H} :
    IsInputStrictlyIncrementallyPositive μ R ↔ ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
        μ * ‖u₁ - u₂‖ ^ 2 ≤ ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := Iff.rfl
/-- `IsInputStrictlyIncrementallyPositive μ` equals `MonotoneOperator.IsSetStronglyMonotone μ`. -/
theorem isInputStrictlyIncrementallyPositive_iff_isSetStronglyMonotone {μ : ℝ} {R : H → Set H} :
    IsInputStrictlyIncrementallyPositive μ R ↔ MonotoneOperator.IsSetStronglyMonotone μ R := Iff.rfl
/-- $0$-input strict incremental positivity is equivalent to incremental positivity. -/
theorem isInputStrictlyIncrementallyPositive_zero_iff {R : H → Set H} :
    IsInputStrictlyIncrementallyPositive 0 R ↔ IsIncrementallyPositive R := by
  simp [IsInputStrictlyIncrementallyPositive, IsIncrementallyPositive]
/-- Input-strict incremental positivity ($\mu$-input strict for some $\mu > 0$). -/
def IsStrictlyInputPositive (R : H → Set H) : Prop :=
  ∃ μ > 0, IsInputStrictlyIncrementallyPositive μ R
/-- Definitional expansion of `IsStrictlyInputPositive`. -/
theorem isStrictlyInputPositive_def (R : H → Set H) :
    IsStrictlyInputPositive R = ∃ μ > 0, IsInputStrictlyIncrementallyPositive μ R := rfl
/-- Characterization of `IsStrictlyInputPositive`. -/
@[simp, grind =] theorem isStrictlyInputPositive_iff {R : H → Set H} :
    IsStrictlyInputPositive R ↔ ∃ μ > 0, IsInputStrictlyIncrementallyPositive μ R := Iff.rfl
/-- $1/\gamma$-output strict incremental positivity with secant gain $\gamma$. -/
def IsOutputStrictlyIncrementallyPositive (γ : ℝ) (R : H → Set H) : Prop :=
  ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ → ‖y₁ - y₂‖ ^ 2 ≤ γ * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ
/-- Definitional expansion of `IsOutputStrictlyIncrementallyPositive`. -/
theorem isOutputStrictlyIncrementallyPositive_def (γ : ℝ) (R : H → Set H) :
    IsOutputStrictlyIncrementallyPositive γ R = ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
        ‖y₁ - y₂‖ ^ 2 ≤ γ * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := rfl
/-- Characterization of `IsOutputStrictlyIncrementallyPositive`. -/
@[simp, grind =] theorem isOutputStrictlyIncrementallyPositive_iff {γ : ℝ} {R : H → Set H} :
    IsOutputStrictlyIncrementallyPositive γ R ↔ ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
        ‖y₁ - y₂‖ ^ 2 ≤ γ * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := Iff.rfl
/-- Equivalence of `IsOutputStrictlyIncrementallyPositive γ` and `IsSetCocoercive γ⁻¹`. -/
theorem isOutputStrictlyIncrementallyPositive_iff_isSetCocoercive {γ : ℝ} (hγ : 0 < γ)
    {R : H → Set H} :
    IsOutputStrictlyIncrementallyPositive γ R ↔ MonotoneOperator.IsSetCocoercive γ⁻¹ R := by
  simp only [isOutputStrictlyIncrementallyPositive_iff, MonotoneOperator.isSetCocoercive_iff]
  exact ⟨fun h _ _ _ _ hy₁ hy₂ ↦ (inv_mul_le_iff₀ hγ).mpr (h hy₁ hy₂),
    fun h _ _ _ _ hy₁ hy₂ ↦ (inv_mul_le_iff₀ hγ).mp (h hy₁ hy₂)⟩
/-- Output-strict incremental positivity ($1/\gamma$-output strict for some $\gamma > 0$). -/
def IsStrictlyOutputPositive (R : H → Set H) : Prop :=
  ∃ γ > 0, IsOutputStrictlyIncrementallyPositive γ R
/-- Definitional expansion of `IsStrictlyOutputPositive`. -/
theorem isStrictlyOutputPositive_def (R : H → Set H) :
    IsStrictlyOutputPositive R = ∃ γ > 0, IsOutputStrictlyIncrementallyPositive γ R := rfl
/-- Characterization of `IsStrictlyOutputPositive`. -/
@[simp, grind =] theorem isStrictlyOutputPositive_iff {R : H → Set H} :
    IsStrictlyOutputPositive R ↔ ∃ γ > 0, IsOutputStrictlyIncrementallyPositive γ R := Iff.rfl
/-- The incremental secant gain $\gamma \ge 0$ is also an incremental gain bound. -/
theorem IsOutputStrictlyIncrementallyPositive.hasIncrementalGainBound {γ : ℝ} (hγ : 0 ≤ γ)
    {R : H → Set H} (hR : IsOutputStrictlyIncrementallyPositive γ R) :
    HasIncrementalGainBound γ R := by
  intro u₁ u₂ y₁ y₂ hy₁ hy₂
  rcases eq_or_ne y₁ y₂ with rfl | hy
  · rw [sub_self, norm_zero]; positivity
  · have hpos : 0 < ‖y₁ - y₂‖ := norm_sub_pos_iff.mpr hy
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (u₁ - u₂) (y₁ - y₂)) hγ
    have hsq : ‖y₁ - y₂‖ * ‖y₁ - y₂‖ ≤ (γ * ‖u₁ - u₂‖) * ‖y₁ - y₂‖ := by
      calc ‖y₁ - y₂‖ * ‖y₁ - y₂‖ = ‖y₁ - y₂‖ ^ 2 := (sq ‖y₁ - y₂‖).symm
        _ ≤ γ * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := hR hy₁ hy₂
        _ ≤ (γ * ‖u₁ - u₂‖) * ‖y₁ - y₂‖ := by linarith
    exact le_of_mul_le_mul_right hsq hpos
/-- Monotonicity of `IsInputStrictlyIncrementallyPositive` with respect to decreasing $\mu$. -/
theorem IsInputStrictlyIncrementallyPositive.mono {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) {R : H → Set H}
    (hR : IsInputStrictlyIncrementallyPositive μ₂ R) : IsInputStrictlyIncrementallyPositive μ₁ R :=
  fun _ _ _ _ hy₁ hy₂ ↦ (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)).trans (hR hy₁ hy₂)
/-- Every $\mu$-input strictly positive relation with $\mu \ge 0$ is incrementally positive. -/
theorem IsInputStrictlyIncrementallyPositive.isIncrementallyPositive {μ : ℝ} (hμ : 0 ≤ μ)
    {R : H → Set H} (hR : IsInputStrictlyIncrementallyPositive μ R) : IsIncrementallyPositive R :=
  fun _ _ _ _ hy₁ hy₂ ↦ (mul_nonneg hμ (sq_nonneg _)).trans (hR hy₁ hy₂)
/-- Every input-strictly incrementally positive relation is incrementally positive. -/
theorem IsStrictlyInputPositive.isIncrementallyPositive {R : H → Set H}
    (hR : IsStrictlyInputPositive R) : IsIncrementallyPositive R :=
  let ⟨_, hμ, h⟩ := hR; h.isIncrementallyPositive hμ.le
/-- Every $1/\gamma$-output strictly positive relation ($\gamma > 0$) is monotone. -/
theorem IsOutputStrictlyIncrementallyPositive.isIncrementallyPositive {γ : ℝ} (hγ : 0 < γ)
    {R : H → Set H} (hR : IsOutputStrictlyIncrementallyPositive γ R) : IsIncrementallyPositive R :=
  fun _ _ _ _ hy₁ hy₂ ↦ nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hR hy₁ hy₂)) hγ
/-- Monotonicity of `IsOutputStrictlyIncrementallyPositive` in $\gamma$ for $\gamma_1 > 0$. -/
theorem IsOutputStrictlyIncrementallyPositive.mono {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂)
    {R : H → Set H} (hR : IsOutputStrictlyIncrementallyPositive γ₁ R) :
    IsOutputStrictlyIncrementallyPositive γ₂ R := fun _ _ _ _ hy₁ hy₂ ↦
    (hR hy₁ hy₂).trans (mul_le_mul_of_nonneg_right hγ ((hR.isIncrementallyPositive hγ₁) hy₁ hy₂))
/-- Every output-strictly incrementally positive relation is incrementally positive. -/
theorem IsStrictlyOutputPositive.isIncrementallyPositive {R : H → Set H}
    (hR : IsStrictlyOutputPositive R) : IsIncrementallyPositive R :=
  let ⟨_, hγ, h⟩ := hR; h.isIncrementallyPositive hγ
/-- Every output-strictly incrementally positive relation has a positive incremental gain bound. -/
theorem IsStrictlyOutputPositive.exists_hasIncrementalGainBound {R : H → Set H}
    (hR : IsStrictlyOutputPositive R) : ∃ γ > 0, HasIncrementalGainBound γ R :=
  let ⟨γ, hγ, h⟩ := hR; ⟨γ, hγ, h.hasIncrementalGainBound hγ.le⟩
/-- The zero relation `zeroRelation H` is incrementally positive. -/
theorem isIncrementallyPositive_zeroRelation : IsIncrementallyPositive (zeroRelation H) := by
  intro u₁ u₂ y₁ y₂ hy₁ hy₂; rw [mem_zeroRelation_iff] at hy₁ hy₂; simp [hy₁, hy₂]
/-- `zeroRelation H` is $1/\gamma$-output strictly incrementally positive for all $\gamma \ge 0$. -/
theorem IsOutputStrictlyIncrementallyPositive.zeroRelation {γ : ℝ} (hγ : 0 ≤ γ) :
    IsOutputStrictlyIncrementallyPositive γ (zeroRelation H) := by
  intro u₁ u₂ y₁ y₂ hy₁ hy₂
  have hy : ‖y₁ - y₂‖ ^ 2 = 0 := by
    rw [mem_zeroRelation_iff.mp hy₁, mem_zeroRelation_iff.mp hy₂, sub_self, norm_zero, sq, mul_zero]
  rw [hy]; exact mul_nonneg hγ (isIncrementallyPositive_zeroRelation hy₁ hy₂)

/-! ### Scalar and Hilbert-Space Incremental Sector Bounds -/

/-- Scalar incremental sector bound $[\mu, \lambda]$ for a resistor function `r : ℝ → ℝ`. -/
def SatisfiesScalarSectorBound (μ lam : ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ i₁ i₂ : ℝ, μ * (i₁ - i₂) ^ 2 ≤ (i₁ - i₂) * (r i₁ - r i₂) ∧
    (i₁ - i₂) * (r i₁ - r i₂) ≤ lam * (i₁ - i₂) ^ 2
/-- Definitional expansion of `SatisfiesScalarSectorBound`. -/
theorem satisfiesScalarSectorBound_def (μ lam : ℝ) (r : ℝ → ℝ) :
    SatisfiesScalarSectorBound μ lam r = ∀ i₁ i₂ : ℝ,
      μ * (i₁ - i₂) ^ 2 ≤ (i₁ - i₂) * (r i₁ - r i₂) ∧
        (i₁ - i₂) * (r i₁ - r i₂) ≤ lam * (i₁ - i₂) ^ 2 := rfl
/-- Characterization of `SatisfiesScalarSectorBound`. -/
@[simp, grind =] theorem satisfiesScalarSectorBound_iff {μ lam : ℝ} {r : ℝ → ℝ} :
    SatisfiesScalarSectorBound μ lam r ↔ ∀ i₁ i₂ : ℝ,
      μ * (i₁ - i₂) ^ 2 ≤ (i₁ - i₂) * (r i₁ - r i₂) ∧
        (i₁ - i₂) * (r i₁ - r i₂) ≤ lam * (i₁ - i₂) ^ 2 := Iff.rfl
/-- Hilbert-space incremental sector bound $[\mu, \lambda]$ on a real inner product space. -/
def SatisfiesHilbertSectorBound (μ lam : ℝ) (R : H → Set H) : Prop :=
  ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
    0 ≤ ⟪(y₁ - y₂) - μ • (u₁ - u₂), lam • (u₁ - u₂) - (y₁ - y₂)⟫_ℝ
/-- Definitional expansion of `SatisfiesHilbertSectorBound`. -/
theorem satisfiesHilbertSectorBound_def (μ lam : ℝ) (R : H → Set H) :
    SatisfiesHilbertSectorBound μ lam R = ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
      0 ≤ ⟪(y₁ - y₂) - μ • (u₁ - u₂), lam • (u₁ - u₂) - (y₁ - y₂)⟫_ℝ := rfl
/-- Characterization of `SatisfiesHilbertSectorBound`. -/
@[simp, grind =] theorem satisfiesHilbertSectorBound_iff {μ lam : ℝ} {R : H → Set H} :
    SatisfiesHilbertSectorBound μ lam R ↔ ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
      0 ≤ ⟪(y₁ - y₂) - μ • (u₁ - u₂), lam • (u₁ - u₂) - (y₁ - y₂)⟫_ℝ := Iff.rfl
private lemma inner_sector_eq (μ lam : ℝ) (dx dy : H) : ⟪dy - μ • dx, lam • dx - dy⟫_ℝ =
      (μ + lam) * ⟪dx, dy⟫_ℝ - ‖dy‖ ^ 2 - μ * lam * ‖dx‖ ^ 2 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm dy dx]; ring
private lemma sector_inner_bounds {μ lam : ℝ} (hμlam : μ ≤ lam) {dx dy : H}
    (h : 0 ≤ ⟪dy - μ • dx, lam • dx - dy⟫_ℝ) :
    μ * ‖dx‖ ^ 2 ≤ ⟪dx, dy⟫_ℝ ∧ ⟪dx, dy⟫_ℝ ≤ lam * ‖dx‖ ^ 2 := by
  let a := ⟪dx, dy⟫_ℝ - μ * ‖dx‖ ^ 2; let b := lam * ‖dx‖ ^ 2 - ⟪dx, dy⟫_ℝ
  have hcs : ⟪dx, dy⟫_ℝ ^ 2 ≤ (‖dx‖ * ‖dy‖) ^ 2 := by
    rw [← sq_abs ⟪dx, dy⟫_ℝ]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm dx dy) 2
  have hab_mul : 0 ≤ a * b := by
    have hfact : a * b = ‖dx‖ ^ 2 * ⟪dy - μ • dx, lam • dx - dy⟫_ℝ +
        ((‖dx‖ * ‖dy‖) ^ 2 - ⟪dx, dy⟫_ℝ ^ 2) := by dsimp only [a, b]; rw [inner_sector_eq]; ring
    rw [hfact]; exact add_nonneg (mul_nonneg (sq_nonneg _) h) (sub_nonneg.mpr hcs)
  have hab_add : 0 ≤ a + b := by
    have hsum : a + b = (lam - μ) * ‖dx‖ ^ 2 := by dsimp only [a, b]; ring
    rw [hsum]; exact mul_nonneg (sub_nonneg.mpr hμlam) (sq_nonneg _)
  exact ⟨sub_nonneg.mp (by nlinarith [sq_nonneg a]), sub_nonneg.mp (by nlinarith [sq_nonneg b])⟩
/-- Quadratic reformulation of `SatisfiesHilbertSectorBound`. -/
theorem satisfiesHilbertSectorBound_iff_norm_sq_le {μ lam : ℝ} {R : H → Set H} :
    SatisfiesHilbertSectorBound μ lam R ↔ ∀ ⦃u₁ u₂ y₁ y₂ : H⦄, y₁ ∈ R u₁ → y₂ ∈ R u₂ →
      ‖y₁ - y₂‖ ^ 2 + μ * lam * ‖u₁ - u₂‖ ^ 2 ≤ (μ + lam) * ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := by
  simp only [satisfiesHilbertSectorBound_iff, inner_sector_eq]
  refine forall₄_congr fun u₁ u₂ y₁ y₂ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith
/-- Sector bound $[\mu, \lambda]$ ($\mu \le \lambda$) implies $\mu$-input strict positivity. -/
theorem SatisfiesHilbertSectorBound.isInputStrictlyIncrementallyPositive {μ lam : ℝ}
    (hμlam : μ ≤ lam) {R : H → Set H} (hR : SatisfiesHilbertSectorBound μ lam R) :
    IsInputStrictlyIncrementallyPositive μ R :=
  fun _ _ _ _ hy₁ hy₂ ↦ (sector_inner_bounds hμlam (hR hy₁ hy₂)).1
/-- Sector bound $[\mu, \lambda]$ ($0 \le \mu \le \lambda$) gives secant gain $\lambda$. -/
theorem SatisfiesHilbertSectorBound.isOutputStrictlyIncrementallyPositive {μ lam : ℝ}
    (hμ : 0 ≤ μ) (hμlam : μ ≤ lam) {R : H → Set H} (hR : SatisfiesHilbertSectorBound μ lam R) :
    IsOutputStrictlyIncrementallyPositive lam R := by
  intro u₁ u₂ y₁ y₂ hy₁ hy₂; have hsec := hR hy₁ hy₂; have hup := (sector_inner_bounds hμlam hsec).2
  linarith [inner_sector_eq μ lam (u₁ - u₂) (y₁ - y₂), mul_nonneg hμ (sub_nonneg.mpr hup)]
/-- Sector bound $[\mu, \lambda]$ ($0 \le \mu \le \lambda$) gives gain bound $\lambda$. -/
theorem SatisfiesHilbertSectorBound.hasIncrementalGainBound {μ lam : ℝ}
    (hμ : 0 ≤ μ) (hμlam : μ ≤ lam) {R : H → Set H} (hR : SatisfiesHilbertSectorBound μ lam R) :
    HasIncrementalGainBound lam R :=
  (hR.isOutputStrictlyIncrementallyPositive hμ hμlam).hasIncrementalGainBound (hμ.trans hμlam)
private lemma real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  calc ⟪a, b⟫_ℝ = ⟪a • (1 : ℝ), b • (1 : ℝ)⟫_ℝ := by simp
    _ = a * (b * ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ) := by rw [real_inner_smul_left, real_inner_smul_right]
    _ = a * b := by rw [real_inner_self_eq_norm_sq, norm_one]; ring
/-- Equivalence of scalar and Hilbert-space sector bounds for `r : ℝ → ℝ` ($\mu \le \lambda$). -/
theorem satisfiesScalarSectorBound_iff_hilbertSectorBound {μ lam : ℝ} (hμlam : μ ≤ lam)
    {r : ℝ → ℝ} : SatisfiesScalarSectorBound μ lam r ↔
      SatisfiesHilbertSectorBound μ lam (MonotoneOperator.ofFun r) := by
  constructor
  · intro h i₁ i₂ y₁ y₂ hy₁ hy₂
    rw [MonotoneOperator.mem_ofFun_iff] at hy₁ hy₂; subst hy₁; subst hy₂
    rw [real_inner_eq_mul, smul_eq_mul, smul_eq_mul]; obtain ⟨h1, h2⟩ := h i₁ i₂
    rcases eq_or_ne (i₁ - i₂) 0 with hdi | hdi
    · have heq : i₁ = i₂ := sub_eq_zero.mp hdi; simp [heq]
    · have hprod := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      have hfact : ((i₁ - i₂) * (r i₁ - r i₂) - μ * (i₁ - i₂) ^ 2) *
          (lam * (i₁ - i₂) ^ 2 - (i₁ - i₂) * (r i₁ - r i₂)) =
          (i₁ - i₂) ^ 2 *
            ((r i₁ - r i₂ - μ * (i₁ - i₂)) * (lam * (i₁ - i₂) - (r i₁ - r i₂))) := by ring
      rw [hfact] at hprod; exact nonneg_of_mul_nonneg_right hprod (sq_pos_of_ne_zero hdi)
  · intro h i₁ i₂
    obtain ⟨h1, h2⟩ := sector_inner_bounds hμlam (h (u₁ := i₁) (u₂ := i₂) rfl rfl)
    rw [real_inner_eq_mul, Real.norm_eq_abs, sq_abs] at h1 h2; exact ⟨h1, h2⟩
end IncrementalProperties

/-! ### Closure of Incremental Positivity under Sum and Inversion -/

section PositivityClosure
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Pointwise addition of two incrementally positive relations is incrementally positive. -/
theorem IsIncrementallyPositive.opAdd {A B : H → Set H}
    (hA : IsIncrementallyPositive A) (hB : IsIncrementallyPositive B) :
    IsIncrementallyPositive (MonotoneOperator.opAdd A B) := by
  rintro u₁ u₂ _ _ ⟨y₁, hy₁, z₁, hz₁, rfl⟩ ⟨y₂, hy₂, z₂, hz₂, rfl⟩
  rw [show (y₁ + z₁) - (y₂ + z₂) = (y₁ - y₂) + (z₁ - z₂) by abel, inner_add_right]
  exact add_nonneg (hA hy₁ hy₂) (hB hz₁ hz₂)
/-- Relational inversion preserves incremental positivity. -/
theorem IsIncrementallyPositive.opInv {A : H → Set H} (hA : IsIncrementallyPositive A) :
    IsIncrementallyPositive (MonotoneOperator.opInv A) :=
  fun _ _ _ _ hu₁ hu₂ ↦ by rw [real_inner_comm]; exact hA hu₁ hu₂
/-- Relational inversion is an equivalence for `IsIncrementallyPositive`. -/
theorem isIncrementallyPositive_opInv_iff {A : H → Set H} :
    IsIncrementallyPositive (MonotoneOperator.opInv A) ↔ IsIncrementallyPositive A :=
  ⟨fun h ↦ h.opInv, fun h ↦ h.opInv⟩
/-- Sum of $\mu_A$- and $\mu_B$-input strictly positive relations is $(\mu_A + \mu_B)$-strict. -/
theorem IsInputStrictlyIncrementallyPositive.opAdd {μA μB : ℝ} {A B : H → Set H}
    (hA : IsInputStrictlyIncrementallyPositive μA A)
    (hB : IsInputStrictlyIncrementallyPositive μB B) :
    IsInputStrictlyIncrementallyPositive (μA + μB) (MonotoneOperator.opAdd A B) := by
  rintro u₁ u₂ _ _ ⟨y₁, hy₁, z₁, hz₁, rfl⟩ ⟨y₂, hy₂, z₂, hz₂, rfl⟩
  rw [show (y₁ + z₁) - (y₂ + z₂) = (y₁ - y₂) + (z₁ - z₂) by abel, inner_add_right, add_mul]
  exact add_le_add (hA hy₁ hy₂) (hB hz₁ hz₂)
/-- If `A` and `B` are input-strictly incrementally positive, so is `A + B`. -/
theorem IsStrictlyInputPositive.opAdd {A B : H → Set H}
    (hA : IsStrictlyInputPositive A) (hB : IsStrictlyInputPositive B) :
    IsStrictlyInputPositive (MonotoneOperator.opAdd A B) :=
  let ⟨μA, hμA, hA'⟩ := hA; let ⟨μB, hμB, hB'⟩ := hB; ⟨μA + μB, add_pos hμA hμB, hA'.opAdd hB'⟩
/-- Sum of output-strictly positive relations with gains $\gamma_A, \gamma_B > 0$. -/
theorem IsOutputStrictlyIncrementallyPositive.opAdd {γA γB : ℝ} (hγA : 0 < γA) (hγB : 0 < γB)
    {A B : H → Set H} (hA : IsOutputStrictlyIncrementallyPositive γA A)
    (hB : IsOutputStrictlyIncrementallyPositive γB B) :
    IsOutputStrictlyIncrementallyPositive (γA + γB) (MonotoneOperator.opAdd A B) := by
  rintro u₁ u₂ _ _ ⟨y₁, hy₁, z₁, hz₁, rfl⟩ ⟨y₂, hy₂, z₂, hz₂, rfl⟩
  let a := ‖y₁ - y₂‖; let b := ‖z₁ - z₂‖
  let ipA := ⟪u₁ - u₂, y₁ - y₂⟫_ℝ; let ipB := ⟪u₁ - u₂, z₁ - z₂⟫_ℝ
  have ha : γB * a ^ 2 ≤ γB * (γA * ipA) := mul_le_mul_of_nonneg_left (hA hy₁ hy₂) hγB.le
  have hb : γA * b ^ 2 ≤ γA * (γB * ipB) := mul_le_mul_of_nonneg_left (hB hz₁ hz₂) hγA.le
  have hsum := mul_le_mul_of_nonneg_left (add_le_add ha hb) (add_pos hγA hγB).le
  have hident : γA * γB * (a + b) ^ 2 + (γB * a - γA * b) ^ 2 =
      (γA + γB) * (γB * a ^ 2 + γA * b ^ 2) := by ring
  have hrhs : (γA + γB) * (γB * (γA * ipA) + γA * (γB * ipB)) =
      γA * γB * ((γA + γB) * (ipA + ipB)) := by ring
  have hscaled : γA * γB * (a + b) ^ 2 ≤ γA * γB * ((γA + γB) * (ipA + ipB)) := by
    linarith [sq_nonneg (γB * a - γA * b)]
  have hab_le := le_of_mul_le_mul_left hscaled (mul_pos hγA hγB)
  have htri : ‖(y₁ - y₂) + (z₁ - z₂)‖ ^ 2 ≤ (a + b) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (y₁ - y₂) (z₁ - z₂)) 2
  rw [show (y₁ + z₁) - (y₂ + z₂) = (y₁ - y₂) + (z₁ - z₂) by abel, inner_add_right]
  exact htri.trans hab_le
private lemma opAdd_zero_secant_left {γB : ℝ} (hγB : 0 ≤ γB) {A B : H → Set H}
    (hA : IsOutputStrictlyIncrementallyPositive 0 A)
    (hB : IsOutputStrictlyIncrementallyPositive γB B) (hAp : IsIncrementallyPositive A) :
    IsOutputStrictlyIncrementallyPositive γB (MonotoneOperator.opAdd A B) := by
  rintro u₁ u₂ _ _ ⟨y₁, hy₁, z₁, hz₁, rfl⟩ ⟨y₂, hy₂, z₂, hz₂, rfl⟩; have hy0 : y₁ - y₂ = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (y₁ - y₂), hA hy₁ hy₂])
  have hnorm : ‖(y₁ + z₁) - (y₂ + z₂)‖ ^ 2 = ‖z₁ - z₂‖ ^ 2 := by
    rw [show (y₁ + z₁) - (y₂ + z₂) = (y₁ - y₂) + (z₁ - z₂) by abel, hy0, zero_add]
  rw [hnorm, show (y₁ + z₁) - (y₂ + z₂) = (y₁ - y₂) + (z₁ - z₂) by abel, inner_add_right]
  linarith [hB hz₁ hz₂, mul_nonneg hγB (hAp hy₁ hy₂)]
/-- Nonnegative-gain `IsOutputStrictlyIncrementallyPositive.opAdd` for positive relations. -/
theorem IsOutputStrictlyIncrementallyPositive.opAdd_of_isIncrementallyPositive {γA γB : ℝ}
    (hγA : 0 ≤ γA) (hγB : 0 ≤ γB) {A B : H → Set H}
    (hA : IsOutputStrictlyIncrementallyPositive γA A)
    (hB : IsOutputStrictlyIncrementallyPositive γB B)
    (hAp : IsIncrementallyPositive A) (hBp : IsIncrementallyPositive B) :
    IsOutputStrictlyIncrementallyPositive (γA + γB) (MonotoneOperator.opAdd A B) := by
  rcases eq_or_lt_of_le hγA with rfl | hγA_pos
  · simpa using opAdd_zero_secant_left hγB hA hB hAp
  · rcases eq_or_lt_of_le hγB with rfl | hγB_pos
    · rw [add_zero, MonotoneOperator.opAdd_comm]; exact opAdd_zero_secant_left hγA hB hA hBp
    · exact hA.opAdd hγA_pos hγB_pos hB
/-- If `A` and `B` are output-strictly incrementally positive, so is `A + B`. -/
theorem IsStrictlyOutputPositive.opAdd {A B : H → Set H}
    (hA : IsStrictlyOutputPositive A) (hB : IsStrictlyOutputPositive B) :
    IsStrictlyOutputPositive (MonotoneOperator.opAdd A B) :=
  let ⟨γA, hγA, hA'⟩ := hA; let ⟨γB, hγB, hB'⟩ := hB
  ⟨γA + γB, add_pos hγA hγB, hA'.opAdd hγA hγB hB'⟩
/-- If `A` is $\mu$-input strictly positive ($\mu > 0$), $A^{-1}$ has secant gain $\mu^{-1}$. -/
theorem IsInputStrictlyIncrementallyPositive.opInv {μ : ℝ} (hμ : 0 < μ) {A : H → Set H}
    (hA : IsInputStrictlyIncrementallyPositive μ A) :
    IsOutputStrictlyIncrementallyPositive μ⁻¹ (MonotoneOperator.opInv A) :=
  fun _ _ _ _ hu₁ hu₂ ↦ by rw [real_inner_comm]; exact (le_inv_mul_iff₀ hμ).mpr (hA hu₁ hu₂)
/-- If `A` has secant gain $\gamma > 0$, $A^{-1}$ is $\gamma^{-1}$-input strictly positive. -/
theorem IsOutputStrictlyIncrementallyPositive.opInv {γ : ℝ} (hγ : 0 < γ) {A : H → Set H}
    (hA : IsOutputStrictlyIncrementallyPositive γ A) :
    IsInputStrictlyIncrementallyPositive γ⁻¹ (MonotoneOperator.opInv A) :=
  fun _ _ _ _ hu₁ hu₂ ↦ by rw [real_inner_comm]; exact (inv_mul_le_iff₀ hγ).mpr (hA hu₁ hu₂)
/-- Duality between $\gamma^{-1}$-input strictness of $A^{-1}$ and secant gain $\gamma$ of $A$. -/
theorem isInputStrictlyIncrementallyPositive_opInv_iff {γ : ℝ} (hγ : 0 < γ) {A : H → Set H} :
    IsInputStrictlyIncrementallyPositive γ⁻¹ (MonotoneOperator.opInv A) ↔
      IsOutputStrictlyIncrementallyPositive γ A :=
  ⟨fun h ↦ by simpa using h.opInv (inv_pos.mpr hγ), fun h ↦ h.opInv hγ⟩
/-- Duality between secant gain $\mu^{-1}$ of $A^{-1}$ and $\mu$-input strictness of $A$. -/
theorem isOutputStrictlyIncrementallyPositive_opInv_iff {μ : ℝ} (hμ : 0 < μ) {A : H → Set H} :
    IsOutputStrictlyIncrementallyPositive μ⁻¹ (MonotoneOperator.opInv A) ↔
      IsInputStrictlyIncrementallyPositive μ A :=
  ⟨fun h ↦ by simpa using h.opInv (inv_pos.mpr hμ), fun h ↦ h.opInv hμ⟩
/-- If `A` is input-strictly incrementally positive, $A^{-1}$ is output-strictly positive. -/
theorem IsStrictlyInputPositive.opInv {A : H → Set H} (hA : IsStrictlyInputPositive A) :
    IsStrictlyOutputPositive (MonotoneOperator.opInv A) :=
  let ⟨μ, hμ, hA'⟩ := hA; ⟨μ⁻¹, inv_pos.mpr hμ, hA'.opInv hμ⟩
/-- If `A` is output-strictly incrementally positive, $A^{-1}$ is input-strictly positive. -/
theorem IsStrictlyOutputPositive.opInv {A : H → Set H} (hA : IsStrictlyOutputPositive A) :
    IsStrictlyInputPositive (MonotoneOperator.opInv A) :=
  let ⟨γ, hγ, hA'⟩ := hA; ⟨γ⁻¹, inv_pos.mpr hγ, hA'.opInv hγ⟩
/-- $A^{-1}$ is input-strictly incrementally positive iff $A$ is output-strictly positive. -/
theorem isStrictlyInputPositive_opInv_iff {A : H → Set H} :
    IsStrictlyInputPositive (MonotoneOperator.opInv A) ↔ IsStrictlyOutputPositive A :=
  ⟨fun h ↦ h.opInv, fun h ↦ h.opInv⟩
/-- $A^{-1}$ is output-strictly incrementally positive iff $A$ is input-strictly positive. -/
theorem isStrictlyOutputPositive_opInv_iff {A : H → Set H} :
    IsStrictlyOutputPositive (MonotoneOperator.opInv A) ↔ IsStrictlyInputPositive A :=
  ⟨fun h ↦ h.opInv, fun h ↦ h.opInv⟩
end PositivityClosure

end Papers.arxiv_2204_01434
