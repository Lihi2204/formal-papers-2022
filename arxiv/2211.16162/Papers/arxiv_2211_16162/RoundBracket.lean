module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Scalable Hierarchical Over-the-Air Federated Learning", arXiv:2211.16162 (v3),
   https://arxiv.org/abs/2211.16162. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_16162.SlotOrthogonality
public import PaperLib.Optimization.FirstOrder.ProximalGradient
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Repaired Error Bracket, Active-Set Indicators, and $L^2$ Quadratic Helpers

Defines the repaired per-round additive error bracket `multiAirFedErrorBracket` together with
shared active-set indicator measurability/adaptivity helpers and the orthogonal three-term
$L^2$ Young inequality (`integral_norm_add_three_sq_le_of_orth`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16162».multiAirFedErrorBracket`, `multiAirFedErrorBracket_nonneg`,
  `multiAirFedErrorBracket_zero_noise`: repaired per-round additive error bracket.
* `Papers.«arxiv-2211.16162».finsetInd`, `measurable_inv_totalActiveDevices`,
  `adaptedBefore_aInter_active`, `adaptedBefore_inv_card_aInter`,
  `adaptedBefore_inv_card_aIntra`: active-set indicator and inverse-cardinality helpers.
* `Papers.«arxiv-2211.16162».integral_norm_add_three_sq_le_of_orth`: $L^2$ bound
  `E[‖a + b + c‖²] ≤ 2 E[‖a‖²] + 3 E[‖b‖²] + 2 E[‖c‖²]` when `E[⟪a, c⟫] = 0`.

## Source correspondence

* `MultiServerFL_Revised_arXiv.tex` (`arXiv:2211.16162v3`), Section V (`\label{convergence}`) and
  Appendix A (`\label{diffnorm}`, `\label{RHS1}`, `\label{2RHS21}`).

## Formalization notes

* Appendix A omits cross-terms between prior-round reference discrepancy, cumulative drift, and
  zero-mean round noise; `multiAirFedErrorBracket` and `integral_norm_add_three_sq_le_of_orth`
  provide the repaired exact constants (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace

universe u₁ u₂ u₃

/-! ### Repaired One-Round Error Bracket -/

/-- Repaired per-round additive stochastic-and-interference error bracket in the one-round
descent and multi-round convergence bounds of `MultiAirFed`. -/
noncomputable def multiAirFedErrorBracket (L μ : ℝ) (τ γ : ℕ)
    (σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu vd : ℝ) : ℝ :=
  L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) * eInvAo +
  L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
  L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) +
  L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA +
  eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
    L * μ ^ 2 * (τ : ℝ) * eSqRatio) * vuo +
  eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
    L * μ ^ 2 * (τ : ℝ) * eInvA) * vdo +
  L / 2 * eInvSqA * vu +
  eInvSqA * (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L) * vd

theorem multiAirFedErrorBracket_def (L μ : ℝ) (τ γ : ℕ)
    (σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu vd : ℝ) :
    multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu vd =
      L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) * eInvAo +
      L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
      L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) +
      L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA +
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eSqRatio) * vuo +
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eInvA) * vdo +
      L / 2 * eInvSqA * vu +
      eInvSqA * (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L) * vd := by
  rfl

theorem multiAirFedErrorBracket_apply (L μ : ℝ) (τ γ : ℕ)
    (σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu vd : ℝ) :
    multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio vuo vdo vu vd =
      L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) * eInvAo +
      L * μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
      L ^ 2 * μ ^ 3 * (σ ^ 2 / B) * ((γ : ℝ) * ((γ : ℝ) - 1) / 2) +
      L * μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA +
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eSqRatio) * vuo +
      eInvSqAo * (L ^ 2 * μ ^ 3 * ((τ : ℝ) * ((τ : ℝ) - 1) / 2 + (τ : ℝ) * (γ : ℝ)) +
        L * μ ^ 2 * (τ : ℝ) * eInvA) * vdo +
      L / 2 * eInvSqA * vu +
      eInvSqA * (2 * L ^ 2 * μ * ((τ : ℝ) + (γ : ℝ)) + 3 / 2 * L * eInvA + 5 / 2 * L) * vd := by
  rfl

private theorem natCast_mul_pred_div_two_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases n with _ | n
  · simp
  · have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
    rw [Nat.cast_succ, add_sub_cancel_right]
    positivity

/-- Nonnegativity of `multiAirFedErrorBracket` under standard parameter sign assumptions. -/
theorem multiAirFedErrorBracket_nonneg {L μ : ℝ} (τ γ : ℕ) {σ B eInvAo eInvSqAo eInvA eInvSqA
    eSqRatio vuo vdo vu vd : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) (hB : 0 ≤ B)
    (he1 : 0 ≤ eInvAo) (he2 : 0 ≤ eInvSqAo) (he3 : 0 ≤ eInvA) (he4 : 0 ≤ eInvSqA)
    (he5 : 0 ≤ eSqRatio) (hv1 : 0 ≤ vuo) (hv2 : 0 ≤ vdo) (hv3 : 0 ≤ vu) (hv4 : 0 ≤ vd) :
    0 ≤ multiAirFedErrorBracket L μ τ γ σ B eInvAo eInvSqAo eInvA eInvSqA eSqRatio
      vuo vdo vu vd := by
  have hτ := natCast_mul_pred_div_two_nonneg τ
  have hγ := natCast_mul_pred_div_two_nonneg γ
  have hvar : 0 ≤ σ ^ 2 / B := div_nonneg (sq_nonneg σ) hB
  rw [multiAirFedErrorBracket_apply]
  positivity

/-- Under zero stochastic gradient variance (`σ = 0`) and error-free communication (`0`),
`multiAirFedErrorBracket` vanishes identically. -/
@[simp]
theorem multiAirFedErrorBracket_zero_noise (L μ : ℝ) (τ γ : ℕ)
    (B eInvAo eInvSqAo eInvA eInvSqA eSqRatio : ℝ) :
    multiAirFedErrorBracket L μ τ γ 0 B eInvAo eInvSqAo eInvA eInvSqA eSqRatio 0 0 0 0 = 0 := by
  simp [multiAirFedErrorBracket_apply]

/-! ### Active-Set Indicator and Bounded $L^2$ Helpers -/

/-- Real indicator `1` if `a ∈ s` else `0` for a finite active-device set `s : Finset α`. -/
noncomputable def finsetInd {α : Type*} (a : α) (s : Finset α) : ℝ :=
  by classical exact if a ∈ s then 1 else 0

theorem measurable_finsetInd {α : Type*} (a : α) : Measurable (finsetInd a) :=
  Measurable.ite (measurableSet_mem_finset a) measurable_const measurable_const

theorem abs_finsetInd_le_one {α : Type*} (a : α) (s : Finset α) :
    |finsetInd a s| ≤ 1 := by classical dsimp only [finsetInd]; split_ifs <;> norm_num

theorem finsetInd_nonneg {α : Type*} (a : α) (s : Finset α) : 0 ≤ finsetInd a s := by
  classical dsimp only [finsetInd]; split_ifs <;> norm_num

theorem finsetInd_le_one {α : Type*} (a : α) (s : Finset α) : finsetInd a s ≤ 1 := by
  classical dsimp only [finsetInd]; split_ifs <;> norm_num

@[simp]
theorem finsetInd_sq {α : Type*} (a : α) (s : Finset α) :
    finsetInd a s ^ 2 = finsetInd a s := by
  classical dsimp only [finsetInd]; split_ifs <;> norm_num

@[simp]
theorem finsetInd_of_mem {α : Type*} {a : α} {s : Finset α} (ha : a ∈ s) :
    finsetInd a s = 1 := by
  classical simp [finsetInd, ha]

@[simp]
theorem finsetInd_of_notMem {α : Type*} {a : α} {s : Finset α} (ha : a ∉ s) :
    finsetInd a s = 0 := by
  classical simp [finsetInd, ha]

theorem sum_univ_finsetInd_eq_card {α : Type*} [Fintype α] (s : Finset α) :
    ∑ a : α, finsetInd a s = (s.card : ℝ) := by
  classical simp [finsetInd, Finset.sum_ite_mem]

theorem sum_mem_eq_univ_finsetInd {α M : Type*} [Fintype α] [AddCommMonoid M]
    [Module ℝ M] (s : Finset α) (v : α → M) :
    ∑ a ∈ s, v a = ∑ a : α, finsetInd a s • v a := by
  classical simp [finsetInd, Finset.sum_ite_mem]

theorem measurable_card {α : Type*} [Finite α] :
    Measurable fun s : Finset α ↦ (s.card : ℝ) := by
  classical let _inst := Fintype.ofFinite α
  rw [show (fun s : Finset α ↦ (s.card : ℝ)) = fun s ↦ ∑ a : α, finsetInd a s from
    funext fun s ↦ (sum_univ_finsetInd_eq_card s).symm]
  exact Finset.measurable_sum Finset.univ fun a _ ↦ measurable_finsetInd a

theorem measurable_inv_totalActiveDevices {Cluster Device : Type*} [Finite Device]
    (C : Finset Cluster) :
    Measurable fun A : Cluster → Finset Device ↦ (totalActiveDevices C A : ℝ)⁻¹ := by
  classical
  rw [show (fun A : Cluster → Finset Device ↦ (totalActiveDevices C A : ℝ)⁻¹) =
      fun A ↦ (∑ x ∈ C, ((A x).card : ℝ))⁻¹ from funext fun A ↦ by
        simp [totalActiveDevices_apply]]
  exact (Finset.measurable_sum C fun x _ ↦ measurable_card.comp (measurable_pi_apply x)).inv

theorem integrable_finset_sum_fun' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem memLp_bdd_smul' {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Ω → ℝ} (hc : Measurable c) {M : ℝ} (hcBdd : ∀ ω, |c ω| ≤ M)
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 P) :
    MemLp (fun ω ↦ c ω • v ω) 2 P := by
  have hASM : AEStronglyMeasurable (fun ω ↦ c ω • v ω) P :=
    hc.aestronglyMeasurable.smul hv.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hASM]
  refine Integrable.mono' ((hv.integrable_norm_pow (by norm_num)).const_mul (M ^ 2))
    (hASM.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right
    (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcBdd ω) 2) (sq_nonneg _)

theorem memLp_finset_sum_fun' {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → EuclideanSpace ℝ (Fin d)} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem inv_nat_le_one (n : ℕ) : ((n : ℝ)⁻¹) ≤ 1 := by
  rcases n with _ | n <;> [norm_num; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)]

theorem totalActiveDevices_pos_of_nonempty {Cluster Device : Type*} {C : Finset Cluster}
    {A : Cluster → Finset Device} (hC : C.Nonempty) (hA : ∀ x ∈ C, (A x).Nonempty) :
    0 < totalActiveDevices C A := by
  rcases hC with ⟨x₀, hx₀⟩; rw [totalActiveDevices_apply]
  exact lt_of_lt_of_le (Finset.card_pos.mpr (hA x₀ hx₀))
    (Finset.single_le_sum (f := fun x ↦ (A x).card) (fun _ _ ↦ Nat.zero_le _) hx₀)

theorem adaptedBefore_aInter_active {d : ℕ} {Cluster : Type u₁} {Device : Type u₂}
    {Ξ : Type u₃} {Ω : Type*} [MeasurableSpace Ξ]
    (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
    (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
    (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
    (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (τ γ r T : ℕ) :
    AdaptedBefore (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) τ γ T true (fun ω x ↦ AInter r x ω) :=
  adaptedBefore_comp measurable_down (adaptedBefore_active_slot
    (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter) τ γ T (s := .aInter r) (by simp))

theorem adaptedBefore_inv_card_aInter {d : ℕ} {Cluster : Type u₁} {Device : Type u₂}
    {Ξ : Type u₃} {Ω : Type*} [Finite Device] [MeasurableSpace Ξ]
    (C : Finset Cluster) (τ γ : ℕ)
    (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
    (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
    (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
    (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    {r T : ℕ} (hT : r * (2 * τ + γ + 3) + 2 * τ + γ < T) :
    AdaptedBefore (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) τ γ T false
      (fun ω ↦ (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹) :=
  adaptedBefore_comp (measurable_inv_totalActiveDevices C)
    (adaptedBefore_comp measurable_down (adaptedBefore_slot_lt
      (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter) false (s := .aInter r) (by simp only [slotTime_aInter]; exact hT)))

theorem adaptedBefore_inv_card_aIntra {d : ℕ} {Cluster : Type u₁} {Device : Type u₂}
    {Ξ : Type u₃} {Ω : Type*} [Finite Device] [MeasurableSpace Ξ]
    (τ γ : ℕ) (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device)
    (AInter : ℕ → Cluster → Ω → Finset Device)
    (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
    (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
    (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
    {r i T : ℕ} (hT : r * (2 * τ + γ + 3) + 2 * i < T) (x : Cluster) :
    AdaptedBefore (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) τ γ T false
      (fun ω ↦ ((AIntra r i x ω).card : ℝ)⁻¹) :=
  adaptedBefore_comp measurable_card.inv
    (adaptedBefore_comp measurable_down (adaptedBefore_slot_lt
      (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter) false (s := .aIntra r i x) (by simp only [slotTime_aIntra]; exact hT)))

/-! ### Deterministic Quadratic, Sum, and Orthogonal $L^2$ Bounds -/

theorem norm_finset_sum_sq_le' {E ι : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  calc ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, (1 : ℝ) * ‖v i‖) ^ 2 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2
    _ ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖v i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
    _ = (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by simp

theorem norm_avg_sq_le' {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} (hs : s.Nonempty) (v : ι → E) :
    ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have hne : (s.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs.card_pos).ne'
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
  calc ((s.card : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ s, v i‖ ^ 2
    _ ≤ ((s.card : ℝ) ^ 2)⁻¹ * ((s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_finset_sum_sq_le' s v) (inv_nonneg.mpr (sq_nonneg _))
    _ = (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i‖ ^ 2 := by field_simp

theorem norm_convex_sum_sq_le {E ι : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (v : ι → E) :
    ‖∑ i ∈ s, p i • v i‖ ^ 2 ≤ ∑ i ∈ s, p i * ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, p i • v i‖ ≤ ∑ i ∈ s, Real.sqrt (p i) * (Real.sqrt (p i) * ‖v i‖) := by
    refine (norm_sum_le s _).trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hp i hi), ← mul_assoc, Real.mul_self_sqrt (hp i hi)]
  calc ‖∑ i ∈ s, p i • v i‖ ^ 2
    _ ≤ (∑ i ∈ s, Real.sqrt (p i) * (Real.sqrt (p i) * ‖v i‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i ∈ s, Real.sqrt (p i) ^ 2) * ∑ i ∈ s, (Real.sqrt (p i) * ‖v i‖) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (p i))
          (fun i ↦ Real.sqrt (p i) * ‖v i‖)
    _ = ∑ i ∈ s, p i * ‖v i‖ ^ 2 := by
        rw [Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hp i hi), hsum, one_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hp i hi)]

theorem sum_mul_range_sum_le' (m : ℕ) {a : ℕ → ℝ} (ha : ∀ j < m, 0 ≤ a j) :
    ∑ i ∈ Finset.range m, (i : ℝ) * (∑ j ∈ Finset.range i, a j) ≤
      ((m : ℝ) * ((m : ℝ) - 1) / 2) * ∑ j ∈ Finset.range m, a j := by
  have hcast : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring
  calc ∑ i ∈ Finset.range m, (i : ℝ) * (∑ j ∈ Finset.range i, a j)
    _ ≤ ∑ i ∈ Finset.range m, (i : ℝ) * (∑ j ∈ Finset.range m, a j) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Finset.mem_range.mp hi).le)
            fun j hj _ ↦ ha j (Finset.mem_range.mp hj)) (Nat.cast_nonneg i)
    _ = ((m : ℝ) * ((m : ℝ) - 1) / 2) * ∑ j ∈ Finset.range m, a j := by
        rw [← Finset.sum_mul, hcast m]

theorem norm_core_active_avg_sq_le' {E Cluster Device : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {C : Finset Cluster} (hC : C.Nonempty)
    {A : Cluster → Finset Device} (hA : ∀ x ∈ C, (A x).Nonempty) (v : Cluster → Device → E) :
    ‖(totalActiveDevices C A : ℝ)⁻¹ • ∑ x ∈ C, ∑ y ∈ A x, v x y‖ ^ 2 ≤
      (totalActiveDevices C A : ℝ)⁻¹ * ∑ x ∈ C, ∑ y ∈ A x, ‖v x y‖ ^ 2 := by
  classical
  rcases hC with ⟨x₀, hx₀⟩; rcases hA x₀ hx₀ with ⟨y₀, hy₀⟩
  have hne : (C.sigma A).Nonempty := ⟨⟨x₀, y₀⟩, Finset.mem_sigma.mpr ⟨hx₀, hy₀⟩⟩
  have hCard : (C.sigma A).card = totalActiveDevices C A := by
    simp [Finset.card_sigma, totalActiveDevices_apply]
  rw [← Finset.sum_sigma C A fun p ↦ v p.1 p.2,
    ← Finset.sum_sigma C A fun p ↦ ‖v p.1 p.2‖ ^ 2, ← hCard]
  exact norm_avg_sq_le' hne (fun p ↦ v p.1 p.2)

/-- For square-integrable `a b c` with `E[⟪a, c⟫] = 0`,
`E[‖a + b + c‖²] ≤ 2 E[‖a‖²] + 3 E[‖b‖²] + 2 E[‖c‖²]`. -/
theorem integral_norm_add_three_sq_le_of_orth {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b c : Ω → EuclideanSpace ℝ (Fin d)}
    (ha : MemLp a 2 P) (hb : MemLp b 2 P) (hc : MemLp c 2 P)
    (horth : ∫ ω, ⟪a ω, c ω⟫ ∂P = 0) :
    ∫ ω, ‖a ω + b ω + c ω‖ ^ 2 ∂P ≤
      2 * ∫ ω, ‖a ω‖ ^ 2 ∂P + 3 * ∫ ω, ‖b ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖c ω‖ ^ 2 ∂P := by
  have hintA : Integrable (fun ω ↦ ‖a ω‖ ^ 2) P := ha.integrable_norm_pow (by norm_num)
  have hintB : Integrable (fun ω ↦ ‖b ω‖ ^ 2) P := hb.integrable_norm_pow (by norm_num)
  have hintC : Integrable (fun ω ↦ ‖c ω‖ ^ 2) P := hc.integrable_norm_pow (by norm_num)
  have hintAC : Integrable (fun ω ↦ ⟪a ω, c ω⟫) P := ha.integrable_inner (𝕜 := ℝ) hc
  have hintLHS : Integrable (fun ω ↦ ‖a ω + b ω + c ω‖ ^ 2) P :=
    ((ha.add hb).add hc).integrable_norm_pow (by norm_num)
  have hpt : ∀ ω, ‖a ω + b ω + c ω‖ ^ 2 ≤
      (2 * ‖a ω‖ ^ 2 + 3 * ‖b ω‖ ^ 2 + 2 * ‖c ω‖ ^ 2) + 2 * ⟪a ω, c ω⟫ := fun ω ↦ by
    have hab := norm_add_sq_real (a ω + b ω) (c ω)
    have h0 := norm_add_sq_real (a ω) (b ω)
    have h1 := norm_sub_sq_real (a ω) (b ω)
    have h2 := norm_sub_sq_real (c ω) (b ω)
    have hin : ⟪a ω + b ω, c ω⟫ = ⟪a ω, c ω⟫ + ⟪b ω, c ω⟫ :=
      inner_add_left (𝕜 := ℝ) (a ω) (b ω) (c ω)
    have hsym : ⟪c ω, b ω⟫ = ⟪b ω, c ω⟫ := real_inner_comm _ _
    linarith [sq_nonneg ‖a ω - b ω‖, sq_nonneg ‖c ω - b ω‖]
  have hAB : Integrable (fun ω ↦ 2 * ‖a ω‖ ^ 2 + 3 * ‖b ω‖ ^ 2) P :=
    (hintA.const_mul 2).add (hintB.const_mul 3)
  have hRHS : Integrable (fun ω ↦ 2 * ‖a ω‖ ^ 2 + 3 * ‖b ω‖ ^ 2 + 2 * ‖c ω‖ ^ 2) P :=
    hAB.add (hintC.const_mul 2)
  have hle := integral_mono hintLHS (hRHS.add (hintAC.const_mul 2)) hpt
  change ∫ ω, ‖a ω + b ω + c ω‖ ^ 2 ∂P ≤
    ∫ ω, (2 * ‖a ω‖ ^ 2 + 3 * ‖b ω‖ ^ 2 + 2 * ‖c ω‖ ^ 2) + 2 * ⟪a ω, c ω⟫ ∂P at hle
  rw [integral_add hRHS (hintAC.const_mul 2), integral_const_mul, horth, mul_zero, add_zero,
    integral_add hAB (hintC.const_mul 2), integral_add (hintA.const_mul 2) (hintB.const_mul 3),
    integral_const_mul, integral_const_mul, integral_const_mul] at hle
  exact hle

end Papers.arxiv_2211_16162
