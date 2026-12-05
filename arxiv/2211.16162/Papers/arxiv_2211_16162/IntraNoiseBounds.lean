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

public import Papers.arxiv_2211_16162.RoundBracket
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Intra-Cluster Round Noise, Orthogonality, and Second-Moment Bounds

Defines the combined round-`r` intra-cluster stochastic and over-the-air noise vector
`roundIntraNoise` and proves its `L²` integrability, chronological adaptivity before the
inter-cluster active-set slot, orthogonality to earlier adapted test vectors, and second-moment
upper bound (`roundIntraNoise_orth_and_bound`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16162».roundIntraNoise`, `roundIntraNoise_def`, `roundIntraNoise_apply`:
  combined intra-cluster gradient and over-the-air noise vector for global round `r`.
* `Papers.«arxiv-2211.16162».roundIntraNoise_orth_and_bound`: `L²` regularity, slot adaptivity,
  zero-mean orthogonality, and four-term second-moment bound for `roundIntraNoise`.

## Source correspondence

* `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Appendix A (`\label{update}`,
  `\label{lipexp}`, `\label{RHS1}`, `\label{2RHS22}`, `\label{new_var}`). See
  `README.md#formalization-notes` for notes on intra-to-local drift coupling and conditional
  expectation bounds.
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace

universe u₁ u₂ u₃

section RoundIntraNoiseDef
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))

/-- Combined round-`r` intra-cluster noise (gradient mini-batch and intra-cluster over-the-air
errors plus local-step mini-batch noise) preceding the round-`r` inter-cluster slots. -/
noncomputable def roundIntraNoise (r : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let Ntot : ℝ := totalActiveDevices C (fun x ↦ AInter r x ω)
  (-((μ * Ntot⁻¹) • ∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
      ((AIntra r i x ω).card : ℝ)⁻¹ • ∑ y' ∈ AIntra r i x ω, nv (.xiIntra r i x y') ω)
  - (μ * Ntot⁻¹) • ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ, nv (.xiLocal r k x y) ω
  - (μ * Ntot⁻¹) • ∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
      ((AIntra r i x ω).card : ℝ)⁻¹ • nv (.errUIntra r i x) ω
  - (μ * Ntot⁻¹) • ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ i ∈ Finset.range τ,
      ((AIntra r i x ω).card : ℝ)⁻¹ • nv (.errDIntra r i x y) ω)

theorem roundIntraNoise_def :
    roundIntraNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit = fun r ω ↦
      let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit
      let Ntot : ℝ := totalActiveDevices C (fun x ↦ AInter r x ω)
      (-((μ * Ntot⁻¹) • ∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
          ((AIntra r i x ω).card : ℝ)⁻¹ • ∑ y' ∈ AIntra r i x ω, nv (.xiIntra r i x y') ω)
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ,
          nv (.xiLocal r k x y) ω
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
          ((AIntra r i x ω).card : ℝ)⁻¹ • nv (.errUIntra r i x) ω
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ i ∈ Finset.range τ,
          ((AIntra r i x ω).card : ℝ)⁻¹ • nv (.errDIntra r i x y) ω) := by rfl

@[simp]
theorem roundIntraNoise_apply (r : ℕ) (ω : Ω) :
    roundIntraNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r ω =
      let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit
      let Ntot : ℝ := totalActiveDevices C (fun x ↦ AInter r x ω)
      (-((μ * Ntot⁻¹) • ∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
          ((AIntra r i x ω).card : ℝ)⁻¹ • ∑ y' ∈ AIntra r i x ω, nv (.xiIntra r i x y') ω)
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ k ∈ Finset.range γ,
          nv (.xiLocal r k x y) ω
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ((AInter r x ω).card : ℝ) • ∑ i ∈ Finset.range τ,
          ((AIntra r i x ω).card : ℝ)⁻¹ • nv (.errUIntra r i x) ω
      - (μ * Ntot⁻¹) • ∑ x ∈ C, ∑ y ∈ AInter r x ω, ∑ i ∈ Finset.range τ,
          ((AIntra r i x ω).card : ℝ)⁻¹ • nv (.errDIntra r i x y) ω) := by rfl

private theorem inv_totalActiveDevices_mul_card_le_one (r : ℕ) {x : Cluster} (hx : x ∈ C)
    (ω : Ω) :
    (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ * ((AInter r x ω).card : ℝ) ≤ 1 := by
  rw [totalActiveDevices_apply]
  rcases (∑ x' ∈ C, (AInter r x' ω).card).eq_zero_or_pos with h0 | hpos
  · rw [h0]; norm_num
  · have hle : ((AInter r x ω).card : ℝ) ≤ ((∑ x' ∈ C, (AInter r x' ω).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun x' ↦ (AInter r x' ω).card)
        (fun _ _ ↦ Nat.zero_le _) hx
    rw [← div_eq_inv_mul, div_le_one (Nat.cast_pos.mpr hpos)]; exact hle

private theorem mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := (mul_le_of_le_one_left hb0 ha).trans hb

private theorem abs_neg_mul_le_of_unit {μ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |-(μ * p)| ≤ |μ| := by
  rw [abs_neg, abs_mul, abs_of_nonneg hp0]
  exact (mul_le_mul_of_nonneg_left hp1 (abs_nonneg μ)).trans_eq (mul_one _)

private theorem abs_neg_mul_four_le {μ a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    |-(μ * a * b * c)| ≤ |μ| := by
  rw [show -(μ * a * b * c) = -(μ * (a * (b * c))) by ring]
  exact abs_neg_mul_le_of_unit (mul_nonneg ha0 (mul_nonneg hb0 hc0))
    (mul_le_one_of_le_one ha1 (mul_nonneg hb0 hc0) (mul_le_one_of_le_one hb1 hc0 hc1))

private theorem sq_neg_mul_four_le {μ a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (-(μ * a * b * c)) ^ 2 ≤ μ ^ 2 := by
  rw [← sq_abs (-(μ * a * b * c)), ← sq_abs μ]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_neg_mul_four_le ha0 ha1 hb0 hb1 hc0 hc1) 2

end RoundIntraNoiseDef

section RoundIntraNoiseBounds
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))

omit P in
private theorem measurable_aInter_fun (r : ℕ)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s)) :
    Measurable fun ω x ↦ AInter r x ω := by
  rw [show (fun ω x ↦ AInter r x ω) = fun ω ↦ (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra
    AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter (.aInter r) ω).down from
    funext fun ω ↦ by simp only [multiAirFedPrimitiveDraw_aInter]]
  exact measurable_down.comp (hMeas (.aInter r))

omit P in
private theorem measurable_aIntra_fun (r i : ℕ) (x : Cluster)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s)) :
    Measurable (AIntra r i x) := by
  rw [show AIntra r i x = fun ω ↦ (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter
    ξIntra ξLocal εuIntra εdIntra εuInter εdInter (.aIntra r i x) ω).down from
    funext fun ω ↦ by simp only [multiAirFedPrimitiveDraw_aIntra]]
  exact measurable_down.comp (hMeas (.aIntra r i x))

omit [MeasurableSpace Ξ] [MeasurableSpace Ω] P in
private theorem measurable_aInter_card_ratio [Finite Device] (r : ℕ) (x : Cluster) :
    Measurable fun a : MultiAirFedSlotCodomain d Cluster Device Ξ (.aInter r) ↦
      ((a.down x).card : ℝ) ^ 2 / (totalActiveDevices C a.down : ℝ) ^ 2 := by
  have hM : Measurable fun A : Cluster → Finset Device ↦
      ((A x).card : ℝ) ^ 2 / (totalActiveDevices C A : ℝ) ^ 2 := by
    simp_rw [totalActiveDevices_apply, Nat.cast_sum]
    exact ((measurable_card.comp (measurable_pi_apply x)).pow_const 2).div
      ((Finset.measurable_sum C fun x' _ ↦
        measurable_card.comp (measurable_pi_apply x')).pow_const 2)
  exact hM.comp measurable_down

private theorem integrable_aInter_card_ratio [Finite Device] (r : ℕ)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s)) {x : Cluster} (hx : x ∈ C) :
    Integrable (fun ω ↦ ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) P := by
  have hm : Measurable fun ω ↦ ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2 := by
    simpa only [Function.comp_def, multiAirFedPrimitiveDraw_aInter] using
      (measurable_aInter_card_ratio (d := d) (Ξ := Ξ) C r x).comp (hMeas (.aInter r))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  rcases (totalActiveDevices C (fun x' ↦ AInter r x' ω)).eq_zero_or_pos with h0 | hpos
  · rw [h0]; norm_num
  · have hpos' : (0 : ℝ) < (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) :=
      Nat.cast_pos.mpr hpos
    rw [div_le_one (sq_pos_of_pos hpos')]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((div_le_one hpos').mp (by
      rw [div_eq_inv_mul]; exact inv_totalActiveDevices_mul_card_le_one C AInter r hx ω)) 2

private theorem sum_aInter_ratio_mul_le [Finite Device] {α c e eSqRatio : ℝ}
    (hC : C.Nonempty) (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ)
      AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter s))
    (hc : 0 ≤ c) (r : ℕ) {f : ℕ → Cluster → Ω → ℝ}
    (hf : ∀ i < τ, ∀ x ∈ C, ∫ ω, f i x ω ∂P ≤ e) (hf0 : ∀ i < τ, ∀ x ∈ C, ∀ ω, 0 ≤ f i x ω)
    (heSqRatio : ∫ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ eSqRatio) :
    c * ∑ x ∈ C, ∑ i ∈ Finset.range τ, α ^ 2 * ((∫ ω, ((AInter r x ω).card : ℝ) ^ 2 /
        (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2 ∂P) *
        (∫ ω, f i x ω ∂P)) ≤ α ^ 2 * c * (τ : ℝ) * eSqRatio * e := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf i (Finset.mem_range.mp hi) x hx)
      (integral_nonneg fun ω ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg α)) hc).trans ?_
  simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← integral_finsetSum C fun x hx ↦ integrable_aInter_card_ratio C AIntra AInter ξIntra
    ξLocal εuIntra εdIntra εuInter εdInter r hMeas hx]
  rcases τ with _ | τ'
  · simp
  · rcases hC with ⟨x₀, hx₀⟩
    have he0 : 0 ≤ e := (integral_nonneg (hf0 0 (Nat.zero_lt_succ τ') x₀ hx₀)).trans
      (hf 0 (Nat.zero_lt_succ τ') x₀ hx₀)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right heSqRatio he0) (sq_nonneg α)) (Nat.cast_nonneg (τ' + 1)))
      hc).trans_eq (by ring)

private theorem roundIntra_xiIntra_bound [Fintype Device] {σ B eInvAo eSqRatio : ℝ}
    (hC : C.Nonempty)
    (hind : iIndepFun (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s))
    (hB : 0 < B) (r : ℕ)
    (hAIntraNE : ∀ i < τ, ∀ x ∈ C, ∀ ω, (AIntra r i x ω).Nonempty)
    (heInvAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, ((AIntra r i x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heSqRatio : ∫ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ eSqRatio) :
    let Ntot : Ω → ℝ := fun ω ↦ (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)
    ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y' : Device,
      (σ ^ 2 / B) * ∫ ω, (-(μ * (Ntot ω)⁻¹ * ((AInter r x ω).card : ℝ) *
        ((AIntra r i x ω).card : ℝ)⁻¹ * finsetInd y' (AIntra r i x ω))) ^ 2 ∂P ≤
      μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio := by
  intro Ntot
  have hMAInter := measurable_aInter_fun AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter r hMeas
  have hTerm : ∀ x ∈ C, ∀ i ∈ Finset.range τ,
      ∑ y' : Device, ∫ ω, (-(μ * (Ntot ω)⁻¹ * ((AInter r x ω).card : ℝ) *
        ((AIntra r i x ω).card : ℝ)⁻¹ * finsetInd y' (AIntra r i x ω))) ^ 2 ∂P =
      μ ^ 2 * ((∫ ω, ((AInter r x ω).card : ℝ) ^ 2 / (Ntot ω) ^ 2 ∂P) *
        (∫ ω, ((AIntra r i x ω).card : ℝ)⁻¹ ∂P)) := fun x hx i hi ↦ by
    have hMAIntra := measurable_aIntra_fun AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter r i x hMeas
    have hIntT : ∀ y' : Device, Integrable (fun ω ↦ (-(μ * (Ntot ω)⁻¹ *
        ((AInter r x ω).card : ℝ) * ((AIntra r i x ω).card : ℝ)⁻¹ *
        finsetInd y' (AIntra r i x ω))) ^ 2) P := fun y' ↦ by
      refine Integrable.of_bound (((((((measurable_const.mul ((measurable_inv_totalActiveDevices
        C).comp hMAInter)).mul (measurable_card.comp ((measurable_pi_apply x).comp hMAInter))).mul
        (measurable_card.inv.comp hMAIntra)).mul ((measurable_finsetInd y').comp
        hMAIntra))).neg.pow_const 2).aestronglyMeasurable) (μ ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_assoc μ (Ntot ω)⁻¹]
      exact sq_neg_mul_four_le (by positivity)
        (inv_totalActiveDevices_mul_card_le_one C AInter r hx ω) (by positivity)
        (inv_nat_le_one _) (finsetInd_nonneg _ _) (finsetInd_le_one _ _)
    rw [← integral_finsetSum Finset.univ fun y' _ ↦ hIntT y',
      show (fun ω ↦ ∑ y' : Device, (-(μ * (Ntot ω)⁻¹ * ((AInter r x ω).card : ℝ) *
          ((AIntra r i x ω).card : ℝ)⁻¹ * finsetInd y' (AIntra r i x ω))) ^ 2) =
          fun ω ↦ μ ^ 2 * ((((AInter r x ω).card : ℝ) ^ 2 / (Ntot ω) ^ 2) *
            ((AIntra r i x ω).card : ℝ)⁻¹) from funext fun ω ↦ by
        have hpos : 0 < ((AIntra r i x ω).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (hAIntraNE i (Finset.mem_range.mp hi) x hx ω))
        simp_rw [show ∀ y' : Device, (-(μ * (Ntot ω)⁻¹ * ((AInter r x ω).card : ℝ) *
            ((AIntra r i x ω).card : ℝ)⁻¹ * finsetInd y' (AIntra r i x ω))) ^ 2 =
            μ ^ 2 * (((AInter r x ω).card : ℝ) ^ 2 / (Ntot ω) ^ 2) *
              (((AIntra r i x ω).card : ℝ)⁻¹ ^ 2) * finsetInd y' (AIntra r i x ω) from
          fun y' ↦ by rw [neg_sq, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, div_eq_mul_inv,
            finsetInd_sq]; ring, ← Finset.mul_sum, sum_univ_finsetInd_eq_card]
        field_simp [hpos.ne'], integral_const_mul]
    congr 1; simpa only [Function.comp_apply, Pi.inv_apply, Ntot, multiAirFedPrimitiveDraw_aInter,
      multiAirFedPrimitiveDraw_aIntra] using
      integral_mul_slots_eq_mul hind hMeas (s₁ := .aInter r) (s₂ := .aIntra r i x)
        (by simp : (MultiAirFedSlot.aInter r : MultiAirFedSlot Cluster Device) ≠ .aIntra r i x)
        (measurable_aInter_card_ratio (d := d) (Ξ := Ξ) C r x)
        (measurable_card.inv.comp measurable_down)
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun i hi ↦ hTerm x hx i hi]
  exact (sum_aInter_ratio_mul_le C τ AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
    hC hMeas (div_nonneg (sq_nonneg σ) hB.le) r heInvAo
    (fun _ _ _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) heSqRatio).trans_eq (by ring)

private theorem roundIntra_xiLocal_bound [Fintype Device] {σ B eInvA : ℝ}
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s))
    (hB : 0 < B) (r : ℕ)
    (hAInterNE : ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty)
    (heInvA : ∫ ω, (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤ eInvA) :
    let Ntot : Ω → ℝ := fun ω ↦ (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)
    ∑ x ∈ C, ∑ _k ∈ Finset.range γ, ∑ y : Device,
      (σ ^ 2 / B) * ∫ ω, (-(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω))) ^ 2 ∂P ≤
      μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA := by
  intro Ntot
  have hMAInter := measurable_aInter_fun AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter r hMeas
  have hIntT : ∀ x (y : Device), Integrable (fun ω ↦
      (-(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω))) ^ 2) P := fun x y ↦ by
    refine Integrable.of_bound ((((measurable_const.mul ((measurable_inv_totalActiveDevices
      C).comp hMAInter)).mul ((measurable_finsetInd y).comp ((measurable_pi_apply x).comp
      hMAInter))).neg.pow_const 2).aestronglyMeasurable) (μ ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (-(μ * _ * _)), ← sq_abs μ, mul_assoc μ]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_neg_mul_le_of_unit
      (mul_nonneg (by positivity) (finsetInd_nonneg _ _))
      (mul_le_one_of_le_one (inv_nat_le_one _) (finsetInd_nonneg _ _) (finsetInd_le_one _ _))) 2
  rw [show (∑ x ∈ C, ∑ _k ∈ Finset.range γ, ∑ y : Device, (σ ^ 2 / B) *
        ∫ ω, (-(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω))) ^ 2 ∂P) =
      (σ ^ 2 / B) * ((γ : ℝ) * ∑ x ∈ C, ∑ y : Device,
        ∫ ω, (-(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω))) ^ 2 ∂P) by
    simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]]
  rw [show ∑ x ∈ C, ∑ y : Device,
        ∫ ω, (-(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω))) ^ 2 ∂P =
      ∫ ω, μ ^ 2 * (Ntot ω)⁻¹ ∂P from by
    simp_rw [← integral_finsetSum Finset.univ fun y _ ↦ hIntT _ y]
    rw [← integral_finsetSum C fun x _ ↦ integrable_finset_sum_fun' Finset.univ fun y _ ↦
      hIntT x y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hCne : C.Nonempty
    · have hNpos : 0 < Ntot ω := Nat.cast_pos.mpr
        (totalActiveDevices_pos_of_nonempty hCne (fun x hx ↦ hAInterNE x hx ω))
      simp_rw [show ∀ x y, (-(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω))) ^ 2 =
          μ ^ 2 * ((Ntot ω) ^ 2)⁻¹ * finsetInd y (AInter r x ω) from fun x y ↦ by
        rw [neg_sq, mul_pow, mul_pow, inv_pow, finsetInd_sq], ← Finset.mul_sum,
        sum_univ_finsetInd_eq_card, show ∑ x ∈ C, ((AInter r x ω).card : ℝ) = Ntot ω by
          simp only [Ntot, totalActiveDevices_apply, Nat.cast_sum]]
      field_simp [hNpos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty] at hCne; simp [hCne, Ntot, totalActiveDevices_apply],
    integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heInvA
    (sq_nonneg μ)) (Nat.cast_nonneg γ)) (div_nonneg (sq_nonneg σ) hB.le)).trans_eq (by ring)

private theorem roundIntra_errUIntra_bound [Finite Device] {vuo eInvSqAo eSqRatio : ℝ}
    (hC : C.Nonempty)
    (hind : iIndepFun (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s))
    (hVuo : 0 ≤ vuo) (r : ℕ)
    (heInvSqAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heSqRatio : ∫ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ eSqRatio) :
    let Ntot : Ω → ℝ := fun ω ↦ (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)
    ∑ x ∈ C, ∑ i ∈ Finset.range τ,
      vuo * ∫ ω, (-(μ * (Ntot ω)⁻¹ * ((AInter r x ω).card : ℝ) *
        ((AIntra r i x ω).card : ℝ)⁻¹)) ^ 2 ∂P ≤
      μ ^ 2 * (τ : ℝ) * eSqRatio * eInvSqAo * vuo := by
  intro Ntot
  have hTerm : ∀ x ∈ C, ∀ i ∈ Finset.range τ,
      ∫ ω, (-(μ * (Ntot ω)⁻¹ * ((AInter r x ω).card : ℝ) *
        ((AIntra r i x ω).card : ℝ)⁻¹)) ^ 2 ∂P =
      μ ^ 2 * ((∫ ω, ((AInter r x ω).card : ℝ) ^ 2 / (Ntot ω) ^ 2 ∂P) *
        (∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P)) := fun x _ i _ ↦ by
    rw [show (fun ω ↦ (-(μ * (Ntot ω)⁻¹ * ((AInter r x ω).card : ℝ) *
        ((AIntra r i x ω).card : ℝ)⁻¹)) ^ 2) = fun ω ↦ μ ^ 2 * ((((AInter r x ω).card : ℝ) ^ 2 /
        (Ntot ω) ^ 2) * (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹) from funext fun ω ↦ by
      rw [neg_sq, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, div_eq_mul_inv]; ring,
      integral_const_mul]
    congr 1; simpa only [Function.comp_apply, Pi.inv_apply, Ntot, multiAirFedPrimitiveDraw_aInter,
      multiAirFedPrimitiveDraw_aIntra] using
      integral_mul_slots_eq_mul hind hMeas (s₁ := .aInter r) (s₂ := .aIntra r i x)
        (by simp : (MultiAirFedSlot.aInter r : MultiAirFedSlot Cluster Device) ≠ .aIntra r i x)
        (measurable_aInter_card_ratio (d := d) (Ξ := Ξ) C r x)
        ((measurable_card.pow_const 2).inv.comp measurable_down)
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun i hi ↦ hTerm x hx i hi]
  exact (sum_aInter_ratio_mul_le C τ AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
    hC hMeas hVuo r heInvSqAo (fun _ _ _ _ _ ↦ inv_nonneg.mpr (sq_nonneg _))
    heSqRatio).trans_eq (by ring)

private theorem roundIntra_errDIntra_bound [Fintype Device] {vdo eInvA eInvSqAo : ℝ}
    (hC : C.Nonempty)
    (hind : iIndepFun (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra
      ξLocal εuIntra εdIntra εuInter εdInter s))
    (hVdo : 0 ≤ vdo) (r : ℕ)
    (hAInterNE : ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty)
    (heInvSqAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heInvA : ∫ ω, (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤ eInvA) :
    let Ntot : Ω → ℝ := fun ω ↦ (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)
    ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y : Device,
      vdo * ∫ ω, (-(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω) *
        ((AIntra r i x ω).card : ℝ)⁻¹)) ^ 2 ∂P ≤
      μ ^ 2 * (τ : ℝ) * eInvA * eInvSqAo * vdo := by
  intro Ntot
  have hMAInter := measurable_aInter_fun AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter r hMeas
  have hMeasAInterInvInd : ∀ x y, Measurable fun a :
      MultiAirFedSlotCodomain d Cluster Device Ξ (.aInter r) ↦
      ((totalActiveDevices C a.down : ℝ) ^ 2)⁻¹ * finsetInd y (a.down x) := fun x y ↦ by
    have hM : Measurable fun A : Cluster → Finset Device ↦
        ((totalActiveDevices C A : ℝ) ^ 2)⁻¹ * finsetInd y (A x) := by
      simp_rw [totalActiveDevices_apply, Nat.cast_sum]
      exact (((Finset.measurable_sum C fun x' _ ↦
        measurable_card.comp (measurable_pi_apply x')).pow_const 2).inv).mul
        ((measurable_finsetInd y).comp (measurable_pi_apply x))
    exact hM.comp measurable_down
  have hTerm : ∀ x ∈ C, ∀ i ∈ Finset.range τ, ∀ y : Device,
      ∫ ω, (-(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω) *
        ((AIntra r i x ω).card : ℝ)⁻¹)) ^ 2 ∂P =
      μ ^ 2 * ((∫ ω, ((Ntot ω) ^ 2)⁻¹ * finsetInd y (AInter r x ω) ∂P) *
        (∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P)) := fun x _ i _ y ↦ by
    rw [show (fun ω ↦ (-(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω) *
        ((AIntra r i x ω).card : ℝ)⁻¹)) ^ 2) = fun ω ↦ μ ^ 2 * ((((Ntot ω) ^ 2)⁻¹ *
        finsetInd y (AInter r x ω)) * (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹) from funext fun ω ↦ by
      rw [neg_sq, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, finsetInd_sq]; ring,
      integral_const_mul]
    congr 1; simpa only [Function.comp_apply, Pi.inv_apply, Ntot, multiAirFedPrimitiveDraw_aInter,
      multiAirFedPrimitiveDraw_aIntra] using
      integral_mul_slots_eq_mul hind hMeas (s₁ := .aInter r) (s₂ := .aIntra r i x)
        (by simp : (MultiAirFedSlot.aInter r : MultiAirFedSlot Cluster Device) ≠ .aIntra r i x)
        (hMeasAInterInvInd x y) ((measurable_card.pow_const 2).inv.comp measurable_down)
  simp_rw [← Finset.mul_sum]
  have hIntInd : ∀ x (y : Device), Integrable (fun ω ↦
      ((Ntot ω) ^ 2)⁻¹ * finsetInd y (AInter r x ω)) P := fun x y ↦ by
    have hm : Measurable fun ω ↦ ((Ntot ω) ^ 2)⁻¹ * finsetInd y (AInter r x ω) := by
      simp_rw [← inv_pow]
      exact (((measurable_inv_totalActiveDevices C).comp hMAInter).pow_const 2).mul
        ((measurable_finsetInd y).comp ((measurable_pi_apply x).comp hMAInter))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (finsetInd_nonneg _ _))]
    refine mul_le_one_of_le_one ?_ (finsetInd_nonneg _ _) (finsetInd_le_one _ _)
    rw [← inv_pow]
    exact pow_le_one₀ (by positivity)
      (inv_nat_le_one (totalActiveDevices C fun x' ↦ AInter r x' ω))
  have hLe1 : ∑ x ∈ C, ∑ i ∈ Finset.range τ, ∑ y : Device,
        ∫ ω, (-(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω) *
          ((AIntra r i x ω).card : ℝ)⁻¹)) ^ 2 ∂P ≤
      ∑ x ∈ C, ∑ _i ∈ Finset.range τ, ∑ y : Device,
        μ ^ 2 * ((∫ ω, ((Ntot ω) ^ 2)⁻¹ * finsetInd y (AInter r x ω) ∂P) * eInvSqAo) :=
    Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun y _ ↦ by
      rw [hTerm x hx i hi y]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (heInvSqAo i (Finset.mem_range.mp hi) x hx) (integral_nonneg fun ω ↦
          mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (finsetInd_nonneg _ _))) (sq_nonneg μ)
  refine (mul_le_mul_of_nonneg_left hLe1 hVdo).trans ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun y _ ↦ hIntInd _ y]
  rw [← integral_finsetSum C fun x _ ↦ integrable_finset_sum_fun' Finset.univ fun y _ ↦
    hIntInd x y, show (∫ ω, ∑ x ∈ C, ∑ y : Device, ((Ntot ω) ^ 2)⁻¹ *
      finsetInd y (AInter r x ω) ∂P) = ∫ ω, (Ntot ω)⁻¹ ∂P from
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      have hNpos : 0 < Ntot ω := Nat.cast_pos.mpr
        (totalActiveDevices_pos_of_nonempty hC (fun x hx ↦ hAInterNE x hx ω))
      simp_rw [← Finset.mul_sum, sum_univ_finsetInd_eq_card,
        show ∑ x ∈ C, ((AInter r x ω).card : ℝ) = Ntot ω by
          simp only [Ntot, totalActiveDevices_apply, Nat.cast_sum]]
      field_simp [hNpos.ne'])]
  rcases τ with _ | τ'
  · simp
  · rcases hC with ⟨x₀, hx₀⟩
    have he0 : 0 ≤ eInvSqAo := (integral_nonneg fun ω ↦
      inv_nonneg.mpr (sq_nonneg _)).trans (heInvSqAo 0 (Nat.zero_lt_succ τ') x₀ hx₀)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left heInvA (Nat.cast_nonneg (τ' + 1))) he0) (sq_nonneg μ))
      hVdo).trans_eq (by ring)

/-- `L²` regularity, adaptivity, orthogonality, and four-term variance bound for
`roundIntraNoise`. -/
theorem roundIntraNoise_orth_and_bound [Finite Cluster] [Finite Device]
    {L σ B vuo vdo vu vd eInvAo eInvSqAo eInvA eSqRatio : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {μΞ : Cluster → Device → Measure Ξ}
    (hC : C.Nonempty) (hLip : TauCeti.HasLipschitzGrad L F gradF)
    (hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)))
    (hind : iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter s))
    (hB : 0 < B) (hVuo : 0 ≤ vuo) (hVdo : 0 ≤ vdo) (hVu : 0 ≤ vu) (hVd : 0 ≤ vd)
    (hξIntra : ∀ r i x y, P.map (ξIntra r i x y) = μΞ x y)
    (hξLocal : ∀ r k x y, P.map (ξLocal r k x y) = μΞ x y)
    (hgLp : ∀ x y w, MemLp (gLoc x y w) 2 (μΞ x y))
    (hgMean : ∀ x y w, ∫ z, gLoc x y w z ∂(μΞ x y) = gradF w)
    (hgVar : ∀ x y w, ∫ z, ‖gLoc x y w z - gradF w‖ ^ 2 ∂(μΞ x y) ≤ σ ^ 2 / B)
    (hErrUIntra : ∀ r i x, MemLp (εuIntra r i x) 2 P ∧ ∫ ω, εuIntra r i x ω ∂P = 0 ∧
      ∫ ω, ‖εuIntra r i x ω‖ ^ 2 ∂P ≤ vuo)
    (hErrDIntra : ∀ r i x y, MemLp (εdIntra r i x y) 2 P ∧ ∫ ω, εdIntra r i x y ω ∂P = 0 ∧
      ∫ ω, ‖εdIntra r i x y ω‖ ^ 2 ∂P ≤ vdo)
    (hErrUInter : ∀ r, MemLp (εuInter r) 2 P ∧ ∫ ω, εuInter r ω ∂P = 0 ∧
      ∫ ω, ‖εuInter r ω‖ ^ 2 ∂P ≤ vu)
    (hErrDInter : ∀ r x y, MemLp (εdInter r x y) 2 P ∧ ∫ ω, εdInter r x y ω ∂P = 0 ∧
      ∫ ω, ‖εdInter r x y ω‖ ^ 2 ∂P ≤ vd)
    (r : ℕ)
    (hAIntraNE : ∀ i < τ, ∀ x ∈ C, ∀ ω, (AIntra r i x ω).Nonempty)
    (hAInterNE : ∀ x ∈ C, ∀ ω, (AInter r x ω).Nonempty)
    (heInvAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, ((AIntra r i x ω).card : ℝ)⁻¹ ∂P ≤ eInvAo)
    (heInvSqAo : ∀ i < τ, ∀ x ∈ C, ∫ ω, (((AIntra r i x ω).card : ℝ) ^ 2)⁻¹ ∂P ≤ eInvSqAo)
    (heInvA : ∫ ω, (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ ∂P ≤ eInvA)
    (heSqRatio : ∫ ω, (∑ x ∈ C, ((AInter r x ω).card : ℝ) ^ 2 /
      (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ) ^ 2) ∂P ≤ eSqRatio) :
    let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    let nIntra := roundIntraNoise C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit r
    MemLp nIntra 2 P ∧
      AdaptedBefore Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + γ) true nIntra ∧
      (∀ {φ : Ω → EuclideanSpace ℝ (Fin d)}, MemLp φ 2 P →
        AdaptedBefore Z τ γ (r * (2 * τ + γ + 3)) true φ → ∫ ω, ⟪φ ω, nIntra ω⟫ ∂P = 0) ∧
      ∫ ω, ‖nIntra ω‖ ^ 2 ∂P ≤ μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
        μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA + μ ^ 2 * (τ : ℝ) * eSqRatio * eInvSqAo * vuo +
        μ ^ 2 * (τ : ℝ) * eInvA * eInvSqAo * vdo := by
  let _instD : Fintype Device := Fintype.ofFinite Device
  let _instDec : DecidableEq (MultiAirFedSlot Cluster Device) := Classical.decEq _
  intro Z nIntra
  let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter wInit
  let iv := slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
    wInit
  let Ntot : Ω → ℝ := fun ω ↦ (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)
  have hReg := trajectory_regularity C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
    εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
    hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter r
  let Sτ : Finset ((Cluster × ℕ) × Device) := (C ×ˢ Finset.range τ) ×ˢ Finset.univ
  let Sγ : Finset ((Cluster × ℕ) × Device) := (C ×ˢ Finset.range γ) ×ˢ Finset.univ
  let I₁ := Sτ.image fun p ↦ MultiAirFedSlot.xiIntra r p.1.2 p.1.1 p.2
  let I₂ := Sγ.image fun p ↦ MultiAirFedSlot.xiLocal r p.1.2 p.1.1 p.2
  let I₃ := (C ×ˢ Finset.range τ).image
    fun p ↦ (MultiAirFedSlot.errUIntra r p.2 p.1 : MultiAirFedSlot Cluster Device)
  let I₄ := Sτ.image fun p ↦ MultiAirFedSlot.errDIntra r p.1.2 p.1.1 p.2
  let Iintra := ((I₁ ∪ I₂) ∪ I₃) ∪ I₄
  let cIntra : MultiAirFedSlot Cluster Device → Ω → ℝ := fun sl ω ↦ match sl with
    | .xiIntra _ i x y' => -(μ * (Ntot ω)⁻¹ * ((AInter r x ω).card : ℝ) *
        ((AIntra r i x ω).card : ℝ)⁻¹ * finsetInd y' (AIntra r i x ω))
    | .xiLocal _ _ x y => -(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω))
    | .errUIntra _ i x => -(μ * (Ntot ω)⁻¹ * ((AInter r x ω).card : ℝ) *
        ((AIntra r i x ω).card : ℝ)⁻¹)
    | .errDIntra _ i x y => -(μ * (Ntot ω)⁻¹ * finsetInd y (AInter r x ω) *
        ((AIntra r i x ω).card : ℝ)⁻¹)
    | _ => 0
  have hInj1 : Set.InjOn (fun p : (Cluster × ℕ) × Device ↦
      MultiAirFedSlot.xiIntra r p.1.2 p.1.1 p.2) ↑Sτ :=
    fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h ↦ by cases h; rfl
  have hInj2 : Set.InjOn (fun p : (Cluster × ℕ) × Device ↦
      MultiAirFedSlot.xiLocal r p.1.2 p.1.1 p.2) ↑Sγ :=
    fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h ↦ by cases h; rfl
  have hInj3 : Set.InjOn (fun p : Cluster × ℕ ↦
      (MultiAirFedSlot.errUIntra r p.2 p.1 : MultiAirFedSlot Cluster Device))
      ↑(C ×ˢ Finset.range τ) := fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl
  have hInj4 : Set.InjOn (fun p : (Cluster × ℕ) × Device ↦
      MultiAirFedSlot.errDIntra r p.1.2 p.1.1 p.2) ↑Sτ :=
    fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h ↦ by cases h; rfl
  have hDisj12 : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hDisj123 : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_left.mpr fun _ h12 h3 ↦ by
    rcases Finset.mem_image.mp h3 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h12 with h | h <;>
      (rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h')
  have hDisj1234 : Disjoint ((I₁ ∪ I₂) ∪ I₃) I₄ := Finset.disjoint_left.mpr fun _ h123 h4 ↦ by
    rcases Finset.mem_image.mp h4 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h123 with h12 | h
    · rcases Finset.mem_union.mp h12 with h | h <;>
        (rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h')
    · rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h'
  have hIntraEq : ∀ ω, nIntra ω = ∑ sl ∈ Iintra, cIntra sl ω • nv sl ω := fun ω ↦ by
    rw [Finset.sum_union hDisj1234, Finset.sum_union hDisj123, Finset.sum_union hDisj12,
      Finset.sum_image hInj1, Finset.sum_image hInj2, Finset.sum_image hInj3,
      Finset.sum_image hInj4]
    dsimp only [Sτ, Sγ, nIntra, cIntra]; simp_rw [Finset.sum_product]
    rw [roundIntraNoise_apply]; dsimp only; rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    all_goals rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    all_goals refine Finset.sum_congr rfl fun x _ ↦ ?_
    · rw [← neg_smul, smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_mem_eq_univ_finsetInd, smul_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun y' _ ↦ by rw [smul_smul]; congr 1; ring
    · rw [← neg_smul, Finset.smul_sum, sum_mem_eq_univ_finsetInd]
      simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [smul_smul]; congr 1; ring
    · rw [← neg_smul, smul_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; ring
    · rw [← neg_smul, Finset.smul_sum, sum_mem_eq_univ_finsetInd]
      simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        rw [smul_smul, smul_smul]; congr 1; ring
  have hAInterAd : ∀ T, AdaptedBefore Z τ γ T true (fun ω x ↦ AInter r x ω) :=
    adaptedBefore_aInter_active AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter τ γ r
  have hNinvAd : ∀ T, AdaptedBefore Z τ γ T true (fun ω ↦ (Ntot ω)⁻¹) := fun T ↦
    adaptedBefore_comp (measurable_inv_totalActiveDevices C) (hAInterAd T)
  have hAInterCardAd : ∀ T x, AdaptedBefore Z τ γ T true (fun ω ↦ ((AInter r x ω).card : ℝ)) :=
    fun T x ↦ adaptedBefore_comp (measurable_card.comp
      (measurable_pi_apply x : Measurable fun A : Cluster → Finset Device ↦ A x)) (hAInterAd T)
  have hAInterIndAd : ∀ T x y, AdaptedBefore Z τ γ T true (fun ω ↦ finsetInd y (AInter r x ω)) :=
    fun T x y ↦ adaptedBefore_comp ((measurable_finsetInd y).comp
      (measurable_pi_apply x : Measurable fun A : Cluster → Finset Device ↦ A x)) (hAInterAd T)
  have hInvAd : ∀ i x T, r * (2 * τ + γ + 3) + 2 * i < T →
      AdaptedBefore Z τ γ T true (fun ω ↦ ((AIntra r i x ω).card : ℝ)⁻¹) := fun _ x _ h ↦
    (adaptedBefore_inv_card_aIntra τ γ AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
      h x).allowTrue
  have hNegMul3 : ∀ {T} {a b : Ω → ℝ}, AdaptedBefore Z τ γ T true a →
      AdaptedBefore Z τ γ T true b →
      AdaptedBefore Z τ γ T true (fun ω ↦ -(μ * (Ntot ω)⁻¹ * a ω * b ω)) := fun ha hb ↦
    adaptedBefore_comp continuous_neg.measurable (adaptedBefore_comp₂ continuous_mul.measurable
      (adaptedBefore_comp₂ continuous_mul.measurable (adaptedBefore_comp
        (continuous_const_mul μ).measurable (hNinvAd _)) ha) hb)
  let Tmax := r * (2 * τ + γ + 3) + 2 * τ + γ
  have hNvGrad : ∀ {v : Ω → EuclideanSpace ℝ (Fin d)} {z : Ω → Ξ} (x : Cluster) (y : Device),
      AdaptedBefore Z τ γ Tmax false v → AdaptedBefore Z τ γ Tmax false z →
      AdaptedBefore Z τ γ Tmax false (fun ω ↦ gLoc x y (v ω) (z ω) - gradF (v ω)) :=
    fun x y hv hz ↦ adaptedBefore_comp₂ continuous_sub.measurable
      (adaptedBefore_comp₂ (hgMeas x y) hv hz)
      (adaptedBefore_comp hLip.continuous_grad.measurable hv)
  have hSlot : ∀ sl ∈ Iintra,
      (isActiveSetSlot sl = false ∧ r * (2 * τ + γ + 3) ≤ slotTime τ γ sl ∧
        slotTime τ γ sl < Tmax) ∧
      AdaptedBefore Z τ γ (slotTime τ γ sl) false (iv sl) ∧
      AdaptedBefore Z τ γ (slotTime τ γ sl) true (cIntra sl) ∧
      (∀ ω, |cIntra sl ω| ≤ |μ|) ∧ AdaptedBefore Z τ γ Tmax false (nv sl) := fun sl hsl ↦ by
    rcases Finset.mem_union.mp hsl with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨⟨⟨x, i⟩, y'⟩, hp, rfl⟩
          simp only [Sτ, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hp
          rcases hp with ⟨hx, hi⟩
          let Ts := slotTime (Cluster := Cluster) (Device := Device) τ γ (.xiIntra r i x y')
          have hLt : Ts < Tmax := by simp only [Tmax, Ts, slotTime_xiIntra]; omega
          have hIter : AdaptedBefore Z τ γ Ts false (iv (.xiIntra r i x y')) := by
            dsimp only [iv]; rw [slotIterVec_xiIntra]
            exact (hReg.2.1 i hi.le x y').adaptedBefore.mono
              (by simp only [Ts, slotTime_xiIntra]; omega) id
          have hA := adaptedBefore_comp (measurable_finsetInd y') (adaptedBefore_comp
            measurable_down (adaptedBefore_slot_lt Z false (τ := τ) (γ := γ) (T := Ts)
              (s := .aIntra r i x)
              (by dsimp only [Ts]; simp only [slotTime_aIntra, slotTime_xiIntra]; omega)))
          have hC : AdaptedBefore Z τ γ Ts true (cIntra (.xiIntra r i x y')) :=
            adaptedBefore_comp continuous_neg.measurable (adaptedBefore_comp₂
              continuous_mul.measurable (adaptedBefore_comp₂ continuous_mul.measurable
                (adaptedBefore_comp₂ continuous_mul.measurable
                  (adaptedBefore_comp (continuous_const_mul μ).measurable (hNinvAd Ts))
                  (hAInterCardAd Ts x))
                (hInvAd i x Ts (by dsimp only [Ts]; simp only [slotTime_xiIntra]; omega)))
              hA.allowTrue)
          refine ⟨⟨isActiveSetSlot_xiIntra _ _ _ _,
              by simp only [slotTime_xiIntra]; omega, hLt⟩,
            hIter, hC, fun ω ↦ by
              dsimp only [cIntra]; rw [mul_assoc μ (Ntot ω)⁻¹]
              exact abs_neg_mul_four_le (by positivity)
                (inv_totalActiveDevices_mul_card_le_one C AInter r hx ω) (by positivity)
                (inv_nat_le_one _) (finsetInd_nonneg _ _) (finsetInd_le_one _ _), ?_⟩
          rw [show nv (.xiIntra r i x y') = fun ω ↦ gLoc x y' (iv (.xiIntra r i x y') ω)
              ((Z (.xiIntra r i x y') ω).down) - gradF (iv (.xiIntra r i x y') ω) from
            funext fun ω ↦ by simp only [nv, iv, slotNoiseVal_xiIntra, slotIterVec_xiIntra, Z,
              multiAirFedPrimitiveDraw_xiIntra]]
          exact hNvGrad x y' (hIter.mono hLt.le id) (adaptedBefore_comp measurable_down
            (adaptedBefore_slot_lt Z false (s := .xiIntra r i x y') hLt))
        · rcases Finset.mem_image.mp h2 with ⟨⟨⟨x, k⟩, y⟩, hp, rfl⟩
          simp only [Sγ, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hp
          rcases hp with ⟨_, hk⟩
          let Ts := slotTime (Cluster := Cluster) (Device := Device) τ γ (.xiLocal r k x y)
          have hLt : Ts < Tmax := by simp only [Tmax, Ts, slotTime_xiLocal]; omega
          have hIter : AdaptedBefore Z τ γ Ts false (iv (.xiLocal r k x y)) := by
            dsimp only [iv]; rw [slotIterVec_xiLocal]
            exact (hReg.2.2.1 k hk.le x y).adaptedBefore.mono
              (by simp only [Ts, slotTime_xiLocal]; omega) id
          have hC : AdaptedBefore Z τ γ Ts true (cIntra (.xiLocal r k x y)) :=
            adaptedBefore_comp continuous_neg.measurable (adaptedBefore_comp₂
              continuous_mul.measurable (adaptedBefore_comp (continuous_const_mul μ).measurable
                (hNinvAd Ts)) (hAInterIndAd Ts x y))
          refine ⟨⟨isActiveSetSlot_xiLocal _ _ _ _,
              by simp only [slotTime_xiLocal]; omega, hLt⟩,
            hIter, hC, fun ω ↦ by
              dsimp only [cIntra]; rw [mul_assoc]
              exact abs_neg_mul_le_of_unit (mul_nonneg (by positivity) (finsetInd_nonneg _ _))
                (mul_le_one_of_le_one (inv_nat_le_one _) (finsetInd_nonneg _ _)
                  (finsetInd_le_one _ _)), ?_⟩
          rw [show nv (.xiLocal r k x y) = fun ω ↦ gLoc x y (iv (.xiLocal r k x y) ω)
              ((Z (.xiLocal r k x y) ω).down) - gradF (iv (.xiLocal r k x y) ω) from
            funext fun ω ↦ by simp only [nv, iv, slotNoiseVal_xiLocal, slotIterVec_xiLocal, Z,
              multiAirFedPrimitiveDraw_xiLocal]]
          exact hNvGrad x y (hIter.mono hLt.le id) (adaptedBefore_comp measurable_down
            (adaptedBefore_slot_lt Z false (s := .xiLocal r k x y) hLt))
      · rcases Finset.mem_image.mp h3 with ⟨⟨x, i⟩, hp, rfl⟩
        simp only [Finset.mem_product, Finset.mem_range] at hp
        rcases hp with ⟨hx, hi⟩
        let Ts := slotTime (Cluster := Cluster) (Device := Device) τ γ (.errUIntra r i x)
        have hLt : Ts < Tmax := by simp only [Tmax, Ts, slotTime_errUIntra]; omega
        refine ⟨⟨isActiveSetSlot_errUIntra _ _ _, by simp only [slotTime_errUIntra]; omega, hLt⟩,
          adaptedBefore_const Z τ γ _ false 0, hNegMul3 (hAInterCardAd Ts x) (hInvAd i x Ts
            (by dsimp only [Ts]; simp only [slotTime_errUIntra]; omega)), fun ω ↦ by
            dsimp only [cIntra]
            rw [show -(μ * (Ntot ω)⁻¹ * ((AInter r x ω).card : ℝ) *
                ((AIntra r i x ω).card : ℝ)⁻¹) = -(μ * (((Ntot ω)⁻¹ *
                ((AInter r x ω).card : ℝ)) * ((AIntra r i x ω).card : ℝ)⁻¹)) by ring]
            exact abs_neg_mul_le_of_unit (by positivity) (mul_le_one_of_le_one
              (inv_totalActiveDevices_mul_card_le_one C AInter r hx ω) (by positivity)
              (inv_nat_le_one ((AIntra r i x ω).card))), ?_⟩
        rw [show nv (.errUIntra r i x) = fun ω ↦ (Z (.errUIntra r i x) ω).down from
          funext fun ω ↦ by
            simp only [nv, slotNoiseVal_errUIntra, Z, multiAirFedPrimitiveDraw_errUIntra]]
        exact adaptedBefore_comp measurable_down
          (adaptedBefore_slot_lt Z false (s := .errUIntra r i x) hLt)
    · rcases Finset.mem_image.mp h4 with ⟨⟨⟨x, i⟩, y⟩, hp, rfl⟩
      simp only [Sτ, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hp
      rcases hp with ⟨_, hi⟩
      let Ts := slotTime (Cluster := Cluster) (Device := Device) τ γ (.errDIntra r i x y)
      have hLt : Ts < Tmax := by simp only [Tmax, Ts, slotTime_errDIntra]; omega
      refine ⟨⟨isActiveSetSlot_errDIntra _ _ _ _, by simp only [slotTime_errDIntra]; omega, hLt⟩,
        adaptedBefore_const Z τ γ _ false 0, hNegMul3 (hAInterIndAd Ts x y) (hInvAd i x Ts
          (by dsimp only [Ts]; simp only [slotTime_errDIntra]; omega)), fun ω ↦
          abs_neg_mul_four_le (by positivity) (inv_nat_le_one _) (finsetInd_nonneg _ _)
            (finsetInd_le_one _ _) (by positivity) (inv_nat_le_one _), ?_⟩
      rw [show nv (.errDIntra r i x y) = fun ω ↦ (Z (.errDIntra r i x y) ω).down from
        funext fun ω ↦ by
          simp only [nv, slotNoiseVal_errDIntra, Z, multiAirFedPrimitiveDraw_errDIntra]]
      exact adaptedBefore_comp measurable_down
        (adaptedBefore_slot_lt Z false (s := .errDIntra r i x y) hLt)
  have hIntraSlot := weighted_slot_noise_sum_bound C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra
    hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter Iintra
    (fun sl hsl ↦ (hSlot sl hsl).1.1) (fun sl hsl ↦ (hSlot sl hsl).2.1)
    cIntra (fun sl hsl ↦ (hSlot sl hsl).2.2.1) (fun sl hsl ↦ (hSlot sl hsl).2.2.2.1)
  have hIntraMemLp : MemLp nIntra 2 P := (funext hIntraEq) ▸ hIntraSlot.1
  have hIntraAd : AdaptedBefore Z τ γ Tmax true nIntra := by
    rw [show nIntra = fun ω ↦ ∑ sl ∈ Iintra, cIntra sl ω • nv sl ω from funext hIntraEq]
    refine adaptedBefore_finset_sum Iintra fun sl hsl ↦ adaptedBefore_comp₂
      continuous_smul.measurable ((hSlot sl hsl).2.2.1.mono (hSlot sl hsl).1.2.2.le id)
      (hSlot sl hsl).2.2.2.2.allowTrue
  have hIntraSq : ∫ ω, ‖nIntra ω‖ ^ 2 ∂P ≤ μ ^ 2 * (σ ^ 2 / B) * (τ : ℝ) * eInvAo * eSqRatio +
      μ ^ 2 * (σ ^ 2 / B) * (γ : ℝ) * eInvA + μ ^ 2 * (τ : ℝ) * eSqRatio * eInvSqAo * vuo +
      μ ^ 2 * (τ : ℝ) * eInvA * eInvSqAo * vdo := by
    rw [show (fun ω ↦ ‖nIntra ω‖ ^ 2) = fun ω ↦ ‖∑ sl ∈ Iintra, cIntra sl ω • nv sl ω‖ ^ 2 from
      funext fun ω ↦ by rw [hIntraEq ω]]
    refine hIntraSlot.2.1.trans ?_
    rw [Finset.sum_union hDisj1234, Finset.sum_union hDisj123, Finset.sum_union hDisj12,
      Finset.sum_image hInj1, Finset.sum_image hInj2, Finset.sum_image hInj3,
      Finset.sum_image hInj4]
    dsimp only [Sτ, Sγ]; simp_rw [Finset.sum_product]
    simp only [cIntra, slotVarBound_xiIntra, slotVarBound_xiLocal, slotVarBound_errUIntra,
      slotVarBound_errDIntra]
    have hBnd1 := roundIntra_xiIntra_bound C μ τ AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (σ := σ) hC hind hMeas hB r hAIntraNE heInvAo heSqRatio
    have hBnd2 := roundIntra_xiLocal_bound C μ γ AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter (σ := σ) hMeas hB r hAInterNE heInvA
    have hBnd3 := roundIntra_errUIntra_bound C μ τ AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter hC hind hMeas hVuo r heInvSqAo heSqRatio
    have hBnd4 := roundIntra_errDIntra_bound C μ τ AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter hC hind hMeas hVdo r hAInterNE heInvSqAo heInvA
    linarith
  refine ⟨hIntraMemLp, hIntraAd, ?_, hIntraSq⟩
  intro φ hφLp hφAd
  rw [show (fun ω ↦ ⟪φ ω, nIntra ω⟫) = fun ω ↦ ⟪φ ω, ∑ sl ∈ Iintra, cIntra sl ω • nv sl ω⟫
    from funext fun ω ↦ by rw [hIntraEq ω]]
  exact hIntraSlot.2.2 hφLp fun sl hsl ↦ notMem_of_adaptedBefore (hSlot sl hsl).1.1
    (hSlot sl hsl).1.2.1 hφAd

end RoundIntraNoiseBounds

end Papers.arxiv_2211_16162
