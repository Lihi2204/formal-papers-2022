module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ali Bereyhi, Saba
   Asaad, Ralf R. Mueller, "How to Coordinate Edge Devices for Over-the-Air Federated
   Learning?", arXiv:2211.03449 (v2), https://arxiv.org/abs/2211.03449. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03449.Defs
public import Papers.arxiv_2211_03449.MMSE

/-!
# Subset Selection for MMSE Coordination

Feasible MMSE settings, closed-form rank-one MMSE coordination under smallest-norm dominance,
and subset monotonicity of aggregation error for multi-antenna over-the-air federated learning.

## Main declarations

* `Papers.«arxiv-2211.03449».mmseSubsetScaling`, `Papers.«arxiv-2211.03449».mmseGVec`:
  canonical scaling vector induced by a subset receiver and regularized correlation-to-target
  vector `g_ℓ = (⟪h_s, h_ℓ⟫_ℂ + (σ² / P) δ_{ℓ,s}) / φ_ℓ`.
* `Papers.«arxiv-2211.03449».isMMSEPhaseFeasibleSetting_of_all_h_ne_zero`,
  `Papers.«arxiv-2211.03449».aggrError_of_isMMSEPhaseFeasibleSetting`,
  `Papers.«arxiv-2211.03449».aggrError_of_isMMSEFeasibleSetting`: connection from MMSE
  optimality to feasible MMSE settings and restriction of `aggrError` to the active subset `S`.
* `Papers.«arxiv-2211.03449».mmse_1_h_ne_zero_of_two_le`,
  `Papers.«arxiv-2211.03449».mmse_1_closed_form`: closed-form rank-one MMSE coordination,
  active maximum-power subset, exact minimum aggregation error, and characterization of all
  MMSE-optimal pairs.
* `Papers.«arxiv-2211.03449».lemma_two_set_MMSE_phase`,
  `Papers.«arxiv-2211.03449».lemma_two_set_MMSE`: subset monotonicity of aggregation error for
  feasible MMSE settings under `S₁ ⊆ S₂`.

## Source correspondence

Corresponds to `CoordinationOTAFL.tex` (`arXiv:2211.03449v2`),
Section VI (`def:2`, `mmse_1`, `lemma_two_set_MMSE`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_03449

open Matrix
open scoped ComplexOrder InnerProductSpace

section FeasibleSettings

variable {N L : ℕ}

/-- Canonical transmit scaling vector induced by subset `S`, unit phases `u : S → ℂ`, and
receiver `subsetReceiver h phi P (σSq / P) S u`. -/
noncomputable def mmseSubsetScaling (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) (u : S → ℂ) (ℓ : Fin L) : ℂ :=
  if hℓ : ℓ ∈ S then (Real.sqrt P : ℂ) * u ⟨ℓ, hℓ⟩
  else phi ℓ / bilinearPair (subsetReceiver h phi P (σSq / P) S u) (h ℓ)

lemma mmseSubsetScaling_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) (u : S → ℂ) (ℓ : Fin L) :
    mmseSubsetScaling h phi P σSq S u ℓ =
      if hℓ : ℓ ∈ S then (Real.sqrt P : ℂ) * u ⟨ℓ, hℓ⟩
      else phi ℓ / bilinearPair (subsetReceiver h phi P (σSq / P) S u) (h ℓ) := by
  rfl

@[simp]
lemma mmseSubsetScaling_apply_mem (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) {S : Finset (Fin L)} (u : S → ℂ) {ℓ : Fin L} (hℓ : ℓ ∈ S) :
    mmseSubsetScaling h phi P σSq S u ℓ = (Real.sqrt P : ℂ) * u ⟨ℓ, hℓ⟩ := by
  rw [mmseSubsetScaling_def]
  split_ifs
  rfl

@[simp]
lemma mmseSubsetScaling_apply_notMem (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) {S : Finset (Fin L)} (u : S → ℂ) {ℓ : Fin L} (hℓ : ℓ ∉ S) :
    mmseSubsetScaling h phi P σSq S u ℓ =
      phi ℓ / bilinearPair (subsetReceiver h phi P (σSq / P) S u) (h ℓ) := by
  rw [mmseSubsetScaling_def]
  split_ifs
  rfl

/-- Any phase-indexed feasible MMSE setting satisfies the transmit power constraint `|b_ℓ|² ≤ P`
and has active maximum-power subset equal to `S`. -/
theorem powerFeasible_and_maxPowerSet_of_isMMSEPhaseFeasibleSetting
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {S : Finset (Fin L)} {u : S → ℂ} {b : Fin L → ℂ}
    (hfeas : IsMMSEPhaseFeasibleSetting h phi P σSq S u b) (hP : 0 ≤ P) :
    PowerFeasible P b ∧ maxPowerSet P b = S := by
  rw [isMMSEPhaseFeasibleSetting_iff] at hfeas
  rcases hfeas with ⟨hon, hoff⟩
  have hsq_on : ∀ ℓ ∈ S, ‖b ℓ‖ ^ 2 = P := fun ℓ hℓ ↦ by
    obtain ⟨hu, hb⟩ := hon ⟨ℓ, hℓ⟩
    rw [hb, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P),
      hu, mul_one, Real.sq_sqrt hP]
  refine ⟨powerFeasible_iff.mpr fun ℓ ↦ ?_, ?_⟩
  · by_cases hℓ : ℓ ∈ S
    · exact (hsq_on ℓ hℓ).le
    · exact (hoff ℓ hℓ).2.le
  · ext ℓ
    rw [mem_maxPowerSet]
    refine ⟨fun hEq ↦ ?_, fun hℓ ↦ hsq_on ℓ hℓ⟩
    by_contra hℓ
    exact (hoff ℓ hℓ).2.ne hEq

/-- Any fixed-phase feasible MMSE setting induces a phase-indexed feasible MMSE setting with
unit phases `u = 1`. -/
theorem isMMSEPhaseFeasibleSetting_of_isMMSEFeasibleSetting
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {S : Finset (Fin L)} {b : Fin L → ℂ}
    (hfeas : IsMMSEFeasibleSetting h phi P σSq S b) :
    IsMMSEPhaseFeasibleSetting h phi P σSq S (fun _ ↦ 1) b := by
  rw [isMMSEFeasibleSetting_iff, mmseSubsetReceiver_def] at hfeas
  rw [isMMSEPhaseFeasibleSetting_iff]
  exact ⟨fun ℓ ↦ ⟨norm_one, by simp [hfeas.1 ℓ.1 ℓ.2]⟩, hfeas.2⟩

/-- Any fixed-phase feasible MMSE setting satisfies `PowerFeasible P b` and
`maxPowerSet P b = S`. -/
theorem powerFeasible_and_maxPowerSet_of_isMMSEFeasibleSetting
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {S : Finset (Fin L)} {b : Fin L → ℂ}
    (hfeas : IsMMSEFeasibleSetting h phi P σSq S b) (hP : 0 ≤ P) :
    PowerFeasible P b ∧ maxPowerSet P b = S :=
  powerFeasible_and_maxPowerSet_of_isMMSEPhaseFeasibleSetting
    (isMMSEPhaseFeasibleSetting_of_isMMSEFeasibleSetting hfeas) hP

/-- If `(m, b)` is MMSE-optimal with `0 < P`, `0 < σSq`, and `∀ ℓ, h ℓ ≠ 0`, then
`D := maxPowerSet P b` with unit phases `u ℓ := b ℓ.1 / √P` forms a phase-indexed feasible
MMSE setting. -/
theorem isMMSEPhaseFeasibleSetting_of_all_h_ne_zero
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hP : 0 < P) (hσ : 0 < σSq)
    (hh : ∀ ℓ : Fin L, h ℓ ≠ 0) :
    IsMMSEPhaseFeasibleSetting h phi P σSq (maxPowerSet P b)
      (fun ℓ ↦ b ℓ.1 / (Real.sqrt P : ℂ)) b :=
  isMMSEPhaseFeasibleSetting_of_isMMSEOptimal hopt hP hσ fun ℓ _ ↦ Or.inr (hh ℓ)

/-- If `(m, b)` is MMSE-optimal with `0 < P`, `0 < σSq`, `∀ ℓ, h ℓ ≠ 0`, and fixed phases
`b ℓ = √P` on `maxPowerSet P b`, then `(maxPowerSet P b, b)` is a fixed-phase feasible MMSE
setting. -/
theorem isMMSEFeasibleSetting_of_all_h_ne_zero
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} {b : Fin L → ℂ}
    (hopt : IsMMSEOptimal h phi P σSq m b) (hP : 0 < P) (hσ : 0 < σSq)
    (hphase : ∀ ℓ ∈ maxPowerSet P b, b ℓ = (Real.sqrt P : ℂ))
    (hh : ∀ ℓ : Fin L, h ℓ ≠ 0) :
    IsMMSEFeasibleSetting h phi P σSq (maxPowerSet P b) b :=
  isMMSEFeasibleSetting_of_isMMSEOptimal hopt hP hσ hphase fun ℓ _ ↦ Or.inr (hh ℓ)

/-- Characterization of `IsMMSEPhaseFeasibleSetting` for the canonical scaling vector
`mmseSubsetScaling h phi P σSq S u`. -/
theorem mmseSubsetScaling_isMMSEPhaseFeasibleSetting_iff
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {S : Finset (Fin L)} {u : S → ℂ} (hu : ∀ ℓ : S, ‖u ℓ‖ = 1) (hP : 0 < P) :
    IsMMSEPhaseFeasibleSetting h phi P σSq S u (mmseSubsetScaling h phi P σSq S u) ↔
      ∀ ℓ ∉ S,
        ‖phi ℓ‖ ^ 2 < P * ‖bilinearPair (subsetReceiver h phi P (σSq / P) S u) (h ℓ)‖ ^ 2 ∨
          phi ℓ = 0 := by
  let m0 := subsetReceiver h phi P (σSq / P) S u
  rw [isMMSEPhaseFeasibleSetting_iff]
  constructor
  · intro hfeas ℓ hℓ
    obtain ⟨hzf, hlt⟩ := hfeas.2 ℓ hℓ
    rw [mmseSubsetScaling_apply_notMem h phi P σSq u hℓ] at hzf hlt
    by_cases hphi : phi ℓ = 0
    · exact Or.inr hphi
    · left
      have hbil_ne : bilinearPair m0 (h ℓ) ≠ 0 := by
        intro h0
        rw [h0, div_zero, mul_zero] at hzf
        exact hphi hzf.symm
      rw [norm_div, div_pow, div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.2 hbil_ne))] at hlt
      linarith
  · intro hout
    refine ⟨fun ℓ ↦ ⟨hu ℓ, mmseSubsetScaling_apply_mem h phi P σSq u ℓ.2⟩, fun ℓ hℓ ↦ ?_⟩
    rw [mmseSubsetScaling_apply_notMem h phi P σSq u hℓ]
    rcases hout ℓ hℓ with hlt | hphi
    · have hbil_ne : bilinearPair m0 (h ℓ) ≠ 0 := by
        intro h0
        change ‖phi ℓ‖ ^ 2 < P * ‖bilinearPair m0 (h ℓ)‖ ^ 2 at hlt
        rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hlt
        linarith [sq_nonneg ‖phi ℓ‖]
      refine ⟨mul_div_cancel₀ _ hbil_ne, ?_⟩
      rw [norm_div, div_pow, div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.2 hbil_ne))]
      linarith
    · simp [hphi, hP]

/-- Full-set feasibility (`S = Finset.univ`): the root subset `Finset.univ` with `b_ℓ = √P`
always defines a feasible MMSE setting regardless of channel rank. -/
theorem mmse_univ_isMMSEFeasibleSetting
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) (P σSq : ℝ) :
    IsMMSEFeasibleSetting h phi P σSq Finset.univ (fun _ ↦ (Real.sqrt P : ℂ)) := by
  rw [isMMSEFeasibleSetting_iff]
  exact ⟨fun _ _ ↦ rfl, fun ℓ hℓ ↦ False.elim (hℓ (Finset.mem_univ ℓ))⟩

/-- Aggregation error decomposition for a phase-indexed feasible MMSE setting: sub-power
devices outside `S` contribute zero residual error. -/
theorem aggrError_of_isMMSEPhaseFeasibleSetting
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {S : Finset (Fin L)} {u : S → ℂ} {b : Fin L → ℂ}
    (hfeas : IsMMSEPhaseFeasibleSetting h phi P σSq S u b) :
    let m := subsetReceiver h phi P (σSq / P) S u
    aggrError h phi σSq m b =
      ∑ ℓ ∈ S, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
  classical
  intro m
  rw [isMMSEPhaseFeasibleSetting_iff] at hfeas
  rw [aggrError_def, ← Finset.sum_sdiff (Finset.subset_univ S),
    Finset.sum_eq_zero fun ℓ hℓ ↦ ?_, zero_add]
  have hnot := (Finset.mem_sdiff.mp hℓ).2
  rw [(hfeas.2 ℓ hnot).1, sub_self, norm_zero, sq, mul_zero]

/-- Aggregation error decomposition for a fixed-phase feasible MMSE setting: sub-power devices
outside `S` contribute zero residual error. -/
theorem aggrError_of_isMMSEFeasibleSetting
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {S : Finset (Fin L)} {b : Fin L → ℂ}
    (hfeas : IsMMSEFeasibleSetting h phi P σSq S b) :
    let m := mmseSubsetReceiver h phi P σSq S
    aggrError h phi σSq m b =
      ∑ ℓ ∈ S, ‖bilinearPair m (h ℓ) * b ℓ - phi ℓ‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
  dsimp only
  rw [mmseSubsetReceiver_def]
  exact aggrError_of_isMMSEPhaseFeasibleSetting
    (isMMSEPhaseFeasibleSetting_of_isMMSEFeasibleSetting hfeas)

end FeasibleSettings

section ClosedFormAndTwoSet

variable {N L : ℕ}

/-- Regularized correlation-to-target vector
`g_ℓ = (⟪h_s, h_ℓ⟫_ℂ + (σ² / P) δ_{ℓ,s}) / φ_ℓ` corresponding to `Φ⁻¹ (Hᴴ h_s + (σ² / P) o_s)`
in Theorem 2 (`mmse_1`). -/
noncomputable def mmseGVec (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (s ℓ : Fin L) : ℂ :=
  (⟪h s, h ℓ⟫_ℂ + if ℓ = s then ((σSq / P : ℝ) : ℂ) else 0) / phi ℓ

lemma mmseGVec_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (s ℓ : Fin L) :
    mmseGVec h phi P σSq s ℓ =
      (⟪h s, h ℓ⟫_ℂ + if ℓ = s then ((σSq / P : ℝ) : ℂ) else 0) / phi ℓ := by
  rfl

@[simp]
lemma mmseGVec_apply (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (s ℓ : Fin L) :
    mmseGVec h phi P σSq s ℓ =
      (⟪h s, h ℓ⟫_ℂ + if ℓ = s then ((σSq / P : ℝ) : ℂ) else 0) / phi ℓ := by
  rfl

/-- Whenever `2 ≤ L`, the dominance hypothesis `∀ ℓ, ‖g s‖ ≤ ‖g ℓ‖` with `0 < P`, `0 < σSq`,
and `phi s ≠ 0` automatically forces `h s ≠ 0`. -/
theorem mmse_1_h_ne_zero_of_two_le
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ} {s : Fin L}
    (hL : 2 ≤ L) (hP : 0 < P) (hσ : 0 < σSq) (hphis : phi s ≠ 0)
    (hmin_g : ∀ ℓ : Fin L, ‖mmseGVec h phi P σSq s s‖ ≤ ‖mmseGVec h phi P σSq s ℓ‖) :
    h s ≠ 0 := by
  intro hs0
  have hcard : 1 < Fintype.card (Fin L) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨k, hks⟩ := Fintype.exists_ne_of_one_lt_card hcard s
  have hgk : ‖mmseGVec h phi P σSq s k‖ = 0 := by
    rw [mmseGVec_apply, hs0, inner_zero_left, zero_add, ite_eq_right_iff.mpr fun h ↦ (hks h).elim,
      zero_div, norm_zero]
  have hgs_pos : 0 < ‖mmseGVec h phi P σSq s s‖ := by
    rw [mmseGVec_apply, hs0, inner_zero_left, zero_add,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hσ hP).le]
    exact div_pos (div_pos hσ hP) (norm_pos_iff.2 hphis)
  linarith [hmin_g k]

private lemma single_device_quad_lower_bound {N : ℕ}
    {hs : EuclideanSpace ℂ (Fin N)} {phis bs : ℂ} {P σSq : ℝ}
    {m : EuclideanSpace ℂ (Fin N)}
    (hP : 0 < P) (hσ : 0 < σSq) (hhs : hs ≠ 0) (hphis : phis ≠ 0) (hbs : ‖bs‖ ^ 2 ≤ P) :
    let denom : ℝ := P * ‖hs‖ ^ 2 + σSq
    σSq * ‖phis‖ ^ 2 / denom ≤
      ‖bilinearPair m hs * bs - phis‖ ^ 2 + σSq * ‖m‖ ^ 2 ∧
      (‖bilinearPair m hs * bs - phis‖ ^ 2 + σSq * ‖m‖ ^ 2 ≤
          σSq * ‖phis‖ ^ 2 / denom →
        ‖bs‖ ^ 2 = P ∧
          m = ((P : ℂ) * phis / (bs * (denom : ℂ))) • conjVec hs) := by
  intro denom
  have hhs_pos : 0 < ‖hs‖ := norm_pos_iff.2 hhs
  have hhs_sq_pos : 0 < ‖hs‖ ^ 2 := sq_pos_of_pos hhs_pos
  have hphis_pos : 0 < ‖phis‖ := norm_pos_iff.2 hphis
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let x : ℝ := ‖bilinearPair m hs * bs‖
  have hx_nonneg : 0 ≤ x := norm_nonneg _
  have hdiff_sq : (‖phis‖ - x) ^ 2 ≤ ‖bilinearPair m hs * bs - phis‖ ^ 2 := by
    have h1 := norm_sub_norm_le phis (bilinearPair m hs * bs)
    have h2 := norm_sub_norm_le (bilinearPair m hs * bs) phis
    rw [norm_sub_rev] at h1
    by_cases hle : x ≤ ‖phis‖
    · nlinarith [norm_nonneg (bilinearPair m hs * bs - phis)]
    · calc (‖phis‖ - x) ^ 2 = (x - ‖phis‖) ^ 2 := by ring
        _ ≤ ‖bilinearPair m hs * bs - phis‖ ^ 2 := by
          nlinarith [norm_nonneg (bilinearPair m hs * bs - phis)]
  have hx_cs : x ^ 2 ≤ ‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) := by
    dsimp [x]
    rw [norm_mul, mul_pow]
    have hbil_sq : ‖bilinearPair m hs‖ ^ 2 ≤ ‖m‖ ^ 2 * ‖hs‖ ^ 2 := by
      have hle := norm_bilinearPair_le m hs
      calc ‖bilinearPair m hs‖ ^ 2 ≤ (‖m‖ * ‖hs‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖m‖ ^ 2 * ‖hs‖ ^ 2 := mul_pow _ _ 2
    calc ‖bilinearPair m hs‖ ^ 2 * ‖bs‖ ^ 2
        ≤ (‖m‖ ^ 2 * ‖hs‖ ^ 2) * P :=
          mul_le_mul hbil_sq hbs (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) := by ring
  have hquad_id :
      (‖phis‖ - x) ^ 2 + σSq * ‖m‖ ^ 2 - σSq * ‖phis‖ ^ 2 / denom =
        (denom * x - P * ‖hs‖ ^ 2 * ‖phis‖) ^ 2 / (P * ‖hs‖ ^ 2 * denom) +
          (σSq / (P * ‖hs‖ ^ 2)) * (‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) - x ^ 2) := by
    have hPhs_ne : P * ‖hs‖ ^ 2 ≠ 0 := (mul_pos hP hhs_sq_pos).ne'
    field_simp [hPhs_ne, hdenom.ne']
    dsimp [denom]
    ring
  have hPhs_pos : 0 < P * ‖hs‖ ^ 2 := mul_pos hP hhs_sq_pos
  have hrem1_nonneg :
      0 ≤ (denom * x - P * ‖hs‖ ^ 2 * ‖phis‖) ^ 2 / (P * ‖hs‖ ^ 2 * denom) :=
    div_nonneg (sq_nonneg _) (mul_pos hPhs_pos hdenom).le
  have hrem2_nonneg : 0 ≤ (σSq / (P * ‖hs‖ ^ 2)) * (‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) - x ^ 2) :=
    mul_nonneg (div_nonneg hσ.le hPhs_pos.le) (sub_nonneg.mpr hx_cs)
  have hlb :
      σSq * ‖phis‖ ^ 2 / denom ≤
        ‖bilinearPair m hs * bs - phis‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
    linarith
  refine ⟨hlb, fun hub ↦ ?_⟩
  have hrem1_zero :
      (denom * x - P * ‖hs‖ ^ 2 * ‖phis‖) ^ 2 / (P * ‖hs‖ ^ 2 * denom) = 0 := by linarith
  have hrem2_zero :
      (σSq / (P * ‖hs‖ ^ 2)) * (‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) - x ^ 2) = 0 := by linarith
  have hdiff_eq : ‖bilinearPair m hs * bs - phis‖ ^ 2 = (‖phis‖ - x) ^ 2 := by linarith
  have hx_val : denom * x = P * ‖hs‖ ^ 2 * ‖phis‖ := by
    have hsq0 : (denom * x - P * ‖hs‖ ^ 2 * ‖phis‖) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hrem1_zero).resolve_right (mul_pos hPhs_pos hdenom).ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  have hx_cs_eq : x ^ 2 = ‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) := by
    have hsub0 : ‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) - x ^ 2 = 0 :=
      (mul_eq_zero.mp hrem2_zero).resolve_left (div_pos hσ hPhs_pos).ne'
    linarith
  have hx_pos : 0 < x := by
    have hpos : 0 < denom * x := by
      rw [hx_val]
      exact mul_pos hPhs_pos hphis_pos
    exact pos_of_mul_pos_right hpos hdenom.le
  have hm_pos : 0 < ‖m‖ := by
    have hm2_pos : 0 < ‖m‖ ^ 2 := by
      have : 0 < ‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) := by
        rw [← hx_cs_eq]
        exact sq_pos_of_pos hx_pos
      exact pos_of_mul_pos_left this hPhs_pos.le
    nlinarith [norm_nonneg m]
  have hm_ne : m ≠ 0 := norm_pos_iff.1 hm_pos
  have hbil_sq_le : ‖bilinearPair m hs‖ ^ 2 ≤ ‖m‖ ^ 2 * ‖hs‖ ^ 2 := by
    have hle := norm_bilinearPair_le m hs
    calc ‖bilinearPair m hs‖ ^ 2 ≤ (‖m‖ * ‖hs‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ‖m‖ ^ 2 * ‖hs‖ ^ 2 := mul_pow _ _ 2
  have hbs_eq_P : ‖bs‖ ^ 2 = P := by
    refine le_antisymm hbs (le_of_not_gt fun hlt ↦ ?_)
    have hstrict : x ^ 2 < ‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) := by
      dsimp [x]
      rw [norm_mul, mul_pow]
      calc ‖bilinearPair m hs‖ ^ 2 * ‖bs‖ ^ 2
          ≤ (‖m‖ ^ 2 * ‖hs‖ ^ 2) * ‖bs‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hbil_sq_le (sq_nonneg _)
        _ < (‖m‖ ^ 2 * ‖hs‖ ^ 2) * P :=
            mul_lt_mul_of_pos_left hlt (mul_pos (sq_pos_of_pos hm_pos) hhs_sq_pos)
        _ = ‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) := by ring
    linarith
  have hbs_ne : bs ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hbs_eq_P
    linarith
  have hbil_sq_eq : ‖bilinearPair m hs‖ ^ 2 = ‖m‖ ^ 2 * ‖hs‖ ^ 2 := by
    have hx_expand : x ^ 2 = ‖bilinearPair m hs‖ ^ 2 * P := by
      dsimp [x]
      rw [norm_mul, mul_pow, hbs_eq_P]
    have hmul_eq : ‖bilinearPair m hs‖ ^ 2 * P = (‖m‖ ^ 2 * ‖hs‖ ^ 2) * P := by
      calc ‖bilinearPair m hs‖ ^ 2 * P = x ^ 2 := hx_expand.symm
        _ = ‖m‖ ^ 2 * (P * ‖hs‖ ^ 2) := hx_cs_eq
        _ = (‖m‖ ^ 2 * ‖hs‖ ^ 2) * P := by ring
    exact mul_right_cancel₀ hP.ne' hmul_eq
  have hbil_norm_eq : ‖bilinearPair m hs‖ = ‖m‖ * ‖hs‖ := by
    have hprod_nonneg : 0 ≤ ‖m‖ * ‖hs‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← mul_pow] at hbil_sq_eq
    exact (sq_eq_sq₀ (norm_nonneg _) hprod_nonneg).mp hbil_sq_eq
  have hconj_ne : conjVec m ≠ 0 := fun h0 ↦ hm_ne (by simpa using congrArg conjVec h0)
  have hinner_cs : ‖⟪conjVec m, hs⟫_ℂ‖ = ‖conjVec m‖ * ‖hs‖ := by
    rwa [← bilinearPair_eq_inner_conjVec_left, norm_conjVec]
  rcases (norm_inner_eq_norm_iff (𝕜 := ℂ) hconj_ne hhs).1 hinner_cs with ⟨r, hr_ne, hr_eq⟩
  have hm_col : m = (star r)⁻¹ • conjVec hs := by
    rw [hr_eq, conjVec_smul, conjVec_conjVec, inv_smul_smul₀ (star_ne_zero.mpr hr_ne)]
  let w : ℂ := bilinearPair m hs * bs
  have hw_norm : ‖w‖ = x := rfl
  have hw_re : (star w * phis).re = x * ‖phis‖ := by
    have hexp : ‖w - phis‖ ^ 2 = x ^ 2 - 2 * (star w * phis).re + ‖phis‖ ^ 2 := by
      have hnorm_c : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq z),
          Complex.normSq_eq_conj_mul_self, Complex.star_def]
      have hre_symm : (star phis * w).re = (star w * phis).re := by
        rw [← show star (star w * phis) = star phis * w by simp [mul_comm]]
        simp
      have hmul : star (w - phis) * (w - phis) =
          star w * w - (star w * phis + star phis * w) + star phis * phis := by
        simp only [star_sub]; ring
      rw [hnorm_c (w - phis), hmul, Complex.add_re, Complex.sub_re, Complex.add_re,
        hre_symm, ← hnorm_c w, ← hnorm_c phis, hw_norm]
      ring
    change ‖w - phis‖ ^ 2 = (‖phis‖ - x) ^ 2 at hdiff_eq
    linarith
  have hw_eq : w = ((P * ‖hs‖ ^ 2 / denom : ℝ) : ℂ) * phis := by
    let α : ℝ := P * ‖hs‖ ^ 2 / denom
    have hx_eq_α : x = α * ‖phis‖ := by
      dsimp [α]
      field_simp [hdenom.ne']
      linarith
    have hnorm_sub_sq : ‖w - (α : ℂ) * phis‖ ^ 2 = 0 := by
      have hnorm_c : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq z),
          Complex.normSq_eq_conj_mul_self, Complex.star_def]
      have hre_symm : (star phis * w).re = (star w * phis).re := by
        rw [← show star (star w * phis) = star phis * w by simp [mul_comm]]
        simp
      have hmul : star (w - (α : ℂ) * phis) * (w - (α : ℂ) * phis) =
          star w * w - (α : ℂ) * (star w * phis + star phis * w) +
            ((α ^ 2 : ℝ) : ℂ) * (star phis * phis) := by
        simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_pow]
        ring
      rw [hnorm_c (w - (α : ℂ) * phis), hmul, Complex.add_re, Complex.sub_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, hre_symm,
        ← hnorm_c w, ← hnorm_c phis, hw_norm, hw_re, hx_eq_α]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub_sq))
  refine ⟨hbs_eq_P, ?_⟩
  have hhs_sq_ne : (‖hs‖ ^ 2 : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_ne_zero.mpr hhs_sq_pos.ne'
  have hdenom_ne : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom.ne'
  have hr_val : (star r)⁻¹ = (P : ℂ) * phis / (bs * (denom : ℂ)) := by
    have hmul_s : (star r)⁻¹ * (‖hs‖ ^ 2 : ℂ) * bs =
        ((P * ‖hs‖ ^ 2 / denom : ℝ) : ℂ) * phis := by
      dsimp [w] at hw_eq
      rw [hm_col, bilinearPair_smul_left, bilinearPair_conjVec_self] at hw_eq
      exact hw_eq
    rw [eq_div_iff (mul_ne_zero hbs_ne hdenom_ne)]
    have hcast : ((P * ‖hs‖ ^ 2 / denom : ℝ) : ℂ) =
        (P : ℂ) * (‖hs‖ ^ 2 : ℂ) / (denom : ℂ) := by
      push_cast
      rfl
    rw [hcast] at hmul_s
    apply mul_right_cancel₀ hhs_sq_ne
    calc (star r)⁻¹ * (bs * (denom : ℂ)) * (‖hs‖ ^ 2 : ℂ)
        = ((star r)⁻¹ * (‖hs‖ ^ 2 : ℂ) * bs) * (denom : ℂ) := by ring
      _ = ((P : ℂ) * (‖hs‖ ^ 2 : ℂ) / (denom : ℂ) * phis) * (denom : ℂ) := by rw [hmul_s]
      _ = (P : ℂ) * phis * (‖hs‖ ^ 2 : ℂ) := by
          field_simp [hdenom_ne]
  rw [hm_col, hr_val]

/-- Theorem 2 (`mmse_1`): suppose `h s ≠ 0`, `∀ ℓ, phi ℓ ≠ 0`, and `s` minimizes the
regularized correlation-to-target magnitude `‖mmseGVec h phi P σSq s ℓ‖`, with equality on
`S := {ℓ | ‖g ℓ‖ = ‖g s‖}`. Then:
1. The rank-one receiver `mStar = (√P φ_s / (P ‖h_s‖² + σ²)) • conjVec (h_s)` together with
   `bStar ℓ = √P (g_s / g_ℓ)` is MMSE-optimal, has active maximum-power subset
   `maxPowerSet P bStar = S`, and achieves minimum aggregation error
   `σSq * ‖phi s‖ ^ 2 / (P * ‖h s‖ ^ 2 + σSq)`.
2. Every MMSE-optimal pair `(m', b')` satisfies `maxPowerSet P b' = S` and
   `m' = (P φ_s / (b'_s (P ‖h_s‖² + σ²))) • conjVec (h_s)` (which equals `mStar` whenever
   `b' s = √P`). -/
theorem mmse_1_closed_form
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ} {s : Fin L}
    (hP : 0 < P) (hσ : 0 < σSq) (hs_ne : h s ≠ 0) (hphi : ∀ ℓ : Fin L, phi ℓ ≠ 0)
    (hmin_g : ∀ ℓ : Fin L, ‖mmseGVec h phi P σSq s s‖ ≤ ‖mmseGVec h phi P σSq s ℓ‖) :
    let g : Fin L → ℂ := mmseGVec h phi P σSq s
    let S : Finset (Fin L) := Finset.univ.filter fun ℓ ↦ ‖g ℓ‖ = ‖g s‖
    let denom : ℝ := P * ‖h s‖ ^ 2 + σSq
    let mStar : EuclideanSpace ℂ (Fin N) :=
      ((Real.sqrt P : ℂ) * phi s / (denom : ℂ)) • conjVec (h s)
    let bStar : Fin L → ℂ := fun ℓ ↦ (Real.sqrt P : ℂ) * (g s / g ℓ)
    IsMMSEOptimal h phi P σSq mStar bStar ∧
      maxPowerSet P bStar = S ∧
      aggrError h phi σSq mStar bStar = σSq * ‖phi s‖ ^ 2 / denom ∧
      ∀ (m' : EuclideanSpace ℂ (Fin N)) (b' : Fin L → ℂ),
        IsMMSEOptimal h phi P σSq m' b' →
          maxPowerSet P b' = S ∧
            m' = ((P : ℂ) * phi s / (b' s * (denom : ℂ))) • conjVec (h s) ∧
            (b' s = (Real.sqrt P : ℂ) → m' = mStar) := by
  classical
  dsimp only
  let g : Fin L → ℂ := mmseGVec h phi P σSq s
  let S : Finset (Fin L) := Finset.univ.filter fun ℓ ↦ ‖g ℓ‖ = ‖g s‖
  let denom : ℝ := P * ‖h s‖ ^ 2 + σSq
  let mStar : EuclideanSpace ℂ (Fin N) :=
    ((Real.sqrt P : ℂ) * phi s / (denom : ℂ)) • conjVec (h s)
  let bStar : Fin L → ℂ := fun ℓ ↦ (Real.sqrt P : ℂ) * (g s / g ℓ)
  have hhs_pos : 0 < ‖h s‖ := norm_pos_iff.2 hs_ne
  have hhs_sq_pos : 0 < ‖h s‖ ^ 2 := sq_pos_of_pos hhs_pos
  have hsqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have hsqrt_ne : (Real.sqrt P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hP_ne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  have hdenom_ne : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
  have hgs_eq : g s = ((denom / P : ℝ) : ℂ) / phi s := by
    dsimp [g, denom]
    rw [mmseGVec_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap]
    push_cast
    congr 1
    field_simp [hP_ne]
  have hgs_norm : ‖g s‖ = (denom / P) / ‖phi s‖ := by
    rw [hgs_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg (div_pos hdenom_pos hP).le]
  have hgs_pos : 0 < ‖g s‖ := by
    rw [hgs_norm]
    exact div_pos (div_pos hdenom_pos hP) (norm_pos_iff.2 (hphi s))
  have hg_pos : ∀ ℓ : Fin L, 0 < ‖g ℓ‖ := fun ℓ ↦ lt_of_lt_of_le hgs_pos (hmin_g ℓ)
  have hg_ne : ∀ ℓ : Fin L, g ℓ ≠ 0 := fun ℓ ↦ norm_pos_iff.1 (hg_pos ℓ)
  have hbStar_norm_sq : ∀ ℓ : Fin L, ‖bStar ℓ‖ ^ 2 = P * (‖g s‖ / ‖g ℓ‖) ^ 2 := fun ℓ ↦ by
    dsimp [bStar]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      mul_pow, Real.sq_sqrt hP.le]
  have hbStar_feas : PowerFeasible P bStar := by
    rw [powerFeasible_iff]
    intro ℓ
    rw [hbStar_norm_sq ℓ]
    have hdiv_le : ‖g s‖ / ‖g ℓ‖ ≤ 1 := (div_le_one (hg_pos ℓ)).2 (hmin_g ℓ)
    have hsq_le : (‖g s‖ / ‖g ℓ‖) ^ 2 ≤ 1 := by
      nlinarith [div_nonneg hgs_pos.le (hg_pos ℓ).le]
    nlinarith
  have hmaxStar : maxPowerSet P bStar = S := by
    ext ℓ
    simp only [S, mem_maxPowerSet, hbStar_norm_sq ℓ, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hEq
      have hsq1 : (‖g s‖ / ‖g ℓ‖) ^ 2 = 1 := by
        have hPne : P ≠ 0 := hP.ne'
        nlinarith
      have hdiv1 : ‖g s‖ / ‖g ℓ‖ = 1 := by
        nlinarith [div_nonneg hgs_pos.le (hg_pos ℓ).le]
      exact ((div_eq_one_iff_eq (hg_pos ℓ).ne').1 hdiv1).symm
    · intro hEq
      rw [hEq, div_self hgs_pos.ne']
      ring
  have hbilStar : ∀ ℓ : Fin L,
      bilinearPair mStar (h ℓ) =
        ((Real.sqrt P : ℂ) * phi s / (denom : ℂ)) * ⟪h s, h ℓ⟫_ℂ := fun ℓ ↦ by
    dsimp [mStar]
    rw [bilinearPair_smul_left, bilinearPair_conjVec_left]
  have hoff_zf : ∀ ℓ : Fin L, ℓ ≠ s → bilinearPair mStar (h ℓ) * bStar ℓ = phi ℓ := by
    intro ℓ hℓs
    have hgℓ_eq : g ℓ = ⟪h s, h ℓ⟫_ℂ / phi ℓ := by
      dsimp [g]
      rw [mmseGVec_apply, ite_eq_right_iff.mpr fun h ↦ (hℓs h).elim, add_zero]
    have hinn_ne : ⟪h s, h ℓ⟫_ℂ ≠ 0 := by
      intro h0
      apply hg_ne ℓ
      rw [hgℓ_eq, h0, zero_div]
    dsimp [bStar]
    rw [hbilStar ℓ, hgs_eq, hgℓ_eq]
    have hPsq : (Real.sqrt P : ℂ) * (Real.sqrt P : ℂ) = (P : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hP.le
    push_cast
    have hphis := hphi s
    have hphiℓ := hphi ℓ
    calc (Real.sqrt P : ℂ) * phi s / (denom : ℂ) * ⟪h s, h ℓ⟫_ℂ *
          ((Real.sqrt P : ℂ) * ((denom : ℂ) / (P : ℂ) / phi s / (⟪h s, h ℓ⟫_ℂ / phi ℓ)))
        = ((Real.sqrt P : ℂ) * (Real.sqrt P : ℂ)) * phi s / (denom : ℂ) * ⟪h s, h ℓ⟫_ℂ *
            ((denom : ℂ) / (P : ℂ) / phi s / (⟪h s, h ℓ⟫_ℂ / phi ℓ)) := by ring
      _ = (P : ℂ) * phi s / (denom : ℂ) * ⟪h s, h ℓ⟫_ℂ *
            ((denom : ℂ) / (P : ℂ) / phi s / (⟪h s, h ℓ⟫_ℂ / phi ℓ)) := by rw [hPsq]
      _ = phi ℓ := by field_simp [hP_ne, hdenom_ne, hphis, hphiℓ, hinn_ne]
  have hs_res : bilinearPair mStar (h s) * bStar s - phi s =
      -((σSq / denom : ℝ) : ℂ) * phi s := by
    have hbStars : bStar s = (Real.sqrt P : ℂ) := by
      dsimp [bStar]
      rw [div_self (hg_ne s), mul_one]
    have hPsq : (Real.sqrt P : ℂ) * (Real.sqrt P : ℂ) = (P : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hP.le
    rw [hbStars, hbilStar s, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap]
    have hden_sub : (P : ℂ) * (‖h s‖ ^ 2 : ℂ) - (denom : ℂ) = -(σSq : ℂ) := by
      dsimp [denom]
      push_cast
      ring
    push_cast
    calc (Real.sqrt P : ℂ) * phi s / (denom : ℂ) * (‖h s‖ ^ 2 : ℂ) * (Real.sqrt P : ℂ) - phi s
        = (((Real.sqrt P : ℂ) * (Real.sqrt P : ℂ)) * (‖h s‖ ^ 2 : ℂ) - (denom : ℂ)) /
            (denom : ℂ) * phi s := by
          field_simp [hdenom_ne]
      _ = -(σSq : ℂ) / (denom : ℂ) * phi s := by rw [hPsq, hden_sub]
      _ = -((σSq : ℂ) / (denom : ℂ)) * phi s := by ring
  have hmStar_norm_sq : ‖mStar‖ ^ 2 = P * ‖h s‖ ^ 2 * ‖phi s‖ ^ 2 / denom ^ 2 := by
    dsimp [mStar]
    rw [norm_smul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      Complex.norm_real, Real.norm_of_nonneg hdenom_pos.le, norm_conjVec,
      mul_pow, div_pow, mul_pow, Real.sq_sqrt hP.le]
    ring
  have haggrStar : aggrError h phi σSq mStar bStar = σSq * ‖phi s‖ ^ 2 / denom := by
    rw [aggrError_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    have herase0 :
        ∑ ℓ ∈ Finset.univ.erase s, ‖bilinearPair mStar (h ℓ) * bStar ℓ - phi ℓ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        rw [hoff_zf ℓ (Finset.mem_erase.mp hℓ).1, sub_self, norm_zero, zero_pow two_ne_zero]
    have hterm_s : ‖bilinearPair mStar (h s) * bStar s - phi s‖ ^ 2 =
        σSq ^ 2 * ‖phi s‖ ^ 2 / denom ^ 2 := by
      rw [hs_res, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (div_pos hσ hdenom_pos).le, mul_pow, div_pow]
      ring
    rw [herase0, add_zero, hterm_s, hmStar_norm_sq]
    have hden_id : σSq ^ 2 + σSq * (P * ‖h s‖ ^ 2) = σSq * denom := by
      dsimp [denom]
      ring
    field_simp [hdenom_pos.ne']
    nlinarith
  have hlb_all : ∀ (m' : EuclideanSpace ℂ (Fin N)) (b' : Fin L → ℂ),
      PowerFeasible P b' → σSq * ‖phi s‖ ^ 2 / denom ≤ aggrError h phi σSq m' b' := by
    intro m' b' hb'
    rw [aggrError_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    have hrest_nonneg :
        0 ≤ ∑ ℓ ∈ Finset.univ.erase s, ‖bilinearPair m' (h ℓ) * b' ℓ - phi ℓ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs_lb := (single_device_quad_lower_bound (m := m') hP hσ hs_ne (hphi s)
      (powerFeasible_iff.mp hb' s)).1
    change σSq * ‖phi s‖ ^ 2 / denom ≤ _ at hs_lb
    linarith
  have hoptStar : IsMMSEOptimal h phi P σSq mStar bStar := by
    rw [isMMSEOptimal_iff]
    refine ⟨hbStar_feas, fun m' b' hb' ↦ ?_⟩
    rw [haggrStar]
    exact hlb_all m' b' hb'
  refine ⟨hoptStar, hmaxStar, haggrStar, fun m' b' hopt' ↦ ?_⟩
  rw [isMMSEOptimal_iff] at hopt'
  rcases hopt' with ⟨hb'_feas, hmin'⟩
  have haggr_le : aggrError h phi σSq m' b' ≤ σSq * ‖phi s‖ ^ 2 / denom := by
    rw [← haggrStar]
    exact hmin' mStar bStar hbStar_feas
  have haggr_split :
      aggrError h phi σSq m' b' =
        (‖bilinearPair m' (h s) * b' s - phi s‖ ^ 2 + σSq * ‖m'‖ ^ 2) +
          ∑ ℓ ∈ Finset.univ.erase s, ‖bilinearPair m' (h ℓ) * b' ℓ - phi ℓ‖ ^ 2 := by
    rw [aggrError_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    ring
  have hrest_nonneg :
      0 ≤ ∑ ℓ ∈ Finset.univ.erase s, ‖bilinearPair m' (h ℓ) * b' ℓ - phi ℓ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_bound := single_device_quad_lower_bound (m := m') hP hσ hs_ne (hphi s)
    (powerFeasible_iff.mp hb'_feas s)
  have hs_lb : σSq * ‖phi s‖ ^ 2 / denom ≤
      ‖bilinearPair m' (h s) * b' s - phi s‖ ^ 2 + σSq * ‖m'‖ ^ 2 := hs_bound.1
  have hs_le :
      ‖bilinearPair m' (h s) * b' s - phi s‖ ^ 2 + σSq * ‖m'‖ ^ 2 ≤
        σSq * ‖phi s‖ ^ 2 / denom := by
    linarith [hs_lb]
  have hrest_zero :
      ∑ ℓ ∈ Finset.univ.erase s, ‖bilinearPair m' (h ℓ) * b' ℓ - phi ℓ‖ ^ 2 = 0 := by
    linarith [hs_lb]
  obtain ⟨hb's_sq, hm'_formula⟩ := hs_bound.2 hs_le
  change m' = ((P : ℂ) * phi s / (b' s * (denom : ℂ))) • conjVec (h s) at hm'_formula
  have hb's_norm : ‖b' s‖ = Real.sqrt P := by
    rw [← Real.sqrt_sq (norm_nonneg _), hb's_sq]
  have hb's_ne : b' s ≠ 0 := norm_pos_iff.1 (by linarith)
  let u_s : ℂ := b' s / (Real.sqrt P : ℂ)
  have hus_norm : ‖u_s‖ = 1 := by
    dsimp [u_s]
    rw [norm_div, hb's_norm, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      div_self hsqrt_pos.ne']
  have hus_ne : u_s ≠ 0 := norm_pos_iff.1 (by linarith)
  have hm'_scale : m' = u_s⁻¹ • mStar := by
    rw [hm'_formula]
    dsimp [mStar, u_s]
    rw [smul_smul]
    congr 1
    have hPsq : (Real.sqrt P : ℂ) * (Real.sqrt P : ℂ) = (P : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hP.le
    rw [← hPsq]
    field_simp [hb's_ne, hsqrt_ne, hdenom_ne]
  have herase_zf : ∀ ℓ : Fin L, ℓ ≠ s → bilinearPair m' (h ℓ) * b' ℓ = phi ℓ := by
    intro ℓ hℓs
    have hmem : ℓ ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hℓs, Finset.mem_univ ℓ⟩
    have hterm0 : ‖bilinearPair m' (h ℓ) * b' ℓ - phi ℓ‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrest_zero ℓ hmem
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0))
  have hb'_scale : ∀ ℓ : Fin L, b' ℓ = u_s * bStar ℓ := by
    intro ℓ
    by_cases hℓs : ℓ = s
    · subst hℓs
      dsimp [u_s, bStar]
      rw [div_self (hg_ne ℓ), mul_one, div_mul_cancel₀ _ hsqrt_ne]
    · have heq₁ := herase_zf ℓ hℓs
      have heq₂ := hoff_zf ℓ hℓs
      have hbilStar_ne : bilinearPair mStar (h ℓ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at heq₂
        exact hphi ℓ heq₂.symm
      rw [hm'_scale, bilinearPair_smul_left] at heq₁
      have hcancel : u_s⁻¹ * b' ℓ = bStar ℓ :=
        mul_left_cancel₀ hbilStar_ne (by linear_combination heq₁ - heq₂)
      calc b' ℓ = u_s * (u_s⁻¹ * b' ℓ) := by rw [← mul_assoc, mul_inv_cancel₀ hus_ne, one_mul]
        _ = u_s * bStar ℓ := by rw [hcancel]
  have hmax' : maxPowerSet P b' = S := by
    rw [← hmaxStar]
    ext ℓ
    simp only [mem_maxPowerSet, hb'_scale ℓ, norm_mul, hus_norm, one_mul]
  refine ⟨hmax', hm'_formula, fun hb's_eq ↦ ?_⟩
  have hus_one : u_s = 1 := by
    dsimp [u_s]
    rw [hb's_eq, div_self hsqrt_ne]
  rw [hm'_scale, hus_one, inv_one, one_smul]

/-- Lemma 9 (`lemma_two_set_MMSE`, phase-indexed version): if `(S₁, u₁, b₁)` and `(S₂, u₂, b₂)`
are phase-indexed feasible MMSE settings with `S₁ ⊆ S₂` and matching unit phases
`u₁ ℓ = u₂ ⟨ℓ.1, hsub ℓ.2⟩` on `S₁`, then `aggrError` on `S₁` is at most `aggrError` on `S₂`. -/
theorem lemma_two_set_MMSE_phase
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {S₁ S₂ : Finset (Fin L)} (hsub : S₁ ⊆ S₂)
    {u₁ : S₁ → ℂ} {u₂ : S₂ → ℂ} {b₁ b₂ : Fin L → ℂ}
    (hP : 0 < P) (hσ : 0 < σSq)
    (hu_compat : ∀ ℓ : S₁, u₁ ℓ = u₂ ⟨ℓ.1, hsub ℓ.2⟩)
    (hfeas₁ : IsMMSEPhaseFeasibleSetting h phi P σSq S₁ u₁ b₁)
    (hfeas₂ : IsMMSEPhaseFeasibleSetting h phi P σSq S₂ u₂ b₂) :
    aggrError h phi σSq (subsetReceiver h phi P (σSq / P) S₁ u₁) b₁ ≤
      aggrError h phi σSq (subsetReceiver h phi P (σSq / P) S₂ u₂) b₂ := by
  classical
  let m₁ := subsetReceiver h phi P (σSq / P) S₁ u₁
  let m₂ := subsetReceiver h phi P (σSq / P) S₂ u₂
  rw [aggrError_of_isMMSEPhaseFeasibleSetting hfeas₁,
    aggrError_of_isMMSEPhaseFeasibleSetting hfeas₂]
  rw [isMMSEPhaseFeasibleSetting_iff] at hfeas₁ hfeas₂
  have hu₁_norm : ∀ ℓ : S₁, ‖u₁ ℓ‖ = 1 := fun ℓ ↦ (hfeas₁.1 ℓ).1
  have hrew₁ : ∀ m₀ : EuclideanSpace ℂ (Fin N),
      ∑ ℓ ∈ S₁, ‖bilinearPair m₀ (h ℓ) * b₁ ℓ - phi ℓ‖ ^ 2 =
        ∑ ℓ : S₁, ‖bilinearPair m₀ (h ℓ.1) * ((Real.sqrt P : ℂ) * u₁ ℓ) - phi ℓ.1‖ ^ 2 := by
    intro m₀
    rw [← Finset.sum_coe_sort S₁ fun ℓ ↦ ‖bilinearPair m₀ (h ℓ) * b₁ ℓ - phi ℓ‖ ^ 2]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [(hfeas₁.1 ℓ).2]
  have hmin₁ := subsetReceiver_isMin_restricted h phi hP hσ S₁ hu₁_norm m₂
  have hb_match : ∀ ℓ ∈ S₁, b₁ ℓ = b₂ ℓ := fun ℓ hℓ ↦ by
    rw [(hfeas₁.1 ⟨ℓ, hℓ⟩).2, (hfeas₂.1 ⟨ℓ, hsub hℓ⟩).2, hu_compat ⟨ℓ, hℓ⟩]
  have hsum_le :
      ∑ ℓ ∈ S₁, ‖bilinearPair m₂ (h ℓ) * b₁ ℓ - phi ℓ‖ ^ 2 ≤
        ∑ ℓ ∈ S₂, ‖bilinearPair m₂ (h ℓ) * b₂ ℓ - phi ℓ‖ ^ 2 := by
    calc ∑ ℓ ∈ S₁, ‖bilinearPair m₂ (h ℓ) * b₁ ℓ - phi ℓ‖ ^ 2
        = ∑ ℓ ∈ S₁, ‖bilinearPair m₂ (h ℓ) * b₂ ℓ - phi ℓ‖ ^ 2 :=
            Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hb_match ℓ hℓ]
      _ ≤ ∑ ℓ ∈ S₂, ‖bilinearPair m₂ (h ℓ) * b₂ ℓ - phi ℓ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  rw [← hrew₁ m₁, ← hrew₁ m₂] at hmin₁
  dsimp [m₁, m₂] at hmin₁ ⊢
  linarith

/-- Lemma 9 (`lemma_two_set_MMSE`, fixed-phase version): if `(S₁, b₁)` and `(S₂, b₂)` are
fixed-phase feasible MMSE settings with `S₁ ⊆ S₂`, `0 < P`, and `0 < σSq`, then `aggrError`
on `S₁` is at most `aggrError` on `S₂`. -/
theorem lemma_two_set_MMSE
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    {S₁ S₂ : Finset (Fin L)} (hsub : S₁ ⊆ S₂) {b₁ b₂ : Fin L → ℂ}
    (hP : 0 < P) (hσ : 0 < σSq)
    (hfeas₁ : IsMMSEFeasibleSetting h phi P σSq S₁ b₁)
    (hfeas₂ : IsMMSEFeasibleSetting h phi P σSq S₂ b₂) :
    aggrError h phi σSq (mmseSubsetReceiver h phi P σSq S₁) b₁ ≤
      aggrError h phi σSq (mmseSubsetReceiver h phi P σSq S₂) b₂ := by
  rw [mmseSubsetReceiver_def, mmseSubsetReceiver_def]
  exact lemma_two_set_MMSE_phase hsub hP hσ (fun _ ↦ rfl)
    (isMMSEPhaseFeasibleSetting_of_isMMSEFeasibleSetting hfeas₁)
    (isMMSEPhaseFeasibleSetting_of_isMMSEFeasibleSetting hfeas₂)

end ClosedFormAndTwoSet

end Papers.arxiv_2211_03449
