module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13126.DomainWallDynamics
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Stationary Carrier Measure, Burke's Theorem, and Infinite-Line Process

Formalizes the truncated geometric stationary carrier measure $\pi_z$, finite-window and
infinite-line Burke theorems, $(Q^R_0, N_t, Q^L_t)$ decoupling, and the $0$-initialized
infinite-line BBS process from `arXiv:2201.13126`:

- `BoxBallSystem.fugacityToProb`, `BoxBallSystem.carrierGeomZ`, `BoxBallSystem.carrierGeomPMF`,
  `BoxBallSystem.carrierGeomMeasure`, `BoxBallSystem.carrierGeomMeasurePow`: Bernoulli density
  $p = z / (1 + z)$ and truncated geometric carrier measure $\pi_z$ on `Fin (l + 1)`.
- `BoxBallSystem.measurePreserving_carrierStep`, `BoxBallSystem.measurePreserving_multiStepCarrier`,
  `BoxBallSystem.measurePreserving_finWordPass`: exact Burke invariance and i.i.d. stationarity.
- `BoxBallSystem.indepFun_windowTransferred_windowLeftChargeAfter`,
  `BoxBallSystem.indepFun_leftWindow_windowRightCharge`: causal $(Q^R_0, N_t, Q^L_t)$ independence.
- `BoxBallSystem.lineCarrierLoad`, `BoxBallSystem.lineBbsStep`, `BoxBallSystem.infLineCurrent`,
  `BoxBallSystem.infLineTransferred`, `BoxBallSystem.hasLaw_infLineCurrent_pi`,
  `BoxBallSystem.iIndepFun_hasLaw_infLineCurrent`: infinite-line dynamics and a.s. i.i.d. $\pi_z$
  Burke theorem for bond-$0$ currents.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Section 3.1 (, lines 1208--1256): $(Q^R_0, N_t, Q^L_t)$ decoupling.
- Appendix B (, line 1518): invariant carrier weights $z^k / Z_l(z)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open MeasureTheory ProbabilityTheory unitInterval
open scoped MeasureTheory ProbabilityTheory unitInterval ENNReal

/-! ### 2. Stationary Carrier Measure, Burke's Theorem, and Infinite-Line Process -/

/-- Converts fugacity `z ≥ 0` to Bernoulli ball density `p = z / (1 + z) ∈ [0, 1]`. -/
noncomputable def fugacityToProb (z : ℝ) (hz : 0 ≤ z) : unitInterval :=
  ⟨z / (1 + z), div_nonneg hz (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- Definitional equality for `BoxBallSystem.fugacityToProb`. -/
lemma fugacityToProb_def (z : ℝ) (hz : 0 ≤ z) :
    (fugacityToProb z hz : ℝ) = z / (1 + z) := by rfl

@[simp, grind =] lemma fugacityToProb_coe (z : ℝ) (hz : 0 ≤ z) :
    (fugacityToProb z hz : ℝ) = z / (1 + z) := by rfl

lemma fugacityToProb_lt_one (z : ℝ) (hz : 0 ≤ z) : (fugacityToProb z hz : ℝ) < 1 := by
  rw [fugacityToProb_coe, div_lt_one (by linarith)]; linarith

/-- Partition function $Z_l(z) = \sum_{k=0}^l z^k$ of the capacity-$l$ carrier. -/
def carrierGeomZ (l : ℕ) (z : ℝ) : ℝ := ∑ k : Fin (l + 1), z ^ k.val

/-- Definitional equality for `BoxBallSystem.carrierGeomZ`. -/
lemma carrierGeomZ_def (l : ℕ) (z : ℝ) :
    carrierGeomZ l z = ∑ k : Fin (l + 1), z ^ k.val := by rfl

lemma carrierGeomZ_pos (l : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < carrierGeomZ l z := by
  rw [carrierGeomZ_def, Fin.sum_univ_succ]
  have : 0 ≤ ∑ x : Fin l, z ^ x.succ.val := Finset.sum_nonneg fun x _ ↦ pow_nonneg hz _
  simp only [Fin.val_zero, pow_zero]; linarith

/-- Stationary truncated geometric PMF $\pi_z(k) = z^k / Z_l(z)$ on `Fin (l + 1)`. -/
noncomputable def carrierGeomPMF (l : ℕ) (z : ℝ) (hz : 0 ≤ z) : PMF (Fin (l + 1)) :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (z ^ k.val / carrierGeomZ l z)) (by
    have hpos := carrierGeomZ_pos l hz
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ div_nonneg (pow_nonneg hz _) hpos.le),
      ← Finset.sum_div, ← carrierGeomZ_def, div_self hpos.ne', ENNReal.ofReal_one])

/-- Definitional equality for `BoxBallSystem.carrierGeomPMF`. -/
lemma carrierGeomPMF_def (l : ℕ) (z : ℝ) (hz : 0 ≤ z) (k : Fin (l + 1)) :
    carrierGeomPMF l z hz k = ENNReal.ofReal (z ^ k.val / carrierGeomZ l z) := by rfl

@[simp, grind =] lemma carrierGeomPMF_apply (l : ℕ) (z : ℝ) (hz : 0 ≤ z) (k : Fin (l + 1)) :
    carrierGeomPMF l z hz k = ENNReal.ofReal (z ^ k.val / carrierGeomZ l z) := by rfl

/-- Stationary carrier probability measure $\pi_z$ on `Fin (l + 1)`. -/
noncomputable def carrierGeomMeasure (l : ℕ) (z : ℝ) (hz : 0 ≤ z) : Measure (Fin (l + 1)) :=
  (carrierGeomPMF l z hz).toMeasure

/-- Definitional equality for `BoxBallSystem.carrierGeomMeasure`. -/
lemma carrierGeomMeasure_def (l : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    carrierGeomMeasure l z hz = (carrierGeomPMF l z hz).toMeasure := by rfl

instance instIsProbabilityMeasureCarrierGeomMeasure (l : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    IsProbabilityMeasure (carrierGeomMeasure l z hz) := by
  rw [carrierGeomMeasure_def]; infer_instance

lemma carrierGeomMeasure_singleton (l : ℕ) (z : ℝ) (hz : 0 ≤ z) (k : Fin (l + 1)) :
    carrierGeomMeasure l z hz {k} = ENNReal.ofReal (z ^ k.val / carrierGeomZ l z) := by
  rw [carrierGeomMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
    carrierGeomPMF_apply]

/-- Product stationary carrier measure $\pi_z^{\otimes t}$ on `Fin t → Fin (l + 1)`. -/
noncomputable def carrierGeomMeasurePow (l t : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    Measure (Fin t → Fin (l + 1)) :=
  Measure.pi (fun _ : Fin t ↦ carrierGeomMeasure l z hz)

/-- Definitional equality for `BoxBallSystem.carrierGeomMeasurePow`. -/
lemma carrierGeomMeasurePow_def (l t : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    carrierGeomMeasurePow l t z hz = Measure.pi (fun _ : Fin t ↦ carrierGeomMeasure l z hz) := by
  rfl

instance instIsProbabilityMeasureCarrierGeomMeasurePow (l t : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    IsProbabilityMeasure (carrierGeomMeasurePow l t z hz) := by
  rw [carrierGeomMeasurePow_def]; infer_instance

private lemma bernoulliMeasure_bool_singleton (z : ℝ) (hz : 0 ≤ z) (b : Bool) :
    bernoulliMeasure true false (fugacityToProb z hz) {b} =
      ENNReal.ofReal (z ^ b.toNat / (1 + z)) := by
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
      ← ENNReal.ofReal_coe_nnreal]
    congr 1; simp only [coe_toNNReal, coe_symm_eq, fugacityToProb_coe, Bool.toNat_false, pow_zero]
    field_simp; ring
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      ← ENNReal.ofReal_coe_nnreal]
    congr 1; simp [coe_toNNReal, fugacityToProb_coe]

private lemma prod_singleton_eq_weight (l t : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (cs : Fin t → Fin (l + 1)) (b : Bool) :
    ((carrierGeomMeasurePow l t z hz).prod
      (bernoulliMeasure true false (fugacityToProb z hz))) {(cs, b)} =
      ENNReal.ofReal (z ^ (∑ s : Fin t, (cs s).val + b.toNat) /
        (carrierGeomZ l z ^ t * (1 + z))) := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, carrierGeomMeasurePow_def,
    Measure.pi_singleton, bernoulliMeasure_bool_singleton]
  simp_rw [carrierGeomMeasure_singleton]
  have hposZ := carrierGeomZ_pos l hz
  have hprod : (∏ s : Fin t, ENNReal.ofReal (z ^ (cs s).val / carrierGeomZ l z)) =
      ENNReal.ofReal (z ^ (∑ s : Fin t, (cs s).val) / carrierGeomZ l z ^ t) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun s _ ↦ div_nonneg (pow_nonneg hz _) hposZ.le)]
    congr 1; rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
      Finset.card_fin]
  rw [hprod, ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hz _) (pow_nonneg hposZ.le _))]
  congr 1; rw [div_mul_div_comm, ← pow_add]

/-- Single-step **Burke's stationarity theorem**: `carrierStep l` preserves
$\pi_z \otimes \mathrm{Ber}(p)$ for $p = z / (1 + z)$. -/
theorem measurePreserving_carrierStep (l : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    MeasurePreserving (fun p : Fin (l + 1) × Bool ↦ carrierStep l p.1 p.2)
      ((carrierGeomMeasure l z hz).prod (bernoulliMeasure true false (fugacityToProb z hz)))
      ((carrierGeomMeasure l z hz).prod (bernoulliMeasure true false (fugacityToProb z hz))) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun y ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y)]
  have hpre : (fun p : Fin (l + 1) × Bool ↦ carrierStep l p.1 p.2) ⁻¹' {y} =
      {carrierStep l y.1 y.2} := by
    ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ by rw [← hp]; exact (carrierStep_involution l p).symm,
      fun hp ↦ by rw [hp]; exact carrierStep_involution l y⟩
  rw [hpre, ← Set.singleton_prod_singleton, Measure.prod_prod, ← Set.singleton_prod_singleton,
    Measure.prod_prod, carrierGeomMeasure_singleton, carrierGeomMeasure_singleton,
    bernoulliMeasure_bool_singleton, bernoulliMeasure_bool_singleton,
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hz _) (carrierGeomZ_pos l hz).le),
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hz _) (carrierGeomZ_pos l hz).le)]
  congr 1; rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add,
    carrierStep_charge_conservation]

/-- Multi-step **Burke's stationarity theorem**: `multiStepCarrier l t` preserves
$\pi_z^{\otimes t} \otimes \mathrm{Ber}(p)$ for every $t \in \mathbb{N}$ and $p = z / (1 + z)$. -/
theorem measurePreserving_multiStepCarrier (l t : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    MeasurePreserving
      (fun p : (Fin t → Fin (l + 1)) × Bool ↦ multiStepCarrier l t p.1 p.2)
      ((carrierGeomMeasurePow l t z hz).prod
        (bernoulliMeasure true false (fugacityToProb z hz)))
      ((carrierGeomMeasurePow l t z hz).prod
        (bernoulliMeasure true false (fugacityToProb z hz))) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun y ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y)]
  let invY := multiStepCarrierInv l t y.1 y.2
  have hpre : (fun p : (Fin t → Fin (l + 1)) × Bool ↦ multiStepCarrier l t p.1 p.2) ⁻¹' {y} =
      {invY} := by
    ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ by have h := multiStepCarrierInv_left_inv l t p; rw [hp] at h; exact h.symm,
      fun hp ↦ by rw [hp]; exact multiStepCarrier_right_inv l t y⟩
  rw [hpre, prod_singleton_eq_weight, prod_singleton_eq_weight,
    ← multiStepCarrier_charge_conservation l t invY.1 invY.2,
    multiStepCarrier_right_inv l t y]

/-- Multi-pass on a finite `Fin R → Bool` word returning `(finalCarriers, outputWord)`. -/
def finWordPass (l t : ℕ) :
    (R : ℕ) → (Fin t → Fin (l + 1)) × (Fin R → Bool) →
      (Fin t → Fin (l + 1)) × (Fin R → Bool)
  | 0, p => p
  | R + 1, (cs, w) =>
    let r := multiStepCarrier l t cs (w 0)
    let rest := finWordPass l t R (r.1, fun k ↦ w k.succ)
    (rest.1, Fin.cons r.2 rest.2)

/-- Definitional equality for `BoxBallSystem.finWordPass` at `R = 0`. -/
lemma finWordPass_zero_def (l t : ℕ) (p : (Fin t → Fin (l + 1)) × (Fin 0 → Bool)) :
    finWordPass l t 0 p = p := by rfl

/-- Definitional equality for `BoxBallSystem.finWordPass` at `R + 1`. -/
lemma finWordPass_succ_def (l t R : ℕ) (cs : Fin t → Fin (l + 1))
    (w : Fin (R + 1) → Bool) :
    finWordPass l t (R + 1) (cs, w) =
      ((finWordPass l t R ((multiStepCarrier l t cs (w 0)).1, fun k ↦ w k.succ)).1,
        Fin.cons (multiStepCarrier l t cs (w 0)).2
          (finWordPass l t R ((multiStepCarrier l t cs (w 0)).1, fun k ↦ w k.succ)).2) := by
  rfl

@[simp, grind =] lemma finWordPass_zero (l t : ℕ) (p : (Fin t → Fin (l + 1)) × (Fin 0 → Bool)) :
    finWordPass l t 0 p = p := by rfl

@[simp, grind =] lemma finWordPass_succ (l t R : ℕ) (cs : Fin t → Fin (l + 1))
    (w : Fin (R + 1) → Bool) :
    finWordPass l t (R + 1) (cs, w) =
      ((finWordPass l t R ((multiStepCarrier l t cs (w 0)).1, fun k ↦ w k.succ)).1,
        Fin.cons (multiStepCarrier l t cs (w 0)).2
          (finWordPass l t R ((multiStepCarrier l t cs (w 0)).1, fun k ↦ w k.succ)).2) := by
  rfl

private def finWordPassInv (l t : ℕ) :
    (R : ℕ) → (Fin t → Fin (l + 1)) × (Fin R → Bool) →
      (Fin t → Fin (l + 1)) × (Fin R → Bool)
  | 0, p => p
  | R + 1, (cs, w) =>
    let prev := finWordPassInv l t R (cs, fun k ↦ w k.succ)
    let orig := multiStepCarrierInv l t prev.1 (w 0)
    (orig.1, Fin.cons orig.2 prev.2)

private lemma finWordPassInv_left_inv (l t R : ℕ) (p : (Fin t → Fin (l + 1)) × (Fin R → Bool)) :
    finWordPassInv l t R (finWordPass l t R p) = p := by
  induction R with
  | zero => exact Prod.ext rfl (funext fun k ↦ Fin.elim0 k)
  | succ R ih =>
    rcases p with ⟨cs, w⟩
    simp only [finWordPass_succ, finWordPassInv, Fin.cons_zero, Fin.cons_succ]
    rw [ih ((multiStepCarrier l t cs (w 0)).1, fun k ↦ w k.succ)]
    dsimp only; rw [multiStepCarrierInv_left_inv l t (cs, w 0)]
    exact Prod.ext rfl (funext (Fin.cases rfl fun _ ↦ rfl))

private lemma finWordPass_right_inv (l t R : ℕ) (p : (Fin t → Fin (l + 1)) × (Fin R → Bool)) :
    finWordPass l t R (finWordPassInv l t R p) = p := by
  induction R with
  | zero => exact Prod.ext rfl (funext fun k ↦ Fin.elim0 k)
  | succ R ih =>
    rcases p with ⟨cs, w⟩
    simp only [finWordPassInv, finWordPass_succ, Fin.cons_zero, Fin.cons_succ]
    rw [multiStepCarrier_right_inv l t (_, w 0)]
    dsimp only; rw [ih (cs, fun k ↦ w k.succ)]
    exact Prod.ext rfl (funext (Fin.cases rfl fun _ ↦ rfl))

private lemma finWordPass_charge_conservation (l t R : ℕ) (cs : Fin t → Fin (l + 1))
    (w : Fin R → Bool) :
    ∑ s : Fin t, ((finWordPass l t R (cs, w)).1 s).val +
        ∑ k : Fin R, ((finWordPass l t R (cs, w)).2 k).toNat =
      ∑ s : Fin t, (cs s).val + ∑ k : Fin R, (w k).toNat := by
  induction R generalizing cs with
  | zero => simp
  | succ R ih =>
    simp only [finWordPass_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h1 := ih (multiStepCarrier l t cs (w 0)).1 (fun k ↦ w k.succ)
    have h2 := multiStepCarrier_charge_conservation l t cs (w 0)
    omega

lemma finWordPass_eq_multiPass (l t R : ℕ) (cs : Fin t → Fin (l + 1)) (ω : ℤ → Bool) :
    (finWordPass l t R (cs, fun k : Fin R ↦ ω (-(R : ℤ) + k.val))).1 =
      windowCarrierLoads l t R cs ω ∧
    List.ofFn (finWordPass l t R (cs, fun k : Fin R ↦ ω (-(R : ℤ) + k.val))).2 =
      windowLeftOutput l t R cs ω := by
  induction R generalizing cs with
  | zero => simp [windowLeftOutput_def]
  | succ R ih =>
    have hsucc : (fun k : Fin R ↦ ω (-((R + 1 : ℕ) : ℤ) + (k.succ.val : ℤ))) =
        fun k : Fin R ↦ ω (-(R : ℤ) + k.val) := by
      funext k; congr 1; simp only [Fin.val_succ]; omega
    have hz : ω (-((R + 1 : ℕ) : ℤ) + ((0 : Fin (R + 1)).val : ℤ)) = ω (-(R + 1 : ℤ)) := by
      simp
    simp only [finWordPass_succ, hz, hsucc, windowCarrierLoads_succ, windowLeftOutput_def,
      negWindowWord_succ, multiPass_cons]
    have hih := ih (multiStepCarrier l t cs (ω (-(R + 1 : ℤ)))).1
    refine ⟨hih.1, ?_⟩
    rw [List.ofFn_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; rw [hih.2, windowLeftOutput_def]

/-- Exact finite-window Burke invariance: `finWordPass l t R` preserves
$\pi_z^{\otimes t} \otimes \mathrm{Ber}(p)^{\otimes R}$ for every $R \in \mathbb{N}$. -/
theorem measurePreserving_finWordPass (l t R : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    MeasurePreserving (finWordPass l t R)
      ((carrierGeomMeasurePow l t z hz).prod (bernoulliHomMeasure (Fin R) (fugacityToProb z hz)))
      ((carrierGeomMeasurePow l t z hz).prod
        (bernoulliHomMeasure (Fin R) (fugacityToProb z hz))) := by
  let p := fugacityToProb z hz
  let ν := carrierGeomMeasurePow l t z hz
  let μR := bernoulliHomMeasure (Fin R) p
  have hpT : (toNNReal p : ℝ≥0∞) = ENNReal.ofReal (z ^ (true).toNat / (1 + z)) := by
    have h := bernoulliMeasure_bool_singleton z hz true
    rwa [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl
      (by simp)] at h
  have hpF : (toNNReal (σ p) : ℝ≥0∞) = ENNReal.ofReal (z ^ (false).toNat / (1 + z)) := by
    have h := bernoulliMeasure_bool_singleton z hz false
    rwa [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp)
      rfl] at h
  have hwt : ∀ cs w, (ν.prod μR) {(cs, w)} = ENNReal.ofReal
      (z ^ (∑ s : Fin t, (cs s).val + ∑ k : Fin R, (w k).toNat) /
        (carrierGeomZ l z ^ t * (1 + z) ^ R)) := fun cs w ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    have h1 : ν {cs} = ENNReal.ofReal (z ^ (∑ s : Fin t, (cs s).val) / carrierGeomZ l z ^ t) := by
      rw [show ν = carrierGeomMeasurePow l t z hz from rfl, carrierGeomMeasurePow_def,
        Measure.pi_singleton]
      simp_rw [carrierGeomMeasure_singleton]
      have hposZ := carrierGeomZ_pos l hz
      rw [← ENNReal.ofReal_prod_of_nonneg (fun s _ ↦ div_nonneg (pow_nonneg hz _) hposZ.le)]
      congr 1; rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
        Finset.card_fin]
    have h2 : μR {w} = ENNReal.ofReal (z ^ (∑ k : Fin R, (w k).toNat) / (1 + z) ^ R) := by
      rw [show μR = bernoulliHomMeasure (Fin R) p from rfl, bernoulliHomMeasure_def,
        bernoulliProdMeasure_singleton]
      have hterm : ∀ k : Fin R, (if w k then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞)) =
          ENNReal.ofReal (z ^ (w k).toNat / (1 + z)) := fun k ↦ by
        cases w k
        · exact hpF
        · exact hpT
      simp_rw [hterm]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ by positivity)]
      congr 1; rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
        Finset.card_fin]
    have hposZ := carrierGeomZ_pos l hz
    rw [h1, h2, ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hz _) (pow_nonneg hposZ.le _))]
    congr 1; rw [div_mul_div_comm, ← pow_add]
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun y ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y)]
  let invY := finWordPassInv l t R y
  have hpre : finWordPass l t R ⁻¹' {y} = {invY} := by
    ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hq ↦ by have h := finWordPassInv_left_inv l t R q; rw [hq] at h; exact h.symm,
      fun hq ↦ by rw [hq]; exact finWordPass_right_inv l t R y⟩
  rw [hpre, hwt invY.1 invY.2, hwt y.1 y.2,
    ← finWordPass_charge_conservation l t R invY.1 invY.2, finWordPass_right_inv l t R y]

/-- Under `(bernoulliHomMeasure ℤ p).prod (carrierGeomMeasurePow l t z)`,
`(windowCarrierLoads, windowLeftOutput)` has law `π_z^{\otimes t} ⊗ Ber(p)^{\otimes R}`. -/
theorem hasLaw_windowCarrierLoads_and_windowLeftOutput (l t R : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    HasLaw
      (fun q : (ℤ → Bool) × (Fin t → Fin (l + 1)) ↦
        (windowCarrierLoads l t R q.2 q.1,
          fun k : Fin R ↦ (finWordPass l t R (q.2, fun j ↦ q.1 (-(R : ℤ) + j.val))).2 k))
      ((carrierGeomMeasurePow l t z hz).prod
        (bernoulliHomMeasure (Fin R) (fugacityToProb z hz)))
      ((bernoulliHomMeasure ℤ (fugacityToProb z hz)).prod (carrierGeomMeasurePow l t z hz)) := by
  let p := fugacityToProb z hz
  let ν := carrierGeomMeasurePow l t z hz
  have hmap : (bernoulliHomMeasure ℤ p).map (fun ω (k : Fin R) ↦ ω (-(R : ℤ) + k.val)) =
      bernoulliHomMeasure (Fin R) p := by
    rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
      bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ Fin.ext (by omega)
  have hg : MeasurePreserving
      (fun q : (ℤ → Bool) × (Fin t → Fin (l + 1)) ↦
        (q.2, fun k : Fin R ↦ q.1 (-(R : ℤ) + k.val)))
      ((bernoulliHomMeasure ℤ p).prod ν) (ν.prod (bernoulliHomMeasure (Fin R) p)) :=
    ((MeasurePreserving.id ν).prod
      ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _, hmap⟩).comp
      Measure.measurePreserving_swap
  have hcomp := ((measurePreserving_finWordPass l t R z hz).comp hg).hasLaw
  convert hcomp using 2 with q
  exact Prod.ext (finWordPass_eq_multiPass l t R q.2 q.1).1.symm rfl

/-- Finite-window Burke theorem: under
`(bernoulliHomMeasure ℤ p).prod (carrierGeomMeasurePow l t z)`,
the exiting bond-0 carrier loads are `iIndepFun` with law `carrierGeomMeasure l z`. -/
theorem iIndepFun_hasLaw_windowCarrierLoads (l t R : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    iIndepFun (fun (s : Fin t) (q : (ℤ → Bool) × (Fin t → Fin (l + 1))) ↦
        windowCarrierLoads l t R q.2 q.1 s)
      ((bernoulliHomMeasure ℤ (fugacityToProb z hz)).prod (carrierGeomMeasurePow l t z hz)) ∧
    ∀ s : Fin t, HasLaw (fun q ↦ windowCarrierLoads l t R q.2 q.1 s)
      (carrierGeomMeasure l z hz)
      ((bernoulliHomMeasure ℤ (fugacityToProb z hz)).prod (carrierGeomMeasurePow l t z hz)) := by
  have hfst := measurePreserving_fst.fun_comp_hasLaw
    (hasLaw_windowCarrierLoads_and_windowLeftOutput l t R z hz)
  have hcoord : ∀ s : Fin t, HasLaw (fun q ↦ windowCarrierLoads l t R q.2 q.1 s)
      (carrierGeomMeasure l z hz)
      ((bernoulliHomMeasure ℤ (fugacityToProb z hz)).prod (carrierGeomMeasurePow l t z hz)) :=
    fun s ↦ by
      have hev : MeasurePreserving (Function.eval s) (carrierGeomMeasurePow l t z hz)
          (carrierGeomMeasure l z hz) := by
        rw [carrierGeomMeasurePow_def]; exact measurePreserving_eval _ s
      exact hev.fun_comp_hasLaw hfst
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hcoord).mpr hfst, hcoord⟩

/-- Independence of `(windowTransferred, windowLeftChargeAfter)` under the finite-window
stationary measure (`fig:schema`). -/
theorem indepFun_windowTransferred_windowLeftChargeAfter (l t R : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    IndepFun
      (fun q : (ℤ → Bool) × (Fin t → Fin (l + 1)) ↦ windowTransferred l t R q.2 q.1)
      (fun q : (ℤ → Bool) × (Fin t → Fin (l + 1)) ↦ windowLeftChargeAfter l t R q.2 q.1)
      ((bernoulliHomMeasure ℤ (fugacityToProb z hz)).prod (carrierGeomMeasurePow l t z hz)) := by
  have hpair := hasLaw_windowCarrierLoads_and_windowLeftOutput l t R z hz
  have hind := (indepFun_iff_hasLaw_prodMk_prod
    (measurePreserving_fst.fun_comp_hasLaw hpair)
    (measurePreserving_snd.fun_comp_hasLaw hpair)).mpr hpair
  have heqR : (fun q : (ℤ → Bool) × (Fin t → Fin (l + 1)) ↦ windowLeftChargeAfter l t R q.2 q.1) =
      (fun w : Fin R → Bool ↦ wordBallCount (List.ofFn w)) ∘
        (fun q ↦ fun k : Fin R ↦
          (finWordPass l t R (q.2, fun j ↦ q.1 (-(R : ℤ) + j.val))).2 k) := by
    funext q; rw [Function.comp_apply, (finWordPass_eq_multiPass l t R q.2 q.1).2,
      windowLeftChargeAfter_def]
  have heqL : (fun q : (ℤ → Bool) × (Fin t → Fin (l + 1)) ↦ windowTransferred l t R q.2 q.1) =
      (fun cs : Fin t → Fin (l + 1) ↦ ∑ s : Fin t, (cs s).val) ∘
        (fun q ↦ windowCarrierLoads l t R q.2 q.1) := by
    funext q; rw [Function.comp_apply, windowTransferred_def]
  rw [heqL, heqR]
  exact hind.comp
    (measurable_of_countable (fun cs : Fin t → Fin (l + 1) ↦ ∑ s : Fin t, (cs s).val))
    (measurable_of_countable (fun w : Fin R → Bool ↦ wordBallCount (List.ofFn w)))

/-- Independence of $Q^R_0$ from $(N_t, Q^L_t)$ under `bernoulliHomMeasure ℤ p` via
`ProbabilityTheory.indepFun_domRestrict_bernoulliProdMeasure` (`fig:schema`). -/
theorem indepFun_leftWindow_windowRightCharge (l t R M : ℕ) (cs : Fin t → Fin (l + 1))
    (p : unitInterval) :
    IndepFun
      (fun ω : ℤ → Bool ↦ (windowTransferred l t R cs ω, windowLeftChargeAfter l t R cs ω))
      (fun ω : ℤ → Bool ↦ windowRightCharge M ω)
      (bernoulliHomMeasure ℤ p) := by
  have hdisj : Disjoint {x : ℤ | x < 0} {x : ℤ | 0 ≤ x} :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦
      not_le_of_gt (Set.mem_ofPred.mp hx1) (Set.mem_ofPred.mp hx2)
  rw [bernoulliHomMeasure_def]
  have hind := indepFun_domRestrict_bernoulliProdMeasure (fun _ : ℤ ↦ p) hdisj
  let gL : (Fin R → Bool) → ℕ × ℕ := fun v ↦
    let res := multiPass l t cs (List.ofFn v)
    (∑ s : Fin t, (res.1 s).val, wordBallCount res.2)
  let gR : (Fin M → Bool) → ℕ := fun v ↦ ∑ k : Fin M, (v k).toNat
  let pL : ({x : ℤ | x < 0} → Bool) → Fin R → Bool := fun u k ↦
    u ⟨-(R : ℤ) + k.val, by simp only [Set.mem_ofPred_eq]; omega⟩
  let pR : ({x : ℤ | 0 ≤ x} → Bool) → Fin M → Bool := fun v k ↦
    v ⟨k.val, by simp only [Set.mem_ofPred_eq]; omega⟩
  have hfL : Measurable (gL ∘ pL) :=
    (measurable_of_countable gL).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hfR : Measurable (gR ∘ pR) :=
    (measurable_of_countable gR).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  simpa [Function.comp_def, gL, gR, pL, pR, windowTransferred_def, windowCarrierLoads_def,
    negWindowWord_def, windowLeftChargeAfter_def, windowLeftOutput_def, windowRightCharge_def]
    using hind.comp hfL hfR

/-- Finite-window carrier load at site `x : ℤ` initialized to `0` at site `x - R`. -/
def windowLoad (l : ℕ) (ω : ℤ → Bool) (x : ℤ) (R : ℕ) : Fin (l + 1) :=
  (carrierPass l 0 (List.ofFn fun k : Fin R ↦ ω (x - R + k.val))).1

/-- Definitional equality for `BoxBallSystem.windowLoad`. -/
lemma windowLoad_def (l : ℕ) (ω : ℤ → Bool) (x : ℤ) (R : ℕ) :
    windowLoad l ω x R = (carrierPass l 0 (List.ofFn fun k : Fin R ↦ ω (x - R + k.val))).1 := by
  rfl

lemma windowLoad_mono_R (l : ℕ) (ω : ℤ → Bool) (x : ℤ) : Monotone (windowLoad l ω x) := by
  refine monotone_nat_of_le_succ fun R ↦ ?_
  rw [windowLoad_def, windowLoad_def, List.ofFn_succ, carrierPass_cons]
  have htail : (fun k : Fin R ↦ ω (x - ((R + 1 : ℕ) : ℤ) + (k.succ.val : ℤ))) =
      fun k : Fin R ↦ ω (x - (R : ℤ) + k.val) := by
    funext k; congr 1; simp only [Fin.val_succ]; push_cast; ring
  rw [htail]; exact carrierPass_monotone_in_load l _ (Fin.zero_le _)

/-- Monotone $0$-initialized infinite-line carrier load at bond `x : ℤ`. -/
noncomputable def lineCarrierLoad (l : ℕ) (ω : ℤ → Bool) (x : ℤ) : Fin (l + 1) :=
  ⟨sSup (Set.range fun R : ℕ ↦ (windowLoad l ω x R).val),
    Nat.lt_succ_of_le (csSup_le (Set.range_nonempty _)
      (Set.forall_mem_range.mpr fun R ↦ Nat.le_of_lt_succ (windowLoad l ω x R).isLt))⟩

/-- Definitional equality for `BoxBallSystem.lineCarrierLoad`. -/
lemma lineCarrierLoad_def (l : ℕ) (ω : ℤ → Bool) (x : ℤ) :
    (lineCarrierLoad l ω x).val = sSup (Set.range fun R : ℕ ↦ (windowLoad l ω x R).val) := by rfl

lemma exists_windowLoad_eq_lineCarrierLoad (l : ℕ) (ω : ℤ → Bool) (x : ℤ) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, windowLoad l ω x R = lineCarrierLoad l ω x := by
  have hbdd : BddAbove (Set.range fun R : ℕ ↦ (windowLoad l ω x R).val) :=
    ⟨l, Set.forall_mem_range.mpr fun k ↦ Nat.le_of_lt_succ (windowLoad l ω x k).isLt⟩
  obtain ⟨R₀, hR₀⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
  refine ⟨R₀, fun R hR ↦ le_antisymm (le_csSup hbdd ⟨R, rfl⟩) ?_⟩
  change (lineCarrierLoad l ω x).val ≤ (windowLoad l ω x R).val
  rw [lineCarrierLoad_def, ← hR₀]; exact windowLoad_mono_R l ω x hR

lemma measurable_lineCarrierLoad (l : ℕ) (x : ℤ) :
    Measurable (fun ω : ℤ → Bool ↦ lineCarrierLoad l ω x) := by
  have hmeasW : ∀ R : ℕ, Measurable (fun ω : ℤ → Bool ↦ windowLoad l ω x R) := fun R ↦
    (measurable_of_countable (fun u : Fin R → Bool ↦ (carrierPass l 0 (List.ofFn u)).1)).comp
      (Measurable.of_eval fun _ : Fin R ↦ measurable_pi_apply _)
  refine measurable_to_countable' fun c ↦ ?_
  have hbdd : ∀ ω, BddAbove (Set.range fun R : ℕ ↦ (windowLoad l ω x R).val) := fun ω ↦
    ⟨l, Set.forall_mem_range.mpr fun k ↦ Nat.le_of_lt_succ (windowLoad l ω x k).isLt⟩
  have hset : (fun ω : ℤ → Bool ↦ lineCarrierLoad l ω x) ⁻¹' {c} =
      (⋃ R : ℕ, {ω | c.val ≤ (windowLoad l ω x R).val}) \
      (⋃ R : ℕ, {ω | c.val + 1 ≤ (windowLoad l ω x R).val}) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    obtain ⟨R₀, hR₀⟩ := exists_windowLoad_eq_lineCarrierLoad l ω x
    refine ⟨fun hc ↦ ⟨⟨R₀, (hR₀ R₀ le_rfl).symm ▸ hc ▸ le_rfl⟩, fun ⟨R, hR⟩ ↦ ?_⟩,
      fun ⟨⟨R, hR⟩, hnot⟩ ↦ Fin.ext ?_⟩
    · have hle : (windowLoad l ω x R).val ≤ (lineCarrierLoad l ω x).val := by
        rw [lineCarrierLoad_def]; exact le_csSup (hbdd ω) ⟨R, rfl⟩
      omega
    · have h1 : c.val ≤ (lineCarrierLoad l ω x).val :=
        le_trans hR (by rw [lineCarrierLoad_def]; exact le_csSup (hbdd ω) ⟨R, rfl⟩)
      have h2 : ¬(c.val + 1 ≤ (lineCarrierLoad l ω x).val) := fun h ↦
        hnot ⟨R₀, by rwa [hR₀ R₀ le_rfl]⟩
      omega
  rw [hset]
  exact (MeasurableSet.iUnion fun R ↦
      measurableSet_le measurable_const ((measurable_of_countable Fin.val).comp (hmeasW R))).diff
    (MeasurableSet.iUnion fun R ↦
      measurableSet_le measurable_const ((measurable_of_countable Fin.val).comp (hmeasW R)))

/-- Infinite-line single-step BBS dynamics $T_l(\omega)$ on `ℤ → Bool`. -/
noncomputable def lineBbsStep (l : ℕ) (ω : ℤ → Bool) (x : ℤ) : Bool :=
  (carrierStep l (lineCarrierLoad l ω x) (ω x)).2

/-- Definitional equality for `BoxBallSystem.lineBbsStep`. -/
lemma lineBbsStep_def (l : ℕ) (ω : ℤ → Bool) (x : ℤ) :
    lineBbsStep l ω x = (carrierStep l (lineCarrierLoad l ω x) (ω x)).2 := by rfl

lemma measurable_lineBbsStep (l : ℕ) : Measurable (lineBbsStep l) :=
  Measurable.of_eval fun x ↦ (measurable_of_countable
    (fun p : Fin (l + 1) × Bool ↦ (carrierStep l p.1 p.2).2)).comp
    ((measurable_lineCarrierLoad l x).prodMk (measurable_pi_apply x))

/-- Exact single-site carrier transition for `lineCarrierLoad` and `lineBbsStep` on `ℤ → Bool`. -/
theorem lineCarrierLoad_succ (l : ℕ) (ω : ℤ → Bool) (x : ℤ) :
    (lineCarrierLoad l ω (x + 1), lineBbsStep l ω x) =
      carrierStep l (lineCarrierLoad l ω x) (ω x) := by
  obtain ⟨R₁, hR₁⟩ := exists_windowLoad_eq_lineCarrierLoad l ω x
  obtain ⟨R₂, hR₂⟩ := exists_windowLoad_eq_lineCarrierLoad l ω (x + 1)
  set R := max R₁ R₂
  have h1 := hR₁ R (le_max_left _ _)
  have h2 := hR₂ (R + 1) (le_trans (le_max_right _ _) (Nat.le_succ _))
  have hof : List.ofFn (fun k : Fin (R + 1) ↦ ω (x + 1 - ((R + 1 : ℕ) : ℤ) + k.val)) =
      (List.ofFn fun k : Fin R ↦ ω (x - (R : ℤ) + k.val)) ++ [ω x] := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_ofFn] at hi; rw [List.getElem_ofFn, List.getElem_append]
    split_ifs with hlt
    · rw [List.getElem_ofFn]; congr 1; omega
    · have : i = R := by simp at hlt; omega
      subst this; simp
  have hstep : windowLoad l ω (x + 1) (R + 1) = (carrierStep l (windowLoad l ω x R) (ω x)).1 := by
    rw [windowLoad_def, windowLoad_def, hof, carrierPass_append]; simp
  rw [h2, h1] at hstep; exact Prod.ext hstep rfl

/-- Local discrete ball continuity equation on `ℤ`:
`((lineBbsStep l ω x).toNat : ℤ) - (ω x).toNat =`
`lineCarrierLoad l ω x - lineCarrierLoad l ω (x + 1)`. -/
theorem lineBbsStep_ball_continuity (l : ℕ) (ω : ℤ → Bool) (x : ℤ) :
    ((lineBbsStep l ω x).toNat : ℤ) - (ω x).toNat =
      ((lineCarrierLoad l ω x).val : ℤ) - ((lineCarrierLoad l ω (x + 1)).val : ℤ) := by
  have hc := carrierStep_charge_conservation l (lineCarrierLoad l ω x) (ω x)
  have hfst := congr_arg Prod.fst (lineCarrierLoad_succ l ω x)
  have hsnd := congr_arg Prod.snd (lineCarrierLoad_succ l ω x)
  dsimp only at hfst hsnd; rw [← hfst, ← hsnd] at hc; omega

/-- Canonical infinite-line bond-0 carrier current `j(0, s)` at discrete time `s : ℕ`. -/
noncomputable def infLineCurrent (l s : ℕ) (ω : ℤ → Bool) : Fin (l + 1) :=
  lineCarrierLoad l ((lineBbsStep l)^[s] ω) 0

/-- Definitional equality for `BoxBallSystem.infLineCurrent`. -/
lemma infLineCurrent_def (l s : ℕ) (ω : ℤ → Bool) :
    infLineCurrent l s ω = lineCarrierLoad l ((lineBbsStep l)^[s] ω) 0 := by rfl

lemma measurable_infLineCurrent (l s : ℕ) : Measurable (infLineCurrent l s) :=
  (measurable_lineCarrierLoad l 0).comp ((measurable_lineBbsStep l).iterate s)

/-- Total number of balls crossing bond `0` on `ℤ` during times `0, ..., t - 1`. -/
noncomputable def infLineTransferred (l t : ℕ) (ω : ℤ → Bool) : ℕ :=
  ∑ s : Fin t, (infLineCurrent l s.val ω).val

/-- Definitional equality for `BoxBallSystem.infLineTransferred`. -/
lemma infLineTransferred_def (l t : ℕ) (ω : ℤ → Bool) :
    infLineTransferred l t ω = ∑ s : Fin t, (infLineCurrent l s.val ω).val := by rfl

private lemma lineCarrierLoad_zero_of_emptyBlock (l : ℕ) (ω : ℤ → Bool) (a : ℤ)
    (ha : ∀ k : Fin l, ω (a + k.val) = false) : lineCarrierLoad l ω (a + l) = 0 := by
  obtain ⟨R₀, hR₀⟩ := exists_windowLoad_eq_lineCarrierLoad l ω (a + l)
  set R := max R₀ l
  have hlR : l ≤ R := le_max_right _ _
  have hu : (List.ofFn fun k : Fin R ↦ ω (a + l - R + k.val)) =
      (List.ofFn fun k : Fin (R - l) ↦ ω (a + l - R + k.val)) ++ List.replicate l false := by
    refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
    simp only [List.length_ofFn] at hi; rw [List.getElem_ofFn, List.getElem_append]
    split_ifs with hlt
    · simp only [List.length_ofFn] at hlt; rw [List.getElem_ofFn]
    · simp only [List.length_ofFn] at hlt; rw [List.getElem_replicate]
      have hsub : R - l ≤ i := not_lt.mp hlt
      have hidx : a + (l : ℤ) - R + i = a + ((i - (R - l) : ℕ) : ℤ) := by omega
      rw [hidx, ha ⟨i - (R - l), by omega⟩]
  have hw0 : windowLoad l ω (a + l) R = 0 := by
    rw [windowLoad_def, hu, carrierPass_append]
    exact (carrierPass_replicate_false l l 0 _ le_rfl).1
  rw [← hR₀ R (le_max_left _ _), hw0]

private lemma lineBbsStep_emptyBlock_range (l : ℕ) (ω : ℤ → Bool) (a : ℤ) (n : ℕ)
    (hc : lineCarrierLoad l ω a = 0) (ha : ∀ k : Fin n, ω (a + k.val) = false) :
    lineCarrierLoad l ω (a + n) = 0 ∧
      ∀ k : Fin n, lineBbsStep l ω (a + k.val) = false := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    have hprev := ih fun k ↦ ha k.castSucc
    have hsucc := lineCarrierLoad_succ l ω (a + n)
    have han : ω (a + n) = false := ha (Fin.last n)
    rw [hprev.1, han, carrierStep_false_zero] at hsucc
    have h1 := congr_arg Prod.fst hsucc; have h2 := congr_arg Prod.snd hsucc
    dsimp only at h1 h2
    refine ⟨by simpa [Nat.cast_add, add_assoc] using h1,
      Fin.lastCases (by simpa using h2) (fun k' ↦ hprev.2 k')⟩

private lemma lineCarrierLoad_segment (l : ℕ) (ω : ℤ → Bool) (b : ℤ) (m : ℕ)
    (hb : lineCarrierLoad l ω b = 0) :
    lineCarrierLoad l ω (b + m) =
      (carrierPass l 0 (List.ofFn fun k : Fin m ↦ ω (b + k.val))).1 ∧
    List.ofFn (fun k : Fin m ↦ lineBbsStep l ω (b + k.val)) =
      (carrierPass l 0 (List.ofFn fun k : Fin m ↦ ω (b + k.val))).2 := by
  induction m with
  | zero => simp [hb]
  | succ m ih =>
    have hof : (List.ofFn fun k : Fin (m + 1) ↦ ω (b + k.val)) =
        (List.ofFn fun k : Fin m ↦ ω (b + k.val)) ++ [ω (b + m)] := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_ofFn] at hi; rw [List.getElem_ofFn, List.getElem_append]
      split_ifs with hlt
      · simp only [List.length_ofFn] at hlt; rw [List.getElem_ofFn]
      · have : i = m := by simp at hlt; omega
        subst this; simp
    rw [hof, carrierPass_append]; dsimp only; simp only [carrierPass_cons, carrierPass_nil]
    have hsucc := lineCarrierLoad_succ l ω (b + m)
    rw [← ih.1]
    have h1 := congr_arg Prod.fst hsucc; have h2 := congr_arg Prod.snd hsucc
    dsimp only at h1 h2
    refine ⟨by convert h1 using 2; push_cast; ring, ?_⟩
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_ofFn] at hi; rw [List.getElem_ofFn, List.getElem_append]
    split_ifs with hlt
    · simp only [carrierPass_snd_length, List.length_ofFn] at hlt
      have hg := congr_arg (fun ls : List Bool ↦ ls[i]?) ih.2
      have hlen : i < (carrierPass l 0 (List.ofFn fun k : Fin m ↦ ω (b + k.val))).2.length := by
        simp [hlt]
      simp only [List.getElem?_ofFn, hlt, dite_true, List.getElem?_eq_getElem hlen] at hg
      exact Option.some.inj hg
    · have : i = m := by simp at hlt; omega
      subst this; simp [h2]

private lemma infLineCurrent_coupling_aux (l t : ℕ) (b : ℤ) (hb : b ≤ 0) :
    ∀ (ω : ℤ → Bool),
      (∀ k : Fin (l * t), ω (b - (l * t : ℤ) + k.val) = false) →
      ∀ s : Fin t, infLineCurrent l s.val ω =
        (multiPass l t 0 (List.ofFn fun k : Fin (-b).toNat ↦ ω (b + k.val))).1 s := by
  induction t with
  | zero => intro _ _ s; exact Fin.elim0 s
  | succ t ih =>
    intro ω hempty s
    let a : ℤ := b - (l * (t + 1) : ℕ)
    have hc_al : lineCarrierLoad l ω (b - (l * t : ℕ)) = 0 := by
      rw [show b - (l * t : ℕ) = a + l by dsimp only [a]; push_cast; ring]
      exact lineCarrierLoad_zero_of_emptyBlock l ω a fun k ↦ by
        convert hempty ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_right l t.succ_pos)⟩
          using 2; dsimp only [a]; push_cast; ring
    have hseg := lineBbsStep_emptyBlock_range l ω (b - (l * t : ℕ)) (l * t) hc_al fun k ↦ by
      have hk := hempty ⟨l + k.val, by rw [Nat.mul_succ]; omega⟩
      convert hk using 2; push_cast; ring
    have hc_b : lineCarrierLoad l ω b = 0 := by convert hseg.1 using 2; ring
    have hright := lineCarrierLoad_segment l ω b (-b).toNat hc_b
    rw [show b + (-b).toNat = 0 by omega] at hright
    have hs := multiPass_succ l t 0 (List.ofFn fun k : Fin (-b).toNat ↦ ω (b + k.val))
    refine Fin.cases ?_ (fun s' ↦ ?_) s
    · rw [infLineCurrent_def, Fin.val_zero, Function.iterate_zero_apply, hs.1, hright.1]; rfl
    · have hih := ih (lineBbsStep l ω) (fun k ↦ hseg.2 k) s'
      have hs2 := congr_fun hs.2.1 s'
      rw [infLineCurrent_def, Fin.val_succ, Function.iterate_succ_apply, ← infLineCurrent_def,
        hih, hs2, show (fun r : Fin t ↦ (0 : Fin (t + 1) → Fin (l + 1)) r.succ) = 0 from rfl]
      exact congrArg (fun ls ↦ (multiPass l t 0 ls).1 s') hright.2

/-- **Deterministic empty-block coupling**: if `ω` has `l * t` consecutive `false` boxes in
`[-R, -1]`, then `infLineCurrent l s.val ω` equals `windowCarrierLoads l t R cs ω s` for all `cs`.
-/
theorem infLineCurrent_eq_windowCarrierLoads_of_emptyBlock (l t R : ℕ)
    (cs : Fin t → Fin (l + 1)) (ω : ℤ → Bool) (a : ℤ)
    (haL : -(R : ℤ) ≤ a) (haR : a + (l * t : ℕ) ≤ 0)
    (hempty : ∀ k : Fin (l * t), ω (a + k.val) = false) :
    (fun s : Fin t ↦ infLineCurrent l s.val ω) = windowCarrierLoads l t R cs ω := by
  let b : ℤ := a + (l * t : ℕ)
  have hcoup := infLineCurrent_coupling_aux l t b haR ω fun k ↦ by
    convert hempty k using 2; dsimp only [b]; push_cast; ring
  have hsplit : negWindowWord ω R =
      (List.ofFn fun k : Fin (a + R).toNat ↦ ω (-(R : ℤ) + k.val)) ++
      List.replicate (l * t) false ++
      (List.ofFn fun k : Fin (-b).toNat ↦ ω (b + k.val)) := by
    rw [negWindowWord_def]
    refine List.ext_getElem (by simp; dsimp only [b]; omega) fun i hi _ ↦ ?_
    simp only [List.length_ofFn] at hi
    rw [List.getElem_ofFn]; simp only [List.append_assoc, List.getElem_append,
      List.length_ofFn, List.length_replicate]
    split_ifs with h1 h2
    · rw [List.getElem_ofFn]
    · rw [List.getElem_replicate, ← hempty ⟨i - (a + R).toNat, h2⟩]
      congr 1; dsimp only; have : (a + R).toNat ≤ i := not_lt.mp h1; omega
    · rw [List.getElem_ofFn]; congr 1; dsimp only [b]; omega
  funext s; rw [hcoup s, windowCarrierLoads_def, hsplit, multiPass_append]; dsimp only
  rw [multiPass_emptyBlock_sync l t cs]

private lemma ae_exists_emptyBlock_bernoulliHom (m : ℕ) (p : unitInterval) (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂bernoulliHomMeasure ℤ p,
      ∃ n : ℕ, ∀ k : Fin m, ω (-((n + 1 : ℤ) * m) + k.val) = false := by
  let E : ℕ → Set (ℤ → Bool) := fun n ↦
    {ω | ∀ k : Fin m, ω (-((n + 1 : ℤ) * m) + k.val) = false}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ by
    have : E n = ⋂ k : Fin m, {ω | ω (-((n + 1 : ℤ) * m) + k.val) = false} := by ext; simp [E]
    rw [this]; exact MeasurableSet.iInter fun _ ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply _)
  let q : ℝ≥0∞ := 1 - (toNNReal (σ p) : ℝ≥0∞) ^ m
  have hE_val : ∀ n, bernoulliHomMeasure ℤ p (E n) = (toNNReal (σ p) : ℝ≥0∞) ^ m := fun n ↦ by
    let idx : Fin m → ℤ := fun k ↦ -((n + 1 : ℤ) * m) + k.val
    have hmap : (bernoulliHomMeasure ℤ p).map (fun ω k ↦ ω (idx k)) =
        bernoulliHomMeasure (Fin m) p := by
      rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
        bernoulliProdMeasure_def]
      exact Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ Fin.ext (by
        dsimp only [idx] at h; omega)
    have hpre : E n = (fun ω k ↦ ω (idx k)) ⁻¹' {fun _ ↦ false} := by
      ext ω; simp [E, idx, funext_iff]
    rw [hpre, ← Measure.map_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      (measurableSet_singleton _), hmap, bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
    simp
  have hA_val : ∀ N : ℕ, bernoulliHomMeasure ℤ p (⋂ n ∈ Finset.range N, (E n)ᶜ) = q ^ N :=
    fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        have hsplit : (⋂ n ∈ Finset.range (N + 1), (E n)ᶜ) =
            (E N)ᶜ ∩ ⋂ n ∈ Finset.range N, (E n)ᶜ := by
          ext ω; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff]
          exact ⟨fun h ↦ ⟨h N (Nat.lt_succ_self N), fun n hn ↦ h n (Nat.lt_succ_of_lt hn)⟩,
            fun ⟨hN, h⟩ n hn ↦ (Nat.lt_succ_iff_lt_or_eq.mp hn).elim (h n) (fun e ↦ e ▸ hN)⟩
        rw [hsplit, pow_succ']
        let S1 := {x : ℤ | -((N + 1 : ℤ) * m) ≤ x ∧ x < -(N : ℤ) * m}
        let S2 := {x : ℤ | -(N : ℤ) * m ≤ x ∧ x < 0}
        have hind := indepFun_domRestrict_bernoulliProdMeasure (fun _ : ℤ ↦ p)
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1 : Disjoint S1 S2)
        rw [← bernoulliHomMeasure_def] at hind
        have hm1 : MeasurableSet[MeasurableSpace.comap (fun ω : ℤ → Bool ↦ S1.domRestrict ω)
            MeasurableSpace.pi] (E N)ᶜ := by
          have h1 : E N = (fun ω : ℤ → Bool ↦ S1.domRestrict ω) ⁻¹'
              (⋂ k : Fin m, {u : S1 → Bool |
                u ⟨-((N + 1 : ℤ) * m) + k.val, by
                  simp only [S1, Set.mem_ofPred_eq]
                  have hk : (k.val : ℤ) < m := Nat.cast_lt.mpr k.isLt
                  have hk0 : (0 : ℤ) ≤ k.val := Nat.cast_nonneg _
                  exact ⟨by nlinarith, by nlinarith⟩⟩ = false}) := by ext; simp [E]
          exact MeasurableSet.compl (h1 ▸ (MeasurableSet.iInter fun _ ↦
            (measurableSet_singleton false).preimage (measurable_pi_apply _)).preimage
            (Measurable.of_comap_le le_rfl))
        have hm2 : MeasurableSet[MeasurableSpace.comap (fun ω : ℤ → Bool ↦ S2.domRestrict ω)
            MeasurableSpace.pi] (⋂ n ∈ Finset.range N, (E n)ᶜ) := by
          have h2 : (⋂ n ∈ Finset.range N, (E n)ᶜ) = (fun ω : ℤ → Bool ↦ S2.domRestrict ω) ⁻¹'
              (⋂ n : Fin N, (⋂ k : Fin m, {u : S2 → Bool |
                u ⟨-((n.val + 1 : ℤ) * m) + k.val, by
                  simp only [S2, Set.mem_ofPred_eq]
                  have hn : (n.val : ℤ) + 1 ≤ N := by exact_mod_cast n.isLt
                  have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg _
                  have hk : (k.val : ℤ) < m := Nat.cast_lt.mpr k.isLt
                  have hk0 : (0 : ℤ) ≤ k.val := Nat.cast_nonneg _
                  exact ⟨by nlinarith, by nlinarith⟩⟩ = false})ᶜ) := by
            ext ω; simp only [Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff,
              Set.mem_preimage, Set.mem_ofPred_eq, Set.domRestrict_apply, E]
            exact ⟨fun h n ↦ h n.val n.isLt, fun h n hn ↦ h ⟨n, hn⟩⟩
          rw [h2]; exact (MeasurableSet.iInter fun _ ↦ (MeasurableSet.iInter fun _ ↦
            (measurableSet_singleton false).preimage (measurable_pi_apply _)).compl).preimage
            (Measurable.of_comap_le le_rfl)
        rw [(Indep_iff _ _ _).mp hind _ _ hm1 hm2, ih, measure_compl (hE_meas N)
          (measure_ne_top _ _), measure_univ, hE_val N]
  have hq_lt : q < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (pow_ne_zero m (ENNReal.coe_ne_zero.mpr (by
      rw [← NNReal.coe_ne_zero]; simp only [coe_toNNReal, coe_symm_eq]; linarith)))
  have hzero : bernoulliHomMeasure ℤ p (⋂ n : ℕ, (E n)ᶜ) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt) fun N ↦ by
        rw [← hA_val N]; exact measure_mono (Set.subset_iInter₂ fun n _ ↦ Set.iInter_subset _ n))
    bot_le
  rw [ae_iff]; convert hzero using 2; ext; simp [E]

/-- **Burke's theorem on the infinite line**: under `bernoulliHomMeasure ℤ (fugacityToProb z hz)`,
for every horizon `t : ℕ`, `(infLineCurrent l s ·)_{s < t}` has law `carrierGeomMeasurePow l t z`.
-/
theorem hasLaw_infLineCurrent_pi (l t : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    HasLaw (fun (ω : ℤ → Bool) (s : Fin t) ↦ infLineCurrent l s.val ω)
      (carrierGeomMeasurePow l t z hz)
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) := by
  let p := fugacityToProb z hz
  let μℤ := bernoulliHomMeasure ℤ p
  let ν := carrierGeomMeasurePow l t z hz
  let Xinf : (ℤ → Bool) → (Fin t → Fin (l + 1)) := fun ω s ↦ infLineCurrent l s.val ω
  have hmX : Measurable Xinf := Measurable.of_eval fun s ↦ measurable_infLineCurrent l s.val
  refine ⟨hmX.aemeasurable, Measure.ext_of_singleton fun y ↦ ?_⟩
  rw [Measure.map_apply hmX (measurableSet_singleton y)]
  let m := l * t + 1
  let A : ℕ → Set (ℤ → Bool) := fun N ↦
    {ω | ∃ n < N, ∀ k : Fin m, ω (-((n + 1 : ℤ) * m) + k.val) = false}
  have hA_meas : ∀ N, MeasurableSet (A N) := fun N ↦ by
    have : A N = ⋃ n ∈ Finset.range N,
        ⋂ k : Fin m, {ω | ω (-((n + 1 : ℤ) * m) + k.val) = false} := by ext; simp [A]
    rw [this]; exact Finset.measurableSet_biUnion _ fun _ _ ↦
      MeasurableSet.iInter fun _ ↦ (measurableSet_singleton false).preimage (measurable_pi_apply _)
  have hA_union : (⋃ N : ℕ, A N) =
      {ω : ℤ → Bool | ∃ n : ℕ, ∀ k : Fin m, ω (-((n + 1 : ℤ) * m) + k.val) = false} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
    exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
  have hAc_lim : Filter.Tendsto (fun N ↦ μℤ (A N)ᶜ) Filter.atTop (nhds 0) := by
    have h1 : μℤ (⋃ N : ℕ, A N) = 1 := by
      rw [hA_union, ← prob_compl_eq_zero_iff (hA_union ▸ MeasurableSet.iUnion hA_meas)]
      exact ae_iff.mp (ae_exists_emptyBlock_bernoulliHom m p (fugacityToProb_lt_one z hz))
    have ht := tendsto_measure_iUnion_atTop (μ := μℤ) (s := A)
      (fun _ _ hab _ ⟨n, hn, h⟩ ↦ ⟨n, lt_of_lt_of_le hn hab, h⟩)
    rw [h1] at ht
    simpa [measure_compl (hA_meas _) (measure_ne_top _ _), measure_univ] using
      ENNReal.Tendsto.sub tendsto_const_nhds ht (Or.inl ENNReal.one_ne_top)
  have hX_const : ∀ N : ℕ,
      (μℤ.prod ν) {q | windowCarrierLoads l t (N * m) q.2 q.1 = y} = ν {y} := fun N ↦ by
    have hfst := measurePreserving_fst.fun_comp_hasLaw
      (hasLaw_windowCarrierLoads_and_windowLeftOutput l t (N * m) z hz)
    simpa using hfst.measure_eq (measurableSet_singleton y) (p := fun cs ↦ cs = y)
  have hagree : ∀ N : ℕ,
      {q : (ℤ → Bool) × (Fin t → Fin (l + 1)) | q.1 ∈ A N ∧ Xinf q.1 = y} =
      {q | q.1 ∈ A N ∧ windowCarrierLoads l t (N * m) q.2 q.1 = y} := fun N ↦ by
    ext ⟨ω, cs⟩; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    rintro ⟨n, hn, hk⟩
    have haL : -((N * m : ℕ) : ℤ) ≤ -((n + 1 : ℤ) * m) := by
      have hnm : (n + 1) * m ≤ N * m := Nat.mul_le_mul_right m hn
      exact neg_le_neg (by exact_mod_cast hnm)
    have haR : -((n + 1 : ℤ) * m) + (l * t : ℕ) ≤ 0 := by
      have hlt' : l * t ≤ (n + 1) * m := by
        dsimp only [m]; calc l * t ≤ l * t + 1 := Nat.le_succ _
          _ = 1 * (l * t + 1) := (Nat.one_mul _).symm
          _ ≤ (n + 1) * (l * t + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos n)
      have hltZ : ((l * t : ℕ) : ℤ) ≤ (n + 1 : ℤ) * m := by exact_mod_cast hlt'
      omega
    have hinf := infLineCurrent_eq_windowCarrierLoads_of_emptyBlock l t (N * m) cs ω
      (-((n + 1 : ℤ) * m)) haL haR fun k ↦ hk ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_succ _)⟩
    change Xinf ω = y ↔ _; rw [show Xinf ω = fun s ↦ infLineCurrent l s.val ω from rfl, hinf]
  have hμS1 : μℤ (Xinf ⁻¹' {y}) = (μℤ.prod ν) {q | Xinf q.1 = y} := by
    have : {q : (ℤ → Bool) × (Fin t → Fin (l + 1)) | Xinf q.1 = y} =
        (Xinf ⁻¹' {y}) ×ˢ Set.univ := by ext; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  have hP_le : ∀ N, μℤ (Xinf ⁻¹' {y}) ≤ ν {y} + μℤ (A N)ᶜ ∧
      ν {y} ≤ μℤ (Xinf ⁻¹' {y}) + μℤ (A N)ᶜ := fun N ↦ by
    have hAc : (μℤ.prod ν) {q | q.1 ∉ A N} = μℤ (A N)ᶜ := by
      have : {q : (ℤ → Bool) × (Fin t → Fin (l + 1)) | q.1 ∉ A N} = (A N)ᶜ ×ˢ Set.univ := by
        ext; simp
      rw [this, Measure.prod_prod, measure_univ, mul_one]
    have h1 : (μℤ.prod ν) {q | Xinf q.1 = y} ≤ (μℤ.prod ν)
        {q | q.1 ∈ A N ∧ Xinf q.1 = y} + (μℤ.prod ν) {q | q.1 ∉ A N} :=
      (measure_mono fun q h ↦ by
        by_cases hA : q.1 ∈ A N
        · left; exact ⟨hA, h⟩
        · right; exact hA).trans (measure_union_le _ _)
    have h2 : (μℤ.prod ν) {q | windowCarrierLoads l t (N * m) q.2 q.1 = y} ≤ (μℤ.prod ν)
        {q | q.1 ∈ A N ∧ windowCarrierLoads l t (N * m) q.2 q.1 = y} +
        (μℤ.prod ν) {q | q.1 ∉ A N} :=
      (measure_mono fun q h ↦ by
        by_cases hA : q.1 ∈ A N
        · left; exact ⟨hA, h⟩
        · right; exact hA).trans (measure_union_le _ _)
    rw [hagree N] at h1; rw [← hagree N] at h2
    refine ⟨?_, ?_⟩
    · rw [hμS1]; exact h1.trans ((add_le_add (measure_mono fun q (hq : q ∈
        {q : (ℤ → Bool) × (Fin t → Fin (l + 1)) |
          q.1 ∈ A N ∧ windowCarrierLoads l t (N * m) q.2 q.1 = y}) ↦ hq.2) hAc.le).trans
        (by rw [hX_const N]))
    · rw [← hX_const N]; exact h2.trans ((add_le_add (measure_mono fun q (hq : q ∈
        {q : (ℤ → Bool) × (Fin t → Fin (l + 1)) | q.1 ∈ A N ∧ Xinf q.1 = y}) ↦ hq.2)
        hAc.le).trans (by rw [← hμS1]))
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using tendsto_const_nhds.add hAc_lim)
      fun N ↦ (hP_le N).1)
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using tendsto_const_nhds.add hAc_lim)
      fun N ↦ (hP_le N).2)

/-- **Burke's theorem (infinite-line i.i.d. process)**: under `bernoulliHomMeasure ℤ p`, the
canonical bond-0 currents `infLineCurrent l s` are `iIndepFun` with law `carrierGeomMeasure l z`.
-/
theorem iIndepFun_hasLaw_infLineCurrent (l : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    iIndepFun (fun s (ω : ℤ → Bool) ↦ infLineCurrent l s ω)
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) ∧
    ∀ s : ℕ, HasLaw (infLineCurrent l s) (carrierGeomMeasure l z hz)
      (bernoulliHomMeasure ℤ (fugacityToProb z hz)) := by
  let μℤ := bernoulliHomMeasure ℤ (fugacityToProb z hz)
  have heq_pi : μℤ.map (fun ω s ↦ infLineCurrent l s ω) =
      Measure.infinitePi (fun _ : ℕ ↦ carrierGeomMeasure l z hz) := by
    refine Measure.eq_infinitePi _ fun K S hS ↦ ?_
    set t := K.sup id + 1
    have hlt : ∀ s ∈ K, s < t := fun s hs ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hs)
    let J : Finset (Fin t) := Finset.univ.filter fun s : Fin t ↦ s.val ∈ K
    have hpre : (fun ω (s : ℕ) ↦ infLineCurrent l s ω) ⁻¹' (Set.pi K S) =
        (fun ω (s : Fin t) ↦ infLineCurrent l s.val ω) ⁻¹' (Set.pi J fun s ↦ S s.val) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, J]
      exact ⟨fun h s hs ↦ h s.val hs, fun h s hs ↦ h ⟨s, hlt s hs⟩ hs⟩
    rw [Measure.map_apply (Measurable.of_eval fun s ↦ measurable_infLineCurrent l s)
        (.pi K.countable_toSet fun _ _ ↦ hS _), hpre,
      ← Measure.map_apply (Measurable.of_eval fun s : Fin t ↦ measurable_infLineCurrent l s.val)
        (.pi J.countable_toSet fun _ _ ↦ hS _), (hasLaw_infLineCurrent_pi l t z hz).map_eq,
      carrierGeomMeasurePow_def, ← Measure.infinitePi_eq_pi,
      Measure.infinitePi_pi (μ := fun _ : Fin t ↦ carrierGeomMeasure l z hz)
        (s := J) (t := fun s ↦ S s.val) (fun _ _ ↦ hS _)]
    refine Finset.prod_bij (fun (s : Fin t) _ ↦ s.val)
      (fun s hs ↦ (Finset.mem_filter.mp hs).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun s hs ↦ ⟨⟨s, hlt s hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hind : iIndepFun (fun s (ω : ℤ → Bool) ↦ infLineCurrent l s ω) μℤ :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map (fun s ↦ measurable_infLineCurrent l s)).mpr (by
      rw [heq_pi]; congr 1; funext s
      have hev := (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ carrierGeomMeasure l z hz) s).map_eq
      rw [← heq_pi, Measure.map_map (measurable_pi_apply s)
        (Measurable.of_eval fun k ↦ measurable_infLineCurrent l k)] at hev
      exact hev.symm)
  refine ⟨hind, fun s ↦ ⟨(measurable_infLineCurrent l s).aemeasurable, ?_⟩⟩
  have hev : MeasurePreserving (Function.eval ⟨s, Nat.lt_succ_self s⟩)
      (carrierGeomMeasurePow l (s + 1) z hz) (carrierGeomMeasure l z hz) := by
    rw [carrierGeomMeasurePow_def]; exact measurePreserving_eval _ _
  simpa using (hev.fun_comp_hasLaw (hasLaw_infLineCurrent_pi l (s + 1) z hz)).map_eq


end BoxBallSystem

end Papers.arxiv_2201_13126
