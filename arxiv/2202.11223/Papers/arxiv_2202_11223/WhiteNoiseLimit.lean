module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11223.ClusterContraction

import PaperLib.Data.Nat.DoubleFactorial
import PaperLib.Order.Partition.Pairing
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Unified Wick Pairing Contraction Theorem on the Ordered Time Simplex

This module formalizes the multi-pair Wick delta contraction mechanism, fourth-order Wick cluster
expansion, and Gaussian Picard–Dyson series Bochner interchange from Section 5 of
`arXiv:2202.11223v1` (`MomentClosure.tex`, lines 348–404) in Lean
with standard Lean axioms:

1. **Adjacent pairings and simplicial coordinate collapse**: `isAdjacentPairing`, `pairMin`,
   `pairMax`, `pairingLowerSet`, `adjacentCollapseProj`, and `adjacentCollapseMap`.
2. **Unified Wick Pairing Contraction Theorem on $\Omega_n(t)$**
   (`tendsto_pairing_setIntegral_ite` and `tendsto_wickPairingWeight_setIntegral`): non-adjacent
   pairings vanish as $\varepsilon \to 0^+$, while adjacent pairings contract with prefactor
   $(g^2 / 2)^k$.
3. **Fourth-order Wick cluster expansion** (`expectation_dysonTermLeft_fourth`).
4. **Gaussian Picard–Dyson propagator Bochner integrability and series interchange**
   (`integrable_dysonSeriesLeft_multiplicativeNoiseOp` and
   `integral_dysonSeriesLeft_multiplicativeNoiseOp_eq_tsum`).

## Source correspondence

- `MomentClosure.tex`, Section 5 (lines 348–404), Equations (24)–(30): `isAdjacentPairing`,
  `adjacentCollapseMap`, `tendsto_pairing_setIntegral_ite`,
  `tendsto_wickPairingWeight_setIntegral`, `expectation_dysonTermLeft_fourth`,
  `integrable_dysonSeriesLeft_multiplicativeNoiseOp`,
  `integral_dysonSeriesLeft_multiplicativeNoiseOp_eq_tsum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Interval Nat NNReal Topology

namespace Papers.arxiv_2202_11223

/-! ### 1. Adjacent Pairings and Simplicial Coordinate Collapse -/

section PairingContraction

/-- A pairing partition `P'` on `S : Finset (Fin n)` is **adjacent** if every 2-element block
of `P'` consists of consecutive indices `{j, j + 1}` (i.e., whenever `u < v` in `B`,
`v.1 = u.1 + 1`). -/
@[expose] def isAdjacentPairing {n : ℕ} {S : Finset (Fin n)} (P' : Finpartition S) : Prop :=
  P'.IsPairing ∧ ∀ B ∈ P'.parts, ∀ u ∈ B, ∀ v ∈ B, u < v → v.1 = u.1 + 1

theorem isAdjacentPairing_def {n : ℕ} {S : Finset (Fin n)} (P' : Finpartition S) :
    isAdjacentPairing P' =
      (P'.IsPairing ∧ ∀ B ∈ P'.parts, ∀ u ∈ B, ∀ v ∈ B, u < v → v.1 = u.1 + 1) := rfl

@[simp, grind =]
theorem isAdjacentPairing_iff {n : ℕ} {S : Finset (Fin n)} {P' : Finpartition S} :
    isAdjacentPairing P' ↔
      P'.IsPairing ∧ ∀ B ∈ P'.parts, ∀ u ∈ B, ∀ v ∈ B, u < v → v.1 = u.1 + 1 := Iff.rfl

/-- Decidability of the finite pairing predicate `isAdjacentPairing P'`. -/
scoped instance instDecidableIsAdjacentPairing {n : ℕ} {S : Finset (Fin n)}
    (P' : Finpartition S) : Decidable (isAdjacentPairing P') :=
  inferInstanceAs (Decidable (_ ∧ _))

private lemma exists_nonadjacent_pair_of_not_isAdjacentPairing {n : ℕ} {S : Finset (Fin n)}
    {P' : Finpartition S} (hP : P'.IsPairing) (hnadj : ¬ isAdjacentPairing P') :
    ∃ B ∈ P'.parts, ∃ u ∈ B, ∃ v ∈ B, u.1 + 1 < v.1 := by
  by_contra h
  push Not at h
  apply hnadj ⟨hP, fun B hB u hu v hv huv ↦ ?_⟩
  have hle := h B hB u hu v hv
  have hlt : u.1 < v.1 := huv
  omega

/-- Lower endpoint of a 2-element block `B : Finset (Fin n)`. -/
@[expose] def pairMin {n : ℕ} (B : Finset (Fin n)) (hB : B.card = 2) : Fin n :=
  B.min' (Finset.card_pos.mp (by omega))

/-- Upper endpoint of a 2-element block `B : Finset (Fin n)`. -/
@[expose] def pairMax {n : ℕ} (B : Finset (Fin n)) (hB : B.card = 2) : Fin n :=
  B.max' (Finset.card_pos.mp (by omega))

theorem pairMin_mem {n : ℕ} {B : Finset (Fin n)} (hB : B.card = 2) :
    pairMin B hB ∈ B := Finset.min'_mem _ _

theorem pairMax_mem {n : ℕ} {B : Finset (Fin n)} (hB : B.card = 2) :
    pairMax B hB ∈ B := Finset.max'_mem _ _

theorem pairMin_lt_pairMax {n : ℕ} {B : Finset (Fin n)} (hB : B.card = 2) :
    pairMin B hB < pairMax B hB := by
  by_contra hge
  have hle : pairMax B hB ≤ pairMin B hB := not_lt.mp hge
  have heq : pairMin B hB = pairMax B hB :=
    le_antisymm (Finset.min'_le _ _ (pairMax_mem hB)) hle
  have hsub : B.card ≤ 1 := by
    rw [← Finset.card_singleton (pairMin B hB)]
    refine Finset.card_le_card fun x hx ↦ Finset.mem_singleton.mpr ?_
    exact le_antisymm ((Finset.le_max' B x hx).trans heq.symm.le) (Finset.min'_le B x hx)
  omega

theorem pair_eq_pairMin_pairMax {n : ℕ} {B : Finset (Fin n)} (hB : B.card = 2) :
    B = {pairMin B hB, pairMax B hB} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact pairMin_mem hB
    · rw [Finset.mem_singleton.mp hx]; exact pairMax_mem hB
  · rw [Finset.card_pair (pairMin_lt_pairMax hB).ne, hB]

/-- Lower-endpoint index set `U` of a pairing `P'` on `S ⊆ Fin n`. -/
@[expose] def pairingLowerSet {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) : Finset (Fin n) :=
  P'.parts.attach.image fun B ↦ pairMin B.1 (Finpartition.isPairing_iff.mp hP _ B.2)

theorem pairingLowerSet_def {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) :
    pairingLowerSet S P' hP =
      P'.parts.attach.image fun B ↦ pairMin B.1 (Finpartition.isPairing_iff.mp hP _ B.2) := rfl

theorem pairingLower_injective {n : ℕ} {S : Finset (Fin n)} {P' : Finpartition S}
    (hP : P'.IsPairing) :
    Function.Injective
      (fun B : P'.parts ↦ pairMin B.1 (Finpartition.isPairing_iff.mp hP _ B.2)) := by
  intro B₁ B₂ heq
  dsimp only at heq
  by_contra hne
  have hdisj : Disjoint B₁.1 B₂.1 := P'.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hm : pairMin B₁.1 (Finpartition.isPairing_iff.mp hP _ B₁.2) ∈ B₂.1 :=
    heq ▸ pairMin_mem (Finpartition.isPairing_iff.mp hP _ B₂.2)
  exact Finset.disjoint_left.mp hdisj (pairMin_mem (Finpartition.isPairing_iff.mp hP _ B₁.2)) hm

/-- Canonical bijection between blocks of `P'` and
`{u : Fin n // u ∈ pairingLowerSet S P' hP}`. -/
@[expose] def pairingLowerEquiv {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) : P'.parts ≃ {u : Fin n // u ∈ pairingLowerSet S P' hP} :=
  Equiv.ofBijective
    (fun B ↦ ⟨pairMin B.1 (Finpartition.isPairing_iff.mp hP _ B.2),
      Finset.mem_image_of_mem _ (Finset.mem_attach _ B)⟩)
    ⟨fun _ _ h ↦ pairingLower_injective hP (Subtype.mk.inj h), fun ⟨_, hu⟩ ↦ by
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hu; exact ⟨B, rfl⟩⟩

theorem card_pairingLowerSet {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) :
    (pairingLowerSet S P' hP).card = P'.parts.card := by
  have h := Fintype.card_congr (pairingLowerEquiv S P' hP)
  have h1 : Fintype.card {u : Fin n // u ∈ pairingLowerSet S P' hP} =
      (pairingLowerSet S P' hP).card := by
    convert Fintype.card_coe (pairingLowerSet S P' hP)
  rw [← h1, ← h, Fintype.card_coe]

theorem pairMax_notMem_pairingLowerSet {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) (B : P'.parts) :
    pairMax B.1 (Finpartition.isPairing_iff.mp hP _ B.2) ∉ pairingLowerSet S P' hP := by
  intro hu
  obtain ⟨B', _, hB'⟩ := Finset.mem_image.mp hu
  by_cases hBB' : B = B'
  · subst hBB'; exact (pairMin_lt_pairMax (Finpartition.isPairing_iff.mp hP _ B.2)).ne hB'
  · have hdisj : Disjoint B.1 B'.1 := P'.disjoint B.2 B'.2 (Subtype.coe_ne_coe.mpr hBB')
    have hm : pairMin B'.1 (Finpartition.isPairing_iff.mp hP _ B'.2) ∈ B.1 :=
      hB' ▸ pairMax_mem (Finpartition.isPairing_iff.mp hP _ B.2)
    exact Finset.disjoint_left.mp hdisj hm (pairMin_mem (Finpartition.isPairing_iff.mp hP _ B'.2))

/-- Coordinate projection `Fin n → {j : Fin n // j ∉ pairingLowerSet S P' hP}` sending each
lower block endpoint `pairMin B` to its paired upper endpoint `pairMax B` and fixing all other
indices. -/
@[expose] def adjacentCollapseProj {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) (i : Fin n) : {j : Fin n // j ∉ pairingLowerSet S P' hP} :=
  if hi : i ∈ pairingLowerSet S P' hP then
    let B := (pairingLowerEquiv S P' hP).symm ⟨i, hi⟩
    ⟨pairMax B.1 (Finpartition.isPairing_iff.mp hP _ B.2), pairMax_notMem_pairingLowerSet S P' hP B⟩
  else ⟨i, hi⟩

theorem adjacentCollapseProj_pairMin {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) (B : P'.parts) :
    adjacentCollapseProj S P' hP (pairMin B.1 (Finpartition.isPairing_iff.mp hP _ B.2)) =
      ⟨pairMax B.1 (Finpartition.isPairing_iff.mp hP _ B.2),
        pairMax_notMem_pairingLowerSet S P' hP B⟩ := by
  have hm : pairMin B.1 (Finpartition.isPairing_iff.mp hP _ B.2) ∈ pairingLowerSet S P' hP :=
    Finset.mem_image_of_mem _ (Finset.mem_attach _ B)
  apply Subtype.ext
  have hsub : (pairingLowerEquiv S P' hP).symm
      ⟨pairMin B.1 (Finpartition.isPairing_iff.mp hP _ B.2), hm⟩ = B :=
    (pairingLowerEquiv S P' hP).symm_apply_apply B
  simp [adjacentCollapseProj, hm, hsub]

theorem adjacentCollapseProj_of_notMem {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) {i : Fin n} (hi : i ∉ pairingLowerSet S P' hP) :
    adjacentCollapseProj S P' hP i = ⟨i, hi⟩ := by
  simp [adjacentCollapseProj, hi]

/-- Collapsed coordinate map embedding `y : {j : Fin n // j ∉ U} → ℝ` into `Fin n → ℝ` by
duplicating the upper endpoint `pairMax B` onto its paired lower endpoint `pairMin B ∈ U`. -/
@[expose] def adjacentCollapseMap {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) (y : {j : Fin n // j ∉ pairingLowerSet S P' hP} → ℝ) (i : Fin n) : ℝ :=
  y (adjacentCollapseProj S P' hP i)

theorem adjacentCollapseMap_def {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) (y : {j : Fin n // j ∉ pairingLowerSet S P' hP} → ℝ) :
    adjacentCollapseMap S P' hP y = fun i ↦ y (adjacentCollapseProj S P' hP i) := rfl

@[simp, grind =]
theorem adjacentCollapseMap_apply {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) (y : {j : Fin n // j ∉ pairingLowerSet S P' hP} → ℝ) (i : Fin n) :
    adjacentCollapseMap S P' hP y i = y (adjacentCollapseProj S P' hP i) := rfl

theorem continuous_adjacentCollapseMap {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) :
    Continuous (adjacentCollapseMap S P' hP) :=
  continuous_pi fun i ↦ continuous_apply (adjacentCollapseProj S P' hP i)

private lemma rescaledKernel_sub_comm {ρ : ℝ → ℝ} (hρ : IsSymmetricCorrelationKernel ρ)
    (ε u v : ℝ) :
    rescaledKernel ρ ε (u - v) = rescaledKernel ρ ε (v - u) := by
  have hev := hρ.rescaled_even ε (v - u)
  simpa [neg_sub] using hev

private lemma volume_pi_coord_eq_zero {ι : Type*} [Fintype ι] (j : ι) (c : ℝ) :
    volume {x : ι → ℝ | x j = c} = 0 := by
  let S_aff : AffineSubspace ℝ (ι → ℝ) :=
    { carrier := {x : ι → ℝ | x j = c}
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        change p₁ j = c at hp₁
        change p₂ j = c at hp₂
        change p₃ j = c at hp₃
        change r * (p₁ j - p₂ j) + p₃ j = c
        rw [hp₁, hp₂, hp₃]; ring }
  have hne_top : S_aff ≠ ⊤ := by
    intro htop
    have hmem : (fun _ : ι ↦ c + 1) ∈ S_aff := by rw [htop]; trivial
    change c + 1 = c at hmem; linarith
  exact MeasureTheory.Measure.addHaar_affineSubspace volume S_aff hne_top

private lemma volume_pi_coord_eq_coord_zero {ι : Type*} [Fintype ι] {j₁ j₂ : ι} (hj : j₁ ≠ j₂) :
    volume {x : ι → ℝ | x j₁ = x j₂} = 0 := by
  classical
  let S_sub : Submodule ℝ (ι → ℝ) :=
    { carrier := {x : ι → ℝ | x j₁ = x j₂}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; rw [ha, hb]
      smul_mem' := fun c _ hx ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx] }
  have hne_top : S_sub ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single j₁ (1 : ℝ) : ι → ℝ) ∈ S_sub := by rw [htop]; trivial
    change (Pi.single j₁ (1 : ℝ) : ι → ℝ) j₁ = (Pi.single j₁ (1 : ℝ) : ι → ℝ) j₂ at hmem
    simp [hj.symm] at hmem
  exact MeasureTheory.Measure.addHaar_submodule volume S_sub hne_top

private def pairingShearScaleHomeo {ι₁ ι₂ : Type*} (π : ι₁ → ι₂) {ε : ℝ} (hε : 0 < ε) :
    ((ι₁ → ℝ) × (ι₂ → ℝ)) ≃ₜ ((ι₁ → ℝ) × (ι₂ → ℝ)) where
  toFun p := (fun u ↦ p.2 (π u) - ε * p.1 u, p.2)
  invFun p := (fun u ↦ ε⁻¹ * (p.2 (π u) - p.1 u), p.2)
  left_inv p := by
    ext u
    · dsimp only
      rw [show p.2 (π u) - (p.2 (π u) - ε * p.1 u) = ε * p.1 u by ring,
        inv_mul_cancel_left₀ hε.ne']
    · rfl
  right_inv p := by
    ext u
    · dsimp only; rw [mul_inv_cancel_left₀ hε.ne']; ring
    · rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ continuous_snd
    exact continuous_pi fun u ↦ ((continuous_apply (π u)).comp continuous_snd).sub
      (continuous_const.mul ((continuous_apply u).comp continuous_fst))
  continuous_invFun := by
    refine Continuous.prodMk ?_ continuous_snd
    exact continuous_pi fun u ↦ continuous_const.mul
      (((continuous_apply (π u)).comp continuous_snd).sub
        ((continuous_apply u).comp continuous_fst))

private lemma map_pairingShearScaleHomeo {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (π : ι₁ → ι₂) {ε : ℝ} (hε : 0 < ε) :
    Measure.map (pairingShearScaleHomeo π hε)
      ((volume : Measure (ι₁ → ℝ)).prod (volume : Measure (ι₂ → ℝ))) =
      ENNReal.ofReal ((ε ^ Fintype.card ι₁)⁻¹) •
        ((volume : Measure (ι₁ → ℝ)).prod (volume : Measure (ι₂ → ℝ))) := by
  let sh : ((ι₁ → ℝ) × (ι₂ → ℝ)) ≃ₜ ((ι₁ → ℝ) × (ι₂ → ℝ)) :=
    { toFun p := (fun u ↦ p.2 (π u) - p.1 u, p.2)
      invFun p := (fun u ↦ p.2 (π u) - p.1 u, p.2)
      left_inv p := by ext u <;> simp
      right_inv p := by ext u <;> simp
      continuous_toFun := Continuous.prodMk
        (continuous_pi fun u ↦ ((continuous_apply (π u)).comp continuous_snd).sub
          ((continuous_apply u).comp continuous_fst)) continuous_snd
      continuous_invFun := Continuous.prodMk
        (continuous_pi fun u ↦ ((continuous_apply (π u)).comp continuous_snd).sub
          ((continuous_apply u).comp continuous_fst)) continuous_snd }
  have hmp_sh : MeasurePreserving sh
      ((volume : Measure (ι₁ → ℝ)).prod (volume : Measure (ι₂ → ℝ)))
      ((volume : Measure (ι₁ → ℝ)).prod (volume : Measure (ι₂ → ℝ))) := by
    refine ⟨sh.measurable, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
    rw [Measure.map_apply sh.measurable (MeasurableSet.prod hA hB),
      Measure.prod_apply_symm (sh.measurable (MeasurableSet.prod hA hB))]
    have hslice (y : ι₂ → ℝ) :
        volume ((fun z ↦ sh (z, y)) ⁻¹' (A ×ˢ B)) = B.indicator (fun _ ↦ volume A) y := by
      by_cases hy : y ∈ B
      · have hset : (fun z ↦ sh (z, y)) ⁻¹' (A ×ˢ B) =
            (fun z : ι₁ → ℝ ↦ (fun u ↦ y (π u)) + (-z)) ⁻¹' A := by
          ext z
          have hfst : (sh (z, y)).1 = (fun u ↦ y (π u)) + (-z) := by
            ext u; simp [sh, sub_eq_add_neg]
          have hsnd : (sh (z, y)).2 = y := rfl
          simp [Set.mem_preimage, Set.mem_prod, hfst, hsnd, hy]
        have hmp_aff : MeasurePreserving
            (fun z : ι₁ → ℝ ↦ (fun u ↦ y (π u)) + (-z)) volume volume :=
          (measurePreserving_add_left volume (fun u ↦ y (π u))).comp
            (Measure.measurePreserving_neg volume)
        rw [hset, Set.indicator_of_mem hy, hmp_aff.measure_preimage hA.nullMeasurableSet]
      · have hset : (fun z ↦ sh (z, y)) ⁻¹' (A ×ˢ B) = ∅ := by ext z; simp [sh, hy]
        simp [hset, hy]
    change (∫⁻ y, volume ((fun z ↦ sh (z, y)) ⁻¹' (A ×ˢ B)) ∂volume) = _
    simp_rw [hslice, lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
  have hcomp : (pairingShearScaleHomeo π hε : ((ι₁ → ℝ) × (ι₂ → ℝ)) → _) =
      sh ∘ Prod.map (ε • ·) id := by
    ext ⟨w, y⟩ u <;> simp [pairingShearScaleHomeo, sh]
  have hsmul : Measure.map (ε • ·) (volume : Measure (ι₁ → ℝ)) =
      ENNReal.ofReal ((ε ^ Fintype.card ι₁)⁻¹) • volume := by
    rw [Measure.map_addHaar_smul (μ := volume) hε.ne', Module.finrank_pi ℝ,
      abs_inv, abs_of_nonneg (pow_nonneg hε.le _)]
  rw [hcomp, ← Measure.map_map sh.measurable ((by fun_prop : Measurable (ε • ·)).prodMap
      measurable_id),
    ← Measure.map_prod_map volume volume (by fun_prop) measurable_id,
    hsmul, Measure.map_id, Measure.prod_smul_left,
    Measure.map_smul _ sh.measurable.aemeasurable, hmp_sh.map_eq]

private def pairingShearedPoint {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) (ε : ℝ) (w : {u : Fin n // u ∈ pairingLowerSet S P' hP} → ℝ)
    (y : {j : Fin n // j ∉ pairingLowerSet S P' hP} → ℝ) (i : Fin n) : ℝ :=
  if hi : i ∈ pairingLowerSet S P' hP then
    y (adjacentCollapseProj S P' hP i) - ε * w ⟨i, hi⟩
  else y ⟨i, hi⟩

private lemma pairingShearedPoint_of_mem {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) (ε : ℝ) (w : {u : Fin n // u ∈ pairingLowerSet S P' hP} → ℝ)
    (y : {j : Fin n // j ∉ pairingLowerSet S P' hP} → ℝ) {i : Fin n}
    (hi : i ∈ pairingLowerSet S P' hP) :
    pairingShearedPoint S P' hP ε w y i =
      y (adjacentCollapseProj S P' hP i) - ε * w ⟨i, hi⟩ := by
  dsimp only [pairingShearedPoint]; split_ifs; rfl

private lemma pairingShearedPoint_of_notMem {n : ℕ} (S : Finset (Fin n)) (P' : Finpartition S)
    (hP : P'.IsPairing) (ε : ℝ) (w : {u : Fin n // u ∈ pairingLowerSet S P' hP} → ℝ)
    (y : {j : Fin n // j ∉ pairingLowerSet S P' hP} → ℝ) {i : Fin n}
    (hi : i ∉ pairingLowerSet S P' hP) :
    pairingShearedPoint S P' hP ε w y i = y ⟨i, hi⟩ := by
  dsimp only [pairingShearedPoint]; split_ifs; rfl

private lemma pairing_shear_integrable_and_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsSymmetricCorrelationKernel ρ)
    (n : ℕ) (S : Finset (Fin n)) (P' : Finpartition S) (hP : P'.IsPairing) (t g : ℝ)
    {ε : ℝ} (hε : 0 < ε) {F : (Fin n → ℝ) → E} (hF : Continuous F) :
    IntegrableOn (fun s : Fin n → ℝ ↦
        (∏ B ∈ P'.parts,
          pairBlockWeight (fun (u v : Fin n) ↦ g ^ 2 * rescaledKernel ρ ε (s u - s v)) B) • F s)
      (orderedTimeSimplex n t) volume ∧
    (∫ s in orderedTimeSimplex n t,
        (∏ B ∈ P'.parts,
          pairBlockWeight (fun (u v : Fin n) ↦ g ^ 2 * rescaledKernel ρ ε (s u - s v)) B) • F s) =
      (g ^ 2) ^ P'.parts.card •
        ∫ p : ({u : Fin n // u ∈ pairingLowerSet S P' hP} → ℝ) ×
            ({j : Fin n // j ∉ pairingLowerSet S P' hP} → ℝ),
          (orderedTimeSimplex n t).indicator
            (fun s ↦ (∏ u : {u : Fin n // u ∈ pairingLowerSet S P' hP}, ρ (p.1 u)) • F s)
            (pairingShearedPoint S P' hP ε p.1 p.2) ∂(volume.prod volume) := by
  classical
  let lowerOf (B : P'.parts) : Fin n := pairMin B.1 (Finpartition.isPairing_iff.mp hP _ B.2)
  let upperOf (B : P'.parts) : Fin n := pairMax B.1 (Finpartition.isPairing_iff.mp hP _ B.2)
  let U : Finset (Fin n) := pairingLowerSet S P' hP
  let eU : P'.parts ≃ {u : Fin n // u ∈ U} := pairingLowerEquiv S P' hP
  let π : Fin n → {j : Fin n // j ∉ U} := adjacentCollapseProj S P' hP
  let sOf := pairingShearedPoint S P' hP ε
  have hsOf_mem {w : {u : Fin n // u ∈ U} → ℝ} {y : {j : Fin n // j ∉ U} → ℝ} {i : Fin n}
      (hi : i ∈ U) : sOf w y i = y (π i) - ε * w ⟨i, hi⟩ :=
    pairingShearedPoint_of_mem S P' hP ε w y hi
  have hsOf_nmem {w : {u : Fin n // u ∈ U} → ℝ} {y : {j : Fin n // j ∉ U} → ℝ} {i : Fin n}
      (hi : i ∉ U) : sOf w y i = y ⟨i, hi⟩ :=
    pairingShearedPoint_of_notMem S P' hP ε w y hi
  have hprod_eq (s : Fin n → ℝ) :
      (∏ B ∈ P'.parts,
        pairBlockWeight (fun (u v : Fin n) ↦ g ^ 2 * rescaledKernel ρ ε (s u - s v)) B) =
        (g ^ 2) ^ P'.parts.card *
          ∏ B : P'.parts, rescaledKernel ρ ε (s (upperOf B) - s (lowerOf B)) := by
    rw [← Finset.prod_coe_sort P'.parts]
    have hterm (B : P'.parts) :
        pairBlockWeight (fun (u v : Fin n) ↦ g ^ 2 * rescaledKernel ρ ε (s u - s v)) B.1 =
          g ^ 2 * rescaledKernel ρ ε (s (upperOf B) - s (lowerOf B)) := by
      have hBeq := pair_eq_pairMin_pairMax (Finpartition.isPairing_iff.mp hP _ B.2)
      have hne := (pairMin_lt_pairMax (Finpartition.isPairing_iff.mp hP _ B.2)).ne
      change pairBlockWeight (fun u v ↦ g ^ 2 * rescaledKernel ρ ε (s u - s v)) B.1 = _
      conv_lhs => rw [hBeq]
      rw [pairBlockWeight_pair hne (by rw [rescaledKernel_sub_comm hρ]),
        rescaledKernel_sub_comm hρ]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe]
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (fun i ↦ i ∈ U)
  have hmp_split : MeasurePreserving e_split volume
      ((volume : Measure ({u : Fin n // u ∈ U} → ℝ)).prod
        (volume : Measure ({j : Fin n // j ∉ U} → ℝ))) := by
    have h := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (fun i ↦ i ∈ U)
    rw [Measure.volume_eq_prod] at h
    rwa [show Subtype.fintype (fun i : Fin n ↦ i ∈ U) = Finset.Subtype.fintype U from
      Subsingleton.elim _ _] at h
  let Φ := pairingShearScaleHomeo (fun u : {u : Fin n // u ∈ U} ↦ π u.1) hε
  have hsOf_eq_split (w : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ) :
      e_split.symm (Φ (w, y)) = sOf w y := by
    ext i
    by_cases hi : i ∈ U
    · rw [hsOf_mem hi]; simp [e_split, Φ, pairingShearScaleHomeo, hi]
    · rw [hsOf_nmem hi]; simp [e_split, Φ, pairingShearScaleHomeo, hi]
  let G (w : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ) : E :=
    (orderedTimeSimplex n t).indicator
      (fun s ↦ (∏ u : {u : Fin n // u ∈ U}, ρ (w u)) • F s) (sOf w y)
  let H (x : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ) : E :=
    if e_split.symm (x, y) ∈ orderedTimeSimplex n t then
      (∏ u : {u : Fin n // u ∈ U}, rescaledKernel ρ ε (y (π u.1) - x u)) • F (e_split.symm (x, y))
    else 0
  have hH_rel (w : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ) :
      ε ^ Fintype.card {u : Fin n // u ∈ U} • H (Φ (w, y)).1 (Φ (w, y)).2 = G w y := by
    change ε ^ Fintype.card {u : Fin n // u ∈ U} •
      (if e_split.symm (Φ (w, y)) ∈ orderedTimeSimplex n t then
        (∏ u : {u : Fin n // u ∈ U}, rescaledKernel ρ ε (y (π u.1) - (Φ (w, y)).1 u)) •
          F (e_split.symm (Φ (w, y))) else 0) = G w y
    rw [hsOf_eq_split]; dsimp only [G]
    by_cases hs : sOf w y ∈ orderedTimeSimplex n t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, Set.indicator_of_mem hs]
      have hterm (u : {u : Fin n // u ∈ U}) :
          rescaledKernel ρ ε (y (π u.1) - (Φ (w, y)).1 u) = ε⁻¹ * ρ (w u) := by
        change rescaledKernel ρ ε (y (π u.1) - (y (π u.1) - ε * w u)) = _
        rw [show y (π u.1) - (y (π u.1) - ε * w u) = ε * w u by ring,
          rescaledKernel_apply, mul_div_cancel_left₀ _ hε.ne']
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]
      rw [mul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_smul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, Set.indicator_of_notMem hs, smul_zero]
  have hH_prod_eq (x : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ) :
      (∏ B : P'.parts,
        rescaledKernel ρ ε (e_split.symm (x, y) (upperOf B) - e_split.symm (x, y) (lowerOf B))) =
        ∏ u : {u : Fin n // u ∈ U}, rescaledKernel ρ ε (y (π u.1) - x u) := by
    refine Fintype.prod_equiv eU _ _ fun B ↦ ?_
    have hnm : upperOf B ∉ U := pairMax_notMem_pairingLowerSet S P' hP B
    have hm : lowerOf B ∈ U := Finset.mem_image_of_mem _ (Finset.mem_attach _ B)
    have he1 : e_split.symm (x, y) (upperOf B) = y ⟨upperOf B, hnm⟩ := by simp [e_split, hnm]
    have he2 : e_split.symm (x, y) (lowerOf B) = x (eU B) := by simp [e_split, hm]; rfl
    rw [he1, he2, show π (eU B).1 = ⟨upperOf B, hnm⟩ from adjacentCollapseProj_pairMin S P' hP B]
  obtain ⟨M₀, hM₀⟩ := ((isCompact_orderedTimeSimplex n t).image
    (continuous_norm.comp hF)).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0 + 1
  let RBox : Set ({j : Fin n // j ∉ U} → ℝ) := Set.pi Set.univ fun _ ↦ Icc 0 t
  have hsOf_cont : Continuous fun p : ({u : Fin n // u ∈ U} → ℝ) ×
      ({j : Fin n // j ∉ U} → ℝ) ↦ sOf p.1 p.2 := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ U
    · simp_rw [hsOf_mem hi]
      exact ((continuous_apply (π i)).comp continuous_snd).sub
        (continuous_const.mul ((continuous_apply (⟨i, hi⟩ : {u : Fin n // u ∈ U})).comp
          continuous_fst))
    · simp_rw [hsOf_nmem hi]
      exact (continuous_apply (⟨i, hi⟩ : {j : Fin n // j ∉ U})).comp continuous_snd
  have h1 : Integrable (fun w : {u : Fin n // u ∈ U} → ℝ ↦
      ∏ u : {u : Fin n // u ∈ U}, ρ (w u)) volume := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ ρ) fun _ ↦ hρ.integrable
  have h2 : Integrable (RBox.indicator fun _ : {j : Fin n // j ∉ U} → ℝ ↦ M) volume :=
    (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
      (integrableOn_const (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne)
  have hG_aesm : AEStronglyMeasurable (fun p : ({u : Fin n // u ∈ U} → ℝ) ×
      ({j : Fin n // j ∉ U} → ℝ) ↦ G p.1 p.2) (volume.prod volume) :=
    (((h1.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).smul
        (hF.comp hsOf_cont).aestronglyMeasurable).indicator
          (hsOf_cont.measurable (measurableSet_orderedTimeSimplex n t))).congr
            (ae_of_all _ fun p ↦ by simp [G, Set.indicator])
  have hG_int : Integrable (fun p : ({u : Fin n // u ∈ U} → ℝ) × ({j : Fin n // j ∉ U} → ℝ) ↦
      G p.1 p.2) (volume.prod volume) := by
    refine (h1.mul_prod h2).mono' hG_aesm (ae_of_all _ fun ⟨w, y⟩ ↦ ?_)
    by_cases hs : sOf w y ∈ orderedTimeSimplex n t
    · have hy : y ∈ RBox := fun j _ ↦ by
        rw [← hsOf_nmem (w := w) (y := y) j.2]; exact hs.1 j.1
      have hnn : 0 ≤ ∏ u : {u : Fin n // u ∈ U}, ρ (w u) :=
        Finset.prod_nonneg fun u _ ↦ hρ.nonneg (w u)
      have hfM : ‖F (sOf w y)‖ ≤ M := by
        have hb := hM₀ ‖F (sOf w y)‖ ⟨sOf w y, hs, rfl⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hb; linarith [le_max_left M₀ 0]
      dsimp only [G]
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hy, norm_smul, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left hfM hnn
    · dsimp only [G]
      rw [Set.indicator_of_notMem hs, norm_zero]
      exact mul_nonneg (Finset.prod_nonneg fun u _ ↦ hρ.nonneg (w u))
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) y)
  have hH_Φ_int : Integrable ((fun p ↦ H p.1 p.2) ∘ Φ) (volume.prod volume) := by
    refine (Integrable.smul ((ε ^ Fintype.card {u : Fin n // u ∈ U})⁻¹) hG_int).congr
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply, Pi.smul_apply]
    rw [← hH_rel p.1 p.2, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_smul]
  have hc_ne0 : ENNReal.ofReal ((ε ^ Fintype.card {u : Fin n // u ∈ U})⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hε _))).ne'
  have hH_int : Integrable (fun p ↦ H p.1 p.2) (volume.prod volume) :=
    (integrable_smul_measure hc_ne0 ENNReal.ofReal_ne_top).mp
      ((map_pairingShearScaleHomeo (fun u : {u : Fin n // u ∈ U} ↦ π u.1) hε) ▸
        Φ.measurableEmbedding.integrable_map_iff.mpr hH_Φ_int)
  have hbase_int : IntegrableOn (fun s : Fin n → ℝ ↦
      (∏ B : P'.parts, rescaledKernel ρ ε (s (upperOf B) - s (lowerOf B))) • F s)
      (orderedTimeSimplex n t) volume := by
    rw [← integrable_indicator_iff (measurableSet_orderedTimeSimplex n t)]
    refine ((hmp_split.integrable_comp_emb e_split.measurableEmbedding).mpr hH_int).congr
      (ae_of_all _ fun s ↦ ?_)
    dsimp only [Function.comp_apply, H, Set.indicator]
    rw [Prod.mk.eta, e_split.symm_apply_apply]
    split_ifs with hs
    · rw [← hH_prod_eq (e_split s).1 (e_split s).2, Prod.mk.eta, e_split.symm_apply_apply]
    · rfl
  refine ⟨?_, ?_⟩
  · simp_rw [hprod_eq, mul_smul]
    exact (Integrable.smul ((g ^ 2) ^ P'.parts.card) hbase_int).congr (ae_of_all _ fun _ ↦ rfl)
  · simp_rw [hprod_eq, mul_smul]; rw [integral_smul]
    congr 1
    have hstep1 : (∫ s in orderedTimeSimplex n t,
        (∏ B : P'.parts, rescaledKernel ρ ε (s (upperOf B) - s (lowerOf B))) • F s) =
        ∫ p, H p.1 p.2 ∂(volume.prod volume) := by
      rw [← integral_indicator (measurableSet_orderedTimeSimplex n t),
        ← hmp_split.symm.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
      simp only [Set.indicator, H]; split_ifs with hs
      · rw [hH_prod_eq x y]
      · rfl
    rw [hstep1]
    have hmap_int := Φ.measurableEmbedding.integral_map (μ := volume.prod volume)
      (fun p ↦ H p.1 p.2)
    rw [map_pairingShearScaleHomeo _ hε, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.mpr (pow_pos hε _)).le] at hmap_int
    have hmul := congrArg (fun v : E ↦ ε ^ Fintype.card {u : Fin n // u ∈ U} • v) hmap_int
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_smul, ← integral_smul] at hmul
    exact hmul.trans (integral_congr_ae (ae_of_all _ fun ⟨w, y⟩ ↦ hH_rel w y))

/-! ### 2. Unified Wick Pairing Contraction Theorem on $\Omega_n(t)$ -/

/-- Unified **Wick Pairing Contraction Theorem** on `orderedTimeSimplex n t` for any pairing `P'`
of `S ⊆ Fin n`:
- If `P'` is **non-adjacent**, the integral converges to `0` as `ε → 0⁺`.
- If `P'` is **adjacent** (`k = P'.parts.card` pairs `(u, u + 1)`), the integral converges to
  `(g² / 2)^k • ∫_{y ∈ simplex(n - k, t)} F(adjacentCollapseMap y) dy`. -/
theorem tendsto_pairing_setIntegral_ite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsSymmetricCorrelationKernel ρ)
    (n : ℕ) (S : Finset (Fin n)) (P' : Finpartition S) (hP : P'.IsPairing) (t : ℝ) (g : ℝ)
    {F : (Fin n → ℝ) → E} (hF : Continuous F) :
    Tendsto (fun ε ↦ ∫ s in orderedTimeSimplex n t,
        (∏ B ∈ P'.parts,
          pairBlockWeight (fun (u v : Fin n) ↦ g ^ 2 * rescaledKernel ρ ε (s u - s v)) B) •
          F s)
      (𝓝[>] 0)
      (𝓝 (if isAdjacentPairing P' then
        ((g ^ 2 / 2) ^ P'.parts.card) •
          ∫ y in {y : {j : Fin n // j ∉ pairingLowerSet S P' hP} → ℝ |
              (∀ j, y j ∈ Icc 0 t) ∧ Monotone y},
            F (adjacentCollapseMap S P' hP y)
        else 0)) := by
  classical
  let lowerOf (B : P'.parts) : Fin n := pairMin B.1 (Finpartition.isPairing_iff.mp hP _ B.2)
  let upperOf (B : P'.parts) : Fin n := pairMax B.1 (Finpartition.isPairing_iff.mp hP _ B.2)
  have hdisj : ∀ B₁ B₂ : P'.parts, B₁ ≠ B₂ → Disjoint B₁.1 B₂.1 := fun B₁ B₂ hne ↦
    P'.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hne)
  let U : Finset (Fin n) := pairingLowerSet S P' hP
  let eU : P'.parts ≃ {u : Fin n // u ∈ U} := pairingLowerEquiv S P' hP
  have hupper_not_mem (B : P'.parts) : upperOf B ∉ U := pairMax_notMem_pairingLowerSet S P' hP B
  let π : Fin n → {j : Fin n // j ∉ U} := adjacentCollapseProj S P' hP
  have hπ_lower (B : P'.parts) : π (lowerOf B) = ⟨upperOf B, hupper_not_mem B⟩ :=
    adjacentCollapseProj_pairMin S P' hP B
  have hπ_nonlower {i : Fin n} (hi : i ∉ U) : π i = ⟨i, hi⟩ :=
    adjacentCollapseProj_of_notMem S P' hP hi
  let sOf := pairingShearedPoint S P' hP
  have hsOf_mem (ε : ℝ) (w : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ)
      {i : Fin n} (hi : i ∈ U) : sOf ε w y i = y (π i) - ε * w ⟨i, hi⟩ :=
    pairingShearedPoint_of_mem S P' hP ε w y hi
  have hsOf_nmem (ε : ℝ) (w : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ)
      {i : Fin n} (hi : i ∉ U) : sOf ε w y i = y ⟨i, hi⟩ :=
    pairingShearedPoint_of_notMem S P' hP ε w y hi
  have hsOf_diff (ε : ℝ) (w : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ)
      (B : P'.parts) : sOf ε w y (upperOf B) - sOf ε w y (lowerOf B) = ε * w (eU B) := by
    have hm : lowerOf B ∈ U := Finset.mem_image_of_mem _ (Finset.mem_attach _ B)
    have hlo : sOf ε w y (lowerOf B) = y ⟨upperOf B, hupper_not_mem B⟩ - ε * w (eU B) := by
      rw [hsOf_mem ε w y hm, hπ_lower]; rfl
    rw [hsOf_nmem ε w y (hupper_not_mem B), hlo]; ring
  let RSimp : Set ({j : Fin n // j ∉ U} → ℝ) := {y | (∀ j, y j ∈ Icc 0 t) ∧ Monotone y}
  let RBox : Set ({j : Fin n // j ∉ U} → ℝ) := Set.pi Set.univ fun _ ↦ Icc 0 t
  have hRBox_meas : MeasurableSet RBox := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hRBox_fin : volume RBox < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hRSimp_sub : RSimp ⊆ RBox := fun _ hy j _ ↦ hy.1 j
  have hsOf_mem_RBox {ε : ℝ} {w : {u : Fin n // u ∈ U} → ℝ} {y : {j : Fin n // j ∉ U} → ℝ} :
      sOf ε w y ∈ orderedTimeSimplex n t → y ∈ RBox := fun hs j _ ↦ by
    rw [← hsOf_nmem ε w y j.2]; exact hs.1 j.1
  have hsOf_w_nonneg {ε : ℝ} (hε : 0 < ε) {w : {u : Fin n // u ∈ U} → ℝ}
      {y : {j : Fin n // j ∉ U} → ℝ} :
      sOf ε w y ∈ orderedTimeSimplex n t → ∀ u, 0 ≤ w u := fun hs u ↦ by
    obtain ⟨B, rfl⟩ := eU.surjective u
    have hdiff : 0 ≤ ε * w (eU B) := by
      rw [← hsOf_diff ε w y B]
      exact sub_nonneg.mpr (hs.2 (pairMin_lt_pairMax (Finpartition.isPairing_iff.mp hP _ B.2)).le)
    exact nonneg_of_mul_nonneg_right hdiff hε
  obtain ⟨M₀, hM₀⟩ := ((isCompact_orderedTimeSimplex n t).image
    (continuous_norm.comp hF)).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0 + 1
  have hM : 0 ≤ M := by positivity
  have hfM : ∀ s ∈ orderedTimeSimplex n t, ‖F s‖ ≤ M := fun s hs ↦ by
    have hb := hM₀ ‖F s‖ ⟨s, hs, rfl⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb; linarith [le_max_left M₀ 0]
  let G (ε : ℝ) (w : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ) : E :=
    if sOf ε w y ∈ orderedTimeSimplex n t then
      (∏ u : {u : Fin n // u ∈ U}, ρ (w u)) • F (sOf ε w y) else 0
  let dom (w : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ) : ℝ :=
    if y ∈ RBox ∧ (∀ u, 0 ≤ w u) then M * ∏ u : {u : Fin n // u ∈ U}, ρ (w u) else 0
  have hdom_int : Integrable (fun p : ({u : Fin n // u ∈ U} → ℝ) × ({j : Fin n // j ∉ U} → ℝ) ↦
      dom p.1 p.2) (volume.prod volume) := by
    have h1 : Integrable (fun w : {u : Fin n // u ∈ U} → ℝ ↦
        if ∀ u, 0 ≤ w u then M * ∏ u : {u : Fin n // u ∈ U}, ρ (w u) else 0) volume := by
      let fpos : ℝ → ℝ := fun r ↦ if 0 ≤ r then ρ r else 0
      have hfpos_int : Integrable fpos volume :=
        (hρ.integrable.indicator (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))).congr
          (ae_of_all _ fun r ↦ by by_cases hr : 0 ≤ r <;> simp [fpos, hr])
      have hp_int : Integrable (fun w : {u : Fin n // u ∈ U} → ℝ ↦
          ∏ u : {u : Fin n // u ∈ U}, fpos (w u)) volume := by
        rw [MeasureTheory.volume_pi]
        exact MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ fpos) fun _ ↦ hfpos_int
      refine (hp_int.const_mul M).congr (ae_of_all _ fun w ↦ ?_)
      by_cases hw : ∀ u, 0 ≤ w u
      · simp [hw, fpos]
      · simp only [hw, ↓reduceIte, fpos]; push Not at hw; obtain ⟨u₀, hu₀⟩ := hw
        rw [Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀.not_ge]), mul_zero]
    have h2 : Integrable (fun y : {j : Fin n // j ∉ U} → ℝ ↦
        RBox.indicator (fun _ ↦ (1 : ℝ)) y) volume :=
      (integrable_indicator_iff hRBox_meas).mpr (integrableOn_const hRBox_fin.ne)
    refine (h1.mul_prod h2).congr (ae_of_all _ fun ⟨w, y⟩ ↦ ?_)
    by_cases hy : y ∈ RBox <;> by_cases hw : ∀ u, 0 ≤ w u <;> simp [dom, hy, hw]
  have hG_norm_le {ε : ℝ} (hε : 0 < ε) (w : {u : Fin n // u ∈ U} → ℝ)
      (y : {j : Fin n // j ∉ U} → ℝ) : ‖G ε w y‖ ≤ dom w y := by
    by_cases hs : sOf ε w y ∈ orderedTimeSimplex n t
    · have hprod_nn : 0 ≤ ∏ u : {u : Fin n // u ∈ U}, ρ (w u) :=
        Finset.prod_nonneg fun u _ ↦ hρ.nonneg (w u)
      dsimp only [G, dom]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hsOf_mem_RBox hs, hsOf_w_nonneg hε hs⟩ h,
        norm_smul, Real.norm_of_nonneg hprod_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfM _ hs) hprod_nn
    · dsimp only [G, dom]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, norm_zero]
      split_ifs with h
      · exact mul_nonneg hM (Finset.prod_nonneg fun u _ ↦ hρ.nonneg (w u))
      · exact le_rfl
  have hsOf_cont (ε : ℝ) : Continuous fun p : ({u : Fin n // u ∈ U} → ℝ) ×
      ({j : Fin n // j ∉ U} → ℝ) ↦ sOf ε p.1 p.2 := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ U
    · have hfn : (fun p : ({u : Fin n // u ∈ U} → ℝ) × ({j : Fin n // j ∉ U} → ℝ) ↦
          sOf ε p.1 p.2 i) = fun p ↦ p.2 (π i) - ε * p.1 ⟨i, hi⟩ :=
        funext fun p ↦ hsOf_mem ε p.1 p.2 hi
      rw [hfn]
      exact ((continuous_apply (π i)).comp continuous_snd).sub
        (continuous_const.mul ((continuous_apply (⟨i, hi⟩ : {u : Fin n // u ∈ U})).comp
          continuous_fst))
    · have hfn : (fun p : ({u : Fin n // u ∈ U} → ℝ) × ({j : Fin n // j ∉ U} → ℝ) ↦
          sOf ε p.1 p.2 i) = fun p ↦ p.2 ⟨i, hi⟩ :=
        funext fun p ↦ hsOf_nmem ε p.1 p.2 hi
      rw [hfn]
      exact (continuous_apply (⟨i, hi⟩ : {j : Fin n // j ∉ U})).comp continuous_snd
  have hG_aesm (ε : ℝ) : AEStronglyMeasurable (fun p : ({u : Fin n // u ∈ U} → ℝ) ×
      ({j : Fin n // j ∉ U} → ℝ) ↦ G ε p.1 p.2) (volume.prod volume) := by
    have hp_int : Integrable (fun w : {u : Fin n // u ∈ U} → ℝ ↦
        ∏ u : {u : Fin n // u ∈ U}, ρ (w u)) volume := by
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ ρ) fun _ ↦ hρ.integrable
    exact (((hp_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).smul
        (hF.comp (hsOf_cont ε)).aestronglyMeasurable).indicator
          ((hsOf_cont ε).measurable (measurableSet_orderedTimeSimplex n t))).congr
            (ae_of_all _ fun p ↦ by simp [G, Set.indicator])
  have hlim_int : Tendsto (fun ε ↦ ∫ p : ({u : Fin n // u ∈ U} → ℝ) ×
      ({j : Fin n // j ∉ U} → ℝ), G ε p.1 p.2 ∂(volume.prod volume))
      (𝓝[>] 0)
      (𝓝 (if isAdjacentPairing P' then
        (1 / 2 : ℝ) ^ P'.parts.card • ∫ y in RSimp, F (adjacentCollapseMap S P' hP y)
        else 0)) := by
    let p_ae : ({u : Fin n // u ∈ U} → ℝ) × ({j : Fin n // j ∉ U} → ℝ) → Prop := fun p ↦
      (∀ u, p.1 u ≠ 0) ∧ (∀ j, p.2 j ≠ 0 ∧ p.2 j ≠ t) ∧
        (∀ j₁ j₂ : {j : Fin n // j ∉ U}, j₁ ≠ j₂ → p.2 j₁ ≠ p.2 j₂)
    have hae_w : ∀ᵐ w : {u : Fin n // u ∈ U} → ℝ, ∀ u, w u ≠ 0 :=
      ae_all_iff.mpr fun u ↦ ae_iff.mpr (by simpa using volume_pi_coord_eq_zero u 0)
    have hae_y : ∀ᵐ y : {j : Fin n // j ∉ U} → ℝ,
        (∀ j, y j ≠ 0 ∧ y j ≠ t) ∧
          (∀ j₁ j₂ : {j : Fin n // j ∉ U}, j₁ ≠ j₂ → y j₁ ≠ y j₂) := by
      refine (ae_all_iff.mpr fun j ↦
        (ae_iff.mpr (by simpa using volume_pi_coord_eq_zero j 0)).and
        (ae_iff.mpr (by simpa using volume_pi_coord_eq_zero j t))).and ?_
      rw [ae_all_iff]; intro j₁; rw [ae_all_iff]; intro j₂
      by_cases hj : j₁ = j₂
      · exact ae_of_all _ fun _ hne ↦ absurd hj hne
      · exact (ae_iff.mpr (by simpa using volume_pi_coord_eq_coord_zero hj)).mono fun _ hy _ ↦ hy
    have hae_good : ∀ᵐ p ∂(volume.prod volume), p_ae p :=
      (Measure.quasiMeasurePreserving_fst.ae hae_w).and
        (Measure.quasiMeasurePreserving_snd.ae hae_y)
    have hsOf_tendsto_yπ (w : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ) :
        Tendsto (fun ε ↦ sOf ε w y) (𝓝[>] 0) (𝓝 fun i ↦ y (π i)) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      by_cases hi : i ∈ U
      · have hfn : (fun ε ↦ sOf ε w y i) = fun ε ↦ y (π i) - ε * w ⟨i, hi⟩ :=
          funext fun ε ↦ hsOf_mem ε w y hi
        rw [hfn]
        have h0 : Tendsto (fun ε : ℝ ↦ y (π i) - ε * w ⟨i, hi⟩) (𝓝[>] 0)
            (𝓝 (y (π i) - 0 * w ⟨i, hi⟩)) :=
          tendsto_const_nhds.sub
            ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
        simpa using h0
      · have hfn : (fun ε ↦ sOf ε w y i) = fun _ ↦ y (π i) := funext fun ε ↦ by
          rw [hsOf_nmem ε w y hi, hπ_nonlower hi]
        rw [hfn]; exact tendsto_const_nhds
    have hmemU {x : Fin n} (hx : x ∈ U) : ∃ B : P'.parts, lowerOf B = x :=
      ⟨eU.symm ⟨x, hx⟩, congrArg Subtype.val (eU.apply_symm_apply ⟨x, hx⟩)⟩
    have hG_tendsto_good (w : {u : Fin n // u ∈ U} → ℝ) (y : {j : Fin n // j ∉ U} → ℝ)
        (hgood : p_ae (w, y)) :
        Tendsto (fun ε ↦ G ε w y) (𝓝[>] 0)
          (𝓝 (if isAdjacentPairing P' then
            if (∀ u, 0 < w u) ∧ y ∈ RSimp then
              (∏ u : {u : Fin n // u ∈ U}, ρ (w u)) • F (adjacentCollapseMap S P' hP y)
            else 0
          else 0)) := by
      rcases hgood with ⟨hw_ne, hy_bd, hy_inj⟩
      by_cases hw_pos : ∀ u, 0 < w u
      · by_cases hy_box : y ∈ RBox
        · split_ifs with hadj hcond
          · have h_adj (B : P'.parts) : (upperOf B).1 = (lowerOf B).1 + 1 :=
              hadj.2 B.1 B.2 (lowerOf B) (pairMin_mem _) (upperOf B) (pairMax_mem _)
                (pairMin_lt_pairMax _)
            have hπ_mono : Monotone π := by
              intro a b hab
              by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
              · obtain ⟨Ba, rfl⟩ := hmemU ha; obtain ⟨Bb, rfl⟩ := hmemU hb
                rw [hπ_lower Ba, hπ_lower Bb]; change (upperOf Ba).1 ≤ (upperOf Bb).1
                have : (lowerOf Ba).1 ≤ (lowerOf Bb).1 := hab; linarith [h_adj Ba, h_adj Bb]
              · obtain ⟨Ba, rfl⟩ := hmemU ha
                have hlt : (lowerOf Ba).1 < b.1 :=
                  lt_of_le_of_ne hab fun h ↦ hb ((Fin.ext h) ▸ ha)
                rw [hπ_lower Ba, hπ_nonlower hb]; change (upperOf Ba).1 ≤ b.1
                linarith [h_adj Ba]
              · obtain ⟨Bb, rfl⟩ := hmemU hb
                rw [hπ_nonlower ha, hπ_lower Bb]; change a.1 ≤ (upperOf Bb).1
                have : a.1 ≤ (lowerOf Bb).1 := hab; linarith [h_adj Bb]
              · rw [hπ_nonlower ha, hπ_nonlower hb]; exact hab
            have hπ_eq_iff {a b : Fin n} (hab : a < b) :
                π a = π b ↔ ∃ B : P'.parts, a = lowerOf B ∧ b = upperOf B := by
              refine ⟨fun hpeq ↦ ?_, fun ⟨B, ha, hb⟩ ↦ by
                subst ha; subst hb; rw [hπ_lower B, hπ_nonlower (hupper_not_mem B)]⟩
              by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
              · obtain ⟨Ba, rfl⟩ := hmemU ha; obtain ⟨Bb, rfl⟩ := hmemU hb
                rw [hπ_lower Ba, hπ_lower Bb] at hpeq
                have hv := congrArg (Fin.val ∘ Subtype.val) hpeq
                dsimp only [Function.comp_apply] at hv
                have : (lowerOf Ba).1 < (lowerOf Bb).1 := hab
                linarith [h_adj Ba, h_adj Bb]
              · obtain ⟨Ba, rfl⟩ := hmemU ha
                rw [hπ_lower Ba, hπ_nonlower hb] at hpeq
                exact ⟨Ba, rfl, (congrArg Subtype.val hpeq).symm⟩
              · obtain ⟨Bb, rfl⟩ := hmemU hb
                rw [hπ_nonlower ha, hπ_lower Bb] at hpeq
                exact absurd (congrArg Subtype.val hpeq) (hab.trans (pairMin_lt_pairMax _)).ne
              · rw [hπ_nonlower ha, hπ_nonlower hb] at hpeq
                exact absurd (congrArg Subtype.val hpeq) hab.ne
            have hev_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sOf ε w y ∈ orderedTimeSimplex n t := by
              have hfin_ineq : ∀ i j : Fin n, i < j →
                  ∀ᶠ ε in 𝓝[>] (0 : ℝ), sOf ε w y i ≤ sOf ε w y j := by
                intro i j hij
                by_cases hpeq : π i = π j
                · obtain ⟨B, rfl, rfl⟩ := (hπ_eq_iff hij).mp hpeq
                  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
                  linarith [hsOf_diff ε w y B, mul_pos hε (hw_pos (eU B))]
                · have hy_lt : y (π i) < y (π j) := lt_of_le_of_ne
                    (hcond.2.2 (lt_of_le_of_ne (hπ_mono hij.le) hpeq).le) (hy_inj _ _ hpeq)
                  have hlim_i := (tendsto_pi_nhds.mp (hsOf_tendsto_yπ w y)) i
                  have hlim_j := (tendsto_pi_nhds.mp (hsOf_tendsto_yπ w y)) j
                  filter_upwards [(tendsto_order.mp (hlim_j.sub hlim_i)).1 0
                    (sub_pos.mpr hy_lt)] with ε hε
                  linarith
              have hfin_bd (i : Fin n) :
                  ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ sOf ε w y i ∧ sOf ε w y i ≤ t := by
                have hy0 : 0 < y (π i) := lt_of_le_of_ne (hcond.2.1 (π i)).1 (hy_bd (π i)).1.symm
                have hyt : y (π i) < t := lt_of_le_of_ne (hcond.2.1 (π i)).2 (hy_bd (π i)).2
                have hlim_i := (tendsto_pi_nhds.mp (hsOf_tendsto_yπ w y)) i
                filter_upwards [(tendsto_order.mp hlim_i).1 0 hy0,
                  (tendsto_order.mp hlim_i).2 t hyt] with _ h0 ht'
                exact ⟨h0.le, ht'.le⟩
              have hall_mono : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j : Fin n,
                  i < j → sOf ε w y i ≤ sOf ε w y j :=
                eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
                  if hij : i < j then (hfin_ineq i j hij).mono fun _ h _ ↦ h
                  else Filter.Eventually.of_forall fun _ h ↦ absurd h hij
              filter_upwards [eventually_all.mpr hfin_bd, hall_mono] with ε h1 h2
              exact ⟨h1, fun a b hab ↦ (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) (h2 a b)⟩
            have hev_eq : (fun ε ↦ G ε w y) =ᶠ[𝓝[>] 0] fun ε ↦
                (∏ u : {u : Fin n // u ∈ U}, ρ (w u)) • F (sOf ε w y) :=
              hev_mem.mono fun _ hmem ↦ ite_eq_left_iff.mpr fun h ↦ absurd hmem h
            rw [tendsto_congr' hev_eq]
            exact tendsto_const_nhds.smul ((hF.tendsto _).comp (hsOf_tendsto_yπ w y))
          · have hy_nmono : ¬ Monotone y :=
              fun hm ↦ hcond ⟨hw_pos, ⟨fun j ↦ hy_box j (Set.mem_univ _), hm⟩⟩
            simp only [Monotone, not_forall, not_le] at hy_nmono
            obtain ⟨j₁, j₂, hjlt, hylt⟩ := hy_nmono
            have hev_eq : (fun ε ↦ G ε w y) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
              filter_upwards [self_mem_nhdsWithin] with ε _
              refine ite_eq_right_iff.mpr fun hs ↦ ?_
              linarith [hs.2 hjlt, hsOf_nmem ε w y j₁.2, hsOf_nmem ε w y j₂.2]
            rw [tendsto_congr' hev_eq]; exact tendsto_const_nhds
          · obtain ⟨B₀, hB₀, u₀, hu₀, v₀, hv₀, hgap⟩ :=
              exists_nonadjacent_pair_of_not_isAdjacentPairing hP hadj
            have hBeq := pair_eq_pairMin_pairMax (Finpartition.isPairing_iff.mp hP _ hB₀)
            have hlt_mm : (pairMin B₀ (Finpartition.isPairing_iff.mp hP _ hB₀)).1 <
                (pairMax B₀ (Finpartition.isPairing_iff.mp hP _ hB₀)).1 :=
              pairMin_lt_pairMax (Finpartition.isPairing_iff.mp hP _ hB₀)
            have ⟨hu_min, hv_max⟩ : u₀ = lowerOf ⟨B₀, hB₀⟩ ∧ v₀ = upperOf ⟨B₀, hB₀⟩ := by
              have h1 : u₀ = pairMin B₀ (Finpartition.isPairing_iff.mp hP _ hB₀) ∨
                  u₀ = pairMax B₀ (Finpartition.isPairing_iff.mp hP _ hB₀) := by
                have := hBeq ▸ hu₀; simpa using this
              have h2 : v₀ = pairMin B₀ (Finpartition.isPairing_iff.mp hP _ hB₀) ∨
                  v₀ = pairMax B₀ (Finpartition.isPairing_iff.mp hP _ hB₀) := by
                have := hBeq ▸ hv₀; simpa using this
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> try omega
              exact ⟨rfl, rfl⟩
            let m : Fin n := ⟨u₀.1 + 1, by omega⟩
            have hum : u₀ < m := by rw [Fin.lt_def]; dsimp only [m]; omega
            have hmv : m < v₀ := by rw [Fin.lt_def]; dsimp only [m]; omega
            have hπ_ne : π m ≠ π u₀ := by
              rw [hu_min, hπ_lower ⟨B₀, hB₀⟩]
              by_cases hmU : m ∈ U
              · obtain ⟨Bm, hBm⟩ := hmemU hmU
                rw [← hBm, hπ_lower Bm]; intro heq
                have hu_eq : upperOf Bm = upperOf ⟨B₀, hB₀⟩ := congrArg Subtype.val heq
                by_cases hBB : Bm = ⟨B₀, hB₀⟩
                · subst hBB; exact hum.ne (hu_min.trans hBm)
                · have hm2 : upperOf Bm ∈ B₀ := by
                    rw [hu_eq]; exact pairMax_mem (Finpartition.isPairing_iff.mp hP _ hB₀)
                  exact Finset.disjoint_left.mp (hdisj Bm ⟨B₀, hB₀⟩ hBB)
                    (pairMax_mem (Finpartition.isPairing_iff.mp hP _ Bm.2)) hm2
              · rw [hπ_nonlower hmU]; intro heq
                exact hmv.ne ((congrArg Subtype.val heq).trans hv_max.symm)
            have hev_nmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sOf ε w y ∉ orderedTimeSimplex n t := by
              have hlim_m : Tendsto (fun ε ↦ sOf ε w y m) (𝓝[>] 0) (𝓝 (y (π m))) :=
                (tendsto_pi_nhds.mp (hsOf_tendsto_yπ w y)) m
              rcases lt_or_gt_of_ne (hy_inj _ _ hπ_ne) with hlt | hgt
              · have hlim_u : Tendsto (fun ε ↦ sOf ε w y u₀) (𝓝[>] 0) (𝓝 (y (π u₀))) :=
                  (tendsto_pi_nhds.mp (hsOf_tendsto_yπ w y)) u₀
                filter_upwards [(tendsto_order.mp (hlim_u.sub hlim_m)).1 0
                  (sub_pos.mpr hlt)] with _ hε hs; linarith [hs.2 hum.le]
              · have hlim_v : Tendsto (fun ε ↦ sOf ε w y v₀) (𝓝[>] 0) (𝓝 (y (π v₀))) :=
                  (tendsto_pi_nhds.mp (hsOf_tendsto_yπ w y)) v₀
                have hπv : π v₀ = π u₀ := by
                  rw [hu_min, hv_max, hπ_lower ⟨B₀, hB₀⟩,
                    hπ_nonlower (hupper_not_mem ⟨B₀, hB₀⟩)]
                rw [hπv] at hlim_v
                filter_upwards [(tendsto_order.mp (hlim_m.sub hlim_v)).1 0
                  (sub_pos.mpr hgt)] with _ hε hs; linarith [hs.2 hmv.le]
            rw [tendsto_congr' (hev_nmem.mono fun _ hns ↦
              ite_eq_right_iff.mpr fun hs ↦ absurd hs hns)]
            exact tendsto_const_nhds
        · have hev_eq : (fun ε ↦ G ε w y) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
            filter_upwards [self_mem_nhdsWithin] with _ _
            exact ite_eq_right_iff.mpr fun hs ↦ absurd (hsOf_mem_RBox hs) hy_box
          have hzero : (if isAdjacentPairing P' then
              if (∀ u, 0 < w u) ∧ y ∈ RSimp then
                (∏ u : {u : Fin n // u ∈ U}, ρ (w u)) • F (adjacentCollapseMap S P' hP y)
              else 0 else 0) = 0 := by
            split_ifs with h1 h2
            · exact absurd (hRSimp_sub h2.2) hy_box
            · rfl
            · rfl
          rw [tendsto_congr' hev_eq, hzero]; exact tendsto_const_nhds
      · push Not at hw_pos; obtain ⟨u₀, hu₀⟩ := hw_pos
        have hu₀_neg : w u₀ < 0 := lt_of_le_of_ne hu₀ (hw_ne u₀)
        have hev_eq : (fun ε ↦ G ε w y) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
          filter_upwards [self_mem_nhdsWithin] with _ hε
          exact ite_eq_right_iff.mpr fun hs ↦ absurd (hsOf_w_nonneg hε hs u₀) hu₀_neg.not_ge
        have hzero : (if isAdjacentPairing P' then
            if (∀ u, 0 < w u) ∧ y ∈ RSimp then
              (∏ u : {u : Fin n // u ∈ U}, ρ (w u)) • F (adjacentCollapseMap S P' hP y)
            else 0 else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd (h2.1 u₀) hu₀.not_gt
          · rfl
          · rfl
        rw [tendsto_congr' hev_eq, hzero]; exact tendsto_const_nhds
    have hdom_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ p : ({u : Fin n // u ∈ U} → ℝ) ×
        ({j : Fin n // j ∉ U} → ℝ) ∂(volume.prod volume), ‖G ε p.1 p.2‖ ≤ dom p.1 p.2 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ae_of_all _ fun p ↦ hG_norm_le hε p.1 p.2
    have hpt_ae : ∀ᵐ p : ({u : Fin n // u ∈ U} → ℝ) × ({j : Fin n // j ∉ U} → ℝ)
        ∂(volume.prod volume), Tendsto (fun ε ↦ G ε p.1 p.2) (𝓝[>] 0)
          (𝓝 (if isAdjacentPairing P' then
            if (∀ u, 0 < p.1 u) ∧ p.2 ∈ RSimp then
              (∏ u : {u : Fin n // u ∈ U}, ρ (p.1 u)) • F (adjacentCollapseMap S P' hP p.2)
            else 0 else 0)) :=
      hae_good.mono fun ⟨w, y⟩ hgood ↦ hG_tendsto_good w y hgood
    have hdc := tendsto_integral_filter_of_dominated_convergence (fun p ↦ dom p.1 p.2)
      (Filter.Eventually.of_forall hG_aesm) hdom_ev hdom_int hpt_ae
    split_ifs with hadj
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hadj h] at hdc
      have hlim_val : (∫ p : ({u : Fin n // u ∈ U} → ℝ) × ({j : Fin n // j ∉ U} → ℝ),
          (if (∀ u, 0 < p.1 u) ∧ p.2 ∈ RSimp then
            (∏ u : {u : Fin n // u ∈ U}, ρ (p.1 u)) • F (adjacentCollapseMap S P' hP p.2)
          else 0) ∂(volume.prod volume)) =
          (1 / 2 : ℝ) ^ P'.parts.card • ∫ y in RSimp, F (adjacentCollapseMap S P' hP y) := by
        let w_ind : ({u : Fin n // u ∈ U} → ℝ) → ℝ :=
          fun w ↦ ∏ u : {u : Fin n // u ∈ U}, (Set.Ioi (0 : ℝ)).indicator ρ (w u)
        let y_fn : ({j : Fin n // j ∉ U} → ℝ) → E :=
          RSimp.indicator fun y ↦ F (adjacentCollapseMap S P' hP y)
        have hw_val : ∫ w : {u : Fin n // u ∈ U} → ℝ, w_ind w = (1 / 2 : ℝ) ^ P'.parts.card := by
          have h1 := MeasureTheory.integral_fintype_prod_volume_eq_pow
            (ι := {u : Fin n // u ∈ U}) ((Set.Ioi (0 : ℝ)).indicator ρ)
          have h2 : ∫ r : ℝ, (Set.Ioi (0 : ℝ)).indicator ρ r = 1 / 2 := by
            rw [integral_indicator measurableSet_Ioi]; exact hρ.integral_Ioi_zero
          dsimp only [w_ind]
          rw [h1, h2, (Fintype.card_congr eU).symm.trans (Fintype.card_coe P'.parts)]
        have hRSimp_compact : IsCompact RSimp := by
          refine (isCompact_univ_pi fun _ : {j : Fin n // j ∉ U} ↦
            isCompact_Icc).of_isClosed_subset ?_ hRSimp_sub
          have heq_set : RSimp = (⋂ j, {y | y j ∈ Icc 0 t}) ∩
              ⋂ (a : {j : Fin n // j ∉ U}) (b : {j : Fin n // j ∉ U}) (_ : a ≤ b),
                {y | y a ≤ y b} := by
            ext y; simp [RSimp, Monotone]
          rw [heq_set]
          exact (isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)).inter
            (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
              isClosed_le (continuous_apply a) (continuous_apply b))
        have hprod_eq_fn : (fun p : ({u : Fin n // u ∈ U} → ℝ) × ({j : Fin n // j ∉ U} → ℝ) ↦
            if (∀ u, 0 < p.1 u) ∧ p.2 ∈ RSimp then
              (∏ u : {u : Fin n // u ∈ U}, ρ (p.1 u)) • F (adjacentCollapseMap S P' hP p.2)
            else 0) = fun p ↦ w_ind p.1 • y_fn p.2 := by
          ext ⟨w, y⟩
          by_cases hw : ∀ u, 0 < w u <;> by_cases hy : y ∈ RSimp
          · simp [w_ind, y_fn, hw, hy, Set.indicator_of_mem]
          · simp [w_ind, y_fn, hw, hy, Set.indicator_of_notMem]
          · simp only [hw, false_and, ↓reduceIte]; push Not at hw; obtain ⟨u₀, hu₀⟩ := hw
            rw [show w_ind w = 0 from Finset.prod_eq_zero (Finset.mem_univ u₀)
              (Set.indicator_of_notMem (Set.notMem_Ioi.mpr hu₀) _), zero_smul]
          · simp [hy, y_fn, Set.indicator_of_notMem]
        rw [hprod_eq_fn, MeasureTheory.integral_prod_smul, hw_val,
          MeasureTheory.integral_indicator hRSimp_compact.measurableSet]
      rwa [hlim_val] at hdc
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hadj, integral_zero] at hdc
      exact hdc
  have hev : (fun ε ↦ ∫ s in orderedTimeSimplex n t,
      (∏ B ∈ P'.parts,
        pairBlockWeight (fun (u v : Fin n) ↦ g ^ 2 * rescaledKernel ρ ε (s u - s v)) B) •
        F s) =ᶠ[𝓝[>] 0] fun ε ↦
      (g ^ 2) ^ P'.parts.card •
        ∫ p : ({u : Fin n // u ∈ U} → ℝ) × ({j : Fin n // j ∉ U} → ℝ),
          G ε p.1 p.2 ∂(volume.prod volume) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [(pairing_shear_integrable_and_integral hρ n S P' hP t g hε hF).2]
    exact congrArg ((g ^ 2) ^ P'.parts.card • ·)
      (integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only [G, sOf, U]; simp [Set.indicator]))
  rw [tendsto_congr' hev]
  by_cases hadj : isAdjacentPairing P'
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h] at hlim_int ⊢
    have hpow : (g ^ 2) ^ P'.parts.card • ((1 / 2 : ℝ) ^ P'.parts.card •
        ∫ y in RSimp, F (adjacentCollapseMap S P' hP y)) =
        ((g ^ 2 / 2) ^ P'.parts.card) • ∫ y in RSimp, F (adjacentCollapseMap S P' hP y) := by
      rw [smul_smul, ← mul_pow, show g ^ 2 * (1 / 2 : ℝ) = g ^ 2 / 2 by ring]
    rw [← hpow]
    exact hlim_int.const_smul ((g ^ 2) ^ P'.parts.card)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj] at hlim_int ⊢
    simpa only [smul_zero] using hlim_int.const_smul ((g ^ 2) ^ P'.parts.card)

/-- Cluster-summed Wick contraction limit on `orderedTimeSimplex n t` for any noise index set
`S ⊆ Fin n` and continuous Banach-space-valued integrand `F`: non-adjacent pairings drop out as
`ε → 0⁺`, leaving only adjacent pairings of `S`. -/
theorem tendsto_wickPairingWeight_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsSymmetricCorrelationKernel ρ)
    (n : ℕ) (S : Finset (Fin n)) (t : ℝ) (g : ℝ) {F : (Fin n → ℝ) → E} (hF : Continuous F) :
    Tendsto (fun ε ↦ ∫ s in orderedTimeSimplex n t,
        wickPairingWeight (fun u v ↦ g ^ 2 * rescaledKernel ρ ε (u - v)) S s • F s)
      (𝓝[>] 0)
      (𝓝 (∑ P' ∈ (Finset.univ.filter fun P' : Finpartition S ↦ P'.IsPairing).attach,
        if isAdjacentPairing P'.1 then
          ((g ^ 2 / 2) ^ P'.1.parts.card) •
            ∫ y in {y : {j : Fin n //
                j ∉ pairingLowerSet S P'.1 (Finset.mem_filter.mp P'.2).2} → ℝ |
                (∀ j, y j ∈ Icc 0 t) ∧ Monotone y},
              F (adjacentCollapseMap S P'.1 (Finset.mem_filter.mp P'.2).2 y)
        else 0)) := by
  classical
  let PS := Finset.univ.filter fun P' : Finpartition S ↦ P'.IsPairing
  have hev_sum : (fun ε ↦ ∫ s in orderedTimeSimplex n t,
      wickPairingWeight (fun u v ↦ g ^ 2 * rescaledKernel ρ ε (u - v)) S s • F s) =ᶠ[𝓝[>] 0]
      fun ε ↦ ∑ P' ∈ PS.attach, ∫ s in orderedTimeSimplex n t,
        (∏ B ∈ P'.1.parts,
          pairBlockWeight (fun (u v : Fin n) ↦ g ^ 2 * rescaledKernel ρ ε (s u - s v)) B) •
          F s := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hfn : (fun s : Fin n → ℝ ↦
        wickPairingWeight (fun u v ↦ g ^ 2 * rescaledKernel ρ ε (u - v)) S s • F s) =
        fun s ↦ ∑ P' ∈ PS.attach,
          (∏ B ∈ P'.1.parts,
            pairBlockWeight (fun (u v : Fin n) ↦ g ^ 2 * rescaledKernel ρ ε (s u - s v)) B) •
            F s := by
      ext s; rw [wickPairingWeight_def, ← Finset.sum_attach PS, Finset.sum_smul]
    rw [hfn, integral_finsetSum PS.attach fun P' _ ↦
      (pairing_shear_integrable_and_integral hρ n S P'.1 (Finset.mem_filter.mp P'.2).2
        t g hε hF).1]
  rw [tendsto_congr' hev_sum]
  exact tendsto_finsetSum PS.attach fun P' _ ↦
    tendsto_pairing_setIntegral_ite hρ n S P'.1 (Finset.mem_filter.mp P'.2).2 t g hF

end PairingContraction

/-! ### 3. Explicit Fourth-Order Wick Cluster Expansion -/

section FourthOrderExpectation

private lemma wickPairingWeight_univ_fin4 (R : ℝ → ℝ → ℝ) (hRsym : ∀ u v, R u v = R v u)
    (s : Fin 4 → ℝ) :
    wickPairingWeight R (Finset.univ : Finset (Fin 4)) s =
      R (s 3) (s 2) * R (s 1) (s 0) + R (s 3) (s 1) * R (s 2) (s 0) +
        R (s 3) (s 0) * R (s 2) (s 1) := by
  classical
  have h1 := Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_univ (3 : Fin 4))
    (fun B ↦ pairBlockWeight (fun i j : Fin 4 ↦ R (s i) (s j)) B)
  have hrhs (S : Finset (Fin 4)) :
      (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition S ↦ Q.IsPairing),
        ∏ B ∈ Q.parts, pairBlockWeight (fun i j : Fin 4 ↦ R (s i) (s j)) B) =
      wickPairingWeight R S s := (wickPairingWeight_def R S s).symm
  rw [wickPairingWeight_def, h1]; simp_rw [hrhs]
  have hp (i j : Fin 4) (hij : i ≠ j) :
      pairBlockWeight (fun a b : Fin 4 ↦ R (s a) (s b)) {i, j} = R (s i) (s j) :=
    pairBlockWeight_pair hij (hRsym (s i) (s j))
  rw [show (Finset.univ : Finset (Fin 4)).erase 3 = {2, 1, 0} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hp 3 2 (by decide), hp 3 1 (by decide), hp 3 0 (by decide),
    show ({2, 1, 0} : Finset (Fin 4)).erase 2 = {1, 0} by decide,
    show ({2, 1, 0} : Finset (Fin 4)).erase 1 = {2, 0} by decide,
    show ({2, 1, 0} : Finset (Fin 4)).erase 0 = {2, 1} by decide,
    wickPairingWeight_pair R hRsym (by decide) s, wickPairingWeight_pair R hRsym (by decide) s,
    wickPairingWeight_pair R hRsym (by decide) s]
  ring

/-- Explicit fourth-order Wick cluster expansion of the random Picard–Dyson term
`𝔼[dysonTermLeft (C + ξ • V) 4 t]` into the 8 even-noise simplex integrals ($1$ zero-noise term,
$6$ single-contraction terms, and $1$ three-pairing four-noise term). -/
theorem expectation_dysonTermLeft_fourth {Ω B : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ξ : ℝ → Ω → ℝ}
    (hξ : IsGaussianProcess ξ P) (hmean : ∀ t, ∫ ω, ξ t ω ∂P = 0)
    (hξ_cont : ∀ ω, Continuous (ξ · ω)) (hξ_meas : Measurable (Function.uncurry ξ))
    (hcov_cont : Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) 4 t ∂P) =
      (∫ s in orderedTimeSimplex 4 t, C (s 3) * C (s 2) * C (s 1) * C (s 0)) +
      (∫ s in orderedTimeSimplex 4 t,
        (∫ ω, ξ (s 3) ω * ξ (s 2) ω ∂P) • (V (s 3) * V (s 2) * C (s 1) * C (s 0))) +
      (∫ s in orderedTimeSimplex 4 t,
        (∫ ω, ξ (s 3) ω * ξ (s 1) ω ∂P) • (V (s 3) * C (s 2) * V (s 1) * C (s 0))) +
      (∫ s in orderedTimeSimplex 4 t,
        (∫ ω, ξ (s 3) ω * ξ (s 0) ω ∂P) • (V (s 3) * C (s 2) * C (s 1) * V (s 0))) +
      (∫ s in orderedTimeSimplex 4 t,
        (∫ ω, ξ (s 2) ω * ξ (s 1) ω ∂P) • (C (s 3) * V (s 2) * V (s 1) * C (s 0))) +
      (∫ s in orderedTimeSimplex 4 t,
        (∫ ω, ξ (s 2) ω * ξ (s 0) ω ∂P) • (C (s 3) * V (s 2) * C (s 1) * V (s 0))) +
      (∫ s in orderedTimeSimplex 4 t,
        (∫ ω, ξ (s 1) ω * ξ (s 0) ω ∂P) • (C (s 3) * C (s 2) * V (s 1) * V (s 0))) +
      (∫ s in orderedTimeSimplex 4 t,
        ((∫ ω, ξ (s 3) ω * ξ (s 2) ω ∂P) * (∫ ω, ξ (s 1) ω * ξ (s 0) ω ∂P) +
         (∫ ω, ξ (s 3) ω * ξ (s 1) ω ∂P) * (∫ ω, ξ (s 2) ω * ξ (s 0) ω ∂P) +
         (∫ ω, ξ (s 3) ω * ξ (s 0) ω ∂P) * (∫ ω, ξ (s 2) ω * ξ (s 1) ω ∂P)) •
          (V (s 3) * V (s 2) * V (s 1) * V (s 0))) := by
  rw [integral_dysonTermLeft_multiplicativeNoiseOp_eq_sum hC hV hξ hmean hξ_cont hξ_meas
    hcov_cont 4 ht]
  let R (u v : ℝ) : ℝ := ∫ ω, ξ u ω * ξ v ω ∂P
  have hRsym : ∀ u v, R u v = R v u := fun u v ↦ by simp only [R, mul_comm]
  let evenSets : Finset (Finset (Fin 4)) :=
    {∅, {3, 2}, {3, 1}, {3, 0}, {2, 1}, {2, 0}, {1, 0}, Finset.univ}
  have hsum_even : (∑ S : Finset (Fin 4), ∫ s in orderedTimeSimplex 4 t,
      wickPairingWeight R S s • opClusterWord C V 4 S s) =
      ∑ S ∈ evenSets, ∫ s in orderedTimeSimplex 4 t,
        wickPairingWeight R S s • opClusterWord C V 4 S s := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_).symm
    have hodd : Odd S.card := by revert hS; decide +revert
    simp_rw [wickPairingWeight_of_odd R hodd, zero_smul, integral_zero]
  rw [hsum_even]; dsimp only [evenSets]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hpair (i j : Fin 4) (hij : i ≠ j) :
      (∫ s in orderedTimeSimplex 4 t,
        wickPairingWeight R {i, j} s • opClusterWord C V 4 {i, j} s) =
      ∫ s in orderedTimeSimplex 4 t, R (s i) (s j) • opClusterWord C V 4 {i, j} s :=
    setIntegral_congr_fun (measurableSet_orderedTimeSimplex 4 t) fun s _ ↦ by
      rw [wickPairingWeight_pair R hRsym hij s]
  rw [hpair 3 2 (by decide), hpair 3 1 (by decide), hpair 3 0 (by decide),
    hpair 2 1 (by decide), hpair 2 0 (by decide), hpair 1 0 (by decide)]
  have h0 : (∫ s in orderedTimeSimplex 4 t,
      wickPairingWeight R ∅ s • opClusterWord C V 4 ∅ s) =
      ∫ s in orderedTimeSimplex 4 t, C (s 3) * C (s 2) * C (s 1) * C (s 0) :=
    setIntegral_congr_fun (measurableSet_orderedTimeSimplex 4 t) fun s _ ↦ by
      rw [wickPairingWeight_empty, one_smul, opClusterWord_empty]
      simp [timeOrderedProduct_succ, Fin.init, mul_assoc]
  have h4 : (∫ s in orderedTimeSimplex 4 t,
      wickPairingWeight R Finset.univ s • opClusterWord C V 4 Finset.univ s) =
      ∫ s in orderedTimeSimplex 4 t,
        (R (s 3) (s 2) * R (s 1) (s 0) + R (s 3) (s 1) * R (s 2) (s 0) +
         R (s 3) (s 0) * R (s 2) (s 1)) • (V (s 3) * V (s 2) * V (s 1) * V (s 0)) :=
    setIntegral_congr_fun (measurableSet_orderedTimeSimplex 4 t) fun s _ ↦ by
      rw [wickPairingWeight_univ_fin4 R hRsym s, opClusterWord_univ]
      congr 1; simp [timeOrderedProduct_succ, Fin.init, mul_assoc]
  have hw (S : Finset (Fin 4)) (f : (Fin 4 → ℝ) → B)
      (hf : ∀ s, opClusterWord C V 4 S s = f s) (a b : Fin 4) :
      (∫ s in orderedTimeSimplex 4 t, R (s a) (s b) • opClusterWord C V 4 S s) =
        ∫ s in orderedTimeSimplex 4 t, R (s a) (s b) • f s :=
    setIntegral_congr_fun (measurableSet_orderedTimeSimplex 4 t) fun s _ ↦ by rw [hf s]
  rw [h0, h4,
    hw {3, 2} (fun s ↦ V (s 3) * V (s 2) * C (s 1) * C (s 0))
      (fun s ↦ by simp [opClusterWord_succ, Fin.init, mul_assoc]) 3 2,
    hw {3, 1} (fun s ↦ V (s 3) * C (s 2) * V (s 1) * C (s 0))
      (fun s ↦ by simp [opClusterWord_succ, Fin.init, mul_assoc]) 3 1,
    hw {3, 0} (fun s ↦ V (s 3) * C (s 2) * C (s 1) * V (s 0))
      (fun s ↦ by simp [opClusterWord_succ, Fin.init, mul_assoc]) 3 0,
    hw {2, 1} (fun s ↦ C (s 3) * V (s 2) * V (s 1) * C (s 0))
      (fun s ↦ by simp [opClusterWord_succ, Fin.init, mul_assoc]) 2 1,
    hw {2, 0} (fun s ↦ C (s 3) * V (s 2) * C (s 1) * V (s 0))
      (fun s ↦ by simp [opClusterWord_succ, Fin.init, mul_assoc]) 2 0,
    hw {1, 0} (fun s ↦ C (s 3) * C (s 2) * V (s 1) * V (s 0))
      (fun s ↦ by simp [opClusterWord_succ, Fin.init, mul_assoc]) 1 0]
  simp only [add_assoc]; rfl

end FourthOrderExpectation

/-! ### 4. Gaussian Propagator Bochner Integrability & Series Interchange -/

section GaussianPropagatorInterchange

/-- Pointwise Banach-algebra norm bound on `opClusterWord C W m K z`. -/
theorem norm_opClusterWord_le_const {B : Type*} [NormedRing B] {C W : ℝ → B}
    {MC MW : ℝ} (hMC : 0 ≤ MC) (hMW : 0 ≤ MW) :
    ∀ (m : ℕ) (K : Finset (Fin m)) (z : Fin m → ℝ),
      (∀ i, ‖C (z i)‖ ≤ MC) → (∀ i, ‖W (z i)‖ ≤ MW) →
      ‖opClusterWord C W m K z‖ ≤ max ‖(1 : B)‖ 1 * (max MC MW) ^ m
  | 0, _, _, _, _ => by simp [le_max_left ‖(1 : B)‖ 1]
  | m + 1, K, z, hC, hW => by
    let K' : Finset (Fin m) := K.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
    have ih := norm_opClusterWord_le_const hMC hMW m K' (Fin.init z)
      (fun j ↦ hC j.castSucc) (fun j ↦ hW j.castSucc)
    have hhd : ‖if Fin.last m ∈ K then W (z (Fin.last m)) else C (z (Fin.last m))‖ ≤
        max MC MW := by
      split_ifs
      · exact (hW (Fin.last m)).trans (le_max_right MC MW)
      · exact (hC (Fin.last m)).trans (le_max_left MC MW)
    rw [opClusterWord_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul hhd ih (norm_nonneg _) (hMC.trans (le_max_left MC MW))).trans_eq (by ring))

private lemma doubleFactorial_two_mul_sub_one_le (r : ℕ) : (2 * r - 1)‼ ≤ 2 ^ r * r ! := by
  rw [Nat.doubleFactorial_two_mul_sub_one_eq_prod, ← Nat.doubleFactorial_two_mul,
    Nat.doubleFactorial_eq_prod_even]
  gcongr with i; omega

private lemma exists_bound_compact_norm_wn {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (t : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u ∈ Icc 0 t, ‖f u‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image (continuous_norm.comp hf)).isBounded.exists_norm_le
  refine ⟨max M₀ 0 + 1, by linarith [le_max_right M₀ 0], fun u hu ↦ ?_⟩
  have h := hM₀ ‖f u‖ ⟨u, hu, rfl⟩
  rw [Real.norm_of_nonneg (norm_nonneg _)] at h; linarith [le_max_left M₀ 0]

/-- Uniform $L^1$ factorial-root moment bound for products of a centered Gaussian process with
continuous covariance on `[0, t]`. -/
theorem exists_bound_integral_abs_prod_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsGaussianProcess ξ P)
    (hmean : ∀ u, ∫ ω, ξ u ω ∂P = 0)
    (hcov_cont : Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P)) (t : ℝ) :
    ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ (n : ℕ) (S : Finset (Fin n)) (s : Fin n → ℝ),
      (∀ i ∈ S, s i ∈ Icc 0 t) →
      (∫ ω, ‖∏ i ∈ S, ξ (s i) ω‖ ∂P) ≤ Real.sqrt ((2 * c0) ^ S.card * ((S.card)! : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  obtain ⟨R₀, hR₀⟩ := ((isCompact_Icc.prod isCompact_Icc).image
    (continuous_norm.comp hcov_cont)).isBounded.exists_norm_le
  let c0 : ℝ := max R₀ 0 + 1
  refine ⟨c0, by linarith [le_max_right R₀ 0], fun n S s hs ↦ ?_⟩
  let r : ℕ := S.card
  let e2 : Fin (2 * r) ≃ S ⊕ S :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_coe, two_mul])).symm
  let s2 : Fin (2 * r) → ℝ := fun k ↦ s (Sum.elim Subtype.val Subtype.val (e2 k))
  have hs2_mem (k : Fin (2 * r)) : s2 k ∈ Icc 0 t := by
    rcases hek : e2 k with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simpa [s2, hek] using hs i hi
  have hsq_eq (ω : Ω) : (∏ i ∈ S, ξ (s i) ω) ^ 2 = ∏ k : Fin (2 * r), ξ (s2 k) ω := by
    dsimp only [s2]
    rw [e2.prod_comp (fun p : S ⊕ S ↦ ξ (s (Sum.elim Subtype.val Subtype.val p)) ω),
      Fintype.prod_sum_type]
    simp_rw [Sum.elim_inl, Sum.elim_inr, ← Finset.prod_coe_sort S (fun i ↦ ξ (s i) ω), sq]
  have hint_sq : Integrable (fun ω ↦ (∏ i ∈ S, ξ (s i) ω) ^ 2) P := by
    simp_rw [hsq_eq]; exact integrable_prod_of_isGaussianProcess hξ (2 * r) Finset.univ s2
  have hcov_bd {u v : ℝ} (hu : u ∈ Icc 0 t) (hv : v ∈ Icc 0 t) :
      |∫ ω, ξ u ω * ξ v ω ∂P| ≤ c0 := by
    have h := hR₀ ‖∫ ω, ξ u ω * ξ v ω ∂P‖ ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at h
    linarith [le_max_left R₀ 0]
  have hsq_bd : (∫ ω, (∏ i ∈ S, ξ (s i) ω) ^ 2 ∂P) ≤ (2 * c0) ^ r * (r ! : ℝ) := by
    simp_rw [hsq_eq]
    rw [integral_prod_of_isCenteredGaussianProcess hξ hmean (2 * r) Finset.univ s2,
      wickPairingWeight_def]
    let R2 (u v : ℝ) : ℝ := ∫ ω, ξ u ω * ξ v ω ∂P
    have hR2_sym (u v : ℝ) : R2 u v = R2 v u := by dsimp only [R2]; simp_rw [mul_comm]
    change (∑ x ∈ Finset.univ.filter
        (fun P' : Finpartition (Finset.univ : Finset (Fin (2 * r))) ↦ P'.IsPairing),
        ∏ B ∈ x.parts, pairBlockWeight (fun k l ↦ R2 (s2 k) (s2 l)) B) ≤ _
    let PF := Finset.univ.filter
      fun P' : Finpartition (Finset.univ : Finset (Fin (2 * r))) ↦ P'.IsPairing
    have hc0_nn : 0 ≤ c0 := by positivity
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ PF).trans ?_)
    have hp_bd : ∀ P' ∈ PF,
        |∏ B ∈ P'.parts, pairBlockWeight (fun k l ↦ R2 (s2 k) (s2 l)) B| ≤ c0 ^ r := by
      intro P' hP'
      have hP : P'.IsPairing := (Finset.mem_filter.mp hP').2
      have hcard_p : P'.parts.card = r := by
        have := Finpartition.sum_card_parts P'
        rw [Finset.sum_congr rfl fun B hB ↦ Finpartition.isPairing_iff.mp hP _ hB, Finset.sum_const,
          smul_eq_mul, Finset.card_univ, Fintype.card_fin] at this; omega
      have hB_bd : ∀ B ∈ P'.parts, |pairBlockWeight (fun k l ↦ R2 (s2 k) (s2 l)) B| ≤ c0 := by
        intro B hB
        let hb := Finpartition.isPairing_iff.mp hP _ hB
        conv_lhs => rw [pair_eq_pairMin_pairMax hb]
        rw [pairBlockWeight_pair (pairMin_lt_pairMax hb).ne (hR2_sym _ _)]
        exact hcov_bd (hs2_mem _) (hs2_mem _)
      rw [Finset.abs_prod]; conv_rhs => rw [← hcard_p]
      clear hcard_p; revert hB_bd
      induction P'.parts using Finset.induction_on with
      | empty => intro _; simp
      | @insert B s hBs ih =>
        intro hB_bd; rw [Finset.prod_insert hBs, Finset.card_insert_of_notMem hBs, pow_succ']
        exact mul_le_mul (hB_bd B (Finset.mem_insert_self B s))
          (ih fun B' hB' ↦ hB_bd B' (Finset.mem_insert_of_mem hB'))
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hc0_nn
    have hcard_f : PF.card ≤ 2 ^ r * r ! := by
      dsimp only [PF]; rw [Finpartition.card_filter_isPairing]
      simp only [Finset.card_univ, Fintype.card_fin, even_two_mul, ite_true]
      exact doubleFactorial_two_mul_sub_one_le r
    calc ∑ P' ∈ PF, |∏ B ∈ P'.parts, pairBlockWeight (fun k l ↦ R2 (s2 k) (s2 l)) B|
        ≤ ∑ _P' ∈ PF, c0 ^ r := Finset.sum_le_sum hp_bd
      _ = (PF.card : ℝ) * c0 ^ r := by simp
      _ ≤ ((2 ^ r * r ! : ℕ) : ℝ) * c0 ^ r := by gcongr
      _ = (2 * c0) ^ r * (r ! : ℝ) := by push_cast; rw [mul_pow]; ring
  let a : ℝ := Real.sqrt ((2 * c0) ^ r * (r ! : ℝ))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (mul_pos
    (pow_pos (by linarith [le_max_right R₀ 0]) r) (Nat.cast_pos.mpr (Nat.factorial_pos r)))
  have hpt (ω : Ω) : ‖∏ i ∈ S, ξ (s i) ω‖ ≤ ((∏ i ∈ S, ξ (s i) ω) ^ 2 + a ^ 2) / (2 * a) := by
    rw [Real.norm_eq_abs, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|∏ i ∈ S, ξ (s i) ω| - a), sq_abs (∏ i ∈ S, ξ (s i) ω)]
  calc (∫ ω, ‖∏ i ∈ S, ξ (s i) ω‖ ∂P)
      ≤ ∫ ω, ((∏ i ∈ S, ξ (s i) ω) ^ 2 + a ^ 2) / (2 * a) ∂P :=
        integral_mono (integrable_prod_of_isGaussianProcess hξ n S s).norm
          ((hint_sq.add (integrable_const _)).div_const _) hpt
    _ = ((∫ ω, (∏ i ∈ S, ξ (s i) ω) ^ 2 ∂P) + a ^ 2) / (2 * a) := by
        rw [integral_div, integral_add hint_sq (integrable_const _), integral_const,
          probReal_univ, one_smul]
    _ ≤ (a ^ 2 + a ^ 2) / (2 * a) := by gcongr; rw [Real.sq_sqrt (by positivity)]; exact hsq_bd
    _ = a := by field_simp; ring

private lemma summable_integral_norm_dysonTermLeft {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ξ : ℝ → Ω → ℝ}
    (hξ : IsGaussianProcess ξ P) (hmean : ∀ u, ∫ ω, ξ u ω ∂P = 0)
    (hξ_cont : ∀ ω, Continuous (ξ · ω)) (hξ_meas : Measurable (Function.uncurry ξ))
    (hcov_cont : Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P))
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ n, Integrable (fun ω ↦ dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t) P) ∧
      Summable (fun n ↦ ∫ ω, ‖dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t‖ ∂P) := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hp (n : ℕ) := integrableOn_timeOrderedProduct_gaussian_prod hC hV hξ hmean hξ_meas
    hcov_cont n t
  have heq (n : ℕ) : (fun ω ↦ dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t) =
      fun ω ↦ ∫ s in orderedTimeSimplex n t,
        timeOrderedProduct (multiplicativeNoiseOp C V (ξ · ω)) n s :=
    funext fun ω ↦ dysonTermLeft_eq_setIntegral_orderedTimeSimplex
      (continuous_multiplicativeNoiseOp hC hV (hξ_cont ω)) n ht
  have hint (n : ℕ) :
      Integrable (fun ω ↦ dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t) P := by
    rw [heq n]; exact (hp n).integral_prod_left
  refine ⟨hint, ?_⟩
  obtain ⟨c0, hc0, habs_bd⟩ := exists_bound_integral_abs_prod_gaussian hξ hmean hcov_cont t
  obtain ⟨MC, hMC1, hC_bd⟩ := exists_bound_compact_norm_wn hC t
  obtain ⟨MV, _, hV_bd⟩ := exists_bound_compact_norm_wn hV t
  let M : ℝ := max MC MV
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left MC MV)
  let c1 : ℝ := max ‖(1 : B)‖ 1
  let Y : ℝ := 32 * M ^ 2 * c0 * t ^ 2
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_two.mul_left (c1 * Real.sqrt (Real.exp Y)))
  have hswap : ∫ ω, ‖dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t‖ ∂P ≤
      ∫ s in orderedTimeSimplex n t,
        ∫ ω, ‖timeOrderedProduct (multiplicativeNoiseOp C V (ξ · ω)) n s‖ ∂P := by
    rw [← integral_integral_swap (hp n).norm]
    refine integral_mono (hint n).norm (hp n).norm.integral_prod_left fun ω ↦ ?_
    rw [congrFun (heq n) ω]; exact norm_integral_le_integral_norm _
  have hs_bd : ∀ s ∈ orderedTimeSimplex n t,
      (∫ ω, ‖timeOrderedProduct (multiplicativeNoiseOp C V (ξ · ω)) n s‖ ∂P) ≤
        (2 : ℝ) ^ n * (Real.sqrt ((2 * c0) ^ n * (n ! : ℝ)) * (c1 * M ^ n)) := by
    intro s hs
    have hpt (ω : Ω) : ‖timeOrderedProduct (multiplicativeNoiseOp C V (ξ · ω)) n s‖ ≤
        ∑ S : Finset (Fin n), ‖∏ i ∈ S, ξ (s i) ω‖ * (c1 * M ^ n) := by
      rw [timeOrderedProduct_multiplicativeNoiseOp_eq_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (by
        simpa [c1, max_self] using norm_opClusterWord_le_const hM_nn hM_nn n S s
          (fun i ↦ (hC_bd _ (hs.1 i)).trans (le_max_left _ _))
          (fun i ↦ (hV_bd _ (hs.1 i)).trans (le_max_right _ _))) (norm_nonneg _)
    have hint_s (S : Finset (Fin n)) :=
      (integrable_prod_of_isGaussianProcess hξ n S s).norm.mul_const (c1 * M ^ n)
    have hle1 : (∫ ω, ‖timeOrderedProduct (multiplicativeNoiseOp C V (ξ · ω)) n s‖ ∂P) ≤
        ∑ S : Finset (Fin n), (∫ ω, ‖∏ i ∈ S, ξ (s i) ω‖ ∂P) * (c1 * M ^ n) := by
      refine (integral_mono
        (((integrable_finsetSum _ fun S _ ↦
          (integrable_prod_of_isGaussianProcess hξ n S s).smul_const _).congr
          (ae_of_all _ fun ω ↦
            (timeOrderedProduct_multiplicativeNoiseOp_eq_sum C V (ξ · ω) n s).symm))).norm
        (integrable_finsetSum _ fun S _ ↦ hint_s S) hpt).trans_eq ?_
      rw [integral_finsetSum _ fun S _ ↦ hint_s S]
      exact Finset.sum_congr rfl fun S _ ↦ integral_mul_const _ _
    refine hle1.trans ?_
    calc ∑ S : Finset (Fin n), (∫ ω, ‖∏ i ∈ S, ξ (s i) ω‖ ∂P) * (c1 * M ^ n)
        ≤ ∑ _S : Finset (Fin n),
            Real.sqrt ((2 * c0) ^ n * (n ! : ℝ)) * (c1 * M ^ n) := by
          refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hr_le : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
          exact (habs_bd n S s fun i _ ↦ hs.1 i).trans (Real.sqrt_le_sqrt (mul_le_mul
            (pow_le_pow_right₀ (by linarith) hr_le) (Nat.cast_le.mpr (Nat.factorial_le hr_le))
            (by positivity) (by positivity)))
      _ = (2 : ℝ) ^ n * (Real.sqrt ((2 * c0) ^ n * (n ! : ℝ)) * (c1 * M ^ n)) := by simp
  have h1 := setIntegral_mono_on (hp n).norm.integral_prod_right
    (integrableOn_const (hs := (isCompact_orderedTimeSimplex n t).measure_lt_top.ne))
    (measurableSet_orderedTimeSimplex n t) hs_bd
  rw [setIntegral_const, measureReal_orderedTimeSimplex n ht, smul_eq_mul] at h1
  refine (hswap.trans h1).trans ?_
  have hn_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsq_in : (4 * M * t) ^ n * Real.sqrt ((2 * c0) ^ n * (n ! : ℝ)) / (n ! : ℝ) =
      Real.sqrt (Y ^ n / (n ! : ℝ)) := by
    have hpow : ((4 * M * t) ^ n) ^ 2 * ((2 * c0) ^ n * (n ! : ℝ)) / (n ! : ℝ) ^ 2 =
        Y ^ n / (n ! : ℝ) := by
      dsimp only [Y]
      rw [show ((4 * M * t) ^ n) ^ 2 * ((2 * c0) ^ n * (n ! : ℝ)) =
          (32 * M ^ 2 * c0 * t ^ 2) ^ n * (n ! : ℝ) by
        rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_assoc, ← mul_pow]; ring]
      field_simp
    rw [← hpow, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), Real.sqrt_sq hn_pos.le]
  have hrew : (t ^ n / (n ! : ℝ)) *
      ((2 : ℝ) ^ n * (Real.sqrt ((2 * c0) ^ n * (n ! : ℝ)) * (c1 * M ^ n))) =
      c1 * Real.sqrt (Y ^ n / (n ! : ℝ)) * (1 / 2 : ℝ) ^ n := by
    calc (t ^ n / (n ! : ℝ)) *
          ((2 : ℝ) ^ n * (Real.sqrt ((2 * c0) ^ n * (n ! : ℝ)) * (c1 * M ^ n)))
        = c1 * ((2 * M * t) ^ n * Real.sqrt ((2 * c0) ^ n * (n ! : ℝ)) / (n ! : ℝ)) := by
          rw [mul_pow, mul_pow]; ring
      _ = c1 * (((4 * M * t) ^ n * (1 / 2 : ℝ) ^ n) *
          Real.sqrt ((2 * c0) ^ n * (n ! : ℝ)) / (n ! : ℝ)) := by
          rw [show (4 * M * t) ^ n * (1 / 2 : ℝ) ^ n = (2 * M * t) ^ n by rw [← mul_pow]; ring]
      _ = c1 * Real.sqrt (Y ^ n / (n ! : ℝ)) * (1 / 2 : ℝ) ^ n := by
          rw [← hsq_in]; ring
  rw [hrew]
  have hY : Real.sqrt (Y ^ n / (n ! : ℝ)) ≤ Real.sqrt (Real.exp Y) :=
    Real.sqrt_le_sqrt (Real.pow_div_factorial_le_exp Y (by dsimp [Y]; positivity) n)
  gcongr

private lemma hasSum_dysonSeriesLeft_noise {Ω B : Type*} {C V : ℝ → B} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] (hC : Continuous C) (hV : Continuous V)
    {ξ : ℝ → Ω → ℝ} (hξ_cont : ∀ ω, Continuous (ξ · ω)) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    HasSum (fun n ↦ dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t)
      (TauCeti.dysonSeriesLeft (multiplicativeNoiseOp C V (ξ · ω)) t) := by
  simpa [← dysonTermLeft_eq_setIntegral_orderedTimeSimplex
    (continuous_multiplicativeNoiseOp hC hV (hξ_cont ω)) _ ht] using
    hasSum_dysonSeriesLeft_orderedTimeSimplex
      (continuous_multiplicativeNoiseOp hC hV (hξ_cont ω)) ht

/-- **Bochner Integrability of the Random Picard–Dyson Propagator**: for `0 ≤ t`, continuous
`C, V : ℝ → B`, and a centered Gaussian process `ξ` with continuous sample paths, jointly
measurable evaluation, and continuous covariance, the full random propagator
`ω ↦ TauCeti.dysonSeriesLeft (multiplicativeNoiseOp C V (ξ · ω)) t` is Bochner integrable. -/
theorem integrable_dysonSeriesLeft_multiplicativeNoiseOp {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ξ : ℝ → Ω → ℝ}
    (hξ : IsGaussianProcess ξ P) (hmean : ∀ u, ∫ ω, ξ u ω ∂P = 0)
    (hξ_cont : ∀ ω, Continuous (ξ · ω)) (hξ_meas : Measurable (Function.uncurry ξ))
    (hcov_cont : Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P))
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ TauCeti.dysonSeriesLeft (multiplicativeNoiseOp C V (ξ · ω)) t) P := by
  obtain ⟨hint, hsum⟩ := summable_integral_norm_dysonTermLeft hC hV hξ hmean hξ_cont hξ_meas
    hcov_cont ht
  have hhas := hasSum_dysonSeriesLeft_noise hC hV hξ_cont ht
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ (hint n).1)
    (ae_of_all _ fun ω ↦ (hhas ω).tendsto_sum_nat), ?_⟩
  change (∫⁻ ω, ‖TauCeti.dysonSeriesLeft (multiplicativeNoiseOp C V (ξ · ω)) t‖ₑ ∂P) < ⊤
  simp_rw [fun ω ↦ (hhas ω).tsum_eq.symm]
  refine (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_lt ?_
  rw [lintegral_tsum fun n ↦ (hint n).1.eNorm]
  have heq_n (n : ℕ) : (∫⁻ ω, ‖dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t‖ₑ ∂P) =
      ‖∫ ω, ‖dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t‖ ∂P‖ₑ := by
    simp only [eNorm_eq_nnNorm]
    rw [lintegral_coe_eq_integral _ (hint n).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [coe_nnNorm]
  simp_rw [heq_n]
  exact lt_top_iff_ne_top.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum.abs))

/-- **Expectation-Series Interchange for the Random Picard–Dyson Propagator**: at every `0 ≤ t`,
`𝔼[TauCeti.dysonSeriesLeft (C + ξ V) t] = ∑' n, 𝔼[dysonTermLeft (C + ξ V) n t]`. -/
theorem integral_dysonSeriesLeft_multiplicativeNoiseOp_eq_tsum {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ξ : ℝ → Ω → ℝ}
    (hξ : IsGaussianProcess ξ P) (hmean : ∀ u, ∫ ω, ξ u ω ∂P = 0)
    (hξ_cont : ∀ ω, Continuous (ξ · ω)) (hξ_meas : Measurable (Function.uncurry ξ))
    (hcov_cont : Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, TauCeti.dysonSeriesLeft (multiplicativeNoiseOp C V (ξ · ω)) t ∂P) =
      ∑' n, ∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t ∂P := by
  obtain ⟨hint, hsum⟩ := summable_integral_norm_dysonTermLeft hC hV hξ hmean hξ_cont hξ_meas
    hcov_cont ht
  simp_rw [fun ω ↦ (hasSum_dysonSeriesLeft_noise hC hV hξ_cont ht ω).tsum_eq.symm]
  exact (integral_tsum_of_summable_integral_norm hint hsum).symm

end GaussianPropagatorInterchange

end Papers.arxiv_2202_11223
