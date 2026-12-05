module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Aldous, Alice Contat, Nicolas Curien,
   Olivier Hénard, "Parking on the infinite binary tree", arXiv:2205.15932,
   https://arxiv.org/abs/2205.15932, DOI: https://doi.org/10.1007/s00440-023-01189-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15932.WhiteClusterLaw

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith
import TauCeti.Probability.Independence.InfinitePi

/-!
# Survival and Infinitely Many Disjoint Infinite White Void Clusters

Establishes the exact root infinite-white-cluster probability formula
`P(IsVoid ω [] ∧ (whiteCluster ω []).Infinite) = voidProb μ * gwSurvivalProb
(whiteClusterOffspring μ)`, positivity whenever `1 / 2 < voidProb μ`, and the almost-sure
existence of infinitely many pairwise disjoint infinite white void clusters via an explicit
spine-barrier independence construction and the second Borel–Cantelli lemma.

## Main declarations

* `Papers.arxiv_2205_15932.measureReal_isVoid_and_infinite_whiteCluster`,
  `measureReal_isVoid_and_infinite_whiteCluster_pos`: exact survival probability and positivity
  for the root white void cluster when `1 / 2 < voidProb μ`.
* `Papers.arxiv_2205_15932.ae_infinite_disjoint_infinite_whiteClusters`,
  `ae_subcritical_no_black_and_infinite_whiteClusters`: almost-sure existence of infinitely many
  pairwise disjoint infinite white clusters whenever `μ({0}) < 1` and `1 / 2 < voidProb μ`, and in
  particular simultaneously with the absence of infinite black clusters in the subcritical and
  critical `(⋆)` regimes.

## Source correspondence

`ParkingBinary.tex` (`arXiv:2205.15932`): Section 1 (white
void clusters and Galton–Watson representation, lines 273–276) and Section `\label{sec:proba}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15932

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

private abbrev Cfg := List Bool → ℕ

/-! ### 1. Root White Cluster Survival Probability and Positivity -/

/-- Exact survival formula for the root white cluster: under `parkingMeasure μ`, the probability
that the root is void and belongs to an infinite white cluster equals
`voidProb μ * ProbabilityTheory.gwSurvivalProb (whiteClusterOffspring μ)`. -/
theorem measureReal_isVoid_and_infinite_whiteCluster {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hp0 : 0 < voidProb μ) :
    (parkingMeasure μ).real {ω | IsVoid ω [] ∧ (whiteCluster ω []).Infinite} =
      voidProb μ * ProbabilityTheory.gwSurvivalProb (whiteClusterOffspring μ) := by
  let P := parkingMeasure μ
  let V : Set Cfg := {ω | IsVoid ω []}
  let R : Set Cfg := {ω | ProbabilityTheory.HasInfiniteUlamHarrisRay (whiteTreeCfg ω)}
  have hV_eq : V = {ω : Cfg | parkingVisits ω [] = (0 : ℕ∞)} := by
    ext ω; simp [V, isVoid_def]
  have hV_real : P.real V = voidProb μ := by
    rw [voidProb_def, visitProb_def, hV_eq, Nat.cast_zero]
  have hEq : {ω : Cfg | IsVoid ω [] ∧ (whiteCluster ω []).Infinite} = V ∩ R := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_inter_iff, V, R]
    exact ⟨fun ⟨h0, hinf⟩ ↦ ⟨h0, (infinite_whiteCluster_nil_iff h0).mp hinf⟩,
      fun ⟨h0, hray⟩ ↦ ⟨h0, (infinite_whiteCluster_nil_iff h0).mpr hray⟩⟩
  have hP0_ne : P V ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hV_real
    linarith
  have hcond : P (V ∩ R) = P V * (P[| V]) R := by
    rw [cond_apply (measurableSet_isVoid []), ← mul_assoc,
      ENNReal.mul_inv_cancel hP0_ne (measure_ne_top P V), one_mul]
  rw [hEq, measureReal_def, hcond, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    hV_real, condWhiteLaw_real_hasInfiniteUlamHarrisRay hp0]

/-- Positivity of root infinite white cluster probability whenever `1 / 2 < voidProb μ`. -/
theorem measureReal_isVoid_and_infinite_whiteCluster_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hp0 : 1 / 2 < voidProb μ) :
    0 < (parkingMeasure μ).real {ω | IsVoid ω [] ∧ (whiteCluster ω []).Infinite} := by
  have hp0_pos : 0 < voidProb μ := by linarith
  rw [measureReal_isVoid_and_infinite_whiteCluster hp0_pos]
  exact mul_pos hp0_pos (gwSurvivalProb_whiteClusterOffspring hp0).2

/-! ### 2. Infinitely Many Pairwise Disjoint Infinite White Clusters -/

private def spineBarrier (j : ℕ) : List Bool := List.replicate j true ++ [false]
private def spineRoot (j : ℕ) : List Bool := spineBarrier j ++ [false]

private def spineCoord : ℕ × Option (List Bool) → List Bool
  | (j, none) => spineBarrier j
  | (j, some w) => spineRoot j ++ w

private lemma spineBarrier_getElem?_self (j : ℕ) : (spineBarrier j)[j]? = some false := by
  simp [spineBarrier]

private lemma spineBarrier_getElem?_of_lt {j k : ℕ} (hjk : j < k) :
    (spineBarrier k)[j]? = some true := by
  have hlen : j < (List.replicate k true).length := by simpa using hjk
  rw [spineBarrier, List.getElem?_append_left hlen, List.getElem?_replicate]
  simp [hjk]

private lemma spineRoot_getElem?_self (j : ℕ) : (spineRoot j)[j]? = some false := by
  have hlen : j < (spineBarrier j).length := by simp [spineBarrier]
  rw [spineRoot, List.getElem?_append_left hlen, spineBarrier_getElem?_self]

private lemma spineRoot_getElem?_of_lt {j k : ℕ} (hjk : j < k) :
    (spineRoot k)[j]? = some true := by
  have hlen : j < (spineBarrier k).length := by simp [spineBarrier]; omega
  rw [spineRoot, List.getElem?_append_left hlen, spineBarrier_getElem?_of_lt hjk]

private lemma spineCoord_getElem?_self (j : ℕ) (o : Option (List Bool)) :
    (spineCoord (j, o))[j]? = some false := by
  cases o with
  | none => exact spineBarrier_getElem?_self j
  | some w =>
    have hlen : j < (spineRoot j).length := by simp [spineRoot, spineBarrier]
    rw [spineCoord, List.getElem?_append_left hlen, spineRoot_getElem?_self]

private lemma spineCoord_getElem?_of_lt {j k : ℕ} (hjk : j < k) (o : Option (List Bool)) :
    (spineCoord (k, o))[j]? = some true := by
  cases o with
  | none => exact spineBarrier_getElem?_of_lt hjk
  | some w =>
    have hlen : j < (spineRoot k).length := by simp [spineRoot, spineBarrier]; omega
    rw [spineCoord, List.getElem?_append_left hlen, spineRoot_getElem?_of_lt hjk]

private lemma spineCoord_injective : Function.Injective spineCoord := by
  rintro ⟨j₁, o₁⟩ ⟨j₂, o₂⟩ h
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have h1 := spineCoord_getElem?_self j₁ o₁
      have h2 := spineCoord_getElem?_of_lt hlt o₂
      rw [h, h2] at h1; cases h1
    · rfl
    · have h1 := spineCoord_getElem?_of_lt hgt o₁
      have h2 := spineCoord_getElem?_self j₂ o₂
      rw [h, h2] at h1; cases h1
  subst hj
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some w =>
      have hl := congrArg List.length h
      simp [spineCoord, spineRoot, spineBarrier] at hl
  | some w₁ =>
    cases o₂ with
    | none =>
      have hl := congrArg List.length h
      simp [spineCoord, spineRoot, spineBarrier] at hl
    | some w₂ =>
      simp only [spineCoord] at h
      exact congrArg (j₁, some ·) (List.append_cancel_left h)

private lemma not_isVoid_of_one_le {ω : Cfg} {u : List Bool} (hu : 1 ≤ ω u) : ¬IsVoid ω u := by
  intro hvoid
  have hle : (ω u : ℕ∞) ≤ parkingVisits ω u := by
    rw [parkingVisits_def, ← parkingVisitsTrunc_of_length_eq ω (rfl : u.length = u.length)]
    exact le_iSup (fun n ↦ (parkingVisitsTrunc n ω u : ℕ∞)) u.length
  rw [isVoid_def] at hvoid
  rw [hvoid] at hle
  norm_cast at hle
  omega

private lemma disjoint_whiteCluster_spineRoot {ω : Cfg} {j k : ℕ} (hjk : j ≠ k)
    (hj : 1 ≤ ω (spineBarrier j)) (hk : 1 ≤ ω (spineBarrier k)) :
    Disjoint (whiteCluster ω (spineRoot j)) (whiteCluster ω (spineRoot k)) := by
  refine Set.disjoint_left.mpr fun v hvj hvk ↦ ?_
  have hprej : spineRoot j <+: v :=
    prefix_of_mem_whiteCluster_of_not_isVoid (not_isVoid_of_one_le hj) false hvj
  have hprek : spineRoot k <+: v :=
    prefix_of_mem_whiteCluster_of_not_isVoid (not_isVoid_of_one_le hk) false hvk
  rcases hprej with ⟨tj, htj⟩
  rcases hprek with ⟨tk, htk⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hvj' : v[j]? = some false := by
      have hlen : j < (spineRoot j).length := by simp [spineRoot, spineBarrier]
      rw [← htj, List.getElem?_append_left hlen, spineRoot_getElem?_self]
    have hvk' : v[j]? = some true := by
      have hlen : j < (spineRoot k).length := by simp [spineRoot, spineBarrier]; omega
      rw [← htk, List.getElem?_append_left hlen, spineRoot_getElem?_of_lt hlt]
    rw [hvj'] at hvk'; cases hvk'
  · have hvj' : v[k]? = some true := by
      have hlen : k < (spineRoot j).length := by simp [spineRoot, spineBarrier]; omega
      rw [← htj, List.getElem?_append_left hlen, spineRoot_getElem?_of_lt hgt]
    have hvk' : v[k]? = some false := by
      have hlen : k < (spineRoot k).length := by simp [spineRoot, spineBarrier]
      rw [← htk, List.getElem?_append_left hlen, spineRoot_getElem?_self]
    rw [hvj'] at hvk'; cases hvk'

private noncomputable def spinePairEquiv : (Option (List Bool) → ℕ) ≃ᵐ (ℕ × Cfg) where
  toFun f := (f none, fun w ↦ f (some w))
  invFun p := Option.elim' p.1 p.2
  left_inv f := by ext (_ | _) <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun :=
    (measurable_pi_apply none).prodMk (measurable_pi_iff.mpr fun w ↦ measurable_pi_apply (some w))
  measurable_invFun := measurable_pi_iff.mpr fun
    | none => measurable_fst
    | some w => (measurable_pi_apply w).comp measurable_snd

private lemma infinitePi_option_map_spinePairEquiv (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : Option (List Bool) ↦ μ)).map spinePairEquiv =
      μ.prod (parkingMeasure μ) := by
  let Q := Measure.infinitePi (fun _ : Option (List Bool) ↦ μ)
  let e : Unit → Option (List Bool) := fun _ ↦ none
  let g : List Bool → Option (List Bool) := some
  let pairMap : (Option (List Bool) → ℕ) → (Unit → ℕ) × Cfg :=
    fun f ↦ (fun a : Unit ↦ f (e a), fun w : List Bool ↦ f (g w))
  let headEquiv : (Unit → ℕ) ≃ᵐ ℕ := MeasurableEquiv.piUnique fun _ : Unit ↦ ℕ
  have hg : Function.Injective g := Option.some_injective _
  have heg : Disjoint (Set.range e) (Set.range g) :=
    Set.disjoint_left.mpr fun _ ⟨_, he⟩ ⟨_, hg'⟩ ↦ by cases he.trans hg'.symm
  have hm_pairMap : Measurable pairMap :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hcomp : (spinePairEquiv : (Option (List Bool) → ℕ) → ℕ × Cfg) =
      Prod.map headEquiv id ∘ pairMap := by
    ext f <;> rfl
  have hQ_e : (Q.map fun f (a : Unit) ↦ f (e a)).map headEquiv = μ := by
    rw [Measure.map_map headEquiv.measurable
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply none),
      show ((headEquiv : (Unit → ℕ) → ℕ) ∘ fun f (a : Unit) ↦ f (e a)) =
        fun f : Option (List Bool) → ℕ ↦ f none by funext f; rfl]
    exact (measurePreserving_eval_infinitePi (fun _ : Option (List Bool) ↦ μ) none).map_eq
  change Q.map spinePairEquiv = μ.prod (parkingMeasure μ)
  rw [hcomp, ← Measure.map_map (headEquiv.measurable.prodMap measurable_id) hm_pairMap]
  dsimp only [Q]
  rw [show pairMap =
        fun (x : Option (List Bool) → ℕ) ↦ (fun a ↦ x (e a), fun b ↦ x (g b)) from rfl,
    TauCeti.Probability.infinitePi_map_pair_comp (fun _ : Option (List Bool) ↦ μ) hg heg,
    ← Measure.map_prod_map _ _ headEquiv.measurable measurable_id,
    Measure.map_id, hQ_e, parkingMeasure_def]

private lemma parkingMeasure_map_spineSeq (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (parkingMeasure μ).map
        (fun ω (j : ℕ) ↦ (ω (spineBarrier j), binShift (spineRoot j) ω)) =
      Measure.infinitePi (fun _ : ℕ ↦ μ.prod (parkingMeasure μ)) := by
  let Z : Cfg → ℕ → Option (List Bool) → ℕ := fun ω j o ↦ ω (spineCoord (j, o))
  let applyPair : (ℕ → Option (List Bool) → ℕ) → ℕ → ℕ × Cfg := fun f j ↦ spinePairEquiv (f j)
  have hmZ : Measurable Z :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun o ↦ measurable_pi_apply _
  have hm_pair : Measurable (fun ω : Cfg ↦ fun p : ℕ × Option (List Bool) ↦ ω (spineCoord p)) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _
  have hZ_eq : (parkingMeasure μ).map Z =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : Option (List Bool) ↦ μ)) := by
    rw [show Z = (MeasurableEquiv.curry ℕ (Option (List Bool)) ℕ) ∘
        fun ω p ↦ ω (spineCoord p) from rfl,
      ← Measure.map_map (MeasurableEquiv.measurable _) hm_pair,
      parkingMeasure_def, Measure.map_infinitePi_infinitePi_of_inj spineCoord_injective,
      show (fun _ : ℕ × Option (List Bool) ↦ μ) =
        fun p ↦ (fun _ : ℕ ↦ fun _ : Option (List Bool) ↦ μ) p.1 p.2 from rfl,
      Measure.infinitePi_map_curry (fun _ : ℕ ↦ fun _ : Option (List Bool) ↦ μ)]
  have heq : (fun ω (j : ℕ) ↦ (ω (spineBarrier j), binShift (spineRoot j) ω)) = applyPair ∘ Z := by
    funext ω j
    exact Prod.ext rfl (by ext w; simp [applyPair, spinePairEquiv, Z, spineCoord, binShift_apply])
  have hm_apply : Measurable applyPair :=
    measurable_pi_iff.mpr fun j ↦ spinePairEquiv.measurable.comp (measurable_pi_apply j)
  rw [heq, ← Measure.map_map hm_apply hmZ, hZ_eq,
    Measure.infinitePi_map_pi _ fun _ ↦ spinePairEquiv.measurable,
    infinitePi_option_map_spinePairEquiv]

/-- Almost sure existence of infinitely many pairwise disjoint infinite white void clusters
whenever `μ({0}) < 1` and `1 / 2 < voidProb μ`. -/
theorem ae_infinite_disjoint_infinite_whiteClusters {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ0 : μ.real {0} < 1) (hp0 : 1 / 2 < voidProb μ) :
    ∀ᵐ ω ∂parkingMeasure μ, ∃ v : ℕ → List Bool,
      (∀ n : ℕ, IsVoid ω (v n) ∧ (whiteCluster ω (v n)).Infinite) ∧
      Pairwise fun m n ↦ Disjoint (whiteCluster ω (v m)) (whiteCluster ω (v n)) := by
  let P := parkingMeasure μ
  let B₀ : Set Cfg :=
    {η | IsVoid η [] ∧ ProbabilityTheory.HasInfiniteUlamHarrisRay (whiteTreeCfg η)}
  let E : ℕ → Set Cfg := fun j ↦ {ω | 1 ≤ ω (spineBarrier j) ∧ binShift (spineRoot j) ω ∈ B₀}
  let Ψ : Cfg → ℕ → ℕ × Cfg := fun ω j ↦ (ω (spineBarrier j), binShift (spineRoot j) ω)
  have hmB₀ : MeasurableSet B₀ :=
    (measurableSet_isVoid []).inter (measurable_whiteTreeCfg measurableSet_hasInfiniteUlamHarrisRay)
  have hmΨ : Measurable Ψ := measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply (spineBarrier j)).prodMk (measurable_binShift (spineRoot j))
  have hmE : ∀ j : ℕ, MeasurableSet (E j) := fun j ↦
    ((measurable_pi_apply (spineBarrier j)) measurableSet_Ici).inter
      ((measurable_binShift (spineRoot j)) hmB₀)
  have hpre_biInter (s : Finset ℕ) :
      (⋂ j ∈ s, E j) = Ψ ⁻¹' ((s : Set ℕ).pi fun _ ↦ (Ici 1 ×ˢ B₀)) := by
    ext ω; simp [E, Ψ]
  have hbiInter (s : Finset ℕ) : P (⋂ j ∈ s, E j) = ∏ _ ∈ s, (μ.prod P) (Ici 1 ×ˢ B₀) := by
    rw [hpre_biInter s, ← Measure.map_apply hmΨ (.pi s.countable_toSet fun _ _ ↦
        measurableSet_Ici.prod hmB₀),
      parkingMeasure_map_spineSeq μ,
      Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Ici.prod hmB₀]
  have hEj (j : ℕ) : P (E j) = (μ.prod P) (Ici 1 ×ˢ B₀) := by
    simpa using hbiInter {j}
  have hE_indep : ProbabilityTheory.iIndepSet E P :=
    (ProbabilityTheory.iIndepSet_iff_meas_biInter hmE).mpr fun s ↦ by
      rw [hbiInter s]; exact Finset.prod_congr rfl fun j _ ↦ (hEj j).symm
  have hB₀_eq : B₀ = {η | IsVoid η [] ∧ (whiteCluster η []).Infinite} := by
    ext η; simp only [B₀, Set.mem_ofPred_eq]
    exact and_congr_right fun hη ↦ (infinite_whiteCluster_nil_iff hη).symm
  have hB₀_pos : 0 < P B₀ := by
    have hr : 0 < P.real B₀ := by
      rw [hB₀_eq]
      exact measureReal_isVoid_and_infinite_whiteCluster_pos hp0
    exact ENNReal.toReal_pos_iff.mp hr |>.1
  have hμ_ge1_pos : 0 < μ (Ici 1) := by
    have hcompl : ({0} : Set ℕ)ᶜ = Ici 1 := by ext k; simp; omega
    have hr : 0 < μ.real (Ici 1) := by
      rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_singleton 0)]
      linarith
    exact ENNReal.toReal_pos_iff.mp hr |>.1
  have hc_pos : 0 < (μ.prod P) (Ici 1 ×ˢ B₀) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hμ_ge1_pos.ne' hB₀_pos.ne'
  have htsum : (∑' j : ℕ, P (E j)) = ∞ := by
    simp_rw [hEj]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hc_pos.ne'
  have hlim : P (limsup E atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hmE hE_indep htsum
  have hmLim : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact .iInter fun n ↦ .iUnion fun k ↦ .iUnion fun _ ↦ hmE k
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup E atTop := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hmLim).mpr hlim
  filter_upwards [hae] with ω hω
  have hfreq : ∀ n : ℕ, ∃ j ≥ n, ω ∈ E j := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    simpa only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion,
      exists_prop] using hω
  classical
  let ι : ℕ → ℕ := Nat.rec (Nat.find (hfreq 0)) fun _ prev ↦ Nat.find (hfreq (prev + 1))
  have hι_mem (n : ℕ) : ω ∈ E (ι n) := by
    cases n with
    | zero => exact (Nat.find_spec (hfreq 0)).2
    | succ k => exact (Nat.find_spec (hfreq (ι k + 1))).2
  have hι_step (k : ℕ) : ι k < ι (k + 1) := by
    have hs := (Nat.find_spec (hfreq (ι k + 1))).1
    change ι k < Nat.find (hfreq (ι k + 1))
    omega
  have hι_inj : Function.Injective ι := (strictMono_nat_of_lt_succ hι_step).injective
  refine ⟨fun n ↦ spineRoot (ι n), fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · obtain ⟨_, hvoid', hray'⟩ := hι_mem n
    have hvoid_r : IsVoid ω (spineRoot (ι n)) := by
      simpa [isVoid_def, parkingVisits_binShift] using hvoid'
    have hinf_nil : (whiteCluster (binShift (spineRoot (ι n)) ω) []).Infinite :=
      (infinite_whiteCluster_nil_iff hvoid').mpr hray'
    exact ⟨hvoid_r, (hinf_nil.image (List.append_right_injective (spineRoot (ι n))).injOn).mono
      (whiteCluster_binShift_subset hvoid_r)⟩
  · exact disjoint_whiteCluster_spineRoot (fun heq ↦ hmn (hι_inj heq))
      (hι_mem m).1 (hι_mem n).1

/-- In the subcritical regime (including criticality) under `μ({0}) + μ({1}) < 1` and
`HasCriticalTime μ tc`, almost surely every black cluster is finite while simultaneously there
exist infinitely many pairwise disjoint infinite white void clusters. -/
theorem ae_subcritical_no_black_and_infinite_whiteClusters {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hμ : μ.real {0} + μ.real {1} < 1) {tc : ℝ}
    (hstar : HasCriticalTime μ tc) (hsub : IsSubcritical μ) :
    ∀ᵐ ω ∂parkingMeasure μ,
      (∀ u : List Bool, (blackCluster ω u).Finite) ∧
      ∃ v : ℕ → List Bool,
        (∀ n : ℕ, IsVoid ω (v n) ∧ (whiteCluster ω (v n)).Infinite) ∧
        Pairwise fun m n ↦ Disjoint (whiteCluster ω (v m)) (whiteCluster ω (v n)) := by
  have hμ0 : μ.real {0} < 1 := by
    have h1 : 0 ≤ μ.real {1} := measureReal_nonneg
    linarith
  have hp0 : 1 / 2 < voidProb μ := (half_lt_voidProb_of_isSubcritical hμ hstar hsub).1
  filter_upwards [no_infinite_black_cluster hμ hsub,
    ae_infinite_disjoint_infinite_whiteClusters hμ0 hp0] with ω hblack hwhite
  exact ⟨hblack, hwhite⟩

end Papers.arxiv_2205_15932
