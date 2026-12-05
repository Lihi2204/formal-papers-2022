module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Vasal, "A dynamic program to
   achieve capacity of multiple access channel with noiseless feedback", arXiv:2202.02320 (v1),
   https://arxiv.org/abs/2202.02320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02320.DirectedInfo

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Directed-Information Pentagon Inequalities, Compactness, and Hyperplane Duality

Formalizes Kramer's directed-information inner bound region (`Fact 1`, Eq. (8),
) of `arXiv:2202.02320v1`.

## Main results

- `stepDirectedInfoUser1_le_stepDirectedInfoSum`, `stepDirectedInfoUser2_le_stepDirectedInfoSum`,
  `directedInfoUser1_le_directedInfoSum`, `directedInfoUser2_le_directedInfoSum`,
  `directedInfoSum_le_directedInfoUser1_add_directedInfoUser2`,
  `exists_mem_directedRatePentagon_weightedRate_eq`.
- `isCompact_directedRateRegion`, `isCompact_directedInnerBoundRegion`,
  `directedInnerBoundRegion_downward_closed`.
- `dualInnerBoundRegion_subset_directedInnerBoundRegion`,
  `directedInnerBoundRegion_eq_dualInnerBoundRegion`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02320

section InfoTheoryHelpers

private lemma top_eq_inst (α : Type*) [Finite α] [m : MeasurableSpace α]
    [MeasurableSingletonClass α] : (⊤ : MeasurableSpace α) = m := by
  ext s; refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
  classical
  let _ := Fintype.ofFinite α
  rw [show s = ↑(Finset.univ.filter (· ∈ s)) by ext x; simp]; exact Finset.measurableSet _

private lemma measurable_of_finite {Ω S : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [MeasurableSpace S] (g : Ω → S) : Measurable g := fun t _ ↦ by
  classical
  let _ := Fintype.ofFinite Ω
  rw [show g ⁻¹' t = ↑(Finset.univ.filter fun ω ↦ g ω ∈ t) by ext ω; simp]
  exact Finset.measurableSet _

private lemma aem {Ω S : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace S] (g : Ω → S) (P : Measure Ω) : AEMeasurable g P :=
  (measurable_of_finite g).aemeasurable

private def mEquiv {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (e : α ≃ β) : α ≃ᵐ β :=
  ⟨e, measurable_of_finite _, measurable_of_finite _⟩

private lemma real_eq_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : Ω → Prop}
    {r : ℝ} (hqr : P.real {w | q w} = r) (hpq : ∀ w, p w ↔ q w) : P.real {w | p w} = r := by
  rwa [show {w | p w} = {w | q w} from Set.ext hpq]

private lemma condMutualInfoBase2_eq_div_log2 {Ω α β γ : Type*} [Finite Ω] [Fintype α]
    [Fintype β] [Fintype γ] [mΩ : MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [mα : MeasurableSpace α] [MeasurableSingletonClass α] [mβ : MeasurableSpace β]
    [MeasurableSingletonClass β] [mγ : MeasurableSpace γ] [MeasurableSingletonClass γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (p : PMF Ω) :
    @condMutualInfoBase2 Ω α β γ ⊤ _ _ _ ⊤ ⊤ ⊤ U V W (@PMF.toMeasure Ω ⊤ p) =
      condMutualInfoRVReal U V W p.toMeasure / Real.log 2 := by
  obtain rfl := top_eq_inst Ω; obtain rfl := top_eq_inst α
  obtain rfl := top_eq_inst β; obtain rfl := top_eq_inst γ; rfl

section CMIIdentities

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
  [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
  [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]

omit [MeasurableSingletonClass α] in
private lemma cmi_comp_equiv_left {α' : Type*} [Fintype α'] [MeasurableSpace α']
    [MeasurableSingletonClass α'] (e : α ≃ᵐ α') {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal (e ∘ U) V W P = condMutualInfoRVReal U V W P := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def, condEntropyRVReal_comp_equiv_left e hU hW]
  exact congrArg (_ - ·) (condEntropyRVReal_comp_equiv_left
    (e.prodCongr (MeasurableEquiv.refl β)) (hU.prodMk hV) hW)

private lemma cmi_comp_equiv_right {β' : Type*} [Fintype β'] [MeasurableSpace β']
    [MeasurableSingletonClass β'] (e : β ≃ᵐ β') {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    {P : Measure Ω} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U (e ∘ V) W P = condMutualInfoRVReal U V W P := by
  rw [condMutualInfoRVReal_comm hU (e.measurable.comp_aemeasurable hV) hW,
    cmi_comp_equiv_left e hV hU hW, condMutualInfoRVReal_comm hV hU hW]

private lemma cmi_chain_right {δ : Type*} [Fintype δ] [MeasurableSpace δ]
    [MeasurableSingletonClass δ] {U : Ω → α} {V₁ : Ω → β} {V₂ : Ω → γ} {W : Ω → δ}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV₁ : AEMeasurable V₁ P)
    (hV₂ : AEMeasurable V₂ P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U (fun ω ↦ (V₁ ω, V₂ ω)) W P =
      condMutualInfoRVReal U V₂ W P + condMutualInfoRVReal U V₁ (fun ω ↦ (V₂ ω, W ω)) P := by
  rw [condMutualInfoRVReal_eq_cond_sub hU (hV₁.prodMk hV₂) hW, condMutualInfoRVReal_eq_cond_sub hU
    hV₂ hW, condMutualInfoRVReal_eq_cond_sub hU hV₁ (hV₂.prodMk hW)]
  have ha := condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodAssoc hU
    ((hV₁.prodMk hV₂).prodMk hW)
  change condEntropyRVReal U (fun ω ↦ (V₁ ω, (V₂ ω, W ω))) P = _ at ha; rw [ha]; ring

private lemma cmi_chain_left {δ : Type*} [Fintype δ] [MeasurableSpace δ]
    [MeasurableSingletonClass δ] {U₁ : Ω → α} {U₂ : Ω → β} {V : Ω → γ} {W : Ω → δ}
    {P : Measure Ω} [IsFiniteMeasure P] (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal (fun ω ↦ (U₁ ω, U₂ ω)) V W P =
      condMutualInfoRVReal U₂ V W P + condMutualInfoRVReal U₁ V (fun ω ↦ (U₂ ω, W ω)) P := by
  rw [condMutualInfoRVReal_comm (hU₁.prodMk hU₂) hV hW, cmi_chain_right hV hU₁ hU₂ hW,
    condMutualInfoRVReal_comm hV hU₂ hW, condMutualInfoRVReal_comm hV hU₁ (hU₂.prodMk hW)]

private lemma cmi_cond_step_diff {δ : Type*} [Fintype δ] [MeasurableSpace δ]
    [MeasurableSingletonClass δ] {A : Ω → α} {B : Ω → β} {Y : Ω → γ} {C : Ω → δ}
    {P : Measure Ω} [IsFiniteMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hY : AEMeasurable Y P) (hC : AEMeasurable C P) :
    condMutualInfoRVReal A B (fun ω ↦ (Y ω, C ω)) P - condMutualInfoRVReal A B C P =
      condMutualInfoRVReal A Y (fun ω ↦ (B ω, C ω)) P +
        condMutualInfoRVReal B Y (fun ω ↦ (A ω, C ω)) P -
        condMutualInfoRVReal (fun ω ↦ (A ω, B ω)) Y C P := by
  have h1 := cmi_chain_right hA hB hY hC; have h2 := cmi_chain_right hA hY hB hC
  have h3 := cmi_chain_left hB hA hY hC
  have hR := cmi_comp_equiv_right (MeasurableEquiv.prodComm (α := γ) (β := β)) hA
    (hY.prodMk hB) hC
  have hL := cmi_comp_equiv_left (MeasurableEquiv.prodComm (α := β) (β := α))
    (hB.prodMk hA) hY hC
  change condMutualInfoRVReal A (fun ω ↦ (B ω, Y ω)) C P = _ at hR
  change condMutualInfoRVReal (fun ω ↦ (A ω, B ω)) Y C P = _ at hL
  rw [← hL] at h3; rw [← hR] at h2; linarith

private lemma cmi_eq_zero_of_law {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P)
    (h : ∀ x y z, P.real {w | U w = x ∧ V w = y ∧ W w = z} * P.real {w | W w = z} =
      P.real {w | U w = x ∧ W w = z} * P.real {w | V w = y ∧ W w = z}) :
    condMutualInfoRVReal U V W P = 0 :=
  (condMutualInfoRVReal_eq_zero_iff hU hV hW).mpr h

end CMIIdentities

end InfoTheoryHelpers

section TrajectoryMarginalization

private abbrev Traj (X₁ X₂ Y : Type*) (n : ℕ) := (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)

private lemma real_setOf_empty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : Ω → Prop}
    (h : ∀ w, ¬ p w) : P.real {w | p w} = 0 := by
  rw [show {w | p w} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]

private lemma sum_pmf_one {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, p a = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _), p.tsum_coe]

private lemma sum_toReal_pmf_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _, sum_pmf_one, ENNReal.toReal_one]

variable {X₁ X₂ Y : Type*}

private def prefixSeq {α : Type*} {n k : ℕ} (hk : k ≤ n) (w : Fin n → α) : Fin k → α :=
  fun j ↦ w ⟨j.val, j.isLt.trans_le hk⟩

private def prefixTriple {n k : ℕ} (hk : k ≤ n) (w : Traj X₁ X₂ Y n) : Traj X₁ X₂ Y k :=
  (prefixSeq hk w.1, prefixSeq hk w.2.1, prefixSeq hk w.2.2)

private def prefixCausalInputPair {n k : ℕ} (hk : k ≤ n)
    (q : CausalInputPair X₁ X₂ Y n) : CausalInputPair X₁ X₂ Y k where
  kernel₁ t := q.kernel₁ ⟨t.val, t.isLt.trans_le hk⟩
  kernel₂ t := q.kernel₂ ⟨t.val, t.isLt.trans_le hk⟩

private def tripleSnocEquiv (X₁ X₂ Y : Type*) (k : ℕ) :
    (Traj X₁ X₂ Y k × (X₁ × X₂ × Y)) ≃ Traj X₁ X₂ Y (k + 1) where
  toFun p := (Fin.snoc p.1.1 p.2.1, Fin.snoc p.1.2.1 p.2.2.1, Fin.snoc p.1.2.2 p.2.2.2)
  invFun w := ((Fin.init w.1, Fin.init w.2.1, Fin.init w.2.2),
    (w.1 (Fin.last k), w.2.1 (Fin.last k), w.2.2 (Fin.last k)))
  left_inv p := by rcases p with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩; simp
  right_inv w := by rcases w with ⟨_, _, _⟩; simp

private def inclusiveToProdEquiv {α : Type*} (k : ℕ) : (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun s := (s (Fin.last k), Fin.init s)
  invFun p := Fin.snoc p.2 p.1
  left_inv s := @Fin.snoc_init_self k (fun _ ↦ α) s
  right_inv p := Prod.ext (@Fin.snoc_last k (fun _ ↦ α) p.1 p.2)
    (@Fin.init_snoc k (fun _ ↦ α) p.1 p.2)

private lemma sum_last_causalTrajectoryLikelihood_snoc [Fintype X₁] [Fintype X₂] [Fintype Y]
    {k : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y (k + 1))
    (prev : Traj X₁ X₂ Y k) :
    (∑ last : X₁ × X₂ × Y,
      causalTrajectoryLikelihood Q q (tripleSnocEquiv X₁ X₂ Y k (prev, last))) =
    causalTrajectoryLikelihood Q (initCausalInputPair q) prev := by
  rcases prev with ⟨xP1, xP2, yP⟩
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have hY : ∀ xL1 xL2, (∑ yL : Y, causalTrajectoryLikelihood Q q
        (tripleSnocEquiv X₁ X₂ Y k ((xP1, xP2, yP), (xL1, xL2, yL)))) =
      (causalTrajectoryLikelihood Q (initCausalInputPair q) (xP1, xP2, yP) *
        q.kernel₁ (Fin.last k) xP1 yP xL1) * q.kernel₂ (Fin.last k) xP2 yP xL2 := fun xL1 xL2 ↦ by
    have ht : ∀ yL : Y, causalTrajectoryLikelihood Q q
        (tripleSnocEquiv X₁ X₂ Y k ((xP1, xP2, yP), (xL1, xL2, yL))) =
        ((causalTrajectoryLikelihood Q (initCausalInputPair q) (xP1, xP2, yP) *
          q.kernel₁ (Fin.last k) xP1 yP xL1) * q.kernel₂ (Fin.last k) xP2 yP xL2) *
          Q (xL1, xL2) yL := fun yL ↦ by
      dsimp [tripleSnocEquiv]; rw [causalTrajectoryLikelihood_snoc]; ring
    simp_rw [ht, ← Finset.mul_sum, sum_pmf_one, mul_one]
  simp_rw [hY, ← Finset.mul_sum, sum_pmf_one, mul_one, ← Finset.mul_sum, sum_pmf_one, mul_one]

private lemma sum_causalTrajectoryLikelihood_prefix [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y] {n k : ℕ} (hk : k ≤ n)
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) (z : Traj X₁ X₂ Y k) :
    (∑ w ∈ Finset.univ.filter (fun w ↦ prefixTriple hk w = z),
      causalTrajectoryLikelihood Q q w) =
    causalTrajectoryLikelihood Q (prefixCausalInputPair hk q) z := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    rw [show Finset.univ.filter (fun w : Traj X₁ X₂ Y 0 ↦ prefixTriple hk w = z) = Finset.univ by
        ext w; simp [Subsingleton.elim _ z],
      Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_unique,
      Fintype.sum_unique, causalTrajectoryLikelihood_zero, causalTrajectoryLikelihood_zero]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [show Finset.univ.filter (fun w : Traj X₁ X₂ Y (m + 1) ↦ prefixTriple hk w = z) = {z} by
          ext w; simp [prefixTriple, prefixSeq, Prod.ext_iff, funext_iff],
        Finset.sum_singleton, show prefixCausalInputPair hk q = q by ext <;> rfl]
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hp : ∀ prev last, prefixTriple hk (tripleSnocEquiv X₁ X₂ Y m (prev, last)) =
          prefixTriple hkm prev := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by
        ext j <;> dsimp [prefixTriple, prefixSeq, tripleSnocEquiv] <;>
          exact @Fin.snoc_castSucc m _ _ _ ⟨j.val, j.isLt.trans_le hkm⟩
      rw [Finset.sum_filter, ← (tripleSnocEquiv X₁ X₂ Y m).sum_comp, Fintype.sum_prod_type]
      simp_rw [hp]
      have hterm : ∀ prev, (∑ last : X₁ × X₂ × Y, if prefixTriple hkm prev = z then
            causalTrajectoryLikelihood Q q (tripleSnocEquiv X₁ X₂ Y m (prev, last)) else 0) =
          if prefixTriple hkm prev = z then
            causalTrajectoryLikelihood Q (initCausalInputPair q) prev else 0 := fun prev ↦ by
        by_cases h : prefixTriple hkm prev = z
        · simp_rw [ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]
          exact sum_last_causalTrajectoryLikelihood_snoc Q q prev
        · simp [h]
      simp_rw [hterm, ← Finset.sum_filter]; exact ih hkm (initCausalInputPair q) z

private lemma real_finset_causalTrajectory [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] (s : Finset (Traj X₁ X₂ Y n)) :
    (causalTrajectoryPMF Q q).toMeasure.real ↑s =
      ∑ w ∈ s, (causalTrajectoryLikelihood Q q w).toReal := by
  rw [Measure.real, PMF.toMeasure_apply_finset]
  exact ENNReal.toReal_sum fun w _ ↦ (causalTrajectoryPMF Q q).apply_ne_top w

private lemma real_filter_ctl [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] (s : Finset (Traj X₁ X₂ Y n)) :
    (causalTrajectoryPMF Q q).toMeasure.real ↑s =
      (∑ w ∈ s, causalTrajectoryLikelihood Q q w).toReal := by
  rw [real_finset_causalTrajectory, ← ENNReal.toReal_sum fun w _ ↦
    causalTrajectoryPMF_apply Q q w ▸ (causalTrajectoryPMF Q q).apply_ne_top w]

private lemma real_setOf_sum_fiber [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] {α : Type*} [Fintype α]
    (P : Traj X₁ X₂ Y n → Prop) (f : Traj X₁ X₂ Y n → α) :
    (causalTrajectoryPMF Q q).toMeasure.real {w | P w} =
      ∑ a : α, (causalTrajectoryPMF Q q).toMeasure.real {w | P w ∧ f w = a} := by
  classical
  let s := Finset.univ.filter P
  have hs : {w | P w} = (↑s : Set (Traj X₁ X₂ Y n)) := by ext w; simp [s]
  have hfa : ∀ a, {w | P w ∧ f w = a} = (↑(s.filter fun w ↦ f w = a) : Set (Traj X₁ X₂ Y n)) :=
    fun a ↦ by ext w; simp [s]
  simp_rw [hs, hfa, real_finset_causalTrajectory Q q]; exact (Finset.sum_fiberwise s f _).symm

private lemma prefixSeq_eq_snoc_iff {α : Type*} {n : ℕ} (t : Fin n) (u : Fin n → α)
    (prev : Fin t.val → α) (cur : α) :
    (historyPrefix t u = prev ∧ u t = cur) ↔ prefixSeq t.isLt u = Fin.snoc prev cur := by
  refine ⟨fun ⟨hp, hcur⟩ ↦ ?_, fun hu ↦ ⟨?_, ?_⟩⟩
  · ext j; refine Fin.lastCases (by simp [prefixSeq, hcur]) (fun k ↦ ?_) j
    rw [@Fin.snoc_castSucc t.val (fun _ ↦ α) cur prev k, ← hp]; rfl
  · ext k; have h := congrFun hu k.castSucc
    rwa [@Fin.snoc_castSucc t.val (fun _ ↦ α) cur prev k] at h
  · have h := congrFun hu (Fin.last t.val); rwa [@Fin.snoc_last t.val (fun _ ↦ α) cur prev] at h

private lemma stepFiberLaw_toReal [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] (t : Fin n) (a : Fin t.val → X₁)
    (b : Fin t.val → X₂) (c : Fin t.val → Y) (x₁ : X₁) (x₂ : X₂) (y : Y) :
    (causalTrajectoryPMF Q q).toMeasure.real {w | historyPrefix t w.1 = a ∧
      historyPrefix t w.2.1 = b ∧ historyPrefix t w.2.2 = c ∧ w.1 t = x₁ ∧ w.2.1 t = x₂ ∧
      w.2.2 t = y} =
      (causalTrajectoryLikelihood Q (prefixCausalInputPair t.isLt.le q) (a, b, c)).toReal *
        (Q (x₁, x₂) y).toReal * (q.kernel₁ t a c x₁).toReal * (q.kernel₂ t b c x₂).toReal := by
  classical
  let z : Traj X₁ X₂ Y (t.val + 1) :=
    (@Fin.snoc t.val (fun _ ↦ X₁) a x₁, @Fin.snoc t.val (fun _ ↦ X₂) b x₂,
      @Fin.snoc t.val (fun _ ↦ Y) c y)
  have hs : {w : Traj X₁ X₂ Y n | historyPrefix t w.1 = a ∧ historyPrefix t w.2.1 = b ∧
        historyPrefix t w.2.2 = c ∧ w.1 t = x₁ ∧ w.2.1 t = x₂ ∧ w.2.2 t = y} =
      ↑(Finset.univ.filter (fun w ↦ prefixTriple t.isLt w = z)) := by
    ext ⟨w1, w2, w3⟩
    have h1 := prefixSeq_eq_snoc_iff t w1 a x₁; have h2 := prefixSeq_eq_snoc_iff t w2 b x₂
    have h3 := prefixSeq_eq_snoc_iff t w3 c y
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      z, prefixTriple, Prod.ext_iff, ← h1, ← h2, ← h3]; tauto
  rw [hs, real_filter_ctl Q q, sum_causalTrajectoryLikelihood_prefix t.isLt Q q z,
    causalTrajectoryLikelihood_snoc Q (prefixCausalInputPair t.isLt q) a b c x₁ x₂ y]
  change ((causalTrajectoryLikelihood Q (prefixCausalInputPair t.isLt.le q) (a, b, c)) *
      (Q (x₁, x₂) y * q.kernel₁ t a c x₁ * q.kernel₂ t b c x₂)).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]; ring

private lemma stepFiberLaw_marginal_sumY [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] (t : Fin n) (a : Fin t.val → X₁)
    (b : Fin t.val → X₂) (c : Fin t.val → Y) (x₁ : X₁) (x₂ : X₂) :
    (causalTrajectoryPMF Q q).toMeasure.real {w | historyPrefix t w.1 = a ∧
      historyPrefix t w.2.1 = b ∧ historyPrefix t w.2.2 = c ∧ w.1 t = x₁ ∧ w.2.1 t = x₂} =
      (causalTrajectoryLikelihood Q (prefixCausalInputPair t.isLt.le q) (a, b, c)).toReal *
        (q.kernel₁ t a c x₁).toReal * (q.kernel₂ t b c x₂).toReal := by
  rw [real_setOf_sum_fiber Q q _ (fun w ↦ w.2.2 t)]
  simp_rw [and_assoc, stepFiberLaw_toReal Q q]
  have h : ∀ y : Y,
      (causalTrajectoryLikelihood Q (prefixCausalInputPair t.isLt.le q) (a, b, c)).toReal *
        (Q (x₁, x₂) y).toReal * (q.kernel₁ t a c x₁).toReal * (q.kernel₂ t b c x₂).toReal =
      (causalTrajectoryLikelihood Q (prefixCausalInputPair t.isLt.le q) (a, b, c)).toReal *
        (q.kernel₁ t a c x₁).toReal * (q.kernel₂ t b c x₂).toReal *
        (Q (x₁, x₂) y).toReal := fun _ ↦ by ring
  simp_rw [h, ← Finset.mul_sum, sum_toReal_pmf_one, mul_one]

private lemma map_real_of_prefix_filter [Fintype X₁] [Fintype X₂] [Fintype Y] {α : Type*} {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] [MeasurableSpace α] [MeasurableSingletonClass α]
    (t : Fin n) (f : Traj X₁ X₂ Y n → α) (v : α) :
    ((causalTrajectoryPMF Q q).toMeasure.map f).real {v} =
      ∑ abc : Traj X₁ X₂ Y t.val, (causalTrajectoryPMF Q q).toMeasure.real
        {w | historyPrefix t w.1 = abc.1 ∧ historyPrefix t w.2.1 = abc.2.1 ∧
          historyPrefix t w.2.2 = abc.2.2 ∧ f w = v} := by
  rw [Measure.real, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
    ← Measure.real]
  change (causalTrajectoryPMF Q q).toMeasure.real {w | f w = v} = _
  rw [real_setOf_sum_fiber Q q _
    (fun w ↦ (historyPrefix t w.1, historyPrefix t w.2.1, historyPrefix t w.2.2))]
  exact Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ congrArg (causalTrajectoryPMF Q q).toMeasure.real
    (by ext w; simp [Prod.ext_iff, and_left_comm, and_comm])

private lemma condEntropy_channel_of_prefix_factor {δ : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y] [Fintype δ] [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace δ] [MeasurableSingletonClass δ] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) (t : Fin n)
    (g : (Fin t.val → X₁) → (Fin t.val → X₂) → (Fin t.val → Y) → δ) :
    let P := (causalTrajectoryPMF Q q).toMeasure
    let Z := fun w : Traj X₁ X₂ Y n ↦
      g (historyPrefix t w.1) (historyPrefix t w.2.1) (historyPrefix t w.2.2)
    condEntropyRVReal (fun w ↦ w.2.2 t) (fun w ↦ ((w.1 t, w.2.1 t), Z w)) P =
    ∑ u : X₁ × X₂, (P.map (fun w ↦ (w.1 t, w.2.1 t))).real {u} * pmfShannonEntropyReal (Q u) := by
  intro P Z
  refine condEntropyRVReal_of_channel_factorization Q (aem _ P) (aem _ P) (aem _ P)
    fun ⟨x₁, x₂⟩ d y ↦ ?_
  dsimp only [P]; rw [map_real_of_prefix_filter Q q t _ (y, ((x₁, x₂), d)),
    map_real_of_prefix_filter Q q t _ ((x₁, x₂), d), Finset.sum_mul]
  refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ ?_; dsimp only
  by_cases hg : g a b c = d
  · rw [real_eq_trans (stepFiberLaw_toReal Q q t a b c x₁ x₂ y) (fun w ↦ by
        simp only [Z, Prod.ext_iff]
        exact ⟨fun ⟨ha, hb, hc, hy, ⟨hx1, hx2⟩, _⟩ ↦ ⟨ha, hb, hc, hx1, hx2, hy⟩,
          fun ⟨ha, hb, hc, hx1, hx2, hy⟩ ↦ ⟨ha, hb, hc, hy, ⟨hx1, hx2⟩, by rw [ha, hb, hc, hg]⟩⟩),
      real_eq_trans (stepFiberLaw_marginal_sumY Q q t a b c x₁ x₂) (fun w ↦ by
        simp only [Z, Prod.ext_iff]
        exact ⟨fun ⟨ha, hb, hc, ⟨hx1, hx2⟩, _⟩ ↦ ⟨ha, hb, hc, hx1, hx2⟩,
          fun ⟨ha, hb, hc, hx1, hx2⟩ ↦ ⟨ha, hb, hc, ⟨hx1, hx2⟩, by rw [ha, hb, hc, hg]⟩⟩)]
    ring
  · rw [real_setOf_empty _ (fun w ⟨ha, hb, hc, hZ⟩ ↦ by
        have hZ' : Z w = d := congrArg (Prod.snd ∘ Prod.snd) hZ
        exact hg (by simpa only [Z, ha, hb, hc] using hZ')),
      real_setOf_empty _ (fun w ⟨ha, hb, hc, hZ⟩ ↦ by
        have hZ' : Z w = d := congrArg Prod.snd hZ
        exact hg (by simpa only [Z, ha, hb, hc] using hZ')), zero_mul]

end TrajectoryMarginalization

section PentagonInequalities

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

private def incLeftEquiv (α β γ : Type*) (k : ℕ) :
    (α × ((Fin (k + 1) → β) × γ)) ≃ (α × β) × ((Fin k → β) × γ) where
  toFun p := ((p.1, (inclusiveToProdEquiv k p.2.1).1), ((inclusiveToProdEquiv k p.2.1).2, p.2.2))
  invFun p := (p.1.1, (inclusiveToProdEquiv k).symm (p.1.2, p.2.1), p.2.2)
  left_inv p := by rcases p with ⟨_, _, _⟩; simp
  right_inv p := by rcases p with ⟨⟨_, _⟩, _, _⟩; simp

private def incRightEquiv (α β γ : Type*) (k : ℕ) :
    (β × ((Fin (k + 1) → α) × γ)) ≃ (α × β) × ((Fin k → α) × γ) where
  toFun p := (((inclusiveToProdEquiv k p.2.1).1, p.1), ((inclusiveToProdEquiv k p.2.1).2, p.2.2))
  invFun p := (p.1.2, (inclusiveToProdEquiv k).symm (p.1.1, p.2.1), p.2.2)
  left_inv p := by rcases p with ⟨_, _, _⟩; simp
  right_inv p := by rcases p with ⟨⟨_, _⟩, _, _⟩; simp

private def pairIncEquiv (α β γ : Type*) (k : ℕ) :
    ((Fin (k + 1) → α) × ((Fin (k + 1) → β) × γ)) ≃
      (α × β) × ((Fin k → α) × (Fin k → β) × γ) where
  toFun p := ((p.1 (Fin.last k), p.2.1 (Fin.last k)), (Fin.init p.1, Fin.init p.2.1, p.2.2))
  invFun p := ((inclusiveToProdEquiv k).symm (p.1.1, p.2.1),
    (inclusiveToProdEquiv k).symm (p.1.2, p.2.2.1), p.2.2.2)
  left_inv p := by
    rcases p with ⟨x1, x2, y⟩
    dsimp only [inclusiveToProdEquiv]
    exact Prod.ext (@Fin.snoc_init_self k (fun _ ↦ α) x1)
      (Prod.ext (@Fin.snoc_init_self k (fun _ ↦ β) x2) rfl)
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, u, v, y⟩
    dsimp only [inclusiveToProdEquiv]
    exact Prod.ext
      (Prod.ext (@Fin.snoc_last k (fun _ ↦ α) a u) (@Fin.snoc_last k (fun _ ↦ β) b v))
      (Prod.ext (@Fin.init_snoc k (fun _ ↦ α) a u)
        (Prod.ext (@Fin.init_snoc k (fun _ ↦ β) b v) rfl))

private lemma condEntropy_eq_channel_sum_of_equiv {γ δ : Type*} [Fintype γ] [Finite δ]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁] [MeasurableSpace X₂]
    [MeasurableSingletonClass X₂] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] [MeasurableSpace δ]
    [MeasurableSingletonClass δ] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) (f : Traj X₁ X₂ Y n → γ)
    (g : (Fin t.val → X₁) → (Fin t.val → X₂) → (Fin t.val → Y) → δ) (e : γ ≃ (X₁ × X₂) × δ)
    (he : ∀ w, e (f w) =
      ((w.1 t, w.2.1 t), g (historyPrefix t w.1) (historyPrefix t w.2.1) (historyPrefix t w.2.2))) :
    let P := (causalTrajectoryPMF Q q).toMeasure
    condEntropyRVReal (fun w ↦ w.2.2 t) f P =
    ∑ u : X₁ × X₂, (P.map (fun w ↦ (w.1 t, w.2.1 t))).real {u} * pmfShannonEntropyReal (Q u) := by
  intro P; let _ := Fintype.ofFinite δ; let me := mEquiv e
  have hc : (me ∘ f) = fun w ↦ ((w.1 t, w.2.1 t),
      g (historyPrefix t w.1) (historyPrefix t w.2.1) (historyPrefix t w.2.2)) := funext he
  rw [← condEntropyRVReal_comp_equiv_right me (aem _ P) (aem _ P), hc]
  exact condEntropy_channel_of_prefix_factor Q q t g

private lemma causalTrajectoryMeasure_eq {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) :
    causalTrajectoryMeasure Q q =
      @PMF.toMeasure (Traj X₁ X₂ Y n) ⊤ (causalTrajectoryPMF Q q) := rfl

private lemma stepDirectedInfoUser1_eq {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    stepDirectedInfoUser1 Q q t =
      @condMutualInfoBase2 (Traj X₁ X₂ Y n) X₁ Y ((Fin (t.val + 1) → X₂) × (Fin t.val → Y))
        ⊤ _ _ _ ⊤ ⊤ ⊤ (fun w ↦ w.1 t) (fun w ↦ w.2.2 t)
        (fun w ↦ (inclusivePrefix t w.2.1, historyPrefix t w.2.2))
        (causalTrajectoryMeasure Q q) := rfl

private lemma stepDirectedInfoUser2_eq {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    stepDirectedInfoUser2 Q q t =
      @condMutualInfoBase2 (Traj X₁ X₂ Y n) X₂ Y ((Fin (t.val + 1) → X₁) × (Fin t.val → Y))
        ⊤ _ _ _ ⊤ ⊤ ⊤ (fun w ↦ w.2.1 t) (fun w ↦ w.2.2 t)
        (fun w ↦ (inclusivePrefix t w.1, historyPrefix t w.2.2))
        (causalTrajectoryMeasure Q q) := rfl

private lemma stepDirectedInfoSum_eq {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    stepDirectedInfoSum Q q t =
      @condMutualInfoBase2 (Traj X₁ X₂ Y n) (X₁ × X₂) Y (Fin t.val → Y) ⊤ _ _ _ ⊤ ⊤ ⊤
        (fun w ↦ (w.1 t, w.2.1 t)) (fun w ↦ w.2.2 t) (fun w ↦ historyPrefix t w.2.2)
        (causalTrajectoryMeasure Q q) := rfl

private lemma step_le_sum_aux {α δ δ' : Type*} [Fintype α] [Fintype δ] [Finite δ']
    {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) (t : Fin n)
    (U : Traj X₁ X₂ Y n → α) (Z : Traj X₁ X₂ Y n → δ)
    (g : (Fin t.val → X₁) → (Fin t.val → X₂) → (Fin t.val → Y) → δ')
    (e : (α × (δ × (Fin t.val → Y))) ≃ (X₁ × X₂) × δ')
    (he : ∀ w, e (U w, (Z w, historyPrefix t w.2.2)) = ((w.1 t, w.2.1 t),
      g (historyPrefix t w.1) (historyPrefix t w.2.1) (historyPrefix t w.2.2))) :
    @condMutualInfoBase2 (Traj X₁ X₂ Y n) α Y (δ × (Fin t.val → Y)) ⊤ _ _ _ ⊤ ⊤ ⊤ U
        (fun w ↦ w.2.2 t) (fun w ↦ (Z w, historyPrefix t w.2.2))
        (@PMF.toMeasure (Traj X₁ X₂ Y n) ⊤ (causalTrajectoryPMF Q q)) ≤
      stepDirectedInfoSum Q q t := by
  let _ := Fintype.ofFinite δ'
  let _ : MeasurableSpace X₁ := ⊤; let _ : MeasurableSpace X₂ := ⊤; let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace δ := ⊤; let _ : MeasurableSpace δ' := ⊤
  have _ : MeasurableSingletonClass X₁ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X₂ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass δ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass δ' := ⟨fun _ ↦ trivial⟩
  rw [stepDirectedInfoSum_eq, causalTrajectoryMeasure_eq]
  rw [condMutualInfoBase2_eq_div_log2, condMutualInfoBase2_eq_div_log2]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  let P := (causalTrajectoryPMF Q q).toMeasure
  rw [condMutualInfoRVReal_comm (aem _ P) (aem _ P) (aem _ P),
    condMutualInfoRVReal_eq_cond_sub (aem _ P) (aem _ P) (aem _ P),
    condMutualInfoRVReal_comm (aem _ P) (aem _ P) (aem _ P),
    condMutualInfoRVReal_eq_cond_sub (aem _ P) (aem _ P) (aem _ P)]
  have h1 := condEntropyRVReal_prod_right_le (P := P) (U := fun w ↦ w.2.2 t)
    (V := Z) (W := fun w ↦ historyPrefix t w.2.2) (aem _ P) (aem _ P) (aem _ P)
  have h2a := condEntropy_eq_channel_sum_of_equiv Q q t
    (fun w ↦ (U w, (Z w, historyPrefix t w.2.2))) g e he
  have h2b := condEntropy_channel_of_prefix_factor Q q t (fun _ _ c ↦ c)
  dsimp only [P] at h1 h2a h2b; linarith

/-- Step-$t$ user-1 conditional mutual information never exceeds the step-$t$ sum conditional
mutual information: $I(X^1_t; Y_t \mid X^2_{1:t}, Y_{1:t-1}) \le I(X^1_t, X^2_t; Y_t \mid
Y_{1:t-1})$. -/
theorem stepDirectedInfoUser1_le_stepDirectedInfoSum {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    stepDirectedInfoUser1 Q q t ≤ stepDirectedInfoSum Q q t :=
  step_le_sum_aux Q q t (fun w ↦ w.1 t) (fun w ↦ inclusivePrefix t w.2.1) (fun _ b c ↦ (b, c))
    (incLeftEquiv X₁ X₂ (Fin t.val → Y) t.val) (fun _ ↦ rfl)

/-- Step-$t$ user-2 conditional mutual information never exceeds the step-$t$ sum conditional
mutual information: $I(X^2_t; Y_t \mid X^1_{1:t}, Y_{1:t-1}) \le I(X^1_t, X^2_t; Y_t \mid
Y_{1:t-1})$. -/
theorem stepDirectedInfoUser2_le_stepDirectedInfoSum {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    stepDirectedInfoUser2 Q q t ≤ stepDirectedInfoSum Q q t :=
  step_le_sum_aux Q q t (fun w ↦ w.2.1 t) (fun w ↦ inclusivePrefix t w.1) (fun a _ c ↦ (a, c))
    (incRightEquiv X₁ X₂ (Fin t.val → Y) t.val) (fun _ ↦ rfl)

/-- Normalized user-1 directed information never exceeds normalized sum directed information:
$I_n(X^1 \to Y \parallel X^2) \le I_n(X^1, X^2 \to Y)$. -/
theorem directedInfoUser1_le_directedInfoSum {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    directedInfoUser1 Q q ≤ directedInfoSum Q q := by
  rw [directedInfoUser1_def, directedInfoSum_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun t _ ↦ stepDirectedInfoUser1_le_stepDirectedInfoSum Q q t)
    (Nat.cast_nonneg n)

/-- Normalized user-2 directed information never exceeds normalized sum directed information:
$I_n(X^2 \to Y \parallel X^1) \le I_n(X^1, X^2 \to Y)$. -/
theorem directedInfoUser2_le_directedInfoSum {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    directedInfoUser2 Q q ≤ directedInfoSum Q q := by
  rw [directedInfoUser2_def, directedInfoSum_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun t _ ↦ stepDirectedInfoUser2_le_stepDirectedInfoSum Q q t)
    (Nat.cast_nonneg n)

private lemma fin_zero_fun_unique {α : Type*} {m : ℕ}
    (u v : Fin (0 : Fin (m + 1)).val → α) : u = v :=
  funext fun i ↦ (Nat.not_lt_zero i.val i.isLt).elim

private lemma step_cmi_replace_left {α₁ α₂ γ δ₁ δ₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype γ]
    [Finite δ₁] [Finite δ₂] [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace α₂] [MeasurableSingletonClass α₂]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) (U₁ : Traj X₁ X₂ Y n → α₁)
    (U₂ : Traj X₁ X₂ Y n → α₂) (W : Traj X₁ X₂ Y n → γ)
    (g₁ : (Fin t.val → X₁) → (Fin t.val → X₂) → (Fin t.val → Y) → δ₁)
    (g₂ : (Fin t.val → X₁) → (Fin t.val → X₂) → (Fin t.val → Y) → δ₂)
    (e₁ : (α₁ × γ) ≃ (X₁ × X₂) × δ₁) (e₂ : (α₂ × γ) ≃ (X₁ × X₂) × δ₂)
    (he₁ : ∀ w, e₁ (U₁ w, W w) = ((w.1 t, w.2.1 t),
      g₁ (historyPrefix t w.1) (historyPrefix t w.2.1) (historyPrefix t w.2.2)))
    (he₂ : ∀ w, e₂ (U₂ w, W w) = ((w.1 t, w.2.1 t),
      g₂ (historyPrefix t w.1) (historyPrefix t w.2.1) (historyPrefix t w.2.2))) :
    @condMutualInfoBase2 (Traj X₁ X₂ Y n) α₁ Y γ ⊤ _ _ _ ⊤ ⊤ ⊤ U₁ (fun w ↦ w.2.2 t) W
        (@PMF.toMeasure _ ⊤ (causalTrajectoryPMF Q q)) =
      condMutualInfoRVReal U₂ (fun w ↦ w.2.2 t) W (causalTrajectoryPMF Q q).toMeasure /
        Real.log 2 := by
  let _ := Fintype.ofFinite δ₁; let _ := Fintype.ofFinite δ₂
  let _ : MeasurableSpace α₁ := ⊤; let _ : MeasurableSpace δ₁ := ⊤
  let _ : MeasurableSpace δ₂ := ⊤
  have _ : MeasurableSingletonClass α₁ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass δ₁ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass δ₂ := ⟨fun _ ↦ trivial⟩
  let P := (causalTrajectoryPMF Q q).toMeasure
  rw [condMutualInfoBase2_eq_div_log2]
  refine congrArg (· / Real.log 2) ?_
  rw [condMutualInfoRVReal_comm (aem _ P) (aem _ P) (aem _ P),
    condMutualInfoRVReal_eq_cond_sub (aem _ P) (aem _ P) (aem _ P),
    condMutualInfoRVReal_comm (aem _ P) (aem _ P) (aem _ P),
    condMutualInfoRVReal_eq_cond_sub (aem _ P) (aem _ P) (aem _ P),
    condEntropy_eq_channel_sum_of_equiv Q q t _ g₁ e₁ he₁,
    condEntropy_eq_channel_sum_of_equiv Q q t _ g₂ e₂ he₂]

private lemma step_sum_sub_diff_eq {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] :
    let P := (causalTrajectoryPMF Q q).toMeasure
    stepDirectedInfoUser1 Q q t + stepDirectedInfoUser2 Q q t - stepDirectedInfoSum Q q t =
      (condMutualInfoRVReal (fun w ↦ inclusivePrefix t w.1) (fun w ↦ inclusivePrefix t w.2.1)
          (fun w ↦ inclusivePrefix t w.2.2) P -
        condMutualInfoRVReal (fun w ↦ inclusivePrefix t w.1) (fun w ↦ inclusivePrefix t w.2.1)
          (fun w ↦ historyPrefix t w.2.2) P) / Real.log 2 := by
  intro P; let e1 := pairIncEquiv X₁ X₂ (Fin t.val → Y) t.val
  let sw : ((Fin (t.val + 1) → X₂) × ((Fin (t.val + 1) → X₁) × (Fin t.val → Y))) ≃
      ((Fin (t.val + 1) → X₁) × ((Fin (t.val + 1) → X₂) × (Fin t.val → Y))) :=
    ⟨fun ⟨b, a, c⟩ ↦ (a, b, c), fun ⟨a, b, c⟩ ↦ (b, a, c), fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hu1 : stepDirectedInfoUser1 Q q t = condMutualInfoRVReal (fun w ↦ inclusivePrefix t w.1)
      (fun w ↦ w.2.2 t) (fun w ↦ (inclusivePrefix t w.2.1, historyPrefix t w.2.2)) P / Real.log 2 :=
    step_cmi_replace_left Q q t (fun w ↦ w.1 t) (fun w ↦ inclusivePrefix t w.1)
      (fun w ↦ (inclusivePrefix t w.2.1, historyPrefix t w.2.2)) (fun _ b c ↦ (b, c))
      (fun a b c ↦ (a, b, c)) (incLeftEquiv X₁ X₂ _ t.val) e1 (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hu2 : stepDirectedInfoUser2 Q q t = condMutualInfoRVReal (fun w ↦ inclusivePrefix t w.2.1)
      (fun w ↦ w.2.2 t) (fun w ↦ (inclusivePrefix t w.1, historyPrefix t w.2.2)) P / Real.log 2 :=
    step_cmi_replace_left Q q t (fun w ↦ w.2.1 t) (fun w ↦ inclusivePrefix t w.2.1)
      (fun w ↦ (inclusivePrefix t w.1, historyPrefix t w.2.2)) (fun a _ c ↦ (a, c))
      (fun a b c ↦ (a, b,
        c)) (incRightEquiv X₁ X₂ _ t.val) (sw.trans e1) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hS : stepDirectedInfoSum Q q t = condMutualInfoRVReal
      (fun w ↦ (inclusivePrefix t w.1, inclusivePrefix t w.2.1)) (fun w ↦ w.2.2 t)
      (fun w ↦ historyPrefix t w.2.2) P / Real.log 2 :=
    step_cmi_replace_left Q q t (fun w ↦ (w.1 t, w.2.1 t))
      (fun w ↦ (inclusivePrefix t w.1, inclusivePrefix t w.2.1)) (fun w ↦ historyPrefix t w.2.2)
      (fun _ _ c ↦ c) (fun a b c ↦ (a, b, c)) (Equiv.refl _) ((Equiv.prodAssoc _ _ _).trans e1)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hdiff := cmi_cond_step_diff (P := P) (A := fun w ↦ inclusivePrefix t w.1)
    (B := fun w ↦ inclusivePrefix t w.2.1) (Y := fun w ↦ w.2.2 t)
    (C := fun w ↦ historyPrefix t w.2.2) (aem _ P) (aem _ P) (aem _ P) (aem _ P)
  let my := mEquiv (inclusiveToProdEquiv t.val).symm (β := Fin (t.val + 1) → Y)
  have hcY : (my ∘ fun w : Traj X₁ X₂ Y n ↦ (w.2.2 t, historyPrefix t w.2.2)) =
      fun w ↦ inclusivePrefix t w.2.2 := by
    ext w j; exact Fin.lastCases (@Fin.snoc_last t.val (fun _ ↦ Y) _ _)
      (fun k ↦ @Fin.snoc_castSucc t.val (fun _ ↦ Y) _ _ k) j
  have hY' : condMutualInfoRVReal (fun w ↦ inclusivePrefix t w.1) (fun w ↦ inclusivePrefix t w.2.1)
      (fun w ↦ inclusivePrefix t w.2.2) P =
      condMutualInfoRVReal (fun w ↦ inclusivePrefix t w.1) (fun w ↦ inclusivePrefix t w.2.1)
        (fun w ↦ (w.2.2 t, historyPrefix t w.2.2)) P := by
    rw [← hcY, condMutualInfoRVReal_def, condMutualInfoRVReal_def,
      condEntropyRVReal_comp_equiv_right my (aem _ P) (aem _ P),
      condEntropyRVReal_comp_equiv_right my (aem _ P) (aem _ P),
      condEntropyRVReal_comp_equiv_right my (aem _ P) (aem _ P)]
  rw [hu1, hu2, hS, hY', ← add_div, ← sub_div, hdiff]

private lemma prefix_history_abc_real {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] (t : Fin n) (a : Fin t.val → X₁)
    (b : Fin t.val → X₂) (c : Fin t.val → Y) :
    (causalTrajectoryPMF Q q).toMeasure.real
        {w | historyPrefix t w.1 = a ∧ historyPrefix t w.2.1 = b ∧ historyPrefix t w.2.2 = c} =
      (causalTrajectoryLikelihood Q (prefixCausalInputPair t.isLt.le q) (a, b, c)).toReal := by
  classical
  rw [show {w : Traj X₁ X₂ Y n | historyPrefix t w.1 = a ∧ historyPrefix t w.2.1 = b ∧
        historyPrefix t w.2.2 = c} =
      ↑(Finset.univ.filter fun w ↦ prefixTriple t.isLt.le w = (a, b, c)) by
      ext ⟨w1, w2, w3⟩; simp [prefixTriple, Prod.ext_iff]; rfl,
    real_filter_ctl Q q, sum_causalTrajectoryLikelihood_prefix t.isLt.le Q q (a, b, c)]

private lemma prefix_history_abc_x2_real {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] (t : Fin n) (a : Fin t.val → X₁)
    (b : Fin t.val → X₂) (c : Fin t.val → Y) (x₂ : X₂) :
    (causalTrajectoryPMF Q q).toMeasure.real
        {w | historyPrefix t w.1 = a ∧ historyPrefix t w.2.1 = b ∧
          historyPrefix t w.2.2 = c ∧ w.2.1 t = x₂} =
      (causalTrajectoryLikelihood Q (prefixCausalInputPair t.isLt.le q) (a, b, c)).toReal *
        (q.kernel₂ t b c x₂).toReal := by
  rw [real_setOf_sum_fiber Q q _ (fun w ↦ w.1 t)]
  rw [Finset.sum_congr rfl fun x₁' _ ↦
    real_eq_trans (stepFiberLaw_marginal_sumY Q q t a b c x₁' x₂) (fun _ ↦ by tauto)]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_toReal_pmf_one, mul_one]

private lemma prefix_history_marginal_x1 {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] (t : Fin n) (a : Fin t.val → X₁)
    (c : Fin t.val → Y) (x₁ : X₁) :
    let L := fun a' b' c' ↦
      (causalTrajectoryLikelihood Q (prefixCausalInputPair t.isLt.le q) (a', b', c')).toReal
    (causalTrajectoryPMF Q q).toMeasure.real
        {w | historyPrefix t w.1 = a ∧ historyPrefix t w.2.2 = c} = ∑ b', L a b' c ∧
    (causalTrajectoryPMF Q q).toMeasure.real
        {w | w.1 t = x₁ ∧ historyPrefix t w.1 = a ∧ historyPrefix t w.2.2 = c} =
      (∑ b', L a b' c) * (q.kernel₁ t a c x₁).toReal := by
  intro L; constructor
  · rw [real_setOf_sum_fiber Q q _ (fun w ↦ historyPrefix t w.2.1)]
    exact Finset.sum_congr rfl fun b' _ ↦
      real_eq_trans (prefix_history_abc_real Q q t a b' c) (fun _ ↦ by tauto)
  · rw [real_setOf_sum_fiber Q q _ (fun w ↦ (historyPrefix t w.2.1, w.2.1 t)),
      Fintype.sum_prod_type]
    have hrew : ∀ b' x₂, (causalTrajectoryPMF Q q).toMeasure.real
          {w | (w.1 t = x₁ ∧ historyPrefix t w.1 = a ∧ historyPrefix t w.2.2 = c) ∧
            (historyPrefix t w.2.1, w.2.1 t) = (b', x₂)} =
        L a b' c * (q.kernel₁ t a c x₁).toReal * (q.kernel₂ t b' c x₂).toReal := fun b' x₂ ↦
      real_eq_trans (stepFiberLaw_marginal_sumY Q q t a b' c x₁ x₂)
        (fun _ ↦ by simp only [Prod.mk.injEq]; tauto)
    simp_rw [hrew, ← Finset.mul_sum, sum_toReal_pmf_one, mul_one, ← Finset.sum_mul]

private lemma prefix_history_marginal_x2 {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] (t : Fin n) (b : Fin t.val → X₂)
    (c : Fin t.val → Y) (x₂ : X₂) :
    let L := fun a' b' c' ↦
      (causalTrajectoryLikelihood Q (prefixCausalInputPair t.isLt.le q) (a', b', c')).toReal
    (causalTrajectoryPMF Q q).toMeasure.real
        {w | historyPrefix t w.2.1 = b ∧ historyPrefix t w.2.2 = c} = ∑ a', L a' b c ∧
    (causalTrajectoryPMF Q q).toMeasure.real
        {w | w.2.1 t = x₂ ∧ historyPrefix t w.2.1 = b ∧ historyPrefix t w.2.2 = c} =
      (∑ a', L a' b c) * (q.kernel₂ t b c x₂).toReal := by
  intro L; constructor
  · rw [real_setOf_sum_fiber Q q _ (fun w ↦ historyPrefix t w.1)]
    exact Finset.sum_congr rfl fun a' _ ↦
      real_eq_trans (prefix_history_abc_real Q q t a' b c) (fun _ ↦ by tauto)
  · rw [real_setOf_sum_fiber Q q _ (fun w ↦ historyPrefix t w.1)]
    have hrew : ∀ a', (causalTrajectoryPMF Q q).toMeasure.real
          {w | (w.2.1 t = x₂ ∧ historyPrefix t w.2.1 = b ∧ historyPrefix t w.2.2 = c) ∧
            historyPrefix t w.1 = a'} =
        L a' b c * (q.kernel₂ t b c x₂).toReal := fun a' ↦
      real_eq_trans (prefix_history_abc_x2_real Q q t a' b c x₂) (fun _ ↦ by tauto)
    simp_rw [hrew, ← Finset.sum_mul]

private lemma prefix_indep_step_zero {m : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y (m + 1)) [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] :
    condMutualInfoRVReal (fun w ↦ inclusivePrefix (0 : Fin (m + 1)) w.1)
      (fun w ↦ inclusivePrefix (0 : Fin (m + 1)) w.2.1)
      (fun w ↦ historyPrefix (0 : Fin (m + 1)) w.2.2) (causalTrajectoryPMF Q q).toMeasure = 0 := by
  let P := (causalTrajectoryPMF Q q).toMeasure
  have h1 := cmi_comp_equiv_left (mEquiv (Equiv.funUnique (Fin 1) X₁))
    (U := fun w : Traj X₁ X₂ Y (m + 1) ↦ inclusivePrefix 0 w.1)
    (V := fun w ↦ inclusivePrefix 0 w.2.1) (W := fun w ↦ historyPrefix 0 w.2.2) (P := P)
    (aem _ P) (aem _ P) (aem _ P)
  have h2 := cmi_comp_equiv_right (mEquiv (Equiv.funUnique (Fin 1) X₂))
    (U := fun w : Traj X₁ X₂ Y (m + 1) ↦ w.1 0)
    (V := fun w ↦ inclusivePrefix 0 w.2.1) (W := fun w ↦ historyPrefix 0 w.2.2) (P := P)
    (aem _ P) (aem _ P) (aem _ P)
  change condMutualInfoRVReal (fun w ↦ w.1 0) _ _ P = _ at h1
  change condMutualInfoRVReal _ (fun w ↦ w.2.1 0) _ P = _ at h2
  change condMutualInfoRVReal _ _ _ P = 0; refine h1.symm.trans (h2.symm.trans ?_)
  refine cmi_eq_zero_of_law (aem _ P) (aem _ P) (aem _ P) fun x₁ x₂ c ↦ ?_
  let a0 := historyPrefix (0 : Fin (m + 1)) (fun _ ↦ x₁)
  let b0 := historyPrefix (0 : Fin (m + 1)) (fun _ ↦ x₂)
  let _ : Unique (Fin (0 : Fin (m + 1)).val → X₁) := ⟨⟨a0⟩, fun _ ↦ fin_zero_fun_unique _ _⟩
  let _ : Unique (Fin (0 : Fin (m + 1)).val → X₂) := ⟨⟨b0⟩, fun _ ↦ fin_zero_fun_unique _ _⟩
  have hL0 : ∀ a' b', (causalTrajectoryLikelihood Q
      (prefixCausalInputPair (0 : Fin (m + 1)).isLt.le q) (a', b', c)).toReal = 1 := fun _ _ ↦ by
    rw [causalTrajectoryLikelihood_def,
      Finset.prod_eq_one (fun i _ ↦ (Nat.not_lt_zero i.val i.isLt).elim), ENNReal.toReal_one]
  dsimp only [P]
  rw [real_eq_trans (stepFiberLaw_marginal_sumY Q q 0 a0 b0 c x₁ x₂) (fun _ ↦
        ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fin_zero_fun_unique _ _, fin_zero_fun_unique _ _, h3, h1, h2⟩,
         fun ⟨_, _, h3, h1, h2⟩ ↦ ⟨h1, h2, h3⟩⟩),
    real_eq_trans (probReal_univ (μ := (causalTrajectoryPMF Q q).toMeasure))
      (fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ fin_zero_fun_unique _ _⟩),
    real_eq_trans (prefix_history_marginal_x1 Q q 0 a0 c x₁).2
      (fun _ ↦ ⟨fun ⟨h1, h3⟩ ↦ ⟨h1, fin_zero_fun_unique _ _, h3⟩, fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩⟩),
    real_eq_trans (prefix_history_marginal_x2 Q q 0 b0 c x₂).2
      (fun _ ↦ ⟨fun ⟨h2, h3⟩ ↦ ⟨h2, fin_zero_fun_unique _ _, h3⟩, fun ⟨h2, _, h3⟩ ↦ ⟨h2, h3⟩⟩),
    Fintype.sum_unique, Fintype.sum_unique]
  dsimp only; rw [hL0, hL0, hL0]; ring

private lemma prefix_indep_step_succ {m : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y (m + 1)) (k : Fin m)
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁] [MeasurableSpace X₂]
    [MeasurableSingletonClass X₂] [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    let P := (causalTrajectoryPMF Q q).toMeasure
    condMutualInfoRVReal (fun w ↦ inclusivePrefix k.succ w.1)
      (fun w ↦ inclusivePrefix k.succ w.2.1) (fun w ↦ historyPrefix k.succ w.2.2) P =
    condMutualInfoRVReal (fun w ↦ inclusivePrefix k.castSucc w.1)
      (fun w ↦ inclusivePrefix k.castSucc w.2.1) (fun w ↦ inclusivePrefix k.castSucc w.2.2) P := by
  intro P
  let e1 := mEquiv (inclusiveToProdEquiv (k.val + 1) (α := X₁))
  let e2 := mEquiv (inclusiveToProdEquiv (k.val + 1) (α := X₂))
  have hc1 : (e1 ∘ fun w : Traj X₁ X₂ Y (m + 1) ↦ inclusivePrefix k.succ w.1) =
      fun w ↦ (w.1 k.succ, historyPrefix k.succ w.1) := by ext w <;> rfl
  have hc2 : (e2 ∘ fun w : Traj X₁ X₂ Y (m + 1) ↦ inclusivePrefix k.succ w.2.1) =
      fun w ↦ (w.2.1 k.succ, historyPrefix k.succ w.2.1) := by ext w <;> rfl
  rw [← cmi_comp_equiv_left e1 (aem _ P) (aem _ P) (aem _ P), hc1,
    ← cmi_comp_equiv_right e2 (aem _ P) (aem _ P) (aem _ P), hc2,
    cmi_chain_left (aem _ P) (aem _ P) (aem _ P) (aem _ P),
    cmi_chain_right (aem _ P) (aem _ P) (aem _ P) (aem _ P)]
  have hz1 : condMutualInfoRVReal (fun w ↦ w.1 k.succ)
      (fun w ↦ (w.2.1 k.succ, historyPrefix k.succ w.2.1))
      (fun w ↦ (historyPrefix k.succ w.1, historyPrefix k.succ w.2.2)) P = 0 := by
    refine cmi_eq_zero_of_law (aem _ P) (aem _ P) (aem _ P) fun x₁ ⟨x₂, b⟩ ⟨a, c⟩ ↦ ?_
    have hm := prefix_history_marginal_x1 Q q k.succ a c x₁; dsimp only [P]
    rw [real_eq_trans (stepFiberLaw_marginal_sumY Q q k.succ a b c x₁ x₂)
        (fun _ ↦ by simp only [Prod.mk.injEq]; tauto),
      real_eq_trans hm.1 (fun _ ↦ by simp only [Prod.mk.injEq]),
      real_eq_trans hm.2 (fun _ ↦ by simp only [Prod.mk.injEq]),
      real_eq_trans (prefix_history_abc_x2_real Q q k.succ a b c x₂)
        (fun _ ↦ by simp only [Prod.mk.injEq]; tauto)]; ring
  have hz2 : condMutualInfoRVReal (fun w ↦ historyPrefix k.succ w.1) (fun w ↦ w.2.1 k.succ)
      (fun w ↦ (historyPrefix k.succ w.2.1, historyPrefix k.succ w.2.2)) P = 0 := by
    refine cmi_eq_zero_of_law (aem _ P) (aem _ P) (aem _ P) fun a x₂ ⟨b, c⟩ ↦ ?_
    have hm := prefix_history_marginal_x2 Q q k.succ b c x₂; dsimp only [P]
    rw [real_eq_trans (prefix_history_abc_x2_real Q q k.succ a b c x₂)
        (fun _ ↦ by simp only [Prod.mk.injEq]; tauto),
      real_eq_trans hm.1 (fun _ ↦ by simp only [Prod.mk.injEq]),
      real_eq_trans (prefix_history_abc_real Q q k.succ a b c)
        (fun _ ↦ by simp only [Prod.mk.injEq]),
      real_eq_trans hm.2 (fun _ ↦ by simp only [Prod.mk.injEq])]; ring
  rw [hz1, hz2, add_zero, add_zero]; rfl

private lemma fin_telescope_succ_sub_castSucc :
    ∀ {m : ℕ} (f : Fin (m + 1) → ℝ), f 0 + ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m)
  | 0, _ => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_telescope_succ_sub_castSucc (fun j : Fin (m + 1) ↦ f j.castSucc)
    change f 0 + ∑ k : Fin m, (f k.castSucc.succ - f k.castSucc.castSucc) =
      f (Fin.last m).castSucc at ih
    rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl]; linarith

/-- Normalized sum directed information never exceeds the sum of the two marginal directed
informations: $I_n(X^1, X^2 \to Y) \le I_n(X^1 \to Y \parallel X^2) +
I_n(X^2 \to Y \parallel X^1)$. -/
theorem directedInfoSum_le_directedInfoUser1_add_directedInfoUser2 {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    directedInfoSum Q q ≤ directedInfoUser1 Q q + directedInfoUser2 Q q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [directedInfoSum_def, directedInfoUser1_def, directedInfoUser2_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [directedInfoSum_def, directedInfoUser1_def, directedInfoUser2_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (m + 1))
  rw [← sub_nonneg, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  let _ : MeasurableSpace X₁ := ⊤; let _ : MeasurableSpace X₂ := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X₁ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X₂ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let P := (causalTrajectoryPMF Q q).toMeasure
  let φ : Fin (m + 1) → ℝ := fun t ↦ condMutualInfoRVReal (fun w ↦ inclusivePrefix t w.1)
    (fun w ↦ inclusivePrefix t w.2.1) (fun w ↦ inclusivePrefix t w.2.2) P
  have hsum_eq : (∑ t : Fin (m + 1),
      (stepDirectedInfoUser1 Q q t + stepDirectedInfoUser2 Q q t - stepDirectedInfoSum Q q t)) =
      φ (Fin.last m) / Real.log 2 := by
    rw [Fin.sum_univ_succ]
    have h0 : stepDirectedInfoUser1 Q q 0 + stepDirectedInfoUser2 Q q 0 -
        stepDirectedInfoSum Q q 0 = φ 0 / Real.log 2 := by
      rw [step_sum_sub_diff_eq Q q 0, prefix_indep_step_zero Q q, sub_zero]
    have hk : ∀ k : Fin m, stepDirectedInfoUser1 Q q k.succ + stepDirectedInfoUser2 Q q k.succ -
        stepDirectedInfoSum Q q k.succ = (φ k.succ - φ k.castSucc) / Real.log 2 := fun k ↦ by
      rw [step_sum_sub_diff_eq Q q k.succ, prefix_indep_step_succ Q q k]
    simp_rw [h0, hk, ← Finset.sum_div, ← add_div, fin_telescope_succ_sub_castSucc φ]
  rw [hsum_eq]; exact div_nonneg
    (condMutualInfoRVReal_nonneg (aem _ P) (aem _ P) (aem _ P)) (Real.log_pos (by norm_num)).le

/-- For every nonnegative normal vector $(\alpha, \beta) \in \mathbb{R}_{\ge 0}^2$, there exists
a nonnegative multiplier triple $\underline{\lambda} \in \mathbb{R}_{\ge 0}^3$ matching
$\alpha R_1 + \beta R_2$ globally as `weightedRate lam` such that every causal input pair
$q \in \mathcal{P}_n$ attains `weightedDirectedInfo Q q lam` at a corner of
`directedRatePentagon Q q`. -/
theorem exists_mem_directedRatePentagon_weightedRate_eq {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ lam : RateWeights, (∀ v : ℝ × ℝ, weightedRate lam v = α * v.1 + β * v.2) ∧
      ∀ q : CausalInputPair X₁ X₂ Y n,
        ∃ R ∈ directedRatePentagon Q q, weightedRate lam R = weightedDirectedInfo Q q lam := by
  rcases le_total β α with hba | hab
  · refine ⟨⟨α - β, 0, β, sub_nonneg.mpr hba, le_rfl, hβ⟩,
      fun _ ↦ by simp only [weightedRate_def]; ring, fun q ↦
      ⟨(directedInfoUser1 Q q, directedInfoSum Q q - directedInfoUser1 Q q), ?_,
        by simp only [weightedRate_def, weightedDirectedInfo_def]; ring⟩⟩
    rw [mem_directedRatePentagon_iff]
    have h1 := directedInfoUser1_nonneg Q q; have h1s := directedInfoUser1_le_directedInfoSum Q q
    have hsum := directedInfoSum_le_directedInfoUser1_add_directedInfoUser2 Q q
    exact ⟨h1, le_rfl, sub_nonneg.mpr h1s, by linarith, by linarith, by linarith⟩
  · refine ⟨⟨0, β - α, α, le_rfl, sub_nonneg.mpr hab, hα⟩,
      fun _ ↦ by simp only [weightedRate_def]; ring, fun q ↦
      ⟨(directedInfoSum Q q - directedInfoUser2 Q q, directedInfoUser2 Q q), ?_,
        by simp only [weightedRate_def, weightedDirectedInfo_def]; ring⟩⟩
    rw [mem_directedRatePentagon_iff]
    have h2 := directedInfoUser2_nonneg Q q; have h2s := directedInfoUser2_le_directedInfoSum Q q
    have hsum := directedInfoSum_le_directedInfoUser1_add_directedInfoUser2 Q q
    exact ⟨sub_nonneg.mpr h2s, by linarith, h2, le_rfl, by linarith, by linarith⟩

end PentagonInequalities

section CompactnessAndDownwardClosure

private abbrev ParamIdx (X₁ X₂ Y : Type*) (n : ℕ) :=
  (Σ t : Fin n, (Fin t.val → X₁) × (Fin t.val → Y) × X₁) ⊕
    (Σ t : Fin n, (Fin t.val → X₂) × (Fin t.val → Y) × X₂)

private def paramSimplex (X₁ X₂ Y : Type*) [Fintype X₁] [Fintype X₂] (n : ℕ) :
    Set (ParamIdx X₁ X₂ Y n → ℝ) :=
  (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ∩
    ((⋂ k : Σ t : Fin n, (Fin t.val → X₁) × (Fin t.val → Y),
      {θ | ∑ x₁ : X₁, θ (Sum.inl ⟨k.1, k.2.1, k.2.2, x₁⟩) = 1}) ∩
     (⋂ k : Σ t : Fin n, (Fin t.val → X₂) × (Fin t.val → Y),
      {θ | ∑ x₂ : X₂, θ (Sum.inr ⟨k.1, k.2.1, k.2.2, x₂⟩) = 1}))

private lemma isCompact_paramSimplex (X₁ X₂ Y : Type*) [Fintype X₁] [Fintype X₂] (n : ℕ) :
    IsCompact (paramSimplex X₁ X₂ Y n) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    ((isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const).inter
     (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const))

private def encodeCausalInput {X₁ X₂ Y : Type*} {n : ℕ} (q : CausalInputPair X₁ X₂ Y n) :
    ParamIdx X₁ X₂ Y n → ℝ
  | Sum.inl ⟨t, a, c, x₁⟩ => (q.kernel₁ t a c x₁).toReal
  | Sum.inr ⟨t, b, c, x₂⟩ => (q.kernel₂ t b c x₂).toReal

private lemma encodeCausalInput_mem {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] {n : ℕ}
    (q : CausalInputPair X₁ X₂ Y n) : encodeCausalInput q ∈ paramSimplex X₁ X₂ Y n := by
  refine ⟨fun i _ ↦ ?_, Set.mem_iInter.mpr fun _ ↦ sum_toReal_pmf_one _,
    Set.mem_iInter.mpr fun _ ↦ sum_toReal_pmf_one _⟩
  rcases i with ⟨t, a, c, x₁⟩ | ⟨t, b, c, x₂⟩
  · exact ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (q.kernel₁ t a c).coe_le_one x₁)⟩
  · exact ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (q.kernel₂ t b c).coe_le_one x₂)⟩

private def decodeCausalInput {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] {n : ℕ}
    (θ : ParamIdx X₁ X₂ Y n → ℝ) (hθ : θ ∈ paramSimplex X₁ X₂ Y n) :
    CausalInputPair X₁ X₂ Y n where
  kernel₁ t a c := PMF.ofFintype (fun x₁ ↦ ENNReal.ofReal (θ (Sum.inl ⟨t, a, c, x₁⟩))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x₁ _ ↦ (hθ.1 _ trivial).1,
      Set.mem_iInter.mp hθ.2.1 ⟨t, a, c⟩, ENNReal.ofReal_one])
  kernel₂ t b c := PMF.ofFintype (fun x₂ ↦ ENNReal.ofReal (θ (Sum.inr ⟨t, b, c, x₂⟩))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x₂ _ ↦ (hθ.1 _ trivial).1,
      Set.mem_iInter.mp hθ.2.2 ⟨t, b, c⟩, ENNReal.ofReal_one])

private lemma encode_decodeCausalInput {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] {n : ℕ}
    (θ : ParamIdx X₁ X₂ Y n → ℝ) (hθ : θ ∈ paramSimplex X₁ X₂ Y n) :
    encodeCausalInput (decodeCausalInput θ hθ) = θ := by
  ext i; rcases i with ⟨t, a, c, x₁⟩ | ⟨t, b, c, x₂⟩ <;>
    simp [encodeCausalInput, decodeCausalInput, ENNReal.toReal_ofReal (hθ.1 _ trivial).1]

private def trajWeight {X₁ X₂ Y : Type*} {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (θ : ParamIdx X₁ X₂ Y n → ℝ) (w : Traj X₁ X₂ Y n) : ℝ :=
  ∏ t : Fin n, (Q (w.1 t, w.2.1 t) (w.2.2 t)).toReal *
    θ (Sum.inl ⟨t, historyPrefix t w.1, historyPrefix t w.2.2, w.1 t⟩) *
    θ (Sum.inr ⟨t, historyPrefix t w.2.1, historyPrefix t w.2.2, w.2.1 t⟩)

private lemma trajWeight_encode {X₁ X₂ Y : Type*} {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (w : Traj X₁ X₂ Y n) :
    trajWeight Q (encodeCausalInput q) w = (causalTrajectoryLikelihood Q q w).toReal := by
  dsimp only [trajWeight]
  rw [causalTrajectoryLikelihood_def, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

private def shannonOf {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (θ : ParamIdx X₁ X₂ Y n → ℝ) (f : Traj X₁ X₂ Y n → α) : ℝ :=
  ∑ x : α, (∑ w ∈ Finset.univ.filter (fun w ↦ f w = x), trajWeight Q θ w).negMulLog

private lemma continuous_shannonOf {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (f : Traj X₁ X₂ Y n → α) :
    Continuous (fun θ : ParamIdx X₁ X₂ Y n → ℝ ↦ shannonOf Q θ f) :=
  continuous_finsetSum Finset.univ fun _ _ ↦ Real.continuous_negMulLog.comp
    (continuous_finsetSum _ fun _ _ ↦ continuous_finsetProd Finset.univ fun _ _ ↦
      (continuous_const.mul (continuous_apply _)).mul (continuous_apply _))

private lemma shannonOf_encode {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n)
    [MeasurableSpace (Traj X₁ X₂ Y n)] [MeasurableSingletonClass (Traj X₁ X₂ Y n)]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : Traj X₁ X₂ Y n → α) :
    shannonOf Q (encodeCausalInput q) f =
      shannonEntropyRVReal f (causalTrajectoryPMF Q q).toMeasure := by
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
  refine Finset.sum_congr rfl fun x _ ↦ congrArg Real.negMulLog ?_
  rw [Measure.real, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
    ← Measure.real, show f ⁻¹' {x} = ↑(Finset.univ.filter (fun w ↦ f w = x)) by ext w; simp,
    real_finset_causalTrajectory Q q]
  exact Finset.sum_congr rfl fun w _ ↦ trajWeight_encode Q q w

private def cmiOf {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (θ : ParamIdx X₁ X₂ Y n → ℝ) (U : Traj X₁ X₂ Y n → α) (V : Traj X₁ X₂ Y n → β)
    (W : Traj X₁ X₂ Y n → γ) : ℝ :=
  shannonOf Q θ (fun w ↦ (U w, W w)) + shannonOf Q θ (fun w ↦ (V w, W w)) -
    shannonOf Q θ (fun w ↦ ((U w, V w), W w)) - shannonOf Q θ W

private lemma continuous_cmiOf {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (U : Traj X₁ X₂ Y n → α) (V : Traj X₁ X₂ Y n → β) (W : Traj X₁ X₂ Y n → γ) :
    Continuous (fun θ : ParamIdx X₁ X₂ Y n → ℝ ↦ cmiOf Q θ U V W) :=
  (((continuous_shannonOf Q _).add (continuous_shannonOf Q _)).sub
    (continuous_shannonOf Q _)).sub (continuous_shannonOf Q _)

private lemma cmiOf_encode {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) [MeasurableSpace (Traj X₁ X₂ Y n)]
    [MeasurableSingletonClass (Traj X₁ X₂ Y n)] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (U : Traj X₁ X₂ Y n → α) (V : Traj X₁ X₂ Y n → β)
    (W : Traj X₁ X₂ Y n → γ) :
    cmiOf Q (encodeCausalInput q) U V W =
      condMutualInfoRVReal U V W (causalTrajectoryPMF Q q).toMeasure := by
  rw [cmiOf, condMutualInfoRVReal_eq_joint (aem _ _) (aem _ _) (aem _ _),
    shannonOf_encode, shannonOf_encode, shannonOf_encode, shannonOf_encode]

/-- For every discrete memoryless MAC `Q` and horizon `n`, the achievable rate-pentagon union
`directedRateRegion Q n` is compact in `ℝ × ℝ`. -/
theorem isCompact_directedRateRegion (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) :
    IsCompact (directedRateRegion Q n) := by
  classical
  let _ : MeasurableSpace X₁ := ⊤; let _ : MeasurableSpace X₂ := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X₁ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X₂ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let u1Fn : (ParamIdx X₁ X₂ Y n → ℝ) → ℝ := fun θ ↦ (∑ t : Fin n, cmiOf Q θ (fun w ↦ w.1 t)
    (fun w ↦ w.2.2 t) (fun w ↦ (inclusivePrefix t w.2.1, historyPrefix t w.2.2))) / (Real.log 2 * n)
  let u2Fn : (ParamIdx X₁ X₂ Y n → ℝ) → ℝ := fun θ ↦ (∑ t : Fin n, cmiOf Q θ (fun w ↦ w.2.1 t)
    (fun w ↦ w.2.2 t) (fun w ↦ (inclusivePrefix t w.1, historyPrefix t w.2.2))) / (Real.log 2 * n)
  let sumFn : (ParamIdx X₁ X₂ Y n → ℝ) → ℝ := fun θ ↦ (∑ t : Fin n, cmiOf Q θ
    (fun w ↦ (w.1 t, w.2.1 t)) (fun w ↦ w.2.2 t) (fun w ↦ historyPrefix t w.2.2)) /
    (Real.log 2 * n)
  have hu1_eq : ∀ q, u1Fn (encodeCausalInput q) = directedInfoUser1 Q q := fun q ↦ by
    rw [directedInfoUser1_def]; dsimp only [u1Fn]
    simp_rw [stepDirectedInfoUser1_eq, causalTrajectoryMeasure_eq,
      condMutualInfoBase2_eq_div_log2, ← cmiOf_encode Q q, ← Finset.sum_div, div_div]
  have hu2_eq : ∀ q, u2Fn (encodeCausalInput q) = directedInfoUser2 Q q := fun q ↦ by
    rw [directedInfoUser2_def]; dsimp only [u2Fn]
    simp_rw [stepDirectedInfoUser2_eq, causalTrajectoryMeasure_eq,
      condMutualInfoBase2_eq_div_log2, ← cmiOf_encode Q q, ← Finset.sum_div, div_div]
  have hsum_eq : ∀ q, sumFn (encodeCausalInput q) = directedInfoSum Q q := fun q ↦ by
    rw [directedInfoSum_def]; dsimp only [sumFn]
    simp_rw [stepDirectedInfoSum_eq, causalTrajectoryMeasure_eq,
      condMutualInfoBase2_eq_div_log2, ← cmiOf_encode Q q, ← Finset.sum_div, div_div]
  have hcu1 : Continuous u1Fn :=
    (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_cmiOf Q _ _ _).div_const _
  have hcu2 : Continuous u2Fn :=
    (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_cmiOf Q _ _ _).div_const _
  have hcsum : Continuous sumFn :=
    (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_cmiOf Q _ _ _).div_const _
  have hS := isCompact_paramSimplex X₁ X₂ Y n
  obtain ⟨B₁, hB₁⟩ := (hS.image hcu1).bddAbove; obtain ⟨B₂, hB₂⟩ := (hS.image hcu2).bddAbove
  let C : Set ((ℝ × ℝ) × (ParamIdx X₁ X₂ Y n → ℝ)) :=
    {p | p.1.1 ≤ u1Fn p.2 ∧ p.1.2 ≤ u2Fn p.2 ∧ p.1.1 + p.1.2 ≤ sumFn p.2}
  have hC : IsClosed C :=
    (isClosed_le continuous_fst.fst (hcu1.comp continuous_snd)).inter
      ((isClosed_le continuous_fst.snd (hcu2.comp continuous_snd)).inter
        (isClosed_le (continuous_fst.fst.add continuous_fst.snd) (hcsum.comp continuous_snd)))
  have himg : Prod.fst '' (((Set.Icc 0 B₁ ×ˢ Set.Icc 0 B₂) ×ˢ paramSimplex X₁ X₂ Y n) ∩ C) =
      directedRateRegion Q n := by
    rw [directedRateRegion_def]; ext R; constructor
    · rintro ⟨⟨⟨r₁, r₂⟩, θ⟩, ⟨⟨⟨⟨hr10, _⟩, ⟨hr20, _⟩⟩, hθ⟩, ⟨h1, h2, hs⟩⟩, rfl⟩
      refine Set.mem_iUnion.mpr ⟨decodeCausalInput θ hθ, ?_⟩
      rw [mem_directedRatePentagon_iff, ← encode_decodeCausalInput θ hθ] at *
      rw [hu1_eq] at h1; rw [hu2_eq] at h2; rw [hsum_eq] at hs
      exact ⟨hr10, h1, hr20, h2, add_nonneg hr10 hr20, hs⟩
    · intro hR; rw [Set.mem_iUnion] at hR; obtain ⟨q, hq⟩ := hR
      rw [mem_directedRatePentagon_iff] at hq; obtain ⟨h10, h1q, h20, h2q, _, hsq⟩ := hq
      refine ⟨(R, encodeCausalInput q), ⟨⟨⟨⟨h10, h1q.trans (hB₁ ⟨_, encodeCausalInput_mem q,
        hu1_eq q⟩)⟩, ⟨h20, h2q.trans (hB₂ ⟨_, encodeCausalInput_mem q, hu2_eq q⟩)⟩⟩,
        encodeCausalInput_mem q⟩, ?_⟩, rfl⟩
      dsimp only [C]; rw [Set.mem_ofPred_eq, hu1_eq, hu2_eq, hsum_eq]; exact ⟨h1q, h2q, hsq⟩
  rw [← himg]
  exact (((isCompact_Icc.prod isCompact_Icc).prod hS).inter_right hC).image continuous_fst

/-- For every discrete memoryless MAC `Q` and horizon `n`, Kramer's directed-information inner
bound region `directedInnerBoundRegion Q n` is compact in `ℝ × ℝ`. -/
theorem isCompact_directedInnerBoundRegion (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) :
    IsCompact (directedInnerBoundRegion Q n) := by
  rw [directedInnerBoundRegion_def]; exact (isCompact_directedRateRegion Q n).convexHull

private lemma scale_factor_props {r' r : ℝ} (h0 : 0 ≤ r') (h1 : r' ≤ r) :
    let c := if r = 0 then 0 else r' / r
    0 ≤ c ∧ c ≤ 1 ∧ c * r = r' := by
  dsimp only; split_ifs with h
  · exact ⟨le_rfl, zero_le_one, by simp [le_antisymm (h ▸ h1) h0]⟩
  · exact ⟨div_nonneg h0 (h0.trans h1),
      (div_le_one (lt_of_le_of_ne (h0.trans h1) (Ne.symm h))).mpr h1, div_mul_cancel₀ _ h⟩

/-- Kramer's directed-information inner bound region `directedInnerBoundRegion Q n` is
coordinate-wise downward closed in `ℝ_{\ge 0}^2`. -/
theorem directedInnerBoundRegion_downward_closed (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ)
    {R R' : ℝ × ℝ} (hR : R ∈ directedInnerBoundRegion Q n)
    (h10 : 0 ≤ R'.1) (h11 : R'.1 ≤ R.1) (h20 : 0 ≤ R'.2) (h21 : R'.2 ≤ R.2) :
    R' ∈ directedInnerBoundRegion Q n := by
  obtain ⟨ha0, ha1, haR⟩ := scale_factor_props h10 h11
  obtain ⟨hb0, hb1, hbR⟩ := scale_factor_props h20 h21
  let a := if R.1 = 0 then 0 else R'.1 / R.1; let b := if R.2 = 0 then 0 else R'.2 / R.2
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v ↦ (a * v.1, b * v.2)
      map_add' := fun _ _ ↦ Prod.ext (mul_add _ _ _) (mul_add _ _ _)
      map_smul' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp; ring) }
  have hLsub : L '' directedRateRegion Q n ⊆ directedRateRegion Q n := by
    rintro _ ⟨v, hv, rfl⟩; rw [directedRateRegion_def, Set.mem_iUnion] at hv ⊢
    obtain ⟨q, hq⟩ := hv; refine ⟨q, ?_⟩; rw [mem_directedRatePentagon_iff] at hq ⊢
    obtain ⟨v10, v1q, v20, v2q, _, vsq⟩ := hq
    exact ⟨mul_nonneg ha0 v10, (mul_le_of_le_one_left v10 ha1).trans v1q,
      mul_nonneg hb0 v20, (mul_le_of_le_one_left v20 hb1).trans v2q,
      add_nonneg (mul_nonneg ha0 v10) (mul_nonneg hb0 v20),
      (add_le_add (mul_le_of_le_one_left v10 ha1) (mul_le_of_le_one_left v20 hb1)).trans vsq⟩
  rw [directedInnerBoundRegion_def] at hR ⊢
  have hmem : L R ∈ L '' convexHull ℝ (directedRateRegion Q n) := ⟨R, hR, rfl⟩
  rw [show L R = R' from Prod.ext haR hbR, LinearMap.image_convexHull] at hmem
  exact convexHull_mono hLsub hmem

end CompactnessAndDownwardClosure

section HyperplaneDuality

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Every rate pair satisfying all nonnegative weighted-rate inequalities belongs to Kramer's
directed-information inner bound region (converse separating-hyperplane inclusion of Eq. (8)). -/
theorem dualInnerBoundRegion_subset_directedInnerBoundRegion
    [Nonempty X₁] [Nonempty X₂] (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) :
    dualInnerBoundRegion Q n ⊆ directedInnerBoundRegion Q n := by
  intro R hR; by_contra hR_not
  rw [dualInnerBoundRegion_def] at hR; obtain ⟨hR1, hR2, hRsup⟩ := hR
  let q₀ : CausalInputPair X₁ X₂ Y n :=
    ⟨fun _ _ _ ↦ PMF.pure (Classical.arbitrary X₁), fun _ _ _ ↦ PMF.pure (Classical.arbitrary X₂)⟩
  have hne : (directedInnerBoundRegion Q n).Nonempty := by
    refine ⟨(0, 0), ?_⟩; rw [directedInnerBoundRegion_def]; refine subset_convexHull ℝ _ ?_
    rw [directedRateRegion_def, Set.mem_iUnion]; refine ⟨q₀, ?_⟩; rw [mem_directedRatePentagon_iff]
    exact ⟨le_rfl, directedInfoUser1_nonneg Q q₀, le_rfl, directedInfoUser2_nonneg Q q₀,
      by simp, by simpa using directedInfoSum_nonneg Q q₀⟩
  let distSq : ℝ × ℝ → ℝ := fun v ↦ (R.1 - v.1) ^ 2 + (R.2 - v.2) ^ 2
  have hcont : Continuous distSq :=
    ((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2)
  obtain ⟨u, hu_mem, hu_min⟩ :=
    (isCompact_directedInnerBoundRegion Q n).exists_isMinOn hne hcont.continuousOn
  have hu_dual := directedInnerBoundRegion_subset_dualInnerBoundRegion Q n hu_mem
  rw [dualInnerBoundRegion_def] at hu_dual; obtain ⟨hu1, hu2, _⟩ := hu_dual
  have hpos : 0 < distSq u := by
    refine lt_of_le_of_ne (by positivity) fun h0 ↦ hR_not ?_
    dsimp only [distSq] at h0
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0.symm
    exact (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)).symm
      (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)).symm) ▸ hu_mem
  have hu1_le : u.1 ≤ R.1 := by
    by_contra hlt; push Not at hlt
    have hmin' : distSq u ≤ distSq (R.1, u.2) :=
      hu_min (directedInnerBoundRegion_downward_closed Q n hu_mem hR1 hlt.le hu2 le_rfl)
    dsimp only [distSq] at hmin'; nlinarith [sq_nonneg (R.1 - u.1)]
  have hu2_le : u.2 ≤ R.2 := by
    by_contra hlt; push Not at hlt
    have hmin' : distSq u ≤ distSq (u.1, R.2) :=
      hu_min (directedInnerBoundRegion_downward_closed Q n hu_mem hu1 le_rfl hR2 hlt.le)
    dsimp only [distSq] at hmin'; nlinarith [sq_nonneg (R.2 - u.2)]
  let α : ℝ := R.1 - u.1; let β : ℝ := R.2 - u.2
  have hα : 0 ≤ α := sub_nonneg.mpr hu1_le; have hβ : 0 ≤ β := sub_nonneg.mpr hu2_le
  have hsep : ∀ v ∈ directedInnerBoundRegion Q n, α * v.1 + β * v.2 ≤ α * u.1 + β * u.2 := by
    intro v hv; by_contra hgt; push Not at hgt
    let num : ℝ := α * (v.1 - u.1) + β * (v.2 - u.2)
    let den : ℝ := (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 + 1
    have hnum : 0 < num := by dsimp only [num]; linarith
    have hden : 0 < den := by dsimp only [den]; positivity
    let t : ℝ := min 1 (num / den)
    have ht0 : 0 ≤ t := le_min zero_le_one (div_nonneg hnum.le hden.le)
    have ht1 : t ≤ 1 := min_le_left 1 (num / den)
    have hmin' : distSq u ≤ distSq ((1 - t) • u + t • v) :=
      hu_min ((convex_directedInnerBoundRegion Q n) hu_mem hv (sub_nonneg.mpr ht1) ht0 (by ring))
    have htpos : 0 < t := lt_min zero_lt_one (div_pos hnum hden)
    have htd : t * ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) < num :=
      calc t * ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2)
          ≤ (num / den) * ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ < (num / den) * den :=
            mul_lt_mul_of_pos_left (by dsimp only [den]; linarith) (div_pos hnum hden)
        _ = num := div_mul_cancel₀ _ hden.ne'
    dsimp only [distSq, num, α, β] at hmin' htd
    have hexp : (R.1 - ((1 - t) * u.1 + t * v.1)) ^ 2 + (R.2 - ((1 - t) * u.2 + t * v.2)) ^ 2 -
        ((R.1 - u.1) ^ 2 + (R.2 - u.2) ^ 2) =
        t * (t * ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) -
          2 * ((R.1 - u.1) * (v.1 - u.1) + (R.2 - u.2) * (v.2 - u.2))) := by ring
    have hle0 : (0 : ℝ) ≤ (R.1 - ((1 - t) * u.1 + t * v.1)) ^ 2 +
        (R.2 - ((1 - t) * u.2 + t * v.2)) ^ 2 - ((R.1 - u.1) ^ 2 + (R.2 - u.2) ^ 2) := by
      simpa using sub_nonneg.mpr hmin'
    rw [hexp] at hle0; nlinarith
  obtain ⟨lam, hlam_eq, hlam_q⟩ := exists_mem_directedRatePentagon_weightedRate_eq Q hα hβ
  have hsup_le : supWeightedDirectedInfo Q n lam ≤ α * u.1 + β * u.2 := by
    refine csSup_le ⟨_, ⟨q₀, rfl⟩⟩ ?_; rintro _ ⟨q, rfl⟩
    obtain ⟨p, hp_mem, hp_eq⟩ := hlam_q q
    have hp_in : p ∈ directedInnerBoundRegion Q n := by
      rw [directedInnerBoundRegion_def]
      exact subset_convexHull ℝ _ (by rw [directedRateRegion_def, Set.mem_iUnion]; exact ⟨q,
        hp_mem⟩)
    dsimp only; rw [← hp_eq, hlam_eq]; exact hsep p hp_in
  have hR_le := (hRsup lam).trans hsup_le; rw [hlam_eq] at hR_le
  dsimp only [distSq] at hpos
  have hgap : (R.1 - u.1) ^ 2 + (R.2 - u.2) ^ 2 = (α * R.1 + β * R.2) - (α * u.1 + β * u.2) := by
    dsimp only [α, β]; ring
  linarith

/-- Kramer's directed-information inner bound region equals its supporting-hyperplane dual
characterization (`Fact 1`, Eq. (8)): `directedInnerBoundRegion Q n = dualInnerBoundRegion Q n`. -/
theorem directedInnerBoundRegion_eq_dualInnerBoundRegion
    [Nonempty X₁] [Nonempty X₂] (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) :
    directedInnerBoundRegion Q n = dualInnerBoundRegion Q n :=
  Set.Subset.antisymm
    (directedInnerBoundRegion_subset_dualInnerBoundRegion Q n)
    (dualInnerBoundRegion_subset_directedInnerBoundRegion Q n)

end HyperplaneDuality

end Papers.arxiv_2202_02320
