module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Zapata, "On the representation of
weakly maxitive monetary risk measures and their rate functions", arXiv:2207.05982 (v1),
https://arxiv.org/abs/2207.05982. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_05982.RiskRepresentation

/-!
# Representation of Weakly Maxitive Risk Measures and Conjugate Rate Functions

This module formalizes Section 4 (*Main result*) of José M. Zapata, *"On the representation of
weakly maxitive monetary risk measures and their rate functions"* (`arXiv:2207.05982v1`):

1. **Joint maxitivity (`Assumption 4.1`, `SatisfiesJointMaxitivity`)**: pairs of monetary risk
   measures $(\underline{\phi}, \overline{\phi})$ on $B(E)$ satisfying $\underline{\phi} \le
   \overline{\phi}$, weak maxitivity of $\overline{\phi}$, and the mixed upper-by-lower
   semicontinuous supremum bound $\underline{\phi}(f) \le \underline{\phi}(g_1) \vee
   \bigvee_{i=2}^N \overline{\phi}(g_i)$, together with the single-functional specialization
   (`Remark 4.2`).
2. **$\mathcal{H}$-conjugate and $\mathcal{H}$-exposed points (`conjugateOn`, `IsHExposingFun`,
   `IsHExposed`, `exposedLocus`)**: the conjugate
   $\overline{\phi}_{\mathcal{H}}^*(x) = \sup_{f \in \mathcal{H}} \{f(x) - \overline{\phi}(f)\}$,
   upper semicontinuity of $y \mapsto f(y) - \overline{\phi}_{\mathcal{H}}^*(y)$, finiteness at
   exposed points (`Remark 4.8`), and the exposed locus $\mathscr{E}$.
3. **Supporting lemmas (`Lemma 4.9`, `Lemma 4.10`, `Proposition 4.11`)**: domination
   $\overline{\phi}_{\mathcal{H}}^*(x) \le \overline{I}(x) \le \underline{I}(x)$, uniform
   separation of exposed points off compact complements on regular spaces, and neighborhood
   localization $\overline{\phi}(f 1_U - \infty 1_{U^c}) = \overline{\phi}(f) =
   \underline{\phi}(f) = \underline{\phi}(f 1_U - \infty 1_{U^c})$ at $x \in \mathscr{E}$.
4. **Main representation theorem (`Theorem 4.5`)**: identification
   $\underline{I}(x) = \overline{I}(x) = \overline{\phi}_{\mathcal{H}}^*(x)$ on $\mathscr{E}$,
   closed-set upper LDP bound, exposed open-set lower LDP bound, and full LDP and LP with rate
   function $\overline{\phi}_{\mathcal{H}}^*$ under richness of $\mathcal{H}$-exposed points.

## Main declarations

- `Papers.arxiv_2207_05982.SatisfiesJointMaxitivity`,
  `Papers.arxiv_2207_05982.satisfiesJointMaxitivity_def`,
  `Papers.arxiv_2207_05982.satisfiesJointMaxitivity_iff`,
  `Papers.arxiv_2207_05982.IsWeaklyMaxitiveRiskMeasure.satisfiesJointMaxitivity`.
- `Papers.arxiv_2207_05982.conjugateOn`, `Papers.arxiv_2207_05982.conjugateOn_def`,
  `Papers.arxiv_2207_05982.IsHExposingFun`, `Papers.arxiv_2207_05982.IsHExposed`,
  `Papers.arxiv_2207_05982.exposedLocus`, `Papers.arxiv_2207_05982.HasRichExposedPoints`.
- `Papers.arxiv_2207_05982.SatisfiesJointMaxitivity.conjugateOn_le_coe_minRateFunction`,
  `Papers.arxiv_2207_05982.IsHExposingFun.exists_isOpen_closure_subset`,
  `Papers.arxiv_2207_05982.SatisfiesJointMaxitivity.map_indicatorBot_eq_of_mem_exposedLocus`.
- `Papers.arxiv_2207_05982.SatisfiesJointMaxitivity`
    (`.minRateFunction_eq_conjugateOn_of_mem_exposedLocus`),
  `Papers.arxiv_2207_05982.SatisfiesJointMaxitivity`
    (`.riskConcentration_closed_le_neg_iInf_conjugateOn`),
  `Papers.arxiv_2207_05982.SatisfiesJointMaxitivity`
    (`.neg_iInf_exposedLocus_le_riskConcentration_open`),
  `Papers.arxiv_2207_05982.SatisfiesJointMaxitivity`
    (`.hasRiskPairLDP_and_LP_of_hasRichExposedPoints`).

## Source correspondence

- Section 4 (`\label{sec:main}`, lines 564–579 of `submissionJMAA.tex`), Assumption
  `\label{ass:jointMax}` and Remark 4.2: `SatisfiesJointMaxitivity`,
  `IsWeaklyMaxitiveRiskMeasure.satisfiesJointMaxitivity`.
- Section 4, conjugate, `\eqref{eq:niceExp}`, and Remark 4.8 (lines 602–622): `conjugateOn`,
  `IsHExposingFun`, `IsHExposed`, `IsHExposed.conjugateOn_lt_top`, `exposedLocus`.
- Section 4, Lemma `\label{lem:rateMinKappa}` (lines 676–703):
  `SatisfiesJointMaxitivity.conjugateOn_le_coe_minRateFunction`.
- Section 4, Lemma `\label{lem:unifExposed}` (lines 705–737):
  `IsHExposingFun.exists_isOpen_closure_subset`.
- Section 4, Proposition `\label{eq:concentrationExp}` (lines 739–816):
  `SatisfiesJointMaxitivity.map_indicatorBot_eq_of_mem_exposedLocus`.
- Section 4, Theorem `\label{thm:main}` (`\eqref{eq:condition}`, lines 625–645 & 820–872):
  `HasRichExposedPoints`,
  `SatisfiesJointMaxitivity.minRateFunction_eq_conjugateOn_of_mem_exposedLocus`,
  `SatisfiesJointMaxitivity.riskConcentration_closed_le_neg_iInf_conjugateOn`,
  `SatisfiesJointMaxitivity.neg_iInf_exposedLocus_le_riskConcentration_open`,
  `SatisfiesJointMaxitivity.hasRiskPairLDP_and_LP_of_hasRichExposedPoints`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_05982

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Joint Maxitivity Assumption -/

section JointMaxitivity

/-- **Assumption 4.1**: a pair `(φ_low, φ_up)` of monetary risk measures
on `BorelBotFun E` satisfies joint maxitivity if `φ_low f ≤ φ_up f` for all `f ∈ B(E)`, `φ_up` is
weakly maxitive, and whenever $f \in U(E)$ and $g_0, g_1, \dots, g_N \in L(E)$ satisfy
$f \le g_0 \vee \bigvee_{i=1}^N g_i$, one has
$\underline{\phi}(f) \le \underline{\phi}(g_0) \vee \bigvee_{i=1}^N \overline{\phi}(g_i)$. -/
structure SatisfiesJointMaxitivity {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (φ_low φ_up : BorelBotFun E → EReal) : Prop where
  /-- `φ_low` is a monetary risk measure. -/
  isBorelMonetaryRiskMeasure_low : IsBorelMonetaryRiskMeasure φ_low
  /-- `φ_up` is a weakly maxitive monetary risk measure. -/
  isWeaklyMaxitiveRiskMeasure_up : IsWeaklyMaxitiveRiskMeasure φ_up
  /-- Pointwise ordering $\underline{\phi}(f) \le \overline{\phi}(f)$ on $B(E)$. -/
  map_low_le_up : ∀ f : BorelBotFun E, φ_low f ≤ φ_up f
  /-- Mixed upper-by-lower semicontinuous finite supremum bound. -/
  map_usc_le_low_sup_up : ∀ (f : BorelBotFun E), f.IsUSC →
    ∀ (N : ℕ) (g : Fin (N + 1) → BorelBotFun E), (∀ i, (g i).IsLSC) →
      f ≤ Finset.univ.sup g →
      φ_low f ≤ φ_low (g 0) ⊔ Finset.univ.sup (fun i : Fin N ↦ φ_up (g i.succ))

/-- Explicit conjunction unfolding of `SatisfiesJointMaxitivity`. -/
theorem satisfiesJointMaxitivity_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (φ_low φ_up : BorelBotFun E → EReal) :
    SatisfiesJointMaxitivity φ_low φ_up ↔
      IsBorelMonetaryRiskMeasure φ_low ∧ IsWeaklyMaxitiveRiskMeasure φ_up ∧
        (∀ f : BorelBotFun E, φ_low f ≤ φ_up f) ∧
        (∀ (f : BorelBotFun E), f.IsUSC →
          ∀ (N : ℕ) (g : Fin (N + 1) → BorelBotFun E), (∀ i, (g i).IsLSC) →
            f ≤ Finset.univ.sup g →
            φ_low f ≤ φ_low (g 0) ⊔ Finset.univ.sup (fun i : Fin N ↦ φ_up (g i.succ))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

@[grind =]
theorem satisfiesJointMaxitivity_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {φ_low φ_up : BorelBotFun E → EReal} :
    SatisfiesJointMaxitivity φ_low φ_up ↔
      IsBorelMonetaryRiskMeasure φ_low ∧ IsWeaklyMaxitiveRiskMeasure φ_up ∧
        (∀ f : BorelBotFun E, φ_low f ≤ φ_up f) ∧
        (∀ (f : BorelBotFun E), f.IsUSC →
          ∀ (N : ℕ) (g : Fin (N + 1) → BorelBotFun E), (∀ i, (g i).IsLSC) →
            f ≤ Finset.univ.sup g →
            φ_low f ≤ φ_low (g 0) ⊔ Finset.univ.sup (fun i : Fin N ↦ φ_up (g i.succ))) :=
  satisfiesJointMaxitivity_def φ_low φ_up

/-- **Remark 4.2**: a single weakly maxitive monetary risk measure `φ` satisfies
`SatisfiesJointMaxitivity φ φ`. -/
theorem IsWeaklyMaxitiveRiskMeasure.satisfiesJointMaxitivity {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {φ : BorelBotFun E → EReal} (hφ : IsWeaklyMaxitiveRiskMeasure φ) :
    SatisfiesJointMaxitivity φ φ where
  isBorelMonetaryRiskMeasure_low := hφ.toIsBorelMonetaryRiskMeasure
  isWeaklyMaxitiveRiskMeasure_up := hφ
  map_low_le_up _ := le_rfl
  map_usc_le_low_sup_up f hf N g hg hcov := by
    refine (hφ.map_usc_le_sup_lsc f hf (N + 1) g hg hcov).trans ?_
    refine Finset.sup_le fun j _ ↦ ?_
    refine Fin.cases le_sup_left (fun b ↦ le_sup_of_le_right ?_) j
    exact Finset.le_sup (s := Finset.univ) (f := fun i : Fin N ↦ φ (g i.succ)) (Finset.mem_univ b)

/-- `Finset`-indexed form of the mixed upper-by-lower semicontinuous bound in
`SatisfiesJointMaxitivity`. -/
theorem SatisfiesJointMaxitivity.map_usc_le_low_sup_finset_up {E ι : Type*}
    [TopologicalSpace E] [MeasurableSpace E] {φ_low φ_up : BorelBotFun E → EReal}
    (h : SatisfiesJointMaxitivity φ_low φ_up) {f : BorelBotFun E} (hf : f.IsUSC)
    {g₀ : BorelBotFun E} (hg₀ : g₀.IsLSC) (s : Finset ι) {g : ι → BorelBotFun E}
    (hg : ∀ i ∈ s, (g i).IsLSC) (hle : f ≤ g₀ ⊔ s.sup g) :
    φ_low f ≤ φ_low g₀ ⊔ s.sup (fun i ↦ φ_up (g i)) := by
  classical
  let e : Fin s.card ≃ {i // i ∈ s} := s.equivFin.symm
  let G : Fin (s.card + 1) → BorelBotFun E := Fin.cons g₀ (fun k ↦ g (e k).1)
  have hG : ∀ j, (G j).IsLSC := Fin.cases hg₀ (fun k ↦ hg (e k).1 (e k).2)
  have hcov : f ≤ Finset.univ.sup G := fun x ↦ by
    refine (hle x).trans ?_
    rw [BorelBotFun.sup_apply, BorelBotFun.finset_sup_apply, Fin.univ_succ, Finset.sup_cons,
      BorelBotFun.sup_apply, BorelBotFun.finset_sup_apply]
    simp only [G, Fin.cons_zero]
    refine sup_le le_sup_left (Finset.sup_le fun i his ↦ ?_)
    refine le_sup_of_le_right ?_
    let k : Fin s.card := e.symm ⟨i, his⟩
    have hk : G k.succ x = g i x := by simp [G, k]
    rw [← hk]
    exact Finset.le_sup (s := Finset.map ⟨Fin.succ, Fin.succ_injective _⟩ Finset.univ)
      (f := fun j : Fin (s.card + 1) ↦ G j x)
      (Finset.mem_map_of_mem _ (Finset.mem_univ k))
  refine (h.map_usc_le_low_sup_up f hf s.card G hG hcov).trans ?_
  simp only [G, Fin.cons_zero, Fin.cons_succ]
  refine sup_le le_sup_left (Finset.sup_le fun k _ ↦ ?_)
  exact le_sup_of_le_right (Finset.le_sup (f := fun i ↦ φ_up (g i)) (e k).2)

end JointMaxitivity

/-! ### 2. $\mathcal{H}$-Conjugate, $\mathcal{H}$-Exposed Points, and Exposed Locus $\mathscr{E}$ -/

section ConjugateAndExposed

private lemma le_coe_ennreal_biInf {α : Type*} {S : Set α} {I : α → ℝ≥0∞} {z : EReal}
    (h : ∀ x ∈ S, z ≤ (I x : EReal)) :
    z ≤ ((⨅ x ∈ S, I x : ℝ≥0∞) : EReal) := by
  cases hinf : ⨅ x ∈ S, I x with
  | top => simp
  | coe r =>
    refine EReal.le_of_forall_lt_iff_le.1 fun a ha ↦ ?_
    have hr_lt : r < a := by
      rw [← EReal.coe_lt_coe_iff, ← EReal.coe_nnreal_eq_coe_real]
      exact ha
    have hlt_inf : (⨅ x ∈ S, I x) < ENNReal.ofReal a := by
      rw [hinf, ENNReal.ofReal_eq_coe_nnreal (le_trans r.2 hr_lt.le)]
      exact ENNReal.coe_lt_coe.2 hr_lt
    rw [iInf_lt_iff] at hlt_inf
    obtain ⟨x, hlt_inf⟩ := hlt_inf
    rw [iInf_lt_iff] at hlt_inf
    obtain ⟨hxS, hxI⟩ := hlt_inf
    have hzx := h x hxS
    have hxI' : (I x : EReal) < (a : EReal) := by
      have hof : ((ENNReal.ofReal a : ℝ≥0∞) : EReal) = (a : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (le_trans r.2 hr_lt.le)]
      rw [← hof, EReal.coe_ennreal_lt_coe_ennreal_iff]
      exact hxI
    exact (hzx.trans_lt hxI').le

private lemma sub_le_comm_of_ne_top_local {y a b : EReal} (hy : y ≠ ⊤) :
    y - a ≤ b ↔ y - b ≤ a := by
  induction y with
  | bot => simp
  | coe r =>
    induction a with
    | bot =>
      induction b <;> simp [← EReal.coe_sub, EReal.coe_ne_top, EReal.coe_ne_bot]
    | coe u =>
      induction b with
      | bot =>
        simp [← EReal.coe_sub, EReal.coe_ne_top, EReal.coe_ne_bot]
      | coe v =>
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      | top => simp
    | top =>
      induction b <;> simp
  | top => exact (hy rfl).elim

/-- The conjugate $\overline{\phi}_{\mathcal{H}}^*(x) = \sup_{f \in \mathcal{H}}
\{f(x) - \overline{\phi}(f)\}$ of `φ_up` with respect to a set `H : Set C(E, ℝ)` of continuous
real-valued functions on `E`. -/
def conjugateOn {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) (x : E) : EReal :=
  ⨆ f ∈ H, ((f x : EReal) - φ_up (BorelBotFun.ofContinuousMap f))

/-- Definitional unfolding of `conjugateOn`. -/
theorem conjugateOn_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) (x : E) :
    conjugateOn φ_up H x = ⨆ f ∈ H, ((f x : EReal) - φ_up (BorelBotFun.ofContinuousMap f)) := by
  rfl

/-- Each `f ∈ H` bounds `conjugateOn φ_up H x` from below by `f x - φ_up f`. -/
theorem sub_le_conjugateOn {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_up : BorelBotFun E → EReal) {H : Set C(E, ℝ)} {f : C(E, ℝ)}
    (hf : f ∈ H) (x : E) :
    (f x : EReal) - φ_up (BorelBotFun.ofContinuousMap f) ≤ conjugateOn φ_up H x :=
  le_iSup₂ (f := fun (g : C(E, ℝ)) (_ : g ∈ H) ↦
    (g x : EReal) - φ_up (BorelBotFun.ofContinuousMap g)) f hf

/-- Monotonicity of `conjugateOn φ_up H` in the test family `H`. -/
theorem conjugateOn_mono_set {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_up : BorelBotFun E → EReal) {H₁ H₂ : Set C(E, ℝ)}
    (hH : H₁ ⊆ H₂) (x : E) :
    conjugateOn φ_up H₁ x ≤ conjugateOn φ_up H₂ x :=
  iSup₂_le fun _ hf ↦ sub_le_conjugateOn φ_up (hH hf) x

/-- Lower semicontinuity of `conjugateOn φ_up H : E → EReal`. -/
theorem lowerSemicontinuous_conjugateOn {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) :
    LowerSemicontinuous (conjugateOn φ_up H) := by
  have hterm : ∀ f : C(E, ℝ),
      LowerSemicontinuous (fun x : E ↦ (f x : EReal) - φ_up (BorelBotFun.ofContinuousMap f)) := by
    intro f
    simp only [sub_eq_add_neg]
    cases hz : -φ_up (BorelBotFun.ofContinuousMap f) with
    | bot =>
      have hconst : (fun x : E ↦ (f x : EReal) + (⊥ : EReal)) = fun _ ↦ ⊥ :=
        funext fun _ ↦ EReal.add_bot _
      exact hconst ▸ lowerSemicontinuous_const
    | coe r =>
      have hf : LowerSemicontinuous (fun x : E ↦ (f x : EReal)) :=
        (continuous_coe_real_ereal.comp f.continuous).lowerSemicontinuous
      exact hf.add' lowerSemicontinuous_const fun _ ↦
        EReal.continuousAt_add (.inr (EReal.coe_ne_bot r)) (.inr (EReal.coe_ne_top r))
    | top =>
      have hconst : (fun x : E ↦ (f x : EReal) + (⊤ : EReal)) = fun _ ↦ (⊤ : EReal) :=
        funext fun x ↦ EReal.add_top_of_ne_bot (EReal.coe_ne_bot (f x))
      rw [hconst]
      exact lowerSemicontinuous_const
  exact lowerSemicontinuous_biSup fun f _ ↦ hterm f

/-- Upper semicontinuity of `y ↦ f y - \overline{\phi}_{\mathcal{H}}^*(y)` for every
`f : C(E, ℝ)`. -/
theorem upperSemicontinuous_coe_sub_conjugateOn {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (φ_up : BorelBotFun E → EReal)
    (H : Set C(E, ℝ)) (f : C(E, ℝ)) :
    UpperSemicontinuous (fun y : E ↦ (f y : EReal) - conjugateOn φ_up H y) := by
  have hlsc := lowerSemicontinuous_conjugateOn φ_up H
  rw [upperSemicontinuous_iff_isClosed_preimage]; intro a
  induction a with
  | bot =>
    have hpre : (fun y : E ↦ (f y : EReal) - conjugateOn φ_up H y) ⁻¹' Set.Ici ⊥ = Set.univ := by
      ext y; simp
    exact hpre ▸ isClosed_univ
  | top =>
    have hpre : (fun y : E ↦ (f y : EReal) - conjugateOn φ_up H y) ⁻¹' Set.Ici ⊤ =
        conjugateOn φ_up H ⁻¹' Set.Iic ⊥ := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ici, top_le_iff, Set.mem_Iic, le_bot_iff]
      cases hz : conjugateOn φ_up H y with
      | bot => simp
      | coe r =>
        rw [← EReal.coe_sub]
        exact iff_of_false (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
      | top => simp
    exact hpre ▸ hlsc.isClosed_preimage ⊥
  | coe c =>
    have hpre : (fun y : E ↦ (f y : EReal) - conjugateOn φ_up H y) ⁻¹' Set.Ici (c : EReal) =
        {y : E | conjugateOn φ_up H y ≤ ((f y - c : ℝ) : EReal)} := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
      cases hz : conjugateOn φ_up H y with
      | bot => simp
      | coe r =>
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      | top =>
        simp [-EReal.coe_sub, EReal.coe_ne_bot, EReal.coe_ne_top]
    rw [hpre, ← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
    obtain ⟨q, hfq, hqz⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    refine ⟨{z : E | ((f z - c : ℝ) : EReal) < (q : EReal)} ∩
        {z : E | (q : EReal) < conjugateOn φ_up H z}, ?_, ?_, ⟨hfq, hqz⟩⟩
    · intro z hz hle
      have h1 : ((f z - c : ℝ) : EReal) < (q : EReal) := hz.1
      have h2 : (q : EReal) < conjugateOn φ_up H z := hz.2
      exact not_lt_of_ge hle (lt_trans h1 h2)
    · have hf_open : IsOpen {z : E | ((f z - c : ℝ) : EReal) < (q : EReal)} := by
        have hEq : {z : E | ((f z - c : ℝ) : EReal) < (q : EReal)} =
            {z : E | f z - c < q} := by
          ext z; exact EReal.coe_lt_coe_iff
        rw [hEq]
        exact isOpen_lt (f.continuous.sub continuous_const) continuous_const
      exact hf_open.inter (hlsc.isOpen_preimage (q : EReal))

/-- `f : C(E, ℝ)` is an *exposing function* for `x : E` with respect to `conjugateOn φ_up H` if
`f ∈ H` and $f(y) - \overline{\phi}_{\mathcal{H}}^*(y) < f(x) - \overline{\phi}_{\mathcal{H}}^*(x)$
for all $y \ne x$. -/
def IsHExposingFun {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) (x : E) (f : C(E, ℝ)) : Prop :=
  f ∈ H ∧ ∀ y : E, y ≠ x →
    (f y : EReal) - conjugateOn φ_up H y < (f x : EReal) - conjugateOn φ_up H x

/-- Definitional unfolding of `IsHExposingFun`. -/
theorem isHExposingFun_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) (x : E)
    (f : C(E, ℝ)) :
    IsHExposingFun φ_up H x f ↔
      f ∈ H ∧ ∀ y : E, y ≠ x →
        (f y : EReal) - conjugateOn φ_up H y < (f x : EReal) - conjugateOn φ_up H x := Iff.rfl

/-- `x : E` is an *$\mathcal{H}$-exposed point* of $\overline{\phi}_{\mathcal{H}}^*$ if it admits
an exposing function `f ∈ H`. -/
def IsHExposed {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) (x : E) : Prop :=
  ∃ f : C(E, ℝ), IsHExposingFun φ_up H x f

/-- Definitional unfolding of `IsHExposed`. -/
theorem isHExposed_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) (x : E) :
    IsHExposed φ_up H x ↔ ∃ f : C(E, ℝ), IsHExposingFun φ_up H x f := Iff.rfl

/-- **Remark 4.8**: on a nontrivial space `E`, if `f` exposes `x` for `conjugateOn φ_up H`,
then $\perp < f(x) - \overline{\phi}_{\mathcal{H}}^*(x)$ and
$\overline{\phi}_{\mathcal{H}}^*(x) < \top$. -/
theorem IsHExposingFun.bot_lt_sub_conjugateOn {E : Type*} [TopologicalSpace E] [Nontrivial E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {φ_up : BorelBotFun E → EReal}
    {H : Set C(E, ℝ)} {x : E} {f : C(E, ℝ)} (hf : IsHExposingFun φ_up H x f) :
    ⊥ < (f x : EReal) - conjugateOn φ_up H x := by
  obtain ⟨y, hyx⟩ := exists_ne x
  exact lt_of_le_of_lt bot_le (hf.2 y hyx)

/-- **Remark 4.8**: on a nontrivial space `E`, every $\mathcal{H}$-exposed point `x` satisfies
$\overline{\phi}_{\mathcal{H}}^*(x) < \top$. -/
theorem IsHExposed.conjugateOn_lt_top {E : Type*} [TopologicalSpace E] [Nontrivial E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {φ_up : BorelBotFun E → EReal}
    {H : Set C(E, ℝ)} {x : E} (hx : IsHExposed φ_up H x) :
    conjugateOn φ_up H x < ⊤ := by
  obtain ⟨f, hf⟩ := hx
  have hbot := hf.bot_lt_sub_conjugateOn
  cases hz : conjugateOn φ_up H x with
  | bot => simp
  | coe r => exact EReal.coe_lt_top r
  | top =>
    rw [hz] at hbot
    simp at hbot

/-- The exposed locus $\mathscr{E}$ (`\eqref{eq:niceExp}`): all $\mathcal{H}$-exposed points
`x ∈ E` admitting an exposing function `f ∈ H` such that $\overline{\phi}(f) = \underline{\phi}(f)$
and $f \in B_{\overline{\phi}}(E)$. -/
def exposedLocus {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (φ_low φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) : Set E :=
  {x : E | ∃ f : C(E, ℝ), IsHExposingFun φ_up H x f ∧
    φ_up (BorelBotFun.ofContinuousMap f) = φ_low (BorelBotFun.ofContinuousMap f) ∧
    InExpDomain φ_up (BorelBotFun.ofContinuousMap f)}

/-- Definitional unfolding of `exposedLocus`. -/
theorem exposedLocus_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_low φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) :
    exposedLocus φ_low φ_up H =
      {x : E | ∃ f : C(E, ℝ), IsHExposingFun φ_up H x f ∧
        φ_up (BorelBotFun.ofContinuousMap f) = φ_low (BorelBotFun.ofContinuousMap f) ∧
        InExpDomain φ_up (BorelBotFun.ofContinuousMap f)} := by rfl

@[grind =]
theorem mem_exposedLocus_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ_low φ_up : BorelBotFun E → EReal} {H : Set C(E, ℝ)} {x : E} :
    x ∈ exposedLocus φ_low φ_up H ↔
      ∃ f : C(E, ℝ), IsHExposingFun φ_up H x f ∧
        φ_up (BorelBotFun.ofContinuousMap f) = φ_low (BorelBotFun.ofContinuousMap f) ∧
        InExpDomain φ_up (BorelBotFun.ofContinuousMap f) := Iff.rfl

/-- Richness of exposed points (`\eqref{eq:condition}`): for every open set `O ⊆ E`,
$\inf_{x \in O} \overline{\phi}_{\mathcal{H}}^*(x) =
\inf_{x \in O \cap \mathscr{E}} \overline{\phi}_{\mathcal{H}}^*(x)$. -/
def HasRichExposedPoints {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_low φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) : Prop :=
  ∀ O : Set E, IsOpen O →
    (⨅ x ∈ O, conjugateOn φ_up H x) = ⨅ x ∈ O ∩ exposedLocus φ_low φ_up H, conjugateOn φ_up H x

/-- Definitional unfolding of `HasRichExposedPoints`. -/
theorem hasRichExposedPoints_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (φ_low φ_up : BorelBotFun E → EReal) (H : Set C(E, ℝ)) :
    HasRichExposedPoints φ_low φ_up H ↔
      ∀ O : Set E, IsOpen O →
        (⨅ x ∈ O, conjugateOn φ_up H x) =
          ⨅ x ∈ O ∩ exposedLocus φ_low φ_up H, conjugateOn φ_up H x := Iff.rfl

end ConjugateAndExposed

/-! ### 3. Supporting Lemmas -/

section SupportingLemmas

/-- **Lemma 4.9**: under `SatisfiesJointMaxitivity φ_low φ_up` on
`[OpensMeasurableSpace E]`, for every `x : E`,
$\overline{\phi}_{\mathcal{H}}^*(x) \le \overline{I}(x) \le \underline{I}(x)$. -/
theorem SatisfiesJointMaxitivity.conjugateOn_le_coe_minRateFunction {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ_low φ_up : BorelBotFun E → EReal} (h : SatisfiesJointMaxitivity φ_low φ_up)
    (H : Set C(E, ℝ)) (x : E) :
    conjugateOn φ_up H x ≤ (minRateFunction (riskConcentration φ_up) x : EReal) ∧
      minRateFunction (riskConcentration φ_up) x ≤ minRateFunction (riskConcentration φ_low) x := by
  have hJ_low := h.isBorelMonetaryRiskMeasure_low.isConcentration_riskConcentration
  have hJ_up :=
    h.isWeaklyMaxitiveRiskMeasure_up.toIsBorelMonetaryRiskMeasure.isConcentration_riskConcentration
  refine ⟨iSup₂_le fun f _ ↦ ?_, ?_⟩
  · let bf := BorelBotFun.ofContinuousMap f
    have hlim : Tendsto (fun n : ℕ ↦ convexIntegral (riskConcentration φ_up) (bf.minConst n))
        atTop (𝓝 (convexIntegral (riskConcentration φ_up) bf)) :=
      tendsto_convexIntegral_minConst_nat hJ_up bf
    have hbound : ∀ n : ℕ, convexIntegral (riskConcentration φ_up) (bf.minConst n) ≤ φ_up bf := by
      intro n
      rw [← h.isWeaklyMaxitiveRiskMeasure_up.eq_convexIntegral_of_isBoundedAboveCont
        ((BorelBotFun.isCont_ofContinuousMap f).isBoundedAboveCont_minConst n)]
      exact h.isWeaklyMaxitiveRiskMeasure_up.mono (bf.minConst_le n)
    have hconv_le : convexIntegral (riskConcentration φ_up) bf ≤ φ_up bf :=
      le_of_tendsto' hlim hbound
    have hsub : (bf x : EReal) - φ_up bf ≤
        (bf x : EReal) - convexIntegral (riskConcentration φ_up) bf :=
      EReal.sub_le_sub le_rfl hconv_le
    rw [← BorelBotFun.ofContinuousMap_apply f x]
    refine hsub.trans ?_
    rw [coe_minRateFunction hJ_up x]
    exact le_iSup₂ (f := fun (g : BorelBotFun E) (_ : g.IsLSC) ↦
      g x - convexIntegral (riskConcentration φ_up) g) bf
      (BorelBotFun.isCont_ofContinuousMap f).isLSC
  · rw [minRateFunction_def, minRateFunction_def]
    refine EReal.toENNReal_le_toENNReal (iSup₂_le fun g hg ↦ ?_)
    have hJ_le : convexIntegral (riskConcentration φ_low) g ≤
        convexIntegral (riskConcentration φ_up) g := by
      rw [convexIntegral_def, convexIntegral_def]
      refine iSup_mono fun c ↦ add_le_add le_rfl ?_
      have hm := g.measurableSet_gt (c : EReal)
      rw [riskConcentration_of_measurableSet _ hm, riskConcentration_of_measurableSet _ hm]
      exact h.map_low_le_up _
    exact (EReal.sub_le_sub le_rfl hJ_le).trans
      (le_iSup₂ (f := fun (u : BorelBotFun E) (_ : u.IsLSC) ↦
        u x - convexIntegral (riskConcentration φ_low) u) g hg)

/-- **Lemma 4.10**: on a regular space `E`, if `K` is compact and `f`
exposes `x` for `conjugateOn φ_up H` with `⊥ < f x - \overline{\phi}_{\mathcal{H}}^*(x)`, then for
every open neighborhood `U` of `x` there exists an open set `W` with `K ∩ Uᶜ ⊆ W` and
$\sup_{y \in \mathrm{cl}(W)} \{f(y) - \overline{\phi}_{\mathcal{H}}^*(y)\} <
f(x) - \overline{\phi}_{\mathcal{H}}^*(x)$. -/
theorem IsHExposingFun.exists_isOpen_closure_subset {E : Type*} [TopologicalSpace E]
    [RegularSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ_up : BorelBotFun E → EReal} {H : Set C(E, ℝ)} {x : E} {f : C(E, ℝ)}
    (hf : IsHExposingFun φ_up H x f) (hbot : ⊥ < (f x : EReal) - conjugateOn φ_up H x)
    {K : Set E} (hK : IsCompact K) {U : Set E} (hUo : IsOpen U) (hxU : x ∈ U) :
    ∃ W : Set E, IsOpen W ∧ K ∩ Uᶜ ⊆ W ∧
      (⨆ y ∈ closure W, ((f y : EReal) - conjugateOn φ_up H y)) <
        (f x : EReal) - conjugateOn φ_up H x := by
  let g : E → EReal := fun y ↦ (f y : EReal) - conjugateOn φ_up H y
  have hg : UpperSemicontinuous g := upperSemicontinuous_coe_sub_conjugateOn φ_up H f
  let L : Set E := K ∩ Uᶜ
  have hL : IsCompact L := hK.inter_right hUo.isClosed_compl
  rcases L.eq_empty_or_nonempty with hL_empty | hL_ne
  · refine ⟨∅, isOpen_empty, by simp [L, hL_empty], ?_⟩
    simpa [closure_empty] using hbot
  · have hexSep : ∀ y : L, ∃ (Wy : Set E) (cy : ℝ),
        IsOpen Wy ∧ y.1 ∈ Wy ∧ (cy : EReal) < g x ∧ ∀ z ∈ closure Wy, g z < (cy : EReal) := by
      intro y
      have hy_ne : y.1 ≠ x := fun hxy ↦ y.2.2 (hxy ▸ hxU)
      obtain ⟨cy, hgy, hcx⟩ := EReal.lt_iff_exists_real_btwn.1 (hf.2 y.1 hy_ne)
      let Vy : Set E := {z : E | g z < (cy : EReal)}
      have hVyo : IsOpen Vy := hg.isOpen_preimage (cy : EReal)
      obtain ⟨Cy, hCy_pair, hCyV⟩ := (closed_nhds_basis y.1).mem_iff.1 (hVyo.mem_nhds hgy)
      obtain ⟨Wy, hWyC, hWyo, hyWy⟩ := mem_nhds_iff.1 hCy_pair.1
      refine ⟨Wy, cy, hWyo, hyWy, hcx, fun z hz ↦ ?_⟩
      exact hCyV (hCy_pair.2.closure_subset (closure_mono hWyC hz))
    choose Wy cy hWyo hyWy hcx hclWy using hexSep
    obtain ⟨s, hs⟩ := hL.elim_finite_subcover Wy hWyo
      fun y hy ↦ Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyWy ⟨y, hy⟩⟩
    classical
    obtain ⟨y₀, hy₀L⟩ := hL_ne
    let s' : Finset L := insert ⟨y₀, hy₀L⟩ s
    let c : ℝ := s'.sup' (Finset.insert_nonempty _ _) cy
    have hc_lt : (c : EReal) < g x := by
      obtain ⟨y, _, hyc⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty ⟨y₀, hy₀L⟩ s) cy
      dsimp only [c, s']
      rw [hyc]
      exact hcx y
    let W : Set E := ⋃ y ∈ s, Wy y
    have hWo : IsOpen W := isOpen_biUnion fun y _ ↦ hWyo y
    have hclW : closure W ⊆ ⋃ y ∈ s, closure (Wy y) := by
      dsimp only [W]
      clear hWo W hs s' c hc_lt
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        have hunion : (⋃ y ∈ insert a t, Wy y) = Wy a ∪ ⋃ y ∈ t, Wy y := by
          ext z; simp
        have hunion_cl : (⋃ y ∈ insert a t, closure (Wy y)) =
            closure (Wy a) ∪ ⋃ y ∈ t, closure (Wy y) := by
          ext z; simp
        rw [hunion, closure_union, hunion_cl]
        exact Set.union_subset_union_right _ ih
    refine ⟨W, hWo, hs, lt_of_le_of_lt (iSup₂_le fun z hz ↦ ?_) hc_lt⟩
    obtain ⟨y, hys, hzy⟩ := Set.mem_iUnion₂.1 (hclW hz)
    have hcy_le : cy y ≤ c := Finset.le_sup' cy (Finset.mem_insert_of_mem hys)
    exact (hclWy y z hzy).le.trans (EReal.coe_le_coe_iff.2 hcy_le)

/-- Closed-level open cover helper: on a Hausdorff space with tight weakly maxitive
concentration `J = riskConcentration φ_up`, if `C` is closed and `f y - I y ≤ r₁` on `C`, then for
every real `a`, `C ∩ {y | a ≤ f y}` is covered by finitely many open sets `U` with
`J U ≤ r₁ - a + ε`. -/
private lemma exists_finset_open_cover_level {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {φ_up : BorelBotFun E → EReal}
    (hφ : IsWeaklyMaxitiveRiskMeasure φ_up)
    (htight : IsTightConcentration (riskConcentration φ_up))
    {C : Set E} (hC : IsClosed C) {f : C(E, ℝ)} {r₁ : ℝ}
    (hsup_r₁ : (⨆ y ∈ C, ((f y : EReal) - (minRateFunction (riskConcentration φ_up) y : EReal))) ≤
      (r₁ : EReal))
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (U : Fin n → Set E),
      (∀ i, IsOpen (U i)) ∧
      C ∩ {y : E | a ≤ f y} ⊆ ⋃ i, U i ∧
      ∀ i, riskConcentration φ_up (U i) ≤ ((r₁ - a + ε : ℝ) : EReal) := by
  let J := riskConcentration φ_up
  have hJ := hφ.toIsBorelMonetaryRiskMeasure.isConcentration_riskConcentration
  let Fk : Set E := C ∩ {y : E | a ≤ f y}
  have hFk_closed : IsClosed Fk := hC.inter (isClosed_le continuous_const f.continuous)
  obtain ⟨K, hK, hKc⟩ := isTightConcentration_iff_real.1 htight (a - r₁ - ε)
  have hKc_le : J Kᶜ ≤ ((r₁ - a + ε : ℝ) : EReal) := by
    have hneg : -((a - r₁ - ε : ℝ) : EReal) = ((r₁ - a + ε : ℝ) : EReal) := by
      rw [← EReal.coe_neg]; congr 1; ring
    exact hKc.le.trans_eq hneg
  have hexW : ∀ y : Fk, ∃ Wy : Set E, IsOpen Wy ∧ y.1 ∈ Wy ∧
      J Wy ≤ ((r₁ - a + ε : ℝ) : EReal) := fun y ↦ by
    have hyI : -((minRateFunction J y.1 : EReal)) < ((r₁ - a + ε : ℝ) : EReal) := by
      have hy_sup : (f y.1 : EReal) - (minRateFunction J y.1 : EReal) ≤ (r₁ : EReal) :=
        (le_iSup₂ (f := fun z (_ : z ∈ C) ↦
          (f z : EReal) - (minRateFunction J z : EReal)) y.1 y.2.1).trans hsup_r₁
      cases hIy : minRateFunction J y.1 with
      | top => exact EReal.bot_lt_coe _
      | coe c =>
        rw [hIy, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hy_sup
        rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
        have hay : a ≤ f y.1 := y.2.2
        linarith
    rw [neg_coe_minRateFunction_eq_biInf_isOpen hJ y.1, iInf_lt_iff] at hyI
    obtain ⟨Wy, hyI⟩ := hyI
    rw [iInf_lt_iff] at hyI
    obtain ⟨⟨hWyo, hyWy⟩, hJWy⟩ := hyI
    exact ⟨Wy, hWyo, hyWy, hJWy.le⟩
  choose Wy hWyo hyWy hJWy using hexW
  obtain ⟨s, hs⟩ := (hK.inter_right hFk_closed).elim_finite_subcover Wy hWyo
    fun y hy ↦ Set.mem_iUnion.2 ⟨⟨y, hy.2⟩, hyWy ⟨y, hy.2⟩⟩
  classical
  let e : Fin s.card ≃ {u // u ∈ s} := s.equivFin.symm
  refine ⟨s.card + 1, Fin.cons Kᶜ (fun j ↦ Wy (e j).1), ?_, ?_, ?_⟩
  · exact Fin.cases hK.isClosed.isOpen_compl (fun j ↦ hWyo (e j).1)
  · intro y hy
    by_cases hyK : y ∈ K
    · obtain ⟨z, hzs, hyW⟩ := Set.mem_iUnion₂.1 (hs ⟨hyK, hy⟩)
      refine Set.mem_iUnion.2 ⟨(e.symm ⟨z, hzs⟩).succ, ?_⟩
      simpa using hyW
    · exact Set.mem_iUnion.2 ⟨0, hyK⟩
  · exact Fin.cases hKc_le (fun j ↦ hJWy (e j).1)

/-- For a weakly maxitive monetary risk measure `φ_up` whose concentration `riskConcentration φ_up`
is tight on a Hausdorff space, any closed set `C` and continuous function
`f ∈ C_{\overline{\phi}}(E)` satisfy
$\overline{\phi}(f 1_C - \infty 1_{C^c}) \le \sup_{y \in C} \{f(y) - \overline{I}(y)\}$. -/
private lemma IsWeaklyMaxitiveRiskMeasure.map_indicatorBot_closed_le_iSup_sub_minRateFunction
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ_up : BorelBotFun E → EReal} (hφ : IsWeaklyMaxitiveRiskMeasure φ_up)
    (htight : IsTightConcentration (riskConcentration φ_up))
    {C : Set E} (hC : IsClosed C) {f : C(E, ℝ)}
    (hf_dom : InExpDomain φ_up (BorelBotFun.ofContinuousMap f)) :
    φ_up ((BorelBotFun.ofContinuousMap f).indicatorBot C hC.measurableSet) ≤
      ⨆ y ∈ C, ((f y : EReal) - (minRateFunction (riskConcentration φ_up) y : EReal)) := by
  let bf := BorelBotFun.ofContinuousMap f
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  obtain ⟨r₁, hsup_r₁, hr₁r⟩ := EReal.lt_iff_exists_real_btwn.1 hr
  have hε : 0 < (r - r₁) / 3 := by linarith [EReal.coe_lt_coe_iff.1 hr₁r]
  let ε : ℝ := (r - r₁) / 3
  have htail := hφ.toIsBorelMonetaryRiskMeasure.tendsto_map_indicatorBot_gt_bot hf_dom
  obtain ⟨n, hn_tail⟩ := ((EReal.tendsto_nhds_bot_iff_real.1 htail) r₁).exists
  let M : ℝ := (n : ℝ) + 1
  let L : ℝ := min r₁ (M - 1)
  have hLM : L < M := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hLr₁ : (L : EReal) ≤ (r₁ : EReal) := EReal.coe_le_coe_iff.2 (min_le_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((M - L) / ε))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast this.le
  let δ : ℝ := (M - L) / N
  have hδ_pos : 0 < δ := div_pos (sub_pos.2 hLM) (Nat.cast_pos.2 (by omega))
  have hδ_lt : δ < ε := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hlt : (M - L) / ε < N := lt_of_le_of_lt (le_max_right _ _) hN
    exact (div_lt_iff₀ hNpos).2 ((div_lt_iff₀ hε).1 hlt |>.trans_eq (mul_comm _ _))
  have hexCover : ∀ k : Fin N, ∃ (m : ℕ) (U : Fin m → Set E),
      (∀ i, IsOpen (U i)) ∧
      C ∩ {y : E | L + (k : ℝ) * δ ≤ f y} ⊆ ⋃ i, U i ∧
      ∀ i, riskConcentration φ_up (U i) ≤ ((r₁ - (L + (k : ℝ) * δ) + ε : ℝ) : EReal) :=
    fun k ↦ exists_finset_open_cover_level hφ htight hC hsup_r₁.le (L + (k : ℝ) * δ) hε
  choose m U hUo hFcov hJU using hexCover
  let O_tail : Set E := {y : E | ((n : ℝ) : EReal) < bf y}
  have hO_tail_open : IsOpen O_tail :=
    (BorelBotFun.isLSC_iff.1 (BorelBotFun.isCont_ofContinuousMap f).isLSC).isOpen_preimage _
  classical
  let g_const : BorelBotFun E := BorelBotFun.const E L
  let g_tail : BorelBotFun E := bf.indicatorBot O_tail hO_tail_open.measurableSet
  let g_cell : ∀ (k : Fin N), Fin (m k) → BorelBotFun E := fun k i ↦
    BorelBotFun.constIndicatorBot E (L + ((k : ℝ) + 1) * δ) (U k i) (hUo k i).measurableSet
  let S : Finset (BorelBotFun E) :=
    insert g_const (insert g_tail
      (Finset.univ.biUnion fun k : Fin N ↦ Finset.univ.image fun i : Fin (m k) ↦ g_cell k i))
  have hgLSC : ∀ h ∈ S, h.IsLSC := by
    intro h hhS
    simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hhS
    rcases hhS with rfl | rfl | ⟨k, i, rfl⟩
    · exact (BorelBotFun.isCont_const L).isLSC
    · exact BorelBotFun.isLSC_indicatorBot_gt (BorelBotFun.isCont_ofContinuousMap f).isLSC n
    · exact BorelBotFun.isLSC_constIndicatorBot_of_isOpen _ (hUo k i).measurableSet (hUo k i)
  have hcov : bf.indicatorBot C hC.measurableSet ≤ S.sup id := fun y ↦ by
    rw [BorelBotFun.finset_sup_apply]
    by_cases hyC : y ∈ C
    · rw [BorelBotFun.indicatorBot_apply_of_mem bf hC.measurableSet hyC]
      by_cases hyn : ((n : ℝ) : EReal) < bf y
      · have hg_tail_mem : g_tail ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        refine (BorelBotFun.indicatorBot_apply_of_mem bf hO_tail_open.measurableSet hyn).symm
          |>.trans_le
          (Finset.le_sup (s := S) (f := fun h : BorelBotFun E ↦ h y) hg_tail_mem)
      · by_cases hyL : f y ≤ L
        · have hleL : bf y ≤ (L : EReal) := by
            rw [BorelBotFun.ofContinuousMap_apply]
            exact EReal.coe_le_coe_iff.2 hyL
          have hg_const_mem : g_const ∈ S := Finset.mem_insert_self _ _
          exact (hleL.trans_eq (BorelBotFun.const_apply L y).symm).trans
            (Finset.le_sup (s := S) (f := fun h : BorelBotFun E ↦ h y) hg_const_mem)
        · push Not at hyn hyL
          have hfy_le_M : f y ≤ M := by
            have h1 : f y ≤ (n : ℝ) := by
              rw [BorelBotFun.ofContinuousMap_apply, EReal.coe_le_coe_iff] at hyn
              exact hyn
            dsimp [M]; linarith
          let u : ℝ := (f y - L) / δ
          have hu0 : 0 < u := div_pos (sub_pos.2 hyL) hδ_pos
          have huN : u ≤ N := by
            have hEq : (M - L) / δ = N := by
              dsimp [δ]
              rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (sub_ne_zero.2 hLM.ne')]
            exact hEq ▸ div_le_div_of_nonneg_right (by linarith) hδ_pos.le
          have hc_pos : 1 ≤ ⌈u⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hu0).ne'
          have hc_le : ⌈u⌉₊ ≤ N := Nat.ceil_le.2 huN
          let k : Fin N := ⟨⌈u⌉₊ - 1, by omega⟩
          have hk_lt : (k : ℝ) < u := by
            have hlt_nat : (k : ℕ) < ⌈u⌉₊ := by dsimp [k]; omega
            exact Nat.lt_ceil.1 hlt_nat
          have hu_le : u ≤ (k : ℝ) + 1 := by
            have hk1 : (k : ℝ) + 1 = (⌈u⌉₊ : ℝ) := by
              dsimp [k]; exact_mod_cast Nat.sub_add_cancel hc_pos
            exact hk1 ▸ Nat.le_ceil u
          have hak : L + (k : ℝ) * δ ≤ f y := by
            have hmul : (k : ℝ) * δ < f y - L := (lt_div_iff₀ hδ_pos).1 hk_lt
            linarith
          have hbk : f y ≤ L + ((k : ℝ) + 1) * δ := by
            have hmul : f y - L ≤ ((k : ℝ) + 1) * δ := (div_le_iff₀ hδ_pos).1 hu_le
            linarith
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hFcov k ⟨hyC, hak⟩)
          have hcell_mem : g_cell k i ∈ S := by
            simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_image]
            exact Or.inr (Or.inr ⟨k, i, rfl⟩)
          have hgi : g_cell k i y = ((L + ((k : ℝ) + 1) * δ : ℝ) : EReal) := by
            dsimp [g_cell]
            rw [BorelBotFun.constIndicatorBot_apply, ite_eq_left hi]
            norm_cast
          have hbfy : bf y ≤ ((L + ((k : ℝ) + 1) * δ : ℝ) : EReal) := by
            rw [BorelBotFun.ofContinuousMap_apply]
            exact EReal.coe_le_coe_iff.2 hbk
          exact (hbfy.trans_eq hgi.symm).trans
            (Finset.le_sup (s := S) (f := fun h : BorelBotFun E ↦ h y) hcell_mem)
    · rw [BorelBotFun.indicatorBot_apply_of_notMem bf hC.measurableSet hyC]
      exact bot_le
  have hmain := hφ.map_usc_le_finset_sup_lsc
    (BorelBotFun.isUSC_indicatorBot_of_isClosed (BorelBotFun.isCont_ofContinuousMap f).isUSC
      hC.measurableSet hC)
    S hgLSC hcov
  have hr_sum : ((r₁ + ε + δ : ℝ) : EReal) ≤ (r : EReal) :=
    EReal.coe_le_coe_iff.2 (by dsimp [ε] at *; linarith)
  refine hmain.trans ((Finset.sup_le fun h hhS ↦ ?_).trans hr_sum)
  simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image] at hhS
  rcases hhS with rfl | rfl | ⟨k, i, rfl⟩
  · exact (hφ.map_const L).le.trans (hLr₁.trans (EReal.coe_le_coe_iff.2 (by linarith)))
  · exact hn_tail.le.trans (EReal.coe_le_coe_iff.2 (by linarith))
  · dsimp [g_cell]
    rw [riskConcentration_constIndicatorBot hφ.toIsBorelMonetaryRiskMeasure]
    refine (add_le_add le_rfl (hJU k i)).trans_eq ?_
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring

/-- **Proposition 4.11**: on a regular Hausdorff space `E`, if
`SatisfiesJointMaxitivity φ_low φ_up`, `riskConcentration φ_up` is tight, `x ∈ exposedLocus`, and
`f` is a witness for `x ∈ exposedLocus`, then for every open neighborhood `U` of `x`,
$\overline{\phi}(f 1_U - \infty 1_{U^c}) = \overline{\phi}(f) = \underline{\phi}(f) =
\underline{\phi}(f 1_U - \infty 1_{U^c})$. -/
theorem SatisfiesJointMaxitivity.map_indicatorBot_eq_of_mem_exposedLocus {E : Type*}
    [TopologicalSpace E] [RegularSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ_low φ_up : BorelBotFun E → EReal} (h : SatisfiesJointMaxitivity φ_low φ_up)
    {H : Set C(E, ℝ)} (htight : IsTightConcentration (riskConcentration φ_up))
    {x : E} {f : C(E, ℝ)} (hf_exp : IsHExposingFun φ_up H x f)
    (hf_eq : φ_up (BorelBotFun.ofContinuousMap f) = φ_low (BorelBotFun.ofContinuousMap f))
    (hf_dom : InExpDomain φ_up (BorelBotFun.ofContinuousMap f))
    {U : Set E} (hUo : IsOpen U) (hxU : x ∈ U) :
    φ_up ((BorelBotFun.ofContinuousMap f).indicatorBot U hUo.measurableSet) =
      φ_up (BorelBotFun.ofContinuousMap f) ∧
    φ_up (BorelBotFun.ofContinuousMap f) = φ_low (BorelBotFun.ofContinuousMap f) ∧
    φ_low (BorelBotFun.ofContinuousMap f) =
      φ_low ((BorelBotFun.ofContinuousMap f).indicatorBot U hUo.measurableSet) := by
  let bf := BorelBotFun.ofContinuousMap f
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hU_univ : U = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hxU
    have hind : (BorelBotFun.ofContinuousMap f).indicatorBot U hUo.measurableSet =
        BorelBotFun.ofContinuousMap f := by
      ext y; simp [hU_univ]
    rw [hind]
    exact ⟨rfl, hf_eq, rfl⟩
  · have hlow_le_up_ind :
        φ_low (bf.indicatorBot U hUo.measurableSet) ≤ φ_up (bf.indicatorBot U hUo.measurableSet) :=
      h.map_low_le_up _
    have hup_ind_le_up : φ_up (bf.indicatorBot U hUo.measurableSet) ≤ φ_up bf :=
      h.isWeaklyMaxitiveRiskMeasure_up.mono (bf.indicatorBot_le U hUo.measurableSet)
    have hup_le_low_ind : φ_up bf ≤ φ_low (bf.indicatorBot U hUo.measurableSet) := by
      have hbelow : (f x : EReal) - conjugateOn φ_up H x ≤ φ_up bf :=
        (sub_le_comm_of_ne_top_local (EReal.coe_ne_top (f x))).1
          (sub_le_conjugateOn φ_up hf_exp.1 x)
      have htail :=
        h.isWeaklyMaxitiveRiskMeasure_up.toIsBorelMonetaryRiskMeasure
          |>.tendsto_map_indicatorBot_gt_bot hf_dom
      rw [EReal.tendsto_nhds_bot_iff_real] at htail
      by_contra! hlt
      obtain ⟨r, hr_low, hr_up⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      obtain ⟨n₀, hn₀⟩ := (htail r).exists
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (-r + 1)
      let n : ℕ := max n₀ n₁
      have htail_n : φ_up (bf.indicatorBot {y | ((n : ℝ) : EReal) < bf y}
          (bf.measurableSet_gt _)) < (r : EReal) := by
        have hmono : bf.indicatorBot {y | ((n : ℝ) : EReal) < bf y} (bf.measurableSet_gt _) ≤
            bf.indicatorBot {y | ((n₀ : ℝ) : EReal) < bf y} (bf.measurableSet_gt _) :=
          BorelBotFun.indicatorBot_mono le_rfl (bf.measurableSet_gt _) (bf.measurableSet_gt _)
            fun y (hy : ((n : ℝ) : EReal) < _) ↦
              lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (Nat.cast_le.2 (le_max_left n₀ n₁))) hy
        exact (h.isWeaklyMaxitiveRiskMeasure_up.mono hmono).trans_lt hn₀
      obtain ⟨K, hK, hKc⟩ := isTightConcentration_def (riskConcentration φ_up) |>.1 htight (2 * n)
      obtain ⟨W, hWo, hLW, hW_sup⟩ :=
        hf_exp.exists_isOpen_closure_subset hf_exp.bot_lt_sub_conjugateOn hK hUo hxU
      let O₄ : Set E := {y : E | ((n : ℝ) : EReal) < bf y}
      have hO₄_open : IsOpen O₄ :=
        (BorelBotFun.isLSC_iff.1 (BorelBotFun.isCont_ofContinuousMap f).isLSC).isOpen_preimage _
      let g : Fin 3 → BorelBotFun E :=
        ![bf.indicatorBot W hWo.measurableSet,
          BorelBotFun.constIndicatorBot E (n + 1) Kᶜ hK.isClosed.isOpen_compl.measurableSet,
          bf.indicatorBot O₄ hO₄_open.measurableSet]
      have hgLSC : ∀ i : Fin 3, (g i).IsLSC := by
        intro i; fin_cases i
        · exact BorelBotFun.isLSC_indicatorBot_of_isOpen
            (BorelBotFun.isCont_ofContinuousMap f).isLSC hWo.measurableSet hWo
        · exact BorelBotFun.isLSC_constIndicatorBot_of_isOpen (n + 1)
            hK.isClosed.isOpen_compl.measurableSet hK.isClosed.isOpen_compl
        · exact BorelBotFun.isLSC_indicatorBot_gt (BorelBotFun.isCont_ofContinuousMap f).isLSC n
      have hcov : bf ≤ bf.indicatorBot U hUo.measurableSet ⊔ Finset.univ.sup g := fun y ↦ by
        rw [BorelBotFun.sup_apply, BorelBotFun.finset_sup_apply]
        by_cases hyU : y ∈ U
        · exact (BorelBotFun.indicatorBot_apply_of_mem bf hUo.measurableSet hyU).symm.trans_le
            le_sup_left
        · by_cases hyK : y ∈ K
          · have hyW : y ∈ W := hLW ⟨hyK, hyU⟩
            refine le_sup_of_le_right ?_
            exact (BorelBotFun.indicatorBot_apply_of_mem bf hWo.measurableSet hyW).symm.trans_le
              (Finset.le_sup (s := Finset.univ) (f := fun i : Fin 3 ↦ g i y) (Finset.mem_univ 0))
          · by_cases hyn : ((n : ℝ) : EReal) < bf y
            · refine le_sup_of_le_right ?_
              exact (BorelBotFun.indicatorBot_apply_of_mem bf hO₄_open.measurableSet hyn).symm
                |>.trans_le
                (Finset.le_sup (s := Finset.univ) (f := fun i : Fin 3 ↦ g i y) (Finset.mem_univ 2))
            · have hle_n1 : bf y ≤ ((n + 1 : ℝ) : EReal) :=
                (not_lt.1 hyn).trans (EReal.coe_le_coe_iff.2 (by linarith))
              refine le_sup_of_le_right ?_
              have hg1 : g 1 y = ((n + 1 : ℝ) : EReal) :=
                BorelBotFun.constIndicatorBot_apply (n + 1) Kᶜ
                  hK.isClosed.isOpen_compl.measurableSet y ▸ ite_eq_left hyK
              exact (hle_n1.trans_eq hg1.symm).trans
                (Finset.le_sup (s := Finset.univ) (f := fun i : Fin 3 ↦ g i y) (Finset.mem_univ 1))
      have hmain := h.map_usc_le_low_sup_finset_up (BorelBotFun.isCont_ofContinuousMap f).isUSC
        (BorelBotFun.isLSC_indicatorBot_of_isOpen (BorelBotFun.isCont_ofContinuousMap f).isLSC
          hUo.measurableSet hUo)
        Finset.univ (fun i _ ↦ hgLSC i) hcov
      rw [← hf_eq] at hmain
      have hW_lt : φ_up (g 0) < φ_up bf := by
        have hcl_le : φ_up (g 0) ≤
            φ_up (bf.indicatorBot (closure W) isClosed_closure.measurableSet) :=
          h.isWeaklyMaxitiveRiskMeasure_up.mono
            (BorelBotFun.indicatorBot_mono le_rfl hWo.measurableSet isClosed_closure.measurableSet
              subset_closure)
        have hsup_le :
            (⨆ y ∈ closure W, ((f y : EReal) -
                (minRateFunction (riskConcentration φ_up) y : EReal))) ≤
              ⨆ y ∈ closure W, ((f y : EReal) - conjugateOn φ_up H y) :=
          iSup₂_mono fun y _ ↦ EReal.sub_le_sub le_rfl
            (h.conjugateOn_le_coe_minRateFunction H y).1
        refine hcl_le.trans_lt ?_
        exact ((h.isWeaklyMaxitiveRiskMeasure_up.map_indicatorBot_closed_le_iSup_sub_minRateFunction
          htight isClosed_closure hf_dom).trans hsup_le).trans_lt (hW_sup.trans_le hbelow)
      have hKc_lt : φ_up (g 1) < (r : EReal) := by
        change φ_up (BorelBotFun.constIndicatorBot E (n + 1) Kᶜ
          hK.isClosed.isOpen_compl.measurableSet) < (r : EReal)
        rw [riskConcentration_constIndicatorBot
          h.isWeaklyMaxitiveRiskMeasure_up.toIsBorelMonetaryRiskMeasure]
        have h2n : riskConcentration φ_up Kᶜ ≤ -(((2 * n : ℕ) : ℝ) : EReal) := hKc.le
        have hadd : ((n + 1 : ℝ) : EReal) + riskConcentration φ_up Kᶜ ≤
            ((-(n : ℝ) + 1 : ℝ) : EReal) := by
          refine (add_le_add le_rfl h2n).trans_eq ?_
          rw [Nat.cast_mul, Nat.cast_ofNat, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]
          ring
        refine hadd.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
        have hn_gt : -r + 1 < (n : ℝ) :=
          hn₁.trans_le (Nat.cast_le.2 (le_max_right n₀ n₁))
        linarith
      have hright_lt : φ_low (bf.indicatorBot U hUo.measurableSet) ⊔
          Finset.univ.sup (fun i : Fin 3 ↦ φ_up (g i)) < φ_up bf := by
        refine sup_lt_iff.2 ⟨hlt, Finset.sup_lt_iff (lt_of_le_of_lt bot_le hlt) |>.2 fun i _ ↦ ?_⟩
        fin_cases i
        · exact hW_lt
        · exact hKc_lt.trans hr_up
        · exact htail_n.trans hr_up
      exact not_lt_of_ge hmain hright_lt
    exact ⟨le_antisymm hup_ind_le_up (hlow_le_up_ind.trans' hup_le_low_ind),
      hf_eq, le_antisymm (hf_eq.symm.trans_le hup_le_low_ind)
        ((hlow_le_up_ind.trans hup_ind_le_up).trans_eq hf_eq)⟩

end SupportingLemmas

/-! ### 4. Main Representation Theorem -/

section MainTheorem

/-- **Theorem 4.5(i)**: on a regular Hausdorff space `E` under
`SatisfiesJointMaxitivity φ_low φ_up`, if `riskConcentration φ_up` is tight, then for every
$x \in \mathscr{E}$,
$\underline{I}(x) = \overline{I}(x) = \overline{\phi}_{\mathcal{H}}^*(x)$. -/
theorem SatisfiesJointMaxitivity.minRateFunction_eq_conjugateOn_of_mem_exposedLocus {E : Type*}
    [TopologicalSpace E] [RegularSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ_low φ_up : BorelBotFun E → EReal} (h : SatisfiesJointMaxitivity φ_low φ_up)
    {H : Set C(E, ℝ)} (htight : IsTightConcentration (riskConcentration φ_up))
    {x : E} (hx : x ∈ exposedLocus φ_low φ_up H) :
    (minRateFunction (riskConcentration φ_low) x : EReal) = conjugateOn φ_up H x ∧
      (minRateFunction (riskConcentration φ_up) x : EReal) = conjugateOn φ_up H x := by
  obtain ⟨f, hf_exp, hf_eq, hf_dom⟩ := mem_exposedLocus_iff.1 hx
  have hJ_low := h.isBorelMonetaryRiskMeasure_low.isConcentration_riskConcentration
  have hle_chain := h.conjugateOn_le_coe_minRateFunction H x
  have hlow_le_conj :
      (minRateFunction (riskConcentration φ_low) x : EReal) ≤ conjugateOn φ_up H x := by
    rw [← neg_neg (conjugateOn φ_up H x),
      ← neg_neg (minRateFunction (riskConcentration φ_low) x : EReal),
      EReal.neg_le_neg_iff, neg_coe_minRateFunction_eq_biInf_isOpen hJ_low x]
    refine le_iInf₂ fun U ⟨hUo, hxU⟩ ↦ ?_
    have hε_bound : ∀ ε : ℝ, 0 < ε →
        -conjugateOn φ_up H x ≤ riskConcentration φ_low U + (ε : EReal) := by
      intro ε hε
      let V : Set E := U ∩ {y : E | f y < f x + ε}
      have hVo : IsOpen V := hUo.inter (isOpen_lt f.continuous continuous_const)
      have hxV : x ∈ V := ⟨hxU, lt_add_of_pos_right (f x) hε⟩
      have hloc :=
        (h.map_indicatorBot_eq_of_mem_exposedLocus htight hf_exp hf_eq hf_dom hVo hxV).2.2
      let bf := BorelBotFun.ofContinuousMap f
      have hV_bound : bf.indicatorBot V hVo.measurableSet ≤
          BorelBotFun.constIndicatorBot E (f x + ε) V hVo.measurableSet := fun y ↦ by
        classical by_cases hyV : y ∈ V
        · rw [BorelBotFun.indicatorBot_apply_of_mem bf hVo.measurableSet hyV,
            BorelBotFun.constIndicatorBot_apply, ite_eq_left hyV, BorelBotFun.ofContinuousMap_apply]
          exact EReal.coe_le_coe_iff.2 hyV.2.le
        · rw [BorelBotFun.indicatorBot_apply_of_notMem bf hVo.measurableSet hyV]
          exact bot_le
      have hφ_le_JU : φ_up bf ≤ riskConcentration φ_low U + ((f x + ε : ℝ) : EReal) := by
        rw [hf_eq, hloc]
        refine (h.isBorelMonetaryRiskMeasure_low.mono hV_bound).trans ?_
        rw [riskConcentration_constIndicatorBot h.isBorelMonetaryRiskMeasure_low _
          hVo.measurableSet, add_comm]
        exact add_le_add
          (hJ_low.mono hVo.measurableSet hUo.measurableSet Set.inter_subset_left) le_rfl
      have hbelow : (f x : EReal) - conjugateOn φ_up H x ≤ φ_up bf :=
        (sub_le_comm_of_ne_top_local (EReal.coe_ne_top (f x))).1
          (sub_le_conjugateOn φ_up hf_exp.1 x)
      have hcomb : (f x : EReal) - conjugateOn φ_up H x ≤
          (f x : EReal) + (riskConcentration φ_low U + (ε : EReal)) := by
        refine (hbelow.trans hφ_le_JU).trans_eq ?_
        rw [EReal.coe_add]
        abel
      have h1 := add_le_add_left hcomb (-(f x : EReal))
      have hcancel1 : ((f x : EReal) - conjugateOn φ_up H x) + -(f x : EReal) =
          -conjugateOn φ_up H x := by
        rw [sub_eq_add_neg, add_right_comm, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,
          EReal.coe_zero, zero_add]
      have hcancel2 : ((f x : EReal) + (riskConcentration φ_low U + (ε : EReal))) +
          -(f x : EReal) = riskConcentration φ_low U + (ε : EReal) := by
        rw [add_right_comm, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero,
          zero_add]
      rwa [hcancel1, hcancel2] at h1
    refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
    cases hJU : riskConcentration φ_low U with
    | bot =>
      have h1 := hε_bound 1 zero_lt_one
      rw [hJU, EReal.bot_add] at h1
      exact h1.trans bot_le
    | top =>
      rw [hJU] at hr
      simp at hr
    | coe u =>
      rw [hJU, EReal.coe_lt_coe_iff] at hr
      have h1 := hε_bound (r - u) (sub_pos.2 hr)
      rw [hJU] at h1
      refine h1.trans_eq ?_
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
  have hup_le_low : (minRateFunction (riskConcentration φ_up) x : EReal) ≤
      (minRateFunction (riskConcentration φ_low) x : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.2 hle_chain.2
  exact ⟨le_antisymm hlow_le_conj (hle_chain.1.trans hup_le_low),
    le_antisymm (hup_le_low.trans hlow_le_conj) hle_chain.1⟩

/-- **Theorem 4.5(ii)**: on a Hausdorff space `E` under
`SatisfiesJointMaxitivity φ_low φ_up`, if `riskConcentration φ_up` is tight, then for every closed
set `C ⊆ E`, $\overline{J}_C \le -\inf_{y \in C} \overline{\phi}_{\mathcal{H}}^*(y)$. -/
theorem SatisfiesJointMaxitivity.riskConcentration_closed_le_neg_iInf_conjugateOn {E : Type*}
    [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ_low φ_up : BorelBotFun E → EReal} (h : SatisfiesJointMaxitivity φ_low φ_up)
    (H : Set C(E, ℝ)) (htight : IsTightConcentration (riskConcentration φ_up))
    {C : Set E} (hC : IsClosed C) :
    riskConcentration φ_up C ≤ -(⨅ y ∈ C, conjugateOn φ_up H y) := by
  have hJ_up_wm := h.isWeaklyMaxitiveRiskMeasure_up.isWeaklyMaxitiveConcentration_riskConcentration
  refine (minRateFunction_upperLDP_of_tight_weaklyMaxitive hJ_up_wm htight hC).trans ?_
  rw [EReal.neg_le_neg_iff]
  exact le_coe_ennreal_biInf fun y hy ↦
    (biInf_le (f := conjugateOn φ_up H) hy).trans (h.conjugateOn_le_coe_minRateFunction H y).1

/-- **Theorem 4.5(iii)**: on a regular Hausdorff space `E` under
`SatisfiesJointMaxitivity φ_low φ_up`, if `riskConcentration φ_up` is tight, then for every open
set `O ⊆ E`, $-\inf_{y \in O \cap \mathscr{E}} \overline{\phi}_{\mathcal{H}}^*(y) \le
\underline{J}_O$. -/
theorem SatisfiesJointMaxitivity.neg_iInf_exposedLocus_le_riskConcentration_open {E : Type*}
    [TopologicalSpace E] [RegularSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ_low φ_up : BorelBotFun E → EReal} (h : SatisfiesJointMaxitivity φ_low φ_up)
    (H : Set C(E, ℝ)) (htight : IsTightConcentration (riskConcentration φ_up))
    {O : Set E} (hO : IsOpen O) :
    -(⨅ y ∈ O ∩ exposedLocus φ_low φ_up H, conjugateOn φ_up H y) ≤ riskConcentration φ_low O := by
  have hJ_low := h.isBorelMonetaryRiskMeasure_low.isConcentration_riskConcentration
  refine le_trans ?_ (minRateFunction_lowerLDP hJ_low hO)
  rw [EReal.neg_le_neg_iff]
  refine le_iInf₂ fun y hy ↦ ?_
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.2
    (biInf_le (f := minRateFunction (riskConcentration φ_low)) hy.1)).trans_eq
    (h.minRateFunction_eq_conjugateOn_of_mem_exposedLocus htight hy.2).1

/-- **Theorem 4.5(iv)**: on a regular Hausdorff space `E` under
`SatisfiesJointMaxitivity φ_low φ_up`, if `riskConcentration φ_up` is tight and
`HasRichExposedPoints φ_low φ_up H` holds, then `conjugateOn φ_up H` is nonnegative everywhere and
the pair `(φ_low, φ_up)` satisfies both `HasRiskPairLDP` and `HasRiskPairLP` with rate function
`fun x ↦ (conjugateOn φ_up H x).toENNReal` (whose `EReal` coercion equals `conjugateOn φ_up H x` at
every `x : E`). -/
theorem SatisfiesJointMaxitivity.hasRiskPairLDP_and_LP_of_hasRichExposedPoints {E : Type*}
    [TopologicalSpace E] [RegularSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ_low φ_up : BorelBotFun E → EReal} (h : SatisfiesJointMaxitivity φ_low φ_up)
    {H : Set C(E, ℝ)} (htight : IsTightConcentration (riskConcentration φ_up))
    (hrich : HasRichExposedPoints φ_low φ_up H) :
    (∀ x : E, ((conjugateOn φ_up H x).toENNReal : EReal) = conjugateOn φ_up H x) ∧
      HasRiskPairLDP φ_low φ_up (fun x ↦ (conjugateOn φ_up H x).toENNReal) ∧
      HasRiskPairLP φ_low φ_up (fun x ↦ (conjugateOn φ_up H x).toENNReal) := by
  have hnonneg : ∀ x : E, 0 ≤ conjugateOn φ_up H x := by
    have h0_le : (0 : EReal) ≤ ⨅ x ∈ (Set.univ : Set E), conjugateOn φ_up H x := by
      rw [hrich Set.univ isOpen_univ]
      refine le_iInf₂ fun y hy ↦ ?_
      rw [← (h.minRateFunction_eq_conjugateOn_of_mem_exposedLocus htight hy.2).1]
      exact EReal.coe_ennreal_nonneg _
    intro x
    exact h0_le.trans (biInf_le (f := conjugateOn φ_up H) (Set.mem_univ x))
  have hcoe : ∀ x : E, ((conjugateOn φ_up H x).toENNReal : EReal) = conjugateOn φ_up H x :=
    fun x ↦ EReal.coe_toENNReal (hnonneg x)
  have hLDP : HasRiskPairLDP φ_low φ_up (fun x ↦ (conjugateOn φ_up H x).toENNReal) := by
    rw [hasRiskPairLDP_iff_open_closed h.isBorelMonetaryRiskMeasure_low
      h.isWeaklyMaxitiveRiskMeasure_up.toIsBorelMonetaryRiskMeasure]
    refine ⟨fun O hO ↦ ?_, fun A hA ↦ ?_, fun C hC ↦ ?_⟩
    · have hlow := h.neg_iInf_exposedLocus_le_riskConcentration_open H htight hO
      rw [← hrich O hO] at hlow
      refine le_trans ?_ hlow
      rw [EReal.neg_le_neg_iff]
      exact le_coe_ennreal_biInf fun y hy ↦
        (biInf_le (f := conjugateOn φ_up H) hy).trans_eq (hcoe y).symm
    · rw [riskConcentration_of_measurableSet _ hA, riskConcentration_of_measurableSet _ hA]
      exact h.map_low_le_up _
    · refine (h.riskConcentration_closed_le_neg_iInf_conjugateOn H htight hC).trans ?_
      rw [EReal.neg_le_neg_iff]
      refine le_iInf₂ fun y hy ↦ ?_
      exact (EReal.coe_ennreal_le_coe_ennreal_iff.2
        (biInf_le (f := fun x ↦ (conjugateOn φ_up H x).toENNReal) hy)).trans_eq (hcoe y)
  exact ⟨hcoe, hLDP,
    hLDP.hasRiskPairLP h.isBorelMonetaryRiskMeasure_low h.isWeaklyMaxitiveRiskMeasure_up
      h.map_low_le_up⟩

end MainTheorem

end Papers.arxiv_2207_05982

end
