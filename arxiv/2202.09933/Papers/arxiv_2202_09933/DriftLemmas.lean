module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Achilleas Anastasopoulos,
   S. Sandeep Pradhan, "Upper Bounds on the Feedback Error Exponent of Channels With States and
   Memory", arXiv:2202.09933 (v1), https://arxiv.org/abs/2202.09933. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09933.MaximalAndWitnessLemmas
public import Papers.arxiv_2202_09933.LogStepLemmas

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Output Filtration and Conditional Message Entropy Drift (`arXiv:2202.09933v1`)

Sound output filtration, conditional message entropy drift identity, and supermartingale property
for `arXiv:2202.09933v1`, re-exporting
`MaximalAndWitnessLemmas` and `LogStepLemmas`:

- `outputFiltration`, `outputFiltration_def`, `outputFiltration_le`: output filtration
  $\mathcal{F}_t = \sigma(Y^{\min(t, N)})$.
- `condMsgMutualInfoAtom`, `condMsgMutualInfoAtom_def`, `condMsgMutualInfoAtom_nonneg`: fiberwise
  conditional mutual information $I(W; Y_r \mid Y^{r-1} = y^{r-1})$.
- `condMsgEntropy_drift_eq_condMI`, `condMsgEntropy_expectation_sub`,
  `condMsgEntropy_supermartingale`: sound conditional drift identity
  $\mathbb{E}[H_{r+1} - H_r \mid \mathcal{F}_r] = -I(W; Y_{r+1} \mid Y^r)$, unconditional drop
  $\mathbb{E}[H_{r+1} - H_r] = -I(W; Y_{r+1} \mid Y^r)$, and the resulting supermartingale
  property of $\{H_t\}_{t \ge 0}$.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the refuted claims of `arXiv:2202.09933v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Output filtration and conditional message entropy drift (`lem: linear drift`) -/

section ConditionalDrift

/-- Output filtration $\mathcal{F}_t = \sigma(Y^{\min(t, N)})$ on `Fin M × (Fin N → X × S × Y)`
under the discrete ambient measurable space `⊤`. -/
def outputFiltration {X Y S : Type*} (M N : ℕ) :
    Filtration ℕ (⊤ : MeasurableSpace (Fin M × (Fin N → X × S × Y))) where
  seq t := MeasurableSpace.comap
    (fun ω : Fin M × (Fin N → X × S × Y) ↦
      takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω.2 i).2.2))
    ⊤
  mono' i j hij := by
    have hcomp :
        (fun ω : Fin M × (Fin N → X × S × Y) ↦
          takePrefix (min i N) (min_le_right i N) (fun r ↦ (ω.2 r).2.2)) =
        (fun (y : Fin (min j N) → Y) (r : Fin (min i N)) ↦
          y ⟨r.1, r.2.trans_le (min_le_min_right N hij)⟩) ∘
        (fun ω : Fin M × (Fin N → X × S × Y) ↦
          takePrefix (min j N) (min_le_right j N) (fun r ↦ (ω.2 r).2.2)) := by
      funext ω r; simp [takePrefix_apply]
    dsimp only
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ := le_top

/-- Definitional unfolding of `outputFiltration` at time `t`. -/
lemma outputFiltration_def {X Y S : Type*} (M N t : ℕ) :
    (outputFiltration (X := X) (Y := Y) (S := S) M N) t =
      MeasurableSpace.comap
        (fun ω : Fin M × (Fin N → X × S × Y) ↦
          takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω.2 i).2.2))
        ⊤ := by rfl

/-- Ambient measurability inclusion `(outputFiltration M N) t ≤ ⊤`. -/
lemma outputFiltration_le {X Y S : Type*} (M N t : ℕ) :
    (outputFiltration (X := X) (Y := Y) (S := S) M N) t ≤ ⊤ := le_top

/-- Fiberwise conditional mutual information $I(W; Y_r \mid Y^{r-1} = y^{r-1})$ under
`vlcJointPMF`. -/
def condMsgMutualInfoAtom {X Y S : Type*} {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (r : Fin N) (yPrev : Fin r.1 → Y) : ℝ :=
  let _ : MeasurableSpace (Fin M) := ⊤
  let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
  let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let P := vlcJointPMF Q stateKernel vlc
  let yPref : Fin M × (Fin N → X × S × Y) → Fin r.1 → Y :=
    fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)
  if h : P.map yPref yPrev ≠ 0 then
    (mutualInfoRV Prod.fst (fun ω ↦ (ω.2 r).2.2) (P.fiberCond yPref yPrev h).toMeasure).toReal
  else 0

/-- Definitional unfolding of `condMsgMutualInfoAtom`. -/
lemma condMsgMutualInfoAtom_def {X Y S : Type*} {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (r : Fin N) (yPrev : Fin r.1 → Y) :
    condMsgMutualInfoAtom Q stateKernel vlc r yPrev =
      let _ : MeasurableSpace (Fin M) := ⊤
      let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
      let _ : MeasurableSpace Y := ⊤
      let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
      let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
      let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
      let P := vlcJointPMF Q stateKernel vlc
      let yPref : Fin M × (Fin N → X × S × Y) → Fin r.1 → Y :=
        fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)
      if h : P.map yPref yPrev ≠ 0 then
        (mutualInfoRV Prod.fst (fun ω ↦ (ω.2 r).2.2) (P.fiberCond yPref yPrev h).toMeasure).toReal
      else 0 := by rfl

/-- `0 ≤ condMsgMutualInfoAtom Q stateKernel vlc r yPrev`. -/
lemma condMsgMutualInfoAtom_nonneg {X Y S : Type*} {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (r : Fin N) (yPrev : Fin r.1 → Y) :
    0 ≤ condMsgMutualInfoAtom Q stateKernel vlc r yPrev := by
  rw [condMsgMutualInfoAtom_def]
  dsimp only
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private lemma condPMF_comp_equiv {Ω α β γ : Type*} [Fintype α] [Nonempty α]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (e : β ≃ γ) (b : β) :
    condPMF P U (e ∘ V) (e b) = condPMF P U V b := by
  classical
  have hmap : P.map (e ∘ V) (e b) = P.map V b := by
    rw [PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun ω ↦ by simp [e.apply_eq_iff_eq]
  by_cases h0 : P.map V b = 0
  · have h0' : P.map (e ∘ V) (e b) = 0 := hmap.trans h0
    rw [condPMF_of_eq_zero P U (e ∘ V) h0', condPMF_of_eq_zero P U V h0]
  · have h0' : P.map (e ∘ V) (e b) ≠ 0 := fun h ↦ h0 (hmap.symm.trans h)
    ext a
    rw [condPMF_apply_of_ne_zero P U (e ∘ V) h0' a,
      condPMF_apply_of_ne_zero P U V h0 a, hmap]
    congr 1
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hU : a = U ω <;> by_cases hV : b = V ω
    · simp [hU, hV]
    · have hV' : e b ≠ e (V ω) := fun he ↦ hV (e.injective he)
      simp [hU, hV, hV']
    · simp [hU]
    · simp [hU]

private lemma condPMF_fiberCond_eq {Ω α β γ : Type*} [Finite Ω] [Fintype α] [Nonempty α]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (Z : Ω → γ) {z₀ : γ} (hz₀ : P.map Z z₀ ≠ 0)
    {ω₀ : Ω} (hPω₀ : P ω₀ ≠ 0) (hZω₀ : Z ω₀ = z₀) :
    condPMF (P.fiberCond Z z₀ hz₀) U V (V ω₀) =
      condPMF P U (fun ω ↦ (V ω, Z ω)) (V ω₀, z₀) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let Q₀ := P.fiberCond Z z₀ hz₀
  have hQ₀_ne : Q₀ ω₀ ≠ 0 := by
    dsimp only [Q₀]
    rw [PMF.fiberCond_apply,
      Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hZω₀))]
    exact mul_ne_zero hPω₀ (ENNReal.inv_ne_zero.mpr ((P.map Z).apply_ne_top z₀))
  have hQ₀V := map_apply_ne_zero_of_ne_zero Q₀ V hQ₀_ne
  have hPVZ : P.map (fun ω ↦ (V ω, Z ω)) (V ω₀, z₀) ≠ 0 :=
    hZω₀ ▸ map_apply_ne_zero_of_ne_zero P (fun ω ↦ (V ω, Z ω)) hPω₀
  have hZ_ne_top : P.map Z z₀ ≠ ⊤ := (P.map Z).apply_ne_top z₀
  have hmarg : Q₀.map V (V ω₀) =
      P.map (fun ω ↦ (V ω, Z ω)) (V ω₀, z₀) * (P.map Z z₀)⁻¹ := by
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    dsimp only [Q₀]
    rw [PMF.fiberCond_apply]
    by_cases hZ : Z ω = z₀
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hZ))]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Prod.ext h1 hZ.symm) h2
      · exact absurd (Prod.mk.inj h2).1 h1
      · rw [zero_mul]
    · rw [Set.indicator_of_notMem (fun h ↦ hZ (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h))),
        zero_mul, ite_self]
      split_ifs with h2
      · exact absurd (Prod.mk.inj h2).2.symm hZ
      · rw [zero_mul]
  have hjoint : ∀ a : α, Q₀.map (fun ω ↦ (U ω, V ω)) (a, V ω₀) =
      P.map (fun ω ↦ (U ω, (V ω, Z ω))) (a, (V ω₀, z₀)) * (P.map Z z₀)⁻¹ := fun a ↦ by
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    dsimp only [Q₀]
    rw [PMF.fiberCond_apply]
    by_cases hZ : Z ω = z₀
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hZ))]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd
          (Prod.ext (Prod.mk.inj h1).1 (Prod.ext (Prod.mk.inj h1).2 hZ.symm)) h2
      · exact absurd
          (Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj (Prod.mk.inj h2).2).1) h1
      · rw [zero_mul]
    · rw [Set.indicator_of_notMem (fun h ↦ hZ (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h))),
        zero_mul, ite_self]
      split_ifs with h2
      · exact absurd (Prod.mk.inj (Prod.mk.inj h2).2).2.symm hZ
      · rw [zero_mul]
  have hPVZ_top : P.map (fun ω ↦ (V ω, Z ω)) (V ω₀, z₀) ≠ ⊤ := (P.map _).apply_ne_top _
  ext a
  rw [condPMF_apply_of_ne_zero Q₀ U V hQ₀V a,
    condPMF_apply_of_ne_zero P U (fun ω ↦ (V ω, Z ω)) hPVZ a,
    hjoint a, hmarg, ENNReal.mul_inv (Or.inl hPVZ) (Or.inr (ENNReal.inv_ne_zero.mpr hZ_ne_top)),
    inv_inv,
    show P.map (fun ω ↦ (U ω, (V ω, Z ω))) (a, (V ω₀, z₀)) * (P.map Z z₀)⁻¹ *
        ((P.map (fun ω ↦ (V ω, Z ω)) (V ω₀, z₀))⁻¹ * P.map Z z₀) =
      (P.map (fun ω ↦ (U ω, (V ω, Z ω))) (a, (V ω₀, z₀)) *
        (P.map (fun ω ↦ (V ω, Z ω)) (V ω₀, z₀))⁻¹) * ((P.map Z z₀)⁻¹ * P.map Z z₀) by ring,
    ENNReal.inv_mul_cancel hz₀ hZ_ne_top, mul_one]

/-- **Sound conditional message entropy drift identity** (`lem: linear drift`,
`main_arxiv.tex:272-283`): for `r : Fin N`, the conditional expectation of `H_{r+1} - H_r` given
the output filtration $\mathcal{F}_r = \sigma(Y^r)$ equals `-I(W; Y_{r+1} | Y^r)`. -/
theorem condMsgEntropy_drift_eq_condMI {X Y S : Type*} [Finite X] [Finite Y] [Finite S]
    {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (r : Fin N) :
    let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
    (vlcJointPMF Q stateKernel vlc).toMeasure[
        fun ω ↦ condMsgEntropy Q stateKernel vlc (r.1 + 1) ω -
          condMsgEntropy Q stateKernel vlc r.1 ω | outputFiltration M N r.1] =ᵐ[
      (vlcJointPMF Q stateKernel vlc).toMeasure]
      fun ω ↦ -condMsgMutualInfoAtom Q stateKernel vlc r
        (takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype S := Fintype.ofFinite S
  let _ : MeasurableSpace (Fin M) := ⊤
  let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin r.1 → Y) := ⊤
  let _ : DiscreteMeasurableSpace (Fin r.1 → Y) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin (min r.1 N) → Y) := ⊤
  let _ : DiscreteMeasurableSpace (Fin (min r.1 N) → Y) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
  let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let _ : DiscreteMeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let P := vlcJointPMF Q stateKernel vlc
  let μ := P.toMeasure
  let yPref : Fin M × (Fin N → X × S × Y) → Fin r.1 → Y :=
    fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)
  let Y_r : Fin M × (Fin N → X × S × Y) → Y := fun ω ↦ (ω.2 r).2.2
  let yProj : Fin M × (Fin N → X × S × Y) → Fin (min r.1 N) → Y :=
    fun ω ↦ takePrefix (min r.1 N) (min_le_right r.1 N) (fun i ↦ (ω.2 i).2.2)
  let yProjNext : Fin M × (Fin N → X × S × Y) → Fin (min (r.1 + 1) N) → Y :=
    fun ω ↦ takePrefix (min (r.1 + 1) N) (min_le_right (r.1 + 1) N) (fun i ↦ (ω.2 i).2.2)
  let e_cast : (Fin (min r.1 N) → Y) → (Fin r.1 → Y) :=
    fun f i ↦ f ⟨i.1, i.2.trans_eq (min_eq_left r.2.le).symm⟩
  let e_cast_inv : (Fin r.1 → Y) → (Fin (min r.1 N) → Y) :=
    fun f i ↦ f ⟨i.1, i.2.trans_eq (min_eq_left r.2.le)⟩
  have hyPref_meas :
      Measurable[(outputFiltration (X := X) (Y := Y) (S := S) M N) r.1] yPref := by
    rw [show yPref = e_cast ∘ yProj from funext fun ω ↦ funext fun i ↦ by
      simp [yPref, e_cast, yProj, takePrefix_apply]]
    refine Measurable.comp (mβ := ⊤) (f := yProj) (g := e_cast) ?_ ?_
    · exact @Measurable.of_discrete _ _ ⊤ ⊤ ⟨fun _ ↦ trivial⟩ _
    · rw [outputFiltration_def]
      exact comap_measurable yProj
  let g : Fin M × (Fin N → X × S × Y) → ℝ :=
    fun ω ↦ -condMsgMutualInfoAtom Q stateKernel vlc r (yPref ω)
  have hg_sm :
      StronglyMeasurable[(outputFiltration (X := X) (Y := Y) (S := S) M N) r.1] g :=
    (Measurable.comp (g := fun y₀ : Fin r.1 → Y ↦ -condMsgMutualInfoAtom Q stateKernel vlc r y₀)
      (f := yPref) Measurable.of_discrete hyPref_meas).stronglyMeasurable
  dsimp only
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (outputFiltration_le M N r.1) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hg_sm.aestronglyMeasurable
  rw [outputFiltration_def] at hs
  obtain ⟨B, -, hBs⟩ := hs
  let B' : Set (Fin r.1 → Y) := e_cast_inv ⁻¹' B
  have hs_eq : s = yPref ⁻¹' B' := by
    rw [← hBs]
    ext ω
    simp only [Set.mem_preimage, B', e_cast_inv]
    have hpt :
        (fun i : Fin (min r.1 N) ↦ yPref ω ⟨i.1, i.2.trans_eq (min_eq_left r.2.le)⟩) =
          yProj ω :=
      funext fun i ↦ by simp [yPref, yProj, takePrefix_apply]
    rw [hpt]
  have hfib_eq : ∀ y₀ : Fin r.1 → Y,
      ∫ ω in {ω | yPref ω = y₀}, g ω ∂μ =
        ∫ ω in {ω | yPref ω = y₀},
          (condMsgEntropy Q stateKernel vlc (r.1 + 1) ω -
            condMsgEntropy Q stateKernel vlc r.1 ω) ∂μ := fun y₀ ↦ by
    have hfib_sum : ∀ f : Fin M × (Fin N → X × S × Y) → ℝ,
        ∫ ω in {ω | yPref ω = y₀}, f ω ∂μ =
          ∑ ω : Fin M × (Fin N → X × S × Y),
            if yPref ω = y₀ then (P ω).toReal * f ω else 0 := fun f ↦ by
      rw [← integral_indicator (s := {ω | yPref ω = y₀}) trivial, integral_fintype _]
      · refine Finset.sum_congr rfl fun ω _ ↦ ?_
        change (P.toMeasure.real {ω}) * Set.indicator {ω' | yPref ω' = y₀} f ω = _
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω)]
        by_cases h : yPref ω = y₀ <;> simp [Set.indicator, h]
      · exact Integrable.of_finite
    rw [hfib_sum, hfib_sum]
    by_cases hy₀ : P.map yPref y₀ = 0
    · have hzero : ∀ ω, yPref ω = y₀ → P ω = 0 := fun ω hω ↦ by
        have hle : P ω ≤ P.map yPref y₀ := by
          rw [PMF.map_apply, ← hω]
          refine le_trans ?_ (le_tsum _ ω)
          simp
        exact le_antisymm (hle.trans_eq hy₀) zero_le
      have hL : (∑ ω : Fin M × (Fin N → X × S × Y),
          if yPref ω = y₀ then (P ω).toReal * g ω else 0) = 0 :=
        Finset.sum_eq_zero fun ω _ ↦ by split_ifs with h <;> [simp [hzero ω h]; rfl]
      have hR : (∑ ω : Fin M × (Fin N → X × S × Y),
          if yPref ω = y₀ then (P ω).toReal * (condMsgEntropy Q stateKernel vlc (r.1 + 1) ω -
            condMsgEntropy Q stateKernel vlc r.1 ω) else 0) = 0 :=
        Finset.sum_eq_zero fun ω _ ↦ by split_ifs with h <;> [simp [hzero ω h]; rfl]
      rw [hL, hR]
    · let Q₀ : PMF (Fin M × (Fin N → X × S × Y)) := P.fiberCond yPref y₀ hy₀
      let p₀ : ℝ := (P.map yPref y₀).toReal
      have hp_Q : ∀ ω, (if yPref ω = y₀ then (P ω).toReal else 0) = p₀ * (Q₀ ω).toReal :=
          fun ω ↦ by
        rw [show Q₀ ω = (if yPref ω = y₀ then P ω else 0) * (P.map yPref y₀)⁻¹ by
          rw [PMF.fiberCond_apply]; by_cases h : yPref ω = y₀ <;> simp [h]]
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
        by_cases h : yPref ω = y₀
        · simp only [h, ↓reduceIte, p₀]
          rw [mul_left_comm, mul_inv_cancel₀
            (ENNReal.toReal_pos hy₀ ((P.map yPref).apply_ne_top y₀)).ne', mul_one]
        · simp [h]
      have hrewrite : ∀ f : Fin M × (Fin N → X × S × Y) → ℝ,
          (∑ ω, if yPref ω = y₀ then (P ω).toReal * f ω else 0) =
            p₀ * ∑ ω, (Q₀ ω).toReal * f ω := fun f ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases h : yPref ω = y₀
        · have hPQ := hp_Q ω
          simp only [h, ↓reduceIte] at hPQ ⊢
          rw [hPQ]; ring
        · have hPQ := hp_Q ω
          simp only [h, ↓reduceIte] at hPQ ⊢
          have h0 : p₀ * (Q₀ ω).toReal * f ω = 0 := by rw [← hPQ, zero_mul]
          rw [← h0]; ring
      rw [hrewrite, hrewrite]
      congr 1
      have hL : (∑ ω : Fin M × (Fin N → X × S × Y), (Q₀ ω).toReal * g ω) =
          -(mutualInfoRV Prod.fst Y_r Q₀.toMeasure).toReal := by
        have hconst : ∀ ω, Q₀ ω ≠ 0 → g ω = -(mutualInfoRV Prod.fst Y_r Q₀.toMeasure).toReal := by
          intro ω hQ
          have hy_eq : yPref ω = y₀ := by
            by_contra hne
            have hPQ := hp_Q ω
            simp only [hne, ↓reduceIte] at hPQ
            have hp₀ : p₀ ≠ 0 := (ENNReal.toReal_pos hy₀ ((P.map yPref).apply_ne_top y₀)).ne'
            have hQ0 : (Q₀ ω).toReal = 0 := (mul_eq_zero.mp hPQ.symm).resolve_left hp₀
            exact hQ (((ENNReal.toReal_eq_zero_iff _).mp hQ0).resolve_right (Q₀.apply_ne_top ω))
          change -condMsgMutualInfoAtom Q stateKernel vlc r (yPref ω) = _
          rw [hy_eq, condMsgMutualInfoAtom_def]
          dsimp only
          split_ifs with h'
          · rfl
          · exact absurd hy₀ h'
        calc
          ∑ ω, (Q₀ ω).toReal * g ω =
              ∑ ω, (Q₀ ω).toReal * (-(mutualInfoRV Prod.fst Y_r Q₀.toMeasure).toReal) := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            by_cases hQ : Q₀ ω = 0
            · simp [hQ]
            · rw [hconst ω hQ]
          _ = -(mutualInfoRV Prod.fst Y_r Q₀.toMeasure).toReal := by
            rw [← Finset.sum_mul, Q₀.sum_toReal_eq_one, one_mul]
      have hH_r : (∑ ω : Fin M × (Fin N → X × S × Y),
            (Q₀ ω).toReal * condMsgEntropy Q stateKernel vlc r.1 ω) =
          shannonEntropyRVReal Prod.fst Q₀.toMeasure := by
        have hEq : ∀ ω, Q₀ ω ≠ 0 →
            condMsgEntropy Q stateKernel vlc r.1 ω = pmfShannonEntropyReal (Q₀.map Prod.fst) := by
          intro ω hQ
          have hy_eq : yPref ω = y₀ := by
            by_contra hne
            apply hQ
            dsimp only [Q₀]
            rw [PMF.fiberCond_apply, Set.indicator_of_notMem
              (fun h ↦ hne (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h))), zero_mul]
          rw [condMsgEntropy_def]; dsimp only
          have hr_min : min r.1 N = r.1 := min_eq_left r.2.le
          let e_r : (Fin (min r.1 N) → Y) ≃ (Fin r.1 → Y) :=
            { toFun := fun f i ↦ f ⟨i.1, i.2.trans_eq hr_min.symm⟩
              invFun := fun f i ↦ f ⟨i.1, i.2.trans_eq hr_min⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have he_r : e_r ∘ yProj = yPref := by
            funext ω' i
            simp [e_r, yProj, yPref, takePrefix_apply]
          have hfib := condPMF_comp_equiv P Prod.fst yProj e_r (yProj ω)
          rw [he_r, show e_r (yProj ω) = yPref ω from congrFun he_r ω, hy_eq,
            condPMF_of_ne_zero P Prod.fst yPref hy₀] at hfib
          exact congrArg pmfShannonEntropyReal hfib.symm
        calc
          ∑ ω, (Q₀ ω).toReal * condMsgEntropy Q stateKernel vlc r.1 ω =
              ∑ ω, (Q₀ ω).toReal * pmfShannonEntropyReal (Q₀.map Prod.fst) := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            by_cases hQ : Q₀ ω = 0
            · simp [hQ]
            · rw [hEq ω hQ]
          _ = pmfShannonEntropyReal (Q₀.map Prod.fst) := by
            rw [← Finset.sum_mul, Q₀.sum_toReal_eq_one, one_mul]
          _ = shannonEntropyRVReal Prod.fst Q₀.toMeasure := by
            rw [shannonEntropyRVReal_def, PMF.toMeasure_map Prod.fst Q₀ Measurable.of_discrete,
              shannonEntropyReal_toMeasure]
      have hH_r1 : (∑ ω : Fin M × (Fin N → X × S × Y),
            (Q₀ ω).toReal * condMsgEntropy Q stateKernel vlc (r.1 + 1) ω) =
          condEntropyRVReal Prod.fst Y_r Q₀.toMeasure := by
        rw [← sum_toReal_mul_pmfShannonEntropyReal_condPMF Q₀ Prod.fst Y_r]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hQ : Q₀ ω = 0
        · simp [hQ]
        · have hPω : P ω ≠ 0 := by
            intro hP0
            apply hQ
            dsimp only [Q₀]
            rw [PMF.fiberCond_apply]
            by_cases hmem : yPref ω = y₀
            · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hmem)),
                hP0, zero_mul]
            · rw [Set.indicator_of_notMem
                (fun h ↦ hmem (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h))), zero_mul]
          have hy_eq : yPref ω = y₀ := by
            by_contra hne
            apply hQ
            dsimp only [Q₀]
            rw [PMF.fiberCond_apply, Set.indicator_of_notMem
              (fun h ↦ hne (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h))), zero_mul]
          rw [condMsgEntropy_def]; dsimp only
          have hr_min : min (r.1 + 1) N = r.1 + 1 := min_eq_left r.2
          let e1 : (Fin (min (r.1 + 1) N) → Y) ≃ Y × (Fin r.1 → Y) :=
            { toFun := fun f ↦
                (f ⟨r.1, (Nat.lt_succ_self r.1).trans_eq hr_min.symm⟩,
                  fun i ↦ f ⟨i.1, (Nat.lt_succ_of_lt i.2).trans_eq hr_min.symm⟩)
              invFun := fun p i ↦ if hi : i.1 < r.1 then p.2 ⟨i.1, hi⟩ else p.1
              left_inv := fun f ↦ funext fun i ↦ by
                have hi_lt : i.1 < r.1 + 1 := i.2.trans_eq hr_min
                by_cases hi : i.1 < r.1
                · simp [hi]
                · have h_eq : i = ⟨r.1, (Nat.lt_succ_self r.1).trans_eq hr_min.symm⟩ :=
                    Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hi_lt) (not_lt.mp hi))
                  rw [h_eq]
                  simp
              right_inv := fun ⟨y, f⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp [i.2]) }
          have he1 : e1 ∘ yProjNext = fun ω' ↦ (Y_r ω', yPref ω') := by
            funext ω'; ext1
            · simp [e1, Y_r, yProjNext, takePrefix_apply]
            · funext i
              simp [e1, yPref, yProjNext, takePrefix_apply]
          have hfib := condPMF_comp_equiv P Prod.fst yProjNext e1 (yProjNext ω)
          rw [he1, show e1 (yProjNext ω) = (Y_r ω, yPref ω) from congrFun he1 ω, hy_eq] at hfib
          have hfc := condPMF_fiberCond_eq P Prod.fst Y_r yPref hy₀ hPω hy_eq
          congr 1
          exact congrArg pmfShannonEntropyReal (hfib.symm.trans hfc.symm)
      have hsub_sum : (∑ ω, (Q₀ ω).toReal *
            (condMsgEntropy Q stateKernel vlc (r.1 + 1) ω -
              condMsgEntropy Q stateKernel vlc r.1 ω)) =
          condEntropyRVReal Prod.fst Y_r Q₀.toMeasure -
            shannonEntropyRVReal Prod.fst Q₀.toMeasure := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hH_r1, hH_r]
      rw [hL, hsub_sum, toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        AEMeasurable.of_discrete AEMeasurable.of_discrete]
      ring
  have hsplit : ∀ f : Fin M × (Fin N → X × S × Y) → ℝ,
      ∫ ω in s, f ω ∂μ =
        ∑ y₀ ∈ Finset.univ.filter (· ∈ B'), ∫ ω in {ω | yPref ω = y₀}, f ω ∂μ := fun f ↦ by
    have hs_biUnion : s = ⋃ y₀ ∈ (Finset.univ.filter (· ∈ B') : Finset (Fin r.1 → Y)),
        {ω | yPref ω = y₀} := by
      rw [hs_eq]
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨yPref ω, h, rfl⟩, fun ⟨y₀, hy₀B, heq⟩ ↦ heq ▸ hy₀B⟩
    rw [hs_biUnion, integral_biUnion_finset (s := fun y₀ ↦ {ω | yPref ω = y₀}) _
      (fun _ _ ↦ trivial)
      (fun x _ y _ hxy ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hxy (h1.symm.trans h2))
      (fun _ _ ↦ Integrable.of_finite.integrableOn)]
  rw [hsplit, hsplit]
  exact Finset.sum_congr rfl fun y₀ _ ↦ hfib_eq y₀

/-- **Unconditional step entropy drop** (`main_arxiv.tex:272-283`): for `r : Fin N`,
$\mathbb{E}[H_{r+1} - H_r] = -I(W; Y_{r+1} \mid Y^r) \le 0$. -/
theorem condMsgEntropy_expectation_sub {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (r : Fin N) :
    let _ : MeasurableSpace (Fin M) := ⊤
    let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace Y := ⊤
    let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace (Fin r.1 → Y) := ⊤
    let _ : MeasurableSingletonClass (Fin r.1 → Y) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
    let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
    (∑ ω : Fin M × (Fin N → X × S × Y),
      (vlcJointPMF Q stateKernel vlc ω).toReal *
        (condMsgEntropy Q stateKernel vlc (r.1 + 1) ω -
          condMsgEntropy Q stateKernel vlc r.1 ω)) =
      -condMutualInfoRVReal Prod.fst (fun ω ↦ (ω.2 r).2.2)
        (fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2))
        (vlcJointPMF Q stateKernel vlc).toMeasure := by
  let _ : MeasurableSpace (Fin M) := ⊤
  let _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin r.1 → Y) := ⊤
  let _ : MeasurableSingletonClass (Fin r.1 → Y) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin (min r.1 N) → Y) := ⊤
  let _ : MeasurableSingletonClass (Fin (min r.1 N) → Y) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin (min (r.1 + 1) N) → Y) := ⊤
  let _ : MeasurableSingletonClass (Fin (min (r.1 + 1) N) → Y) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
  let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let P := vlcJointPMF Q stateKernel vlc
  let μ := P.toMeasure
  let yPref : Fin M × (Fin N → X × S × Y) → Fin r.1 → Y :=
    fun ω ↦ takePrefix r.1 r.2.le (fun i ↦ (ω.2 i).2.2)
  let Y_r : Fin M × (Fin N → X × S × Y) → Y := fun ω ↦ (ω.2 r).2.2
  have h0 : (∑ ω, (P ω).toReal * condMsgEntropy Q stateKernel vlc r.1 ω) =
      condEntropyRVReal Prod.fst yPref μ := by
    rw [expected_condMsgEntropy_eq_condEntropyRVReal]
    let e : (Fin (min r.1 N) → Y) ≃ᵐ (Fin r.1 → Y) :=
      { toEquiv := Equiv.piCongrLeft' (fun _ ↦ Y) (finCongr (min_eq_left r.2.le))
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have heq : (e ∘ fun ω : Fin M × (Fin N → X × S × Y) ↦
        takePrefix (min r.1 N) (min_le_right r.1 N) (fun i ↦ (ω.2 i).2.2)) = yPref := by
      funext ω; funext i
      simp [e, yPref, Equiv.piCongrLeft', finCongr, takePrefix_apply]
    rw [← condEntropyRVReal_comp_equiv_right e AEMeasurable.of_discrete AEMeasurable.of_discrete,
      heq]
  have h1 : (∑ ω, (P ω).toReal * condMsgEntropy Q stateKernel vlc (r.1 + 1) ω) =
      condEntropyRVReal Prod.fst (fun ω ↦ (Y_r ω, yPref ω)) μ := by
    rw [expected_condMsgEntropy_eq_condEntropyRVReal]
    have hr_min : min (r.1 + 1) N = r.1 + 1 := min_eq_left r.2
    let e1 : (Fin (min (r.1 + 1) N) → Y) ≃ᵐ Y × (Fin r.1 → Y) :=
      { toEquiv :=
          { toFun := fun f ↦
              (f ⟨r.1, (Nat.lt_succ_self r.1).trans_eq hr_min.symm⟩,
                fun i ↦ f ⟨i.1, (Nat.lt_succ_of_lt i.2).trans_eq hr_min.symm⟩)
            invFun := fun p i ↦ if hi : i.1 < r.1 then p.2 ⟨i.1, hi⟩ else p.1
            left_inv := fun f ↦ funext fun i ↦ by
              have hi_lt : i.1 < r.1 + 1 := i.2.trans_eq hr_min
              by_cases hi : i.1 < r.1
              · simp [hi]
              · have h_eq : i = ⟨r.1, (Nat.lt_succ_self r.1).trans_eq hr_min.symm⟩ :=
                  Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hi_lt) (not_lt.mp hi))
                rw [h_eq]
                simp
            right_inv := fun ⟨y, f⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp [i.2]) }
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have heq : (e1 ∘ fun ω : Fin M × (Fin N → X × S × Y) ↦
        takePrefix (min (r.1 + 1) N) (min_le_right (r.1 + 1) N) (fun i ↦ (ω.2 i).2.2)) =
        fun ω ↦ (Y_r ω, yPref ω) := by
      funext ω; ext1
      · simp [e1, Y_r, takePrefix_apply]
      · funext i
        simp [e1, yPref, takePrefix_apply]
    rw [← condEntropyRVReal_comp_equiv_right e1 AEMeasurable.of_discrete AEMeasurable.of_discrete,
      heq]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h0, condMutualInfoRVReal_eq_cond_sub
    AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete]
  ring

/-- The conditional message entropy process `{H_t}_{t ≥ 0}` is a supermartingale with respect to
`outputFiltration M N`. -/
theorem condMsgEntropy_supermartingale {X Y S : Type*} [Finite X] [Finite Y] [Finite S]
    {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) :
    let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
    Supermartingale (fun t ω ↦ condMsgEntropy Q stateKernel vlc t ω)
      (outputFiltration M N) (vlcJointPMF Q stateKernel vlc).toMeasure := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype S := Fintype.ofFinite S
  let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
  let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let _ : DiscreteMeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let ℱ := outputFiltration (X := X) (Y := Y) (S := S) M N
  let P := vlcJointPMF Q stateKernel vlc
  let μ := P.toMeasure
  have hadp : StronglyAdapted ℱ (fun t ω ↦ condMsgEntropy Q stateKernel vlc t ω) := fun t ↦ by
    let _ : MeasurableSpace (Fin (min t N) → Y) := ⊤
    let g : (Fin (min t N) → Y) → ℝ := fun ySeq ↦
      pmfShannonEntropyReal (condPMF P Prod.fst
        (fun ω' : Fin M × (Fin N → X × S × Y) ↦
          takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω'.2 i).2.2)) ySeq)
    have hcomp : (fun ω ↦ condMsgEntropy Q stateKernel vlc t ω) =
        g ∘ (fun ω : Fin M × (Fin N → X × S × Y) ↦
          takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω.2 i).2.2)) := by
      funext ω; rw [condMsgEntropy_def]; rfl
    dsimp only
    rw [hcomp]
    refine (Measurable.comp (mβ := ⊤) (f := fun ω : Fin M × (Fin N → X × S × Y) ↦
        takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω.2 i).2.2)) (g := g) ?_ ?_
      ).stronglyMeasurable
    · exact @Measurable.of_discrete _ _ ⊤ Real.measurableSpace ⟨fun _ ↦ trivial⟩ _
    · rw [outputFiltration_def]; exact comap_measurable _
  refine supermartingale_of_condExp_sub_nonneg_nat hadp (fun _ ↦ Integrable.of_finite) fun t ↦ ?_
  rcases lt_or_ge t N with ht | ht
  · have hdrift := condMsgEntropy_drift_eq_condMI Q stateKernel vlc ⟨t, ht⟩
    dsimp only at hdrift
    have hsub : ((fun ω ↦ condMsgEntropy Q stateKernel vlc t ω) -
        (fun ω ↦ condMsgEntropy Q stateKernel vlc (t + 1) ω)) =
        -(fun ω ↦ condMsgEntropy Q stateKernel vlc (t + 1) ω -
          condMsgEntropy Q stateKernel vlc t ω) := by
      funext ω; simp only [Pi.sub_apply, Pi.neg_apply]; ring
    rw [hsub]
    filter_upwards [condExp_neg (fun ω ↦ condMsgEntropy Q stateKernel vlc (t + 1) ω -
        condMsgEntropy Q stateKernel vlc t ω) (ℱ t), hdrift] with ω hneg hval
    rw [hneg, Pi.neg_apply, hval, neg_neg]
    exact condMsgMutualInfoAtom_nonneg Q stateKernel vlc ⟨t, ht⟩ _
  · have heq : ((fun ω ↦ condMsgEntropy Q stateKernel vlc t ω) -
        (fun ω ↦ condMsgEntropy Q stateKernel vlc (t + 1) ω)) = 0 := by
      funext ω
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, condMsgEntropy_def]
      have hm1 : min t N = N := min_eq_right ht
      have hm2 : min (t + 1) N = N := min_eq_right (ht.trans (Nat.le_succ t))
      let V₁ : Fin M × (Fin N → X × S × Y) → Fin (min t N) → Y :=
        fun ω' ↦ takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω'.2 i).2.2)
      let V₂ : Fin M × (Fin N → X × S × Y) → Fin (min (t + 1) N) → Y :=
        fun ω' ↦ takePrefix (min (t + 1) N) (min_le_right (t + 1) N) (fun i ↦ (ω'.2 i).2.2)
      let e : (Fin (min t N) → Y) ≃ (Fin (min (t + 1) N) → Y) :=
        { toFun := fun f i ↦ f ⟨i.1, i.2.trans_eq (hm2.trans hm1.symm)⟩
          invFun := fun f i ↦ f ⟨i.1, i.2.trans_eq (hm1.trans hm2.symm)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have he : e ∘ V₁ = V₂ := by
        funext ω' i
        simp [e, V₁, V₂, takePrefix_apply]
      have hcond := condPMF_comp_equiv P Prod.fst V₁ e (V₁ ω)
      rw [he, show e (V₁ ω) = V₂ ω from congrFun he ω] at hcond
      exact congrArg pmfShannonEntropyReal hcond.symm
    rw [heq, condExp_zero]

end ConditionalDrift

end Papers.arxiv_2202_09933

end
