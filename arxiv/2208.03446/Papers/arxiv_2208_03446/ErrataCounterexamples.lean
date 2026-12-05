module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zheng, Alex Infanger, and
   Peter W. Glynn, "A Short Proof of a Convex Representation for Stationary Distributions of Markov
   Chains with an Application to State Space Truncation", arXiv:2208.03446v1 (2022-08-06),
   https://arxiv.org/abs/2208.03446. Original paper copyright (c) 2022 Zeyu Zheng, Alex Infanger,
   and Peter W. Glynn, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_03446.SectionThreeEndToEnd
public import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Section 3 Source-Discrepancy Counterexamples for State-Space Truncation

This module formalizes four concrete Markov-chain counterexamples illustrating source
discrepancies in Section 3 of Zeyu Zheng, Alex Infanger, and Peter W. Glynn, *"A Short Proof of a
Convex Representation for Stationary Distributions of Markov Chains with an Application to State
Space Truncation"* (`arXiv:2208.03446v1`), proved under standard Lean axioms:

1. **Note 1 — Arbitrary Markov extension on `π`-null transient states breaks `G ≤ P`**
   (`elsarticle-template.tex`, lines 253–254 vs. line 272; `err1_arbitrary_breaks_domination`):
   on a 4-state Markov chain `err1Pstar` with `S = {0, 1}` and `A = {0, 1, 2}`, every row of the
   truncation subkernel `G` has finite Neumann mass (`neumannMass G x < ⊤`), yet modifying the
   substochastic return kernel on the `π`-null state `1` (where `ℙ₁(T₁ < ∞) = 1/2 < 1`) to `δ₁`
   produces a Markov kernel `P_bad` agreeing `π`-a.e. with `returnSubKernel` for which `G ≤ P_bad`
   fails (repaired by `inducedMarkovKernel`).
2. **Note 2 — Exit time defined on the embedded chain instead of the ambient chain**
   (`elsarticle-template.tex`, line 256; `err2_embedded_exit_time_eq_top`): defining
   `T = inf {n ≥ 0 : X_n ∈ Aᶜ}` on the embedded process `X_n ∈ S ⊆ A` rather than `Y_n ∈ Aᶜ`
   yields `T ≡ ⊤` and return-before-exit probability `1` on the 3-cycle with `S = {0}` and
   `A = {0, 1}`, whereas the true truncation subkernel satisfies `G(0, {0}) = 0`.
3. **Note 3 (reducible) — Non-invertibility of `I - P₂₂` without extra hypotheses**
   (`elsarticle-template.tex`, lines 270–272 and Remark 3; `err3_reducible_not_isUnit_one_sub`):
   without irreducibility or transience hypotheses on `A \ S`, the identity chain on `Fin 3` with
   `S = {0}`, `A = {0, 1}`, and `π* = δ₀` satisfies `π*(S) = 1 > 0`, yet `1 - P₂₂ = 0` is not
   invertible and `neumannMass G x₀ = ⊤`.
4. **Note 3 (irreducible) — Infinite Neumann potential when `S = A = Set.univ`**
   (`elsarticle-template.tex`, lines 272–315; `err3_irreducible_neumannMass_eq_top`): even for the
   irreducible 3-cycle (`0 → 1 → 2 → 0`) with invariant distribution `π* = (1/3, 1/3, 1/3)`, taking
   `S = A = Set.univ` yields `neumannMass G x = ⊤` everywhere, so no scalar multiple
   `c • neumannPotential G x` (`c ∈ ℝ≥0∞`) normalizes the potential measure to total mass `1`.

## Main declarations

* `Papers.«arxiv-2208.03446».err1Pstar`, `Papers.«arxiv-2208.03446».err1PiStar`,
  `Papers.«arxiv-2208.03446».err1Pstar_invariant`,
  `Papers.«arxiv-2208.03446».err1_arbitrary_breaks_domination`, and
  `Papers.«arxiv-2208.03446».errata_standing_hypotheses_nonvacuous`: 4-state witness for Note 1
  and joint Section 3 standing-hypothesis non-vacuity.
* `Papers.«arxiv-2208.03446».cycle3Pstar`, `Papers.«arxiv-2208.03446».cycle3PiStar`,
  `Papers.«arxiv-2208.03446».cycle3Pstar_invariant`, and
  `Papers.«arxiv-2208.03446».err2_embedded_exit_time_eq_top`: 3-cycle witness for Note 2.
* `Papers.«arxiv-2208.03446».err3_reducible_not_isUnit_one_sub` and
  `Papers.«arxiv-2208.03446».err3_irreducible_neumannMass_eq_top`: reducible and irreducible
  witnesses for Note 3.
-/

public section

namespace Papers.arxiv_2208_03446

open MeasureTheory Filter ProbabilityTheory ProbabilityTheory.Kernel TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory Matrix

section ErrataCounterexamples

/-- Subset `S = {0, 1}` of `Fin 4` for Erratum 1. -/
def err1Subset : Set (Fin 4) := {x : Fin 4 | x.val < 2}

/-- Truncation set `A = {0, 1, 2}` of `Fin 4` for Erratum 1. -/
def err1Trunc : Set (Fin 4) := {x : Fin 4 | x.val < 3}

/-- Element `0` of `↥err1Subset`. -/
def err1X0 : ↥err1Subset := ⟨0, show (0 : Fin 4).val < 2 by decide⟩

/-- Element `1` of `↥err1Subset`. -/
def err1X1 : ↥err1Subset := ⟨1, show (1 : Fin 4).val < 2 by decide⟩

/-- Unique element `2` of `↥(err1Trunc \ err1Subset)`. -/
def err1D0 : ↥(err1Trunc \ err1Subset) :=
  ⟨2, show (2 : Fin 4).val < 3 by decide, show ¬ (2 : Fin 4).val < 2 by decide⟩

/-- Inclusion `err1Subset ⊆ err1Trunc`. -/
theorem err1Subset_subset_err1Trunc : err1Subset ⊆ err1Trunc :=
  fun _ hx ↦ Nat.lt_trans hx (by decide)

/-- Measurability of `err1Subset`. -/
theorem measurableSet_err1Subset : MeasurableSet err1Subset := MeasurableSet.of_discrete

/-- Measurability of `err1Trunc`. -/
theorem measurableSet_err1Trunc : MeasurableSet err1Trunc := MeasurableSet.of_discrete

/-- Membership characterization for `err1Subset`. -/
@[simp] theorem mem_err1Subset_iff (x : Fin 4) : x ∈ err1Subset ↔ x.val < 2 := by
  simp [err1Subset]

/-- Membership characterization for `err1Trunc`. -/
@[simp] theorem mem_err1Trunc_iff (x : Fin 4) : x ∈ err1Trunc ↔ x.val < 3 := by
  simp [err1Trunc]

private lemma err1Subset_eq_or (x : ↥err1Subset) : x = err1X0 ∨ x = err1X1 := by
  rcases x with ⟨k, hk⟩
  have hk' : k.val < 2 := hk
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hk' (by decide)
  · exact absurd hk' (by decide)

private lemma err1Diff_eq (z : ↥(err1Trunc \ err1Subset)) : z = err1D0 := by
  rcases z with ⟨k, hk1, hk2⟩
  have hk1' : k.val < 3 := hk1
  have hk2' : ¬ k.val < 2 := hk2
  fin_cases k
  · exact absurd (show (0 : Fin 4).val < 2 by decide) hk2'
  · exact absurd (show (1 : Fin 4).val < 2 by decide) hk2'
  · rfl
  · exact absurd hk1' (by decide)

private lemma err1Subset_eq_pair : err1Subset = ({0, 1} : Set (Fin 4)) := by
  ext k; fin_cases k <;> simp

/-- 4-state Markov matrix for Erratum 1:
`0 → (1/2, 0, 0, 1/2)`, `1 → (1/2, 0, 1/2, 0)`, `2 → (0, 0, 1, 0)`, `3 → (1, 0, 0, 0)`. -/
noncomputable def err1Mat : Matrix (Fin 4) (Fin 4) ℝ≥0 :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => 0 | 0, 2 => 0     | 0, 3 => 1 / 2
    | 1, 0 => 1 / 2 | 1, 1 => 0 | 1, 2 => 1 / 2 | 1, 3 => 0
    | 2, 0 => 0     | 2, 1 => 0 | 2, 2 => 1     | 2, 3 => 0
    | 3, 0 => 1     | 3, 1 => 0 | 3, 2 => 0     | 3, 3 => 0

/-- `err1Mat` is row-stochastic. -/
theorem err1Mat_mem_rowStochastic : err1Mat ∈ Matrix.rowStochastic ℝ≥0 (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun a ↦ ?_⟩
  fin_cases a <;> simp [err1Mat, Fin.sum_univ_four] <;> norm_num

/-- Markov kernel `P*` for Erratum 1. -/
noncomputable def err1Pstar : Kernel (Fin 4) (Fin 4) :=
  Matrix.rowStochastic.toKernel ⟨err1Mat, err1Mat_mem_rowStochastic⟩

instance instIsMarkovKernelErr1Pstar : IsMarkovKernel err1Pstar := by
  dsimp only [err1Pstar]; infer_instance

/-- Stationary vector `π* = (2/3, 0, 0, 1/3)` for `err1Pstar`. -/
noncomputable def err1PiVec : Fin 4 → ℝ≥0
  | 0 => 2 / 3 | 1 => 0 | 2 => 0 | 3 => 1 / 3

/-- Stationary PMF `π* = (2/3, 0, 0, 1/3)` for `err1Pstar`. -/
noncomputable def err1PiPMF : PMF (Fin 4) :=
  PMF.ofFintype (fun i ↦ (err1PiVec i : ℝ≥0∞)) (by
    norm_cast; simp [Fin.sum_univ_four, err1PiVec]; norm_num)

/-- Stationary probability measure `π* = (2/3, 0, 0, 1/3)` for `err1Pstar`. -/
noncomputable def err1PiStar : ProbabilityMeasure (Fin 4) := ⟨err1PiPMF.toMeasure, inferInstance⟩

/-- `err1PiStar` is invariant for `err1Pstar`. -/
theorem err1Pstar_invariant : err1Pstar.Invariant (err1PiStar : Measure (Fin 4)) := by
  change err1Pstar.Invariant err1PiPMF.toMeasure
  dsimp only [err1Pstar]
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext j
  fin_cases j <;>
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, err1PiPMF, err1PiVec, err1Mat,
      PMF.ofFintype_apply, ENNReal.toNNReal_coe, Matrix.of_apply] <;>
    norm_num

/-- Positivity of `err1PiStar err1Subset`. -/
theorem err1PiStar_err1Subset_pos : 0 < (err1PiStar : Measure (Fin 4)) err1Subset := by
  have h0 : (err1PiStar : Measure (Fin 4)) {0} = 2 / 3 := by
    simp [err1PiStar, err1PiPMF, err1PiVec]
  have hlt : (0 : ℝ≥0∞) < (err1PiStar : Measure (Fin 4)) {0} := by rw [h0]; norm_num
  exact hlt.trans_le
    (measure_mono (Set.singleton_subset_iff.mpr ((mem_err1Subset_iff 0).mpr (by decide))))

private lemma err1Pstar_pow_two_dirac (n : ℕ) : (err1Pstar ^ n) 2 {2} = 1 := by
  induction n with
  | zero => simp [one_def, id_apply]
  | succ n ih =>
    rw [pow_succ_apply_eq_lintegral _ n 2 (measurableSet_singleton 2)]
    have h1 : ∀ᵐ y ∂(err1Pstar ^ n) 2, err1Pstar y {2} = 1 := by
      have hnull : (err1Pstar ^ n) 2 ({2}ᶜ) = 0 := by
        rw [prob_compl_eq_one_sub (measurableSet_singleton 2), ih, tsub_self]
      have hae : ∀ᵐ y ∂(err1Pstar ^ n) 2, y ∈ ({2} : Set (Fin 4)) := by
        rw [ae_iff]
        have heq : {a : Fin 4 | a ∉ ({2} : Set (Fin 4))} = ({2} : Set (Fin 4))ᶜ := rfl
        rw [heq]; exact hnull
      filter_upwards [hae] with y hy
      rw [Set.mem_singleton_iff.mp hy]
      simp [err1Pstar, err1Mat]
    have h_univ : (err1Pstar ^ n) 2 Set.univ = 1 := by
      have hsub := ((isSubMarkov_of_isMarkovKernel (κ := err1Pstar)).pow n) 2
      have hle : (err1Pstar ^ n) 2 {2} ≤ (err1Pstar ^ n) 2 Set.univ :=
        measure_mono (Set.subset_univ _)
      exact le_antisymm hsub (ih ▸ hle)
    rw [lintegral_congr_ae h1, lintegral_one, h_univ]

private lemma err1_return_x1_lt_one :
    returnSubKernel err1Pstar measurableSet_err1Subset err1X1 Set.univ < 1 := by
  let τ : (ℕ → Fin 4) → WithTop ℕ := fun _ ↦ WithTop.some 1
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Fin 4)) τ :=
    isStoppingTime_const _ 1
  let A₁ : Set (ℕ → Fin 4) := {ω : ℕ → Fin 4 | ω 1 = 2}
  have hA₁ : MeasurableSet[hτ.measurableSpace] A₁ := by
    refine ⟨le_iSup (Filtration.piLE (X := fun _ : ℕ ↦ Fin 4)) 1 _
      (Filtration.adapted_piLE 1 (measurableSet_singleton 2)), fun i ↦ ?_⟩
    by_cases hi : (1 : ℕ) ≤ i
    · have hinter : A₁ ∩ {ω : ℕ → Fin 4 | τ ω ≤ WithTop.some i} = A₁ := by
        ext ω; simp [τ, hi]
      change MeasurableSet[Filtration.piLE i] (A₁ ∩ {ω : ℕ → Fin 4 | τ ω ≤ WithTop.some i})
      rw [hinter]
      exact Filtration.piLE.mono hi _ (Filtration.adapted_piLE 1 (measurableSet_singleton 2))
    · have hinter : A₁ ∩ {ω : ℕ → Fin 4 | τ ω ≤ WithTop.some i} = ∅ := by
        ext ω; simp [τ, hi]
      change MeasurableSet[Filtration.piLE i] (A₁ ∩ {ω : ℕ → Fin 4 | τ ω ≤ WithTop.some i})
      rw [hinter]; exact @MeasurableSet.empty _ (Filtration.piLE i)
  let B : Set (ℕ → Fin 4) := {ω : ℕ → Fin 4 | ∀ k : ℕ, ω k = 2}
  have hB : MeasurableSet B := by
    have hEq : B = ⋂ k : ℕ, (fun ω : ℕ → Fin 4 ↦ ω k) ⁻¹' {2} := by ext ω; simp [B]
    rw [hEq]
    exact MeasurableSet.iInter fun k ↦ (measurableSet_singleton 2).preimage (measurable_pi_apply k)
  have hP2_B : markovChainLaw (Measure.dirac (2 : Fin 4)) err1Pstar B = 1 := by
    have hBc : Bᶜ = ⋃ k : ℕ, (fun ω : ℕ → Fin 4 ↦ ω k) ⁻¹' ({2}ᶜ) := by ext ω; simp [B]
    have hnull_k : ∀ k : ℕ, markovChainLaw (Measure.dirac (2 : Fin 4)) err1Pstar
        ((fun ω : ℕ → Fin 4 ↦ ω k) ⁻¹' ({2}ᶜ)) = 0 := fun k ↦ by
      rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton 2).compl,
        Measure.markovChainLaw_map_eval, Measure.dirac_bind (err1Pstar ^ k).measurable,
        prob_compl_eq_one_sub (measurableSet_singleton 2), err1Pstar_pow_two_dirac k, tsub_self]
    have hnull : markovChainLaw (Measure.dirac (2 : Fin 4)) err1Pstar Bᶜ = 0 := by
      rw [hBc]; exact measure_iUnion_null hnull_k
    rw [prob_compl_eq_one_sub hB] at hnull
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hnull)
  have h_ev : A₁ ∩ {ω : ℕ → Fin 4 | τ ω ≠ ⊤} ∩
      stoppedValue (fun n ↦ (shift (Fin 4))^[n]) τ ⁻¹' B ⊆
      {ω : ℕ → Fin 4 | returnVisitTime err1Subset 1 ω = ⊤} := by
    rintro ω ⟨⟨hω1, -⟩, hωB⟩
    change returnVisitTime err1Subset 1 ω = ⊤
    rw [returnVisitTime_one, hittingAfter_eq_top_iff]
    intro j hj1 hjmem
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    have hk : ω (k + 1) = 2 := by
      simpa [τ, stoppedValue, shift_iterate_apply, Nat.add_comm] using hωB k
    rw [hk] at hjmem
    exact absurd hjmem (show ¬ (2 : Fin 4).val < 2 by decide)
  have h_mass : markovChainLaw (Measure.dirac (1 : Fin 4)) err1Pstar
      {ω : ℕ → Fin 4 | returnVisitTime err1Subset 1 ω = ⊤} ≥ 1 / 2 := by
    have h_int := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac (1 : Fin 4)) err1Pstar hτ hA₁ hB
    have hA_eq : A₁ ∩ {ω : ℕ → Fin 4 | τ ω ≠ ⊤} = (fun ω : ℕ → Fin 4 ↦ ω 1) ⁻¹' {2} := by
      ext ω; simp [τ, A₁]
    have hA_mass : markovChainLaw (Measure.dirac (1 : Fin 4)) err1Pstar
        (A₁ ∩ {ω : ℕ → Fin 4 | τ ω ≠ ⊤}) = 1 / 2 := by
      rw [hA_eq, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton 2),
        Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind err1Pstar.measurable]
      simp [err1Pstar, err1Mat]
    have h_integrand : ∀ ω ∈ A₁ ∩ {ω : ℕ → Fin 4 | τ ω ≠ ⊤},
        markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) τ ω)) err1Pstar B = 1 := by
      intro ω hω; rw [hA_eq] at hω
      have hst : stoppedValue (fun n x ↦ x n) τ ω = (2 : Fin 4) := by
        simpa [τ, stoppedValue] using hω
      rw [hst, hP2_B]
    have hτ_meas : Measurable τ := hτ.measurable'
    have h_set_meas : MeasurableSet (A₁ ∩ {ω : ℕ → Fin 4 | τ ω ≠ ⊤}) :=
      (hτ.measurableSpace_le _ hA₁).inter
        ((measurableSet_singleton ⊤).preimage hτ_meas).compl
    rw [setLIntegral_congr_fun h_set_meas h_integrand, setLIntegral_one, hA_mass] at h_int
    exact h_int ▸ measure_mono h_ev
  rw [returnSubKernel_apply_univ]
  change markovChainLaw (Measure.dirac (1 : Fin 4)) err1Pstar
      {ω : ℕ → Fin 4 | returnVisitTime err1Subset 1 ω ≠ ⊤} < 1
  have h_compl : markovChainLaw (Measure.dirac (1 : Fin 4)) err1Pstar
      {ω : ℕ → Fin 4 | returnVisitTime err1Subset 1 ω ≠ ⊤} =
      1 - markovChainLaw (Measure.dirac (1 : Fin 4)) err1Pstar
        {ω : ℕ → Fin 4 | returnVisitTime err1Subset 1 ω = ⊤} := by
    have hset : {ω : ℕ → Fin 4 | returnVisitTime err1Subset 1 ω ≠ ⊤} =
        ((returnVisitTime err1Subset 1) ⁻¹' {⊤})ᶜ := by ext ω; simp
    have htop_eq : (returnVisitTime err1Subset 1) ⁻¹' {⊤} =
        {ω : ℕ → Fin 4 | returnVisitTime err1Subset 1 ω = ⊤} := rfl
    rw [hset, prob_compl_eq_one_sub ((measurableSet_singleton ⊤).preimage
      (measurable_returnVisitTime measurableSet_err1Subset 1)), htop_eq]
  rw [h_compl]
  calc
    1 - markovChainLaw (Measure.dirac (1 : Fin 4)) err1Pstar
        {ω : ℕ → Fin 4 | returnVisitTime err1Subset 1 ω = ⊤} ≤ 1 - 1 / 2 :=
      tsub_le_tsub_left h_mass 1
    _ < 1 := by rw [ENNReal.sub_half ENNReal.one_ne_top]; norm_num

/-- **Counterexample for Note 1** (`elsarticle-template.tex`, lines 253–254 vs. line 272):
on `err1Pstar` with `S = {0, 1}`, `A = {0, 1, 2}`, every row of `G` has `neumannMass G < ⊤`,
yet setting `P(1, ·) = δ₁` on the `π`-null set where `ℙ₁(T₁ < ∞) < 1` gives a Markov kernel
agreeing `π`-a.e. with `returnSubKernel` that fails `G ≤ P` (repaired by
`inducedMarkovKernel`). -/
theorem err1_arbitrary_breaks_domination :
    let G := truncationSubKernel err1Pstar measurableSet_err1Subset measurableSet_err1Trunc
    let π := condProbOnSubset err1PiStar measurableSet_err1Subset err1PiStar_err1Subset_pos
    let P_bad : Kernel ↥err1Subset ↥err1Subset :=
      { toFun x := if x = err1X0 then returnSubKernel err1Pstar measurableSet_err1Subset err1X0
          else Measure.dirac err1X1
        measurable' := measurable_of_countable _ }
    IsMarkovKernel P_bad ∧
    (∀ x, neumannMass G x < ⊤) ∧
    ((π : Measure ↥err1Subset) {err1X1} = 0) ∧
    (returnSubKernel err1Pstar measurableSet_err1Subset err1X1 Set.univ < 1) ∧
    (∀ᵐ x ∂(π : Measure ↥err1Subset),
      P_bad x = returnSubKernel err1Pstar measurableSet_err1Subset x) ∧
    P_bad.Invariant (π : Measure ↥err1Subset) ∧
    ¬ (G ≤ P_bad) ∧
    (G ≤ inducedMarkovKernel err1Pstar measurableSet_err1Subset π) := by
  intro G π P_bad
  have hπ_x1 : (π : Measure ↥err1Subset) {err1X1} = 0 := by
    rw [coe_condProbOnSubset, condMeasureOnSubset_apply measurableSet_err1Subset]
    have h1 : (err1PiStar : Measure (Fin 4)) (Subtype.val '' ({err1X1} : Set ↥err1Subset)) = 0 := by
      simp [err1X1, err1PiStar, err1PiPMF, err1PiVec]
    rw [h1, mul_zero]
  have hRet_x0 : returnSubKernel err1Pstar measurableSet_err1Subset err1X0 Set.univ = 1 := by
    have hae := ae_returnSubKernel_apply_univ_eq_one err1Pstar_invariant
      measurableSet_err1Subset err1PiStar_err1Subset_pos
    by_contra hne
    have h0 : (π : Measure ↥err1Subset) {err1X0} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae)
    have h1 : (π : Measure ↥err1Subset) Set.univ = 0 := by
      have hu : (Set.univ : Set ↥err1Subset) = {err1X0} ∪ {err1X1} := by
        ext x; rcases err1Subset_eq_or x with rfl | rfl <;> simp
      have hne01 : err1X0 ≠ err1X1 := by intro h; cases h
      rw [hu, measure_union (by simp [hne01]) (measurableSet_singleton _), h0, hπ_x1, add_zero]
    rw [measure_univ] at h1; exact one_ne_zero h1
  have hP_bad_markov : IsMarkovKernel P_bad := ⟨fun x ↦ ⟨by
    by_cases hx : x = err1X0 <;> simp [P_bad, hx, hRet_x0]⟩⟩
  have h_ae_eq : ∀ᵐ x ∂(π : Measure ↥err1Subset),
      P_bad x = returnSubKernel err1Pstar measurableSet_err1Subset x := by
    have hnot1 : ∀ᵐ x ∂(π : Measure ↥err1Subset), x ≠ err1X1 := by simpa [ae_iff] using hπ_x1
    filter_upwards [hnot1] with x hx
    rcases err1Subset_eq_or x with rfl | rfl
    · simp [P_bad]
    · exact absurd rfl hx
  have hP21_zero : restrictedSubKernel err1Pstar measurableSet_err1Subset
      (U := err1Trunc \ err1Subset) = 0 := by
    ext z B hB; obtain rfl := err1Diff_eq z; rw [restrictedSubKernel_apply]
    have hsub : Subtype.val '' B ⊆ err1Subset := Subtype.coe_image_subset err1Subset B
    have h2 : err1Pstar 2 err1Subset = 0 := by
      rw [err1Subset_eq_pair]
      have hu : ({0, 1} : Set (Fin 4)) = {0} ∪ {1} := rfl
      rw [hu, measure_union (by simp) (measurableSet_singleton 1)]; simp [err1Pstar, err1Mat]
    exact le_antisymm ((measure_mono hsub).trans h2.le) zero_le
  have hG_eq_P11 : ∀ x B, MeasurableSet B →
      G x B = restrictedSubKernel err1Pstar measurableSet_err1Subset (U := err1Subset) x B := by
    intro x B hB
    rw [truncationSubKernel_apply_eq_tsum err1Pstar err1Subset_subset_err1Trunc
      measurableSet_err1Subset measurableSet_err1Trunc x hB]
    have h0 : ∀ m : ℕ,
        ((restrictedSubKernel err1Pstar measurableSet_err1Subset (U := err1Trunc \ err1Subset)) ∘ₖ
          ((restrictedSubKernel err1Pstar (measurableSet_err1Trunc.diff measurableSet_err1Subset)
            (U := err1Trunc \ err1Subset)) ^ m) ∘ₖ
          (restrictedSubKernel err1Pstar (measurableSet_err1Trunc.diff measurableSet_err1Subset)
            (U := err1Subset))) x B = 0 := fun m ↦ by
      rw [Kernel.comp_apply' _ _ _ hB]; simp [hP21_zero]
    simp [h0]
  have hG_univ : ∀ x : ↥err1Subset, G x Set.univ = 1 / 2 := fun x ↦ by
    rw [hG_eq_P11 x Set.univ .univ, restrictedSubKernel_apply, Set.image_univ,
      Subtype.range_coe]
    have hu : (err1Subset : Set (Fin 4)) = ({0} : Set (Fin 4)) ∪ {1} := by
      rw [err1Subset_eq_pair]; rfl
    rcases err1Subset_eq_or x with rfl | rfl
    · change err1Pstar 0 err1Subset = 1 / 2
      rw [hu, measure_union (by simp) (measurableSet_singleton 1)]; simp [err1Pstar, err1Mat]
    · change err1Pstar 1 err1Subset = 1 / 2
      rw [hu, measure_union (by simp) (measurableSet_singleton 1)]; simp [err1Pstar, err1Mat]
  have hG_fin : ∀ x, neumannMass G x < ⊤ := fun x ↦
    neumannMass_lt_top_of_apply_univ_le (c := 1 / 2) (by norm_num)
      (fun y ↦ (hG_univ y).le) x
  have hG_10 : G err1X1 {err1X0} = 1 / 2 := by
    rw [hG_eq_P11 err1X1 {err1X0} (measurableSet_singleton _), restrictedSubKernel_apply]
    simp [err1X0, err1X1, err1Pstar, err1Mat]
  have h_not_le : ¬ (G ≤ P_bad) := by
    intro hle; have h1 := hle err1X1 {err1X0}
    have hne : err1X1 ≠ err1X0 := by intro h; cases h
    have hP_bad_10 : P_bad err1X1 {err1X0} = 0 := by simp [P_bad, hne]
    rw [hG_10, hP_bad_10] at h1; norm_num at h1
  exact ⟨hP_bad_markov, hG_fin, hπ_x1, err1_return_x1_lt_one, h_ae_eq,
    invariant_condProbOnSubset_of_agrees err1Pstar_invariant measurableSet_err1Subset
      err1PiStar_err1Subset_pos h_ae_eq,
    h_not_le,
    truncationSubKernel_le_inducedMarkovKernel err1Pstar measurableSet_err1Subset
      measurableSet_err1Trunc π⟩

/-- Subset `S = {0}` of `Fin 3` for the 3-cycle counterexamples. -/
def cycle3Subset : Set (Fin 3) := {x : Fin 3 | x.val = 0}

/-- Truncation set `A = {0, 1}` of `Fin 3` for the 3-cycle counterexamples. -/
def cycle3Trunc : Set (Fin 3) := {x : Fin 3 | x.val < 2}

/-- Scoped `Fintype` instance on `↥(cycle3Trunc \ cycle3Subset)` for block-matrix witnesses. -/
noncomputable scoped instance instFintypeCycle3Diff : Fintype ↥(cycle3Trunc \ cycle3Subset) :=
  Fintype.ofFinite _

open scoped Papers.arxiv_2208_03446

/-- 3-cycle transition matrix `0 → 1 → 2 → 0` on `Fin 3`. -/
noncomputable def cycle3Mat : Matrix (Fin 3) (Fin 3) ℝ≥0 :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 2 => 1 | 2, 0 => 1 | _, _ => 0

/-- `cycle3Mat` is row-stochastic. -/
theorem cycle3Mat_mem_rowStochastic : cycle3Mat ∈ Matrix.rowStochastic ℝ≥0 (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun a ↦ ?_⟩
  fin_cases a <;> simp [cycle3Mat, Fin.sum_univ_three]

/-- Markov kernel `P*` of the 3-cycle on `Fin 3`. -/
noncomputable def cycle3Pstar : Kernel (Fin 3) (Fin 3) :=
  Matrix.rowStochastic.toKernel ⟨cycle3Mat, cycle3Mat_mem_rowStochastic⟩

instance instIsMarkovKernelCycle3Pstar : IsMarkovKernel cycle3Pstar := by
  dsimp only [cycle3Pstar]; infer_instance

/-- Uniform vector `(1/3, 1/3, 1/3)` on `Fin 3`. -/
noncomputable def cycle3PiVec : Fin 3 → ℝ≥0
  | _ => 1 / 3

/-- Uniform PMF `(1/3, 1/3, 1/3)` on `Fin 3`. -/
noncomputable def cycle3PiPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun i ↦ (cycle3PiVec i : ℝ≥0∞)) (by
    norm_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cycle3PiVec]
    norm_num)

/-- Uniform stationary distribution `π* = (1/3, 1/3, 1/3)` of `cycle3Pstar`. -/
noncomputable def cycle3PiStar : ProbabilityMeasure (Fin 3) :=
  ⟨cycle3PiPMF.toMeasure, inferInstance⟩

/-- `cycle3PiStar` is invariant for `cycle3Pstar`. -/
theorem cycle3Pstar_invariant : cycle3Pstar.Invariant (cycle3PiStar : Measure (Fin 3)) := by
  change cycle3Pstar.Invariant cycle3PiPMF.toMeasure
  dsimp only [cycle3Pstar]
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext j
  fin_cases j <;>
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, cycle3PiPMF, cycle3PiVec, cycle3Mat,
      PMF.ofFintype_apply, ENNReal.toNNReal_coe, Matrix.of_apply] <;>
    norm_num

/-- Inclusion `cycle3Subset ⊆ cycle3Trunc`. -/
theorem cycle3Subset_subset_cycle3Trunc : cycle3Subset ⊆ cycle3Trunc := by
  intro x hx; have hx' : x.val = 0 := hx; change x.val < 2; omega

/-- Measurability of `cycle3Subset`. -/
theorem measurableSet_cycle3Subset : MeasurableSet cycle3Subset := MeasurableSet.of_discrete

/-- Measurability of `cycle3Trunc`. -/
theorem measurableSet_cycle3Trunc : MeasurableSet cycle3Trunc := MeasurableSet.of_discrete

/-- Membership characterization for `cycle3Subset`. -/
@[simp] theorem mem_cycle3Subset_iff (x : Fin 3) : x ∈ cycle3Subset ↔ x.val = 0 := by
  simp [cycle3Subset]

/-- Membership characterization for `cycle3Trunc`. -/
@[simp] theorem mem_cycle3Trunc_iff (x : Fin 3) : x ∈ cycle3Trunc ↔ x.val < 2 := by
  simp [cycle3Trunc]

/-- Positivity of `cycle3PiStar cycle3Subset`. -/
theorem cycle3PiStar_cycle3Subset_pos : 0 < (cycle3PiStar : Measure (Fin 3)) cycle3Subset := by
  have h0 : (cycle3PiStar : Measure (Fin 3)) {0} = 1 / 3 := by
    simp [cycle3PiStar, cycle3PiPMF, cycle3PiVec]
  have hlt : (0 : ℝ≥0∞) < (cycle3PiStar : Measure (Fin 3)) {0} := by rw [h0]; norm_num
  exact hlt.trans_le
    (measure_mono (Set.singleton_subset_iff.mpr ((mem_cycle3Subset_iff 0).mpr rfl)))

/-- **Counterexample for Note 2** (`elsarticle-template.tex`, line 256):
using `T = inf {n ≥ 0 : X_n ∈ Aᶜ}` on the embedded process `X_n ∈ S ⊆ A` instead of `Y_n ∈ Aᶜ`
gives `T ≡ ⊤` and makes the return probability `1`, whereas on the 3-cycle with `S = {0}`,
`A = {0, 1}`, the true truncation subkernel has `G(0, {0}) = 0` (`firstExitTime` uses `Y`). -/
theorem err2_embedded_exit_time_eq_top :
    let x0 : ↥cycle3Subset := ⟨0, (mem_cycle3Subset_iff 0).mpr rfl⟩
    let T_embedded : (ℕ → Fin 3) → WithTop ℕ :=
      hittingAfter (fun n ω ↦ (embeddedChain cycle3Subset x0 n ω : Fin 3)) cycle3Truncᶜ 0
    (∀ ω : ℕ → Fin 3, T_embedded ω = ⊤) ∧
    (markovChainLaw (Measure.dirac (0 : Fin 3)) cycle3Pstar
      {ω : ℕ → Fin 3 | returnVisitTime cycle3Subset 1 ω < T_embedded ω} = 1) ∧
    (truncationSubKernel cycle3Pstar measurableSet_cycle3Subset measurableSet_cycle3Trunc
      x0 {x0} = 0) := by
  intro x0 T_embedded
  have hT_top : ∀ ω : ℕ → Fin 3, T_embedded ω = ⊤ := fun ω ↦ by
    rw [hittingAfter_eq_top_iff]
    intro j _ hmem
    exact hmem (cycle3Subset_subset_cycle3Trunc (embeddedChain cycle3Subset x0 j ω).2)
  have hP_one : markovChainLaw (Measure.dirac (0 : Fin 3)) cycle3Pstar
      {ω : ℕ → Fin 3 | returnVisitTime cycle3Subset 1 ω < T_embedded ω} = 1 := by
    have hset : {ω : ℕ → Fin 3 | returnVisitTime cycle3Subset 1 ω < T_embedded ω} =
        {ω : ℕ → Fin 3 | returnVisitTime cycle3Subset 1 ω ≠ ⊤} := by
      ext ω; simp [hT_top ω, lt_top_iff_ne_top]
    rw [hset, ← returnSubKernel_apply_univ cycle3Pstar measurableSet_cycle3Subset x0]
    have hae := ae_returnSubKernel_apply_univ_eq_one cycle3Pstar_invariant
      measurableSet_cycle3Subset cycle3PiStar_cycle3Subset_pos
    by_contra hne
    have h0 : (condProbOnSubset cycle3PiStar measurableSet_cycle3Subset
        cycle3PiStar_cycle3Subset_pos : Measure ↥cycle3Subset) {x0} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae)
    have h1 : (condProbOnSubset cycle3PiStar measurableSet_cycle3Subset
        cycle3PiStar_cycle3Subset_pos : Measure ↥cycle3Subset) Set.univ = 0 := by
      have hu : (Set.univ : Set ↥cycle3Subset) = {x0} := by
        ext ⟨k, hk⟩; have hk0 : k = 0 := Fin.ext (by simpa using hk)
        subst hk0; simp [x0]
      rw [hu, h0]
    rw [measure_univ] at h1
    exact one_ne_zero h1
  have hP21_zero : restrictedSubKernel cycle3Pstar measurableSet_cycle3Subset
      (U := cycle3Trunc \ cycle3Subset) = 0 := by
    ext z B hB
    rcases z with ⟨k, hk1, hk2⟩
    have hk1' : k.val < 2 := hk1; have hk2' : ¬ k.val = 0 := hk2
    have hk_one : k = 1 := by fin_cases k <;> omega
    subst hk_one
    rw [restrictedSubKernel_apply]
    have hsub : Subtype.val '' B ⊆ cycle3Subset := Subtype.coe_image_subset cycle3Subset B
    have h0_eq : cycle3Subset = {0} := by ext m; fin_cases m <;> simp
    have hc : cycle3Pstar 1 {0} = 0 := by simp [cycle3Pstar, cycle3Mat]
    exact le_antisymm ((measure_mono (h0_eq ▸ hsub)).trans hc.le) zero_le
  have hG_zero : truncationSubKernel cycle3Pstar measurableSet_cycle3Subset
      measurableSet_cycle3Trunc x0 {x0} = 0 := by
    rw [truncationSubKernel_apply_eq_tsum cycle3Pstar cycle3Subset_subset_cycle3Trunc
      measurableSet_cycle3Subset measurableSet_cycle3Trunc x0 (measurableSet_singleton x0)]
    have hP11 : restrictedSubKernel cycle3Pstar measurableSet_cycle3Subset
        (U := cycle3Subset) x0 {x0} = 0 := by
      rw [restrictedSubKernel_apply]; simp [x0, cycle3Pstar, cycle3Mat]
    have h0 : ∀ m : ℕ,
        ((restrictedSubKernel cycle3Pstar measurableSet_cycle3Subset
          (U := cycle3Trunc \ cycle3Subset)) ∘ₖ
          ((restrictedSubKernel cycle3Pstar
            (measurableSet_cycle3Trunc.diff measurableSet_cycle3Subset)
            (U := cycle3Trunc \ cycle3Subset)) ^ m) ∘ₖ
          (restrictedSubKernel cycle3Pstar
            (measurableSet_cycle3Trunc.diff measurableSet_cycle3Subset)
            (U := cycle3Subset))) x0 {x0} = 0 := fun m ↦ by
      rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton x0)]; simp [hP21_zero]
    simp [hP11, h0]
  exact ⟨hT_top, hP_one, hG_zero⟩

/-- **Counterexample for Note 3 (reducible case)** (`elsarticle-template.tex`, lines 270–272
and Remark 3): without extra invertibility assumptions, the identity chain on `Fin 3` with
`S = {0}`, `A = {0, 1}` leaves `π* = δ₀` stationary (`π*(S) = 1 > 0`), yet `1 - P₂₂ = 0` is not
invertible and `neumannMass G = ⊤`. -/
theorem err3_reducible_not_isUnit_one_sub :
    let _ : DecidableEq ↥(cycle3Trunc \ cycle3Subset) := Classical.decEq _
    let Pstar : Kernel (Fin 3) (Fin 3) := Kernel.id
    let πstar : ProbabilityMeasure (Fin 3) := ⟨Measure.dirac 0, inferInstance⟩
    let P22 := restrictedSubKernel Pstar
      (measurableSet_cycle3Trunc.diff measurableSet_cycle3Subset)
      (U := cycle3Trunc \ cycle3Subset)
    let G := truncationSubKernel Pstar measurableSet_cycle3Subset measurableSet_cycle3Trunc
    let x0 : ↥cycle3Subset := ⟨0, (mem_cycle3Subset_iff 0).mpr rfl⟩
    Pstar.Invariant (πstar : Measure (Fin 3)) ∧
    (0 < (πstar : Measure (Fin 3)) cycle3Subset) ∧
    ¬ IsUnit (1 - realMatrix P22) ∧
    neumannMass G x0 = ⊤ := by
  classical
  intro instD Pstar πstar P22 G x0
  have hinv : Pstar.Invariant (πstar : Measure (Fin 3)) := by
    change Kernel.id ∘ₘ Measure.dirac (0 : Fin 3) = Measure.dirac 0
    exact Measure.id_comp
  have hpos : 0 < (πstar : Measure (Fin 3)) cycle3Subset := by
    change (0 : ℝ≥0∞) < Measure.dirac (0 : Fin 3) cycle3Subset
    rw [Measure.dirac_apply' _ measurableSet_cycle3Subset,
      Set.indicator_of_mem ((mem_cycle3Subset_iff 0).mpr rfl)]
    norm_num
  let d0 : ↥(cycle3Trunc \ cycle3Subset) :=
    ⟨1, show (1 : Fin 3).val < 2 by decide, show ¬ (1 : Fin 3).val = 0 by decide⟩
  have huniq : ∀ z : ↥(cycle3Trunc \ cycle3Subset), z = d0 := by
    rintro ⟨k, hk1, hk2⟩
    have hk1' : k.val < 2 := hk1; have hk2' : ¬ k.val = 0 := hk2
    have hk_one : k = 1 := by fin_cases k <;> omega
    subst hk_one; rfl
  have hP22_eq : (1 : Matrix ↥(cycle3Trunc \ cycle3Subset)
      ↥(cycle3Trunc \ cycle3Subset) ℝ) - realMatrix P22 = 0 := by
    ext a b
    obtain rfl := huniq a; obtain rfl := huniq b
    have h1 := realMatrix_restrictedSubKernel_of_eq Pstar
      (measurableSet_cycle3Trunc.diff measurableSet_cycle3Subset) d0 d0 1
      (by simp [Pstar, Kernel.id_apply])
    change (1 : Matrix _ _ ℝ) d0 d0 - realMatrix P22 d0 d0 = 0
    rw [Matrix.one_apply_eq, h1]
    norm_num
  have hnot : ¬ IsUnit (1 - realMatrix P22) := by
    rw [hP22_eq]
    intro ⟨u, hu⟩
    have h01 : (0 : Matrix ↥(cycle3Trunc \ cycle3Subset)
        ↥(cycle3Trunc \ cycle3Subset) ℝ) = 1 := by
      have hmul : (0 : Matrix ↥(cycle3Trunc \ cycle3Subset)
          ↥(cycle3Trunc \ cycle3Subset) ℝ) * (u⁻¹ : _) = (u : _) * (u⁻¹ : _) := by
        rw [hu]
      simpa using hmul
    have h_entry := congrArg (fun M : Matrix _ _ ℝ ↦ M d0 d0) h01
    simp at h_entry
  have hG_one : G x0 Set.univ = 1 := by
    refine le_antisymm ((isSubMarkov_truncationSubKernel Pstar _ _ x0)) ?_
    rw [truncationSubKernel_apply_eq_tsum Pstar cycle3Subset_subset_cycle3Trunc
      measurableSet_cycle3Subset measurableSet_cycle3Trunc x0 .univ]
    have hP11 : restrictedSubKernel Pstar measurableSet_cycle3Subset
        (U := cycle3Subset) x0 Set.univ = 1 := by
      rw [restrictedSubKernel_apply, Set.image_univ, Subtype.range_coe]
      change Kernel.id (x0 : Fin 3) cycle3Subset = 1
      rw [Kernel.id_apply, Measure.dirac_apply' _ measurableSet_cycle3Subset,
        Set.indicator_of_mem x0.2]
      exact Pi.one_apply _
    rw [hP11]; exact le_self_add
  have hG_pow : ∀ n : ℕ, (G ^ n) x0 Set.univ = 1 := by
    intro n; induction n with
    | zero => simp [one_def]
    | succ n ih =>
      rw [pow_succ_apply_eq_lintegral _ n x0 .univ]
      have h_all : ∀ y : ↥cycle3Subset, G y Set.univ = 1 := fun ⟨k, hk⟩ ↦ by
        have hk0 : k = 0 := Fin.ext (by simpa using hk)
        subst hk0; exact hG_one
      simp_rw [h_all, lintegral_one, ih]
  have hmass : neumannMass G x0 = ⊤ := by
    rw [neumannMass_eq_tsum]; simp_rw [hG_pow]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  exact ⟨hinv, hpos, hnot, hmass⟩

private lemma cycle3Pstar_sq_singleton (i j : Fin 3) :
    (cycle3Pstar ^ 2) i {j} = ∑ y : Fin 3, cycle3Pstar y {j} * cycle3Pstar i {y} := by
  rw [pow_succ_apply_eq_lintegral _ 1 i (measurableSet_singleton j), pow_one,
    lintegral_fintype, Fin.sum_univ_three]

/-- **Counterexample for Note 3 (irreducible case)** (`elsarticle-template.tex`, lines 272–315):
even for the irreducible 3-cycle, taking `S = A = Set.univ` yields `G = P*` with `neumannMass G = ⊤`
everywhere, so no scalar multiple `c • neumannPotential G x` (`c ∈ ℝ≥0∞`) normalizes the potential
measure to total mass `1`. -/
theorem err3_irreducible_neumannMass_eq_top :
    let G := truncationSubKernel cycle3Pstar MeasurableSet.univ MeasurableSet.univ
    cycle3Pstar.Invariant (cycle3PiStar : Measure (Fin 3)) ∧
    (0 < (cycle3PiStar : Measure (Fin 3)) Set.univ) ∧
    (∀ i j : Fin 3, ∃ n : ℕ, 0 < (cycle3Pstar ^ n) i {j}) ∧
    (∀ x, neumannMass G x = ⊤) ∧
    (∀ x (c : ℝ≥0∞), (c • neumannPotential G x) Set.univ ≠ 1) := by
  intro G
  have hirr : ∀ i j : Fin 3, ∃ n : ℕ, 0 < (cycle3Pstar ^ n) i {j} := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp [one_def, id_apply]⟩
    · exact ⟨1, by simp [pow_one, cycle3Pstar, cycle3Mat]⟩
    · exact ⟨2, by rw [cycle3Pstar_sq_singleton]; simp [Fin.sum_univ_three, cycle3Pstar, cycle3Mat]⟩
    · exact ⟨2, by rw [cycle3Pstar_sq_singleton]; simp [Fin.sum_univ_three, cycle3Pstar, cycle3Mat]⟩
    · exact ⟨0, by simp [one_def, id_apply]⟩
    · exact ⟨1, by simp [pow_one, cycle3Pstar, cycle3Mat]⟩
    · exact ⟨1, by simp [pow_one, cycle3Pstar, cycle3Mat]⟩
    · exact ⟨2, by rw [cycle3Pstar_sq_singleton]; simp [Fin.sum_univ_three, cycle3Pstar, cycle3Mat]⟩
    · exact ⟨0, by simp [one_def, id_apply]⟩
  have hG_univ : ∀ x : ↥(Set.univ : Set (Fin 3)), G x Set.univ = 1 := fun x ↦ by
    refine le_antisymm ((isSubMarkov_truncationSubKernel cycle3Pstar .univ .univ x)) ?_
    rw [truncationSubKernel_apply_eq_tsum cycle3Pstar (Set.Subset.refl _) .univ .univ x .univ]
    have hP11 : restrictedSubKernel cycle3Pstar MeasurableSet.univ
        (U := Set.univ) x Set.univ = 1 := by
      rw [restrictedSubKernel_apply, Set.image_univ, Subtype.range_coe]; exact measure_univ
    rw [hP11]; exact le_self_add
  have hG_pow : ∀ n : ℕ, ∀ x : ↥(Set.univ : Set (Fin 3)), (G ^ n) x Set.univ = 1 := by
    intro n; induction n with
    | zero => intro x; simp [one_def]
    | succ n ih =>
      intro x
      rw [pow_succ_apply_eq_lintegral _ n x .univ]; simp_rw [hG_univ, lintegral_one, ih]
  have hmass : ∀ x, neumannMass G x = ⊤ := fun x ↦ by
    rw [neumannMass_eq_tsum]; simp_rw [hG_pow _ x]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hno_norm : ∀ x (c : ℝ≥0∞), (c • neumannPotential G x) Set.univ ≠ 1 := by
    intro x c hEq
    rw [smul_apply, smul_eq_mul, ← neumannMass_def, hmass x] at hEq
    rcases eq_or_ne c 0 with rfl | hc
    · simp at hEq
    · rw [ENNReal.mul_top hc] at hEq
      exact ENNReal.top_ne_one hEq
  exact ⟨cycle3Pstar_invariant, by simp, hirr, hmass, hno_norm⟩

/-- Joint non-vacuity of the Section 3 standing hypotheses: the 4-state Markov chain `err1Pstar`
with `S = {0, 1}` and `A = {0, 1, 2}` simultaneously satisfies `IsMarkovKernel`,
`MeasurableSet S`, `MeasurableSet A`, `S ⊆ A`, `P*.Invariant π*`, `0 < π*(S)`, and finite
Neumann mass `neumannMass G x < ⊤` for all `x : ↥S`. -/
theorem errata_standing_hypotheses_nonvacuous :
    ∃ (Pstar : Kernel (Fin 4) (Fin 4)) (_ : IsMarkovKernel Pstar)
      (πstar : ProbabilityMeasure (Fin 4)) (S A : Set (Fin 4))
      (hS : MeasurableSet S) (hA : MeasurableSet A),
      S ⊆ A ∧
      Pstar.Invariant (πstar : Measure (Fin 4)) ∧
      0 < (πstar : Measure (Fin 4)) S ∧
      ∀ x : ↥S, neumannMass (truncationSubKernel Pstar hS hA) x < ⊤ :=
  ⟨err1Pstar, instIsMarkovKernelErr1Pstar, err1PiStar, err1Subset, err1Trunc,
    measurableSet_err1Subset, measurableSet_err1Trunc, err1Subset_subset_err1Trunc,
    err1Pstar_invariant, err1PiStar_err1Subset_pos, err1_arbitrary_breaks_domination.2.1⟩

end ErrataCounterexamples

end Papers.arxiv_2208_03446
