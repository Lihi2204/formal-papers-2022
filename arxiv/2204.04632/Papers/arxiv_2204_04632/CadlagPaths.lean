module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2204_04632.Foundations

/-!
# Càdlàg Selections, Left Limits, and Basic Necessity Consequences

This module defines càdlàg selections $\mathsf{D}(\Gamma)$, the left-limit convention $y(0-) = 0$,
càdlàg representations $\Gamma(t) = \overline{\{y(t) \mid y \in \mathsf{D}(\Gamma)\}}$ and
countable càdlàg representations, proves stability of càdlàg paths under indicator steps,
scalar-weighted linear combinations, and uniform limits, and establishes the basic necessity
consequences (closedness, full domain, and $\tau_r$-inner-semicontinuity).

## Main declarations

- `Papers.arxiv_2204_04632.IsCadlagSelection`, `Papers.arxiv_2204_04632.cadlagSelections`,
  `Papers.arxiv_2204_04632.cadlagLeftLim`: càdlàg selections of a correspondence and left-limit
  path $y(t-)$ with $y(0-) = 0$.
- `Papers.arxiv_2204_04632.isCadlag_iff_tendsto`, `Papers.arxiv_2204_04632.isCadlag_ite_Ico`,
  `Papers.arxiv_2204_04632.isCadlag_of_tendstoUniformly`,
  `Papers.arxiv_2204_04632.isCadlag_add`, `Papers.arxiv_2204_04632.isCadlag_smul`,
  `Papers.arxiv_2204_04632.isCadlag_finset_sum`: structural stability properties of càdlàg
  paths.
- `Papers.arxiv_2204_04632.HasCadlagRepresentation`,
  `Papers.arxiv_2204_04632.HasCountableCadlagRepresentation`,
  `Papers.arxiv_2204_04632.isClosed_of_hasCadlagRepresentation`,
  `Papers.arxiv_2204_04632.hasFullDomain_of_hasCadlagRepresentation`,
  `Papers.arxiv_2204_04632.isTauRIsc_of_hasCadlagRepresentation`: càdlàg representation
  predicates and immediate necessity properties.

## Source correspondence

- Source file: `MichaelSelections_11feb2022.tex`
  (`arXiv:2204.04632v1`)
- Section 2:
  - Càdlàg selections, left-limit convention $y(0-) = 0$, and càdlàg representation:
    `IsCadlagSelection`,
    `Papers.arxiv_2204_04632.cadlagSelections`, `Papers.arxiv_2204_04632.cadlagLeftLim`,
    `Papers.arxiv_2204_04632.HasCadlagRepresentation`,
    `Papers.arxiv_2204_04632.HasCountableCadlagRepresentation`.
- Section 3:
  - Basic necessity consequences of càdlàg representation:
    `Papers.arxiv_2204_04632.isClosed_of_hasCadlagRepresentation`,
    `Papers.arxiv_2204_04632.hasFullDomain_of_hasCadlagRepresentation`,
    `Papers.arxiv_2204_04632.isTauRIsc_of_hasCadlagRepresentation`.

## Formalization Notes

- In Section 3, an empty-valued correspondence satisfies
  $\Gamma_t = \overline{\emptyset}$ vacuously with no càdlàg selections, so
  `Papers.arxiv_2204_04632.hasFullDomain_of_hasCadlagRepresentation` assumes a nonempty effective
  domain (matching the standing hypothesis of Theorem 2).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2204_04632

/-! ### Càdlàg paths, selections, left limits, and stability -/

section CadlagPaths

/-- A path $y : [0, T] \to E$ is a càdlàg selection of $\Gamma : [0, T] \to \mathcal{P}(E)$ if $y$
is càdlàg (`IsCadlag y`) and $y(t) \in \Gamma(t)$ for all $t \in [0, T]$. -/
def IsCadlagSelection {T : ℝ} {E : Type*} [TopologicalSpace E]
    (Γ : Set.Icc (0 : ℝ) T → Set E) (y : Set.Icc (0 : ℝ) T → E) : Prop :=
  IsCadlag y ∧ ∀ t, y t ∈ Γ t

lemma isCadlagSelection_def {T : ℝ} {E : Type*} [TopologicalSpace E]
    (Γ : Set.Icc (0 : ℝ) T → Set E) (y : Set.Icc (0 : ℝ) T → E) :
    IsCadlagSelection Γ y = (IsCadlag y ∧ ∀ t, y t ∈ Γ t) := rfl

@[simp, grind =]
lemma isCadlagSelection_iff {T : ℝ} {E : Type*} [TopologicalSpace E]
    {Γ : Set.Icc (0 : ℝ) T → Set E} {y : Set.Icc (0 : ℝ) T → E} :
    IsCadlagSelection Γ y ↔ IsCadlag y ∧ ∀ t, y t ∈ Γ t := Iff.rfl

/-- The set $\mathsf{D}(\Gamma)$ of all càdlàg selections of
$\Gamma : [0, T] \to \mathcal{P}(E)$. -/
def cadlagSelections {T : ℝ} {E : Type*} [TopologicalSpace E]
    (Γ : Set.Icc (0 : ℝ) T → Set E) : Set (Set.Icc (0 : ℝ) T → E) :=
  {y | IsCadlagSelection Γ y}

lemma cadlagSelections_def {T : ℝ} {E : Type*} [TopologicalSpace E]
    (Γ : Set.Icc (0 : ℝ) T → Set E) :
    cadlagSelections Γ = {y | IsCadlagSelection Γ y} := rfl

@[simp, grind =]
lemma mem_cadlagSelections_iff {T : ℝ} {E : Type*} [TopologicalSpace E]
    {Γ : Set.Icc (0 : ℝ) T → Set E} {y : Set.Icc (0 : ℝ) T → E} :
    y ∈ cadlagSelections Γ ↔ IsCadlag y ∧ ∀ t, y t ∈ Γ t := Iff.rfl

/-- Left limit $y(t-)$ of a path $y : [0, T] \to E$, set to $0$ at $t = 0$ and equal to
`Function.leftLim y t` for $t > 0$. -/
noncomputable def cadlagLeftLim {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (y : Set.Icc (0 : ℝ) T → E) (t : Set.Icc (0 : ℝ) T) : E :=
  if t.1 = 0 then 0 else Function.leftLim y t

lemma cadlagLeftLim_def {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (y : Set.Icc (0 : ℝ) T → E) (t : Set.Icc (0 : ℝ) T) :
    cadlagLeftLim y t = if t.1 = 0 then 0 else Function.leftLim y t := rfl

@[simp]
lemma cadlagLeftLim_zero {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (y : Set.Icc (0 : ℝ) T → E) {t : Set.Icc (0 : ℝ) T} (ht : t.1 = 0) :
    cadlagLeftLim y t = 0 := by
  rw [cadlagLeftLim_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

lemma cadlagLeftLim_of_pos {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    (y : Set.Icc (0 : ℝ) T → E) {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) :
    cadlagLeftLim y t = Function.leftLim y t := by
  rw [cadlagLeftLim_def, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt ht)]

/-- Every $t \in (0, T]$ is the limit of a strictly increasing sequence in $[0, T]$. -/
lemma exists_strictMono_tendsto_of_pos {T : ℝ} {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) :
    ∃ s : ℕ → Set.Icc (0 : ℝ) T, StrictMono s ∧ Tendsto s atTop (𝓝 t) := by
  let s : ℕ → Set.Icc (0 : ℝ) T := fun n ↦
    ⟨t.1 - t.1 / ((n : ℝ) + 2), by
      have hdiv : t.1 / ((n : ℝ) + 2) ≤ t.1 / 2 :=
        div_le_div_of_nonneg_left ht.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      constructor <;> linarith [t.2.2, div_pos ht (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]⟩
  refine ⟨s, ?_, ?_⟩
  · intro m n hmn
    change s m < s n
    rw [← Subtype.coe_lt_coe]
    dsimp [s]
    have hlt : t.1 / ((n : ℝ) + 2) < t.1 / ((m : ℝ) + 2) :=
      div_lt_div_of_pos_left ht (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 2)
    linarith
  · rw [tendsto_subtype_rng]
    dsimp [s]
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (t.1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hpos : 0 < t.1 / ((n : ℝ) + 2) := div_pos ht (by positivity)
    have h_eq : |(t.1 - t.1 / ((n : ℝ) + 2)) - t.1| = t.1 / ((n : ℝ) + 2) := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hpos]
    rw [h_eq, div_lt_iff₀ (by positivity)]
    have hN' : t.1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hn' : (N : ℝ) < (n : ℝ) + 2 := by
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    nlinarith

lemma strictMono_lt_of_tendsto {T : ℝ} {t : Set.Icc (0 : ℝ) T}
    {s : ℕ → Set.Icc (0 : ℝ) T} (hs_mono : StrictMono s) (hs_lim : Tendsto s atTop (𝓝 t))
    (n : ℕ) : s n < t := by
  have h_val : Tendsto (fun k ↦ (s (k + (n + 1))).1) atTop (𝓝 t.1) :=
    (continuous_subtype_val.tendsto t).comp (hs_lim.comp (tendsto_add_atTop_nat (n + 1)))
  have h_le : (s (n + 1)).1 ≤ t.1 :=
    ge_of_tendsto h_val (Eventually.of_forall fun k ↦
      Subtype.coe_le_coe.mpr (hs_mono.monotone (Nat.le_add_left (n + 1) k)))
  exact lt_of_lt_of_le (hs_mono (Nat.lt_succ_self n)) (Subtype.mk_le_mk.mpr h_le)

lemma nhdsLT_neBot_of_pos {T : ℝ} {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) :
    (𝓝[<] t).NeBot := by
  rcases exists_strictMono_tendsto_of_pos ht with ⟨s, hs_mono, hs_lim⟩
  have h_within : Tendsto s atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
      (Eventually.of_forall (strictMono_lt_of_tendsto hs_mono hs_lim))
  exact h_within.neBot

/-- Characterization of càdlàg paths on $[0, T]$ by right-continuity at $t < T$ and existence of
strict left limits at $t > 0$. -/
theorem isCadlag_iff_tendsto {T : ℝ} {E : Type*} [TopologicalSpace E]
    {y : Set.Icc (0 : ℝ) T → E} :
    IsCadlag y ↔
      (∀ t : Set.Icc (0 : ℝ) T, t.1 < T → ContinuousWithinAt y (Set.Ioi t) t) ∧
        (∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 → ∃ l : E, Tendsto y (𝓝[<] t) (𝓝 l)) := by
  refine ⟨fun hy ↦ ⟨fun t _ ↦ hy.isRightContinuous t, fun t _ ↦ hy.tendsto_nhdsLT t⟩, ?_⟩
  rintro ⟨hright, hleft⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases hlt : t.1 < T
    · exact hright t hlt
    · have hemp : Set.Ioi t = ∅ := by
        ext s
        simp only [Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, ← Subtype.coe_lt_coe]
        have hsT : s.1 ≤ T := s.2.2
        linarith
      simp [ContinuousWithinAt, hemp]
  · by_cases hpos : 0 < t.1
    · exact hleft t hpos
    · have hemp : Set.Iio t = ∅ := by
        ext s
        simp only [Set.mem_Iio, Set.mem_empty_iff_false, iff_false, ← Subtype.coe_lt_coe]
        have hs0 : 0 ≤ s.1 := s.2.1
        linarith
      refine ⟨y t, ?_⟩
      simp [nhdsWithin, hemp]

lemma tendsto_cadlagLeftLim {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    {y : Set.Icc (0 : ℝ) T → E} (hy : IsCadlag y) {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) :
    Tendsto y (𝓝[<] t) (𝓝 (cadlagLeftLim y t)) := by
  rw [cadlagLeftLim_of_pos y ht]
  exact hy.tendsto_nhdsLT_leftLim t

lemma tendsto_seq_cadlagLeftLim {T : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    {y : Set.Icc (0 : ℝ) T → E} (hy : IsCadlag y) {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1)
    {s : ℕ → Set.Icc (0 : ℝ) T} (hs_mono : StrictMono s) (hs_lim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n ↦ y (s n)) atTop (𝓝 (cadlagLeftLim y t)) := by
  have h_within : Tendsto s atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
      (Eventually.of_forall (strictMono_lt_of_tendsto hs_mono hs_lim))
  exact (tendsto_cadlagLeftLim hy ht).comp h_within

/-- Pointwise sum of two càdlàg paths is càdlàg. -/
lemma isCadlag_add {X E : Type*} [LinearOrder X] [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {f g : X → E} (hf : IsCadlag f) (hg : IsCadlag g) :
    IsCadlag (fun x ↦ f x + g x) where
  isRightContinuous x := (hf.isRightContinuous x).add (hg.isRightContinuous x)
  tendsto_nhdsLT x := by
    rcases hf.tendsto_nhdsLT x with ⟨l₁, hl₁⟩
    rcases hg.tendsto_nhdsLT x with ⟨l₂, hl₂⟩
    exact ⟨l₁ + l₂, hl₁.add hl₂⟩

/-- Constant paths are càdlàg. -/
lemma isCadlag_const {X E : Type*} [LinearOrder X] [TopologicalSpace X]
    [TopologicalSpace E] (c : E) :
    IsCadlag (fun _ : X ↦ c) where
  isRightContinuous _ := continuousWithinAt_const
  tendsto_nhdsLT _ := ⟨c, tendsto_const_nhds⟩

/-- Pointwise scalar product of a continuous scalar weight and a càdlàg path is càdlàg. -/
lemma isCadlag_continuous_smul {X 𝕜 E : Type*} [LinearOrder X] [TopologicalSpace X]
    [TopologicalSpace 𝕜] [TopologicalSpace E] [SMul 𝕜 E] [ContinuousSMul 𝕜 E]
    {ρ : X → 𝕜} (hρ : Continuous ρ) {y : X → E} (hy : IsCadlag y) :
    IsCadlag (fun x ↦ ρ x • y x) where
  isRightContinuous x := (hρ.continuousWithinAt).smul (hy.isRightContinuous x)
  tendsto_nhdsLT x := by
    rcases hy.tendsto_nhdsLT x with ⟨l, hl⟩
    exact ⟨ρ x • l, Tendsto.smul hρ.continuousWithinAt hl⟩

/-- Finite sum of càdlàg paths is càdlàg. -/
lemma isCadlag_finset_sum {ι X E : Type*} [LinearOrder X] [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, IsCadlag (f i)) :
    IsCadlag (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isCadlag_const 0
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact isCadlag_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every step function supported on a half-open interval $[a, b) \cap [0, T]$ is càdlàg. -/
lemma isCadlag_ite_Ico {T : ℝ} {E : Type*} [TopologicalSpace E] (a b : ℝ) (v₁ v₂ : E) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then v₁ else v₂) := by
  classical
  rw [isCadlag_iff_tendsto]
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · by_cases hta : t.1 < a
    · have heq : (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then v₁ else v₂) =ᶠ[𝓝[>] t]
          fun _ ↦ v₂ := by
        rw [EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨a - t.1, sub_pos.mpr hta, fun s hs _ ↦ ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq] at hs
        have hlt : s.1 < a := by linarith [abs_lt.mp hs]
        exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt_of_ge h.1)
      have hft : (if a ≤ t.1 ∧ t.1 < b then v₁ else v₂) = v₂ :=
        ite_eq_right_iff.mpr fun h ↦ absurd hta (not_lt_of_ge h.1)
      rw [ContinuousWithinAt, hft]
      exact tendsto_const_nhds.congr' heq.symm
    · push Not at hta
      by_cases htb : t.1 < b
      · have heq : (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then v₁ else v₂) =ᶠ[𝓝[>] t]
            fun _ ↦ v₁ := by
          rw [EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨b - t.1, sub_pos.mpr htb, fun s hs hgt ↦ ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq] at hs
          have hgt' : t.1 < s.1 := Subtype.coe_lt_coe.mp hgt
          have hlt : s.1 < b := by linarith [abs_lt.mp hs]
          exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hta.trans hgt'.le, hlt⟩ h
        have hft : (if a ≤ t.1 ∧ t.1 < b then v₁ else v₂) = v₁ :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hta, htb⟩ h
        rw [ContinuousWithinAt, hft]
        exact tendsto_const_nhds.congr' heq.symm
      · push Not at htb
        have heq : (fun s : Set.Icc (0 : ℝ) T ↦ if a ≤ s.1 ∧ s.1 < b then v₁ else v₂) =ᶠ[𝓝[>] t]
            fun _ ↦ v₂ := by
          rw [EventuallyEq, eventually_nhdsWithin_iff]
          refine Eventually.of_forall fun s hgt ↦ ?_
          have hgt' : t.1 < s.1 := Subtype.coe_lt_coe.mp hgt
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt_of_ge (htb.trans hgt'.le))
        have hft : (if a ≤ t.1 ∧ t.1 < b then v₁ else v₂) = v₂ :=
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt_of_ge htb)
        rw [ContinuousWithinAt, hft]
        exact tendsto_const_nhds.congr' heq.symm
  · by_cases hab : a < b
    · by_cases hta : t.1 ≤ a
      · refine ⟨v₂, tendsto_const_nhds.congr' ?_⟩
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        refine Eventually.of_forall fun s hlt ↦ ?_
        have hlt' : s.1 < t.1 := Subtype.coe_lt_coe.mp hlt
        exact (ite_eq_right_iff.mpr fun h ↦
          absurd (lt_of_lt_of_le hlt' hta) (not_lt_of_ge h.1)).symm
      · push Not at hta
        by_cases htb : t.1 ≤ b
        · refine ⟨v₁, tendsto_const_nhds.congr' ?_⟩
          rw [EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨t.1 - a, sub_pos.mpr hta, fun s hs hlt ↦ ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq] at hs
          have hlt' : s.1 < t.1 := Subtype.coe_lt_coe.mp hlt
          have hge : a ≤ s.1 := by linarith [abs_lt.mp hs]
          exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hge, lt_of_lt_of_le hlt' htb⟩ h).symm
        · push Not at htb
          refine ⟨v₂, tendsto_const_nhds.congr' ?_⟩
          rw [EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨t.1 - b, sub_pos.mpr htb, fun s hs _ ↦ ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq] at hs
          have hgt : b < s.1 := by linarith [abs_lt.mp hs]
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt_of_ge hgt.le)).symm
    · refine ⟨v₂, tendsto_const_nhds.congr' ?_⟩
      exact Eventually.of_forall fun s ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_le_of_lt h.1 h.2) hab).symm

/-- A uniform limit of càdlàg functions into a complete pseudometric space is càdlàg. -/
theorem isCadlag_of_tendstoUniformly {X E : Type*} [LinearOrder X] [TopologicalSpace X]
    [PseudoMetricSpace E] [CompleteSpace E] {F : ℕ → X → E} {f : X → E}
    (hF : ∀ n, IsCadlag (F n)) (hunif : TendstoUniformly F f atTop) :
    IsCadlag f where
  isRightContinuous x := by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    rcases eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif (ε / 3) (by positivity)) with
      ⟨N, hN⟩
    have hFN : ∀ᶠ y in 𝓝[>] x, dist (F N y) (F N x) < ε / 3 :=
      Metric.tendsto_nhds.mp ((hF N).isRightContinuous x) (ε / 3) (by positivity)
    filter_upwards [hFN] with y hy
    have h1 : dist (f y) (F N y) < ε / 3 := hN N le_rfl y
    have h2 : dist (F N x) (f x) < ε / 3 := by simpa [dist_comm] using hN N le_rfl x
    have htri : dist (f y) (f x) ≤ dist (f y) (F N y) + dist (F N y) (F N x) + dist (F N x) (f x) :=
      calc dist (f y) (f x) ≤ dist (f y) (F N x) + dist (F N x) (f x) := dist_triangle _ _ _
      _ ≤ dist (f y) (F N y) + dist (F N y) (F N x) + dist (F N x) (f x) := by
        gcongr; exact dist_triangle _ _ _
    linarith
  tendsto_nhdsLT x := by
    rcases eq_or_neBot (𝓝[<] x) with hbot | hne
    · exact ⟨f x, by rw [hbot]; exact tendsto_bot⟩
    · choose l hl using fun n ↦ (hF n).tendsto_nhdsLT x
      have hcauchy : CauchySeq l := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        rcases eventually_atTop.mp
          (Metric.tendstoUniformly_iff.mp hunif (ε / 4) (by positivity)) with ⟨N, hN⟩
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hm' : ∀ᶠ y in 𝓝[<] x, dist (F m y) (l m) < ε / 4 :=
          Metric.tendsto_nhds.mp (hl m) (ε / 4) (by positivity)
        have hn' : ∀ᶠ y in 𝓝[<] x, dist (F n y) (l n) < ε / 4 :=
          Metric.tendsto_nhds.mp (hl n) (ε / 4) (by positivity)
        rcases (hm'.and hn').exists with ⟨y, hym, hyn⟩
        have hmy : dist (f y) (F m y) < ε / 4 := hN m hm y
        have hny : dist (f y) (F n y) < ε / 4 := hN n hn y
        have hmn : dist (F m y) (F n y) ≤ dist (F m y) (f y) + dist (f y) (F n y) :=
          dist_triangle _ _ _
        rw [dist_comm (F m y) (f y)] at hmn
        have htri : dist (l m) (l n) ≤
            dist (l m) (F m y) + dist (F m y) (F n y) + dist (F n y) (l n) :=
          calc dist (l m) (l n) ≤ dist (l m) (F n y) + dist (F n y) (l n) := dist_triangle _ _ _
          _ ≤ dist (l m) (F m y) + dist (F m y) (F n y) + dist (F n y) (l n) := by
            gcongr; exact dist_triangle _ _ _
        rw [dist_comm (l m) (F m y)] at htri
        linarith
      rcases cauchySeq_tendsto_of_complete hcauchy with ⟨L, hL⟩
      refine ⟨L, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      rcases eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp hunif (ε / 3) (by positivity)) with ⟨N₁, hN₁⟩
      rcases eventually_atTop.mp (Metric.tendsto_nhds.mp hL (ε / 3) (by positivity)) with ⟨N₂, hN₂⟩
      let N := max N₁ N₂
      have hFN : ∀ᶠ y in 𝓝[<] x, dist (F N y) (l N) < ε / 3 :=
        Metric.tendsto_nhds.mp (hl N) (ε / 3) (by positivity)
      filter_upwards [hFN] with y hy
      have h1 : dist (f y) (F N y) < ε / 3 := hN₁ N (le_max_left _ _) y
      have h2 : dist (l N) L < ε / 3 := hN₂ N (le_max_right _ _)
      have htri : dist (f y) L ≤ dist (f y) (F N y) + dist (F N y) (l N) + dist (l N) L :=
        calc dist (f y) L ≤ dist (f y) (l N) + dist (l N) L := dist_triangle _ _ _
        _ ≤ dist (f y) (F N y) + dist (F N y) (l N) + dist (l N) L := by
          gcongr; exact dist_triangle _ _ _
      linarith

end CadlagPaths

/-! ### Càdlàg representations and basic necessity consequences -/

section CadlagRepresentations

/-- A set-valued mapping $\Gamma : [0, T] \to \mathcal{P}(E)$ admits a càdlàg representation if
$\Gamma(t) = \overline{\{y(t) \mid y \in \mathsf{D}(\Gamma)\}}$ for all $t \in [0, T]$. -/
def HasCadlagRepresentation {T : ℝ} {E : Type*} [TopologicalSpace E]
    (Γ : Set.Icc (0 : ℝ) T → Set E) : Prop :=
  ∀ t, Γ t = closure {v | ∃ y ∈ cadlagSelections Γ, y t = v}

lemma hasCadlagRepresentation_def {T : ℝ} {E : Type*} [TopologicalSpace E]
    (Γ : Set.Icc (0 : ℝ) T → Set E) :
    HasCadlagRepresentation Γ =
      (∀ t, Γ t = closure {v | ∃ y ∈ cadlagSelections Γ, y t = v}) := rfl

@[simp, grind =]
lemma hasCadlagRepresentation_iff {T : ℝ} {E : Type*} [TopologicalSpace E]
    {Γ : Set.Icc (0 : ℝ) T → Set E} :
    HasCadlagRepresentation Γ ↔
      ∀ t, Γ t = closure {v | ∃ y ∈ cadlagSelections Γ, y t = v} := Iff.rfl

/-- A set-valued mapping $\Gamma : [0, T] \to \mathcal{P}(E)$ admits a countable càdlàg
representation if there exists a sequence $(y_n)_{n \in \mathbb{N}}$ of càdlàg selections of
$\Gamma$ such that $\Gamma(t) = \overline{\{y_n(t) \mid n \in \mathbb{N}\}}$ for all
$t \in [0, T]$. -/
def HasCountableCadlagRepresentation {T : ℝ} {E : Type*} [TopologicalSpace E]
    (Γ : Set.Icc (0 : ℝ) T → Set E) : Prop :=
  ∃ y : ℕ → Set.Icc (0 : ℝ) T → E,
    (∀ n, y n ∈ cadlagSelections Γ) ∧ ∀ t, Γ t = closure (Set.range fun n ↦ y n t)

lemma hasCountableCadlagRepresentation_def {T : ℝ} {E : Type*} [TopologicalSpace E]
    (Γ : Set.Icc (0 : ℝ) T → Set E) :
    HasCountableCadlagRepresentation Γ =
      (∃ y : ℕ → Set.Icc (0 : ℝ) T → E,
        (∀ n, y n ∈ cadlagSelections Γ) ∧ ∀ t, Γ t = closure (Set.range fun n ↦ y n t)) := rfl

lemma HasCountableCadlagRepresentation.hasCadlagRepresentation {T : ℝ} {E : Type*}
    [TopologicalSpace E] {Γ : Set.Icc (0 : ℝ) T → Set E}
    (h : HasCountableCadlagRepresentation Γ) : HasCadlagRepresentation Γ := by
  rcases h with ⟨y, hy, hcl⟩
  intro t
  have hclosed : IsClosed (Γ t) := by rw [hcl t]; exact isClosed_closure
  refine Set.Subset.antisymm ?_ (hclosed.closure_subset_iff.mpr ?_)
  · rw [hcl t]
    exact closure_mono fun _ ⟨n, hn⟩ ↦ ⟨y n, hy n, hn⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2 t

/-- Every correspondence admitting a càdlàg representation has closed fibers. -/
theorem isClosed_of_hasCadlagRepresentation {T : ℝ} {E : Type*} [TopologicalSpace E]
    {Γ : Set.Icc (0 : ℝ) T → Set E} (hrep : HasCadlagRepresentation Γ) (t : Set.Icc (0 : ℝ) T) :
    IsClosed (Γ t) := by
  rw [hrep t]
  exact isClosed_closure

lemma hasFullDomain_of_nonempty_cadlagSelections {T : ℝ} {E : Type*} [TopologicalSpace E]
    {Γ : Set.Icc (0 : ℝ) T → Set E} (hne : (cadlagSelections Γ).Nonempty) :
    HasFullDomain Γ := by
  rcases hne with ⟨y, hy⟩
  exact hasFullDomain_iff.mpr fun t ↦ ⟨y t, hy.2 t⟩

/-- If $\Gamma$ admits a càdlàg representation and has nonempty effective domain (i.e. at least one
nonempty fiber), then $\Gamma$ has full domain. -/
theorem hasFullDomain_of_hasCadlagRepresentation {T : ℝ} {E : Type*} [TopologicalSpace E]
    {Γ : Set.Icc (0 : ℝ) T → Set E} (hrep : HasCadlagRepresentation Γ)
    (hdom : (SetValuedMap.dom Γ).Nonempty) : HasFullDomain Γ := by
  rcases hdom with ⟨t₀, ht₀⟩
  rw [SetValuedMap.mem_dom_iff, hrep t₀, closure_nonempty_iff] at ht₀
  rcases ht₀ with ⟨_, y, hy, _⟩
  exact hasFullDomain_of_nonempty_cadlagSelections ⟨y, hy⟩

/-- Every correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ admitting a càdlàg
representation is $\tau_r$-inner-semicontinuous. -/
theorem isTauRIsc_of_hasCadlagRepresentation {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hrep : HasCadlagRepresentation Γ) : IsTauRIsc Γ := by
  intro O hO
  have heq : SetValuedMap.preimage Γ O =
      ⋃ (y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)) (_ : y ∈ cadlagSelections Γ),
        y ⁻¹' O := by
    ext t
    simp only [SetValuedMap.mem_preimage_iff, Set.mem_iUnion, Set.mem_preimage]
    rw [hrep t, closure_inter_open_nonempty_iff hO]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyO⟩ ↦ ⟨y, hy, hyO⟩,
      fun ⟨y, hy, hyO⟩ ↦ ⟨y t, ⟨y, hy, rfl⟩, hyO⟩⟩
  rw [heq]
  exact isTauROpen_iUnion fun y ↦ isTauROpen_iUnion fun hy ↦
    isTauROpen_preimage_of_isRightContinuous hy.1.isRightContinuous hO

end CadlagRepresentations

end Papers.arxiv_2204_04632
