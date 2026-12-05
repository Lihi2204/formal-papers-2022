module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Zero-sum continuous-time
   Markov games with one-side stopping", arXiv:2208.03701, https://arxiv.org/abs/2208.03701.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.OptionalSampling
public import PaperLib.Probability.SkorokhodSpace.Cylindrical
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Process.Progressive

/-!
# Càdlàg Path Space, Horizon Filtration, Optional Sampling, and Strategies

This module formalizes the path-space, filtration, stopping-time, optional-sampling, and strategy
foundations of Section 2 and Section 4 of Yurii Averboukh, *Zero-sum continuous-time Markov games
with one-side stopping* (`arXiv:2208.03701`,
`th39_markov_stopping_e.tex`).

## Main declarations

- `Papers.«arxiv-2208.03701».CadlagPath`: the space $D([t_0, T], S)$ of càdlàg paths on
  $[t_0, T]$ with values in a discrete state space $S$, equipped with Billingsley's $J_1$ metric
  induced via embedding into `ProbabilityTheory.SkorokhodD01`, its Borel $\sigma$-algebra, and the
  equivalence `borel_eq_cylindrical` between the Borel and cylindrical $\sigma$-algebras.
- `Papers.«arxiv-2208.03701».restrictPath` and `measurable_restrictPath`: the path restriction
  operator $\mathcal{R}^{s, r} : D([t_0, T], S) \to D([s, r], S)$ and its Borel measurability.
- `Papers.«arxiv-2208.03701».pathFiltration` and
  `Papers.«arxiv-2208.03701».IsHorizonStoppingTime`: the natural coordinate filtration
  $\mathbb{F}_{t_0} = \{\mathcal{F}_{t_0, t}\}_{t \in [t_0, T]}$ and $[t_0, T]$-valued stopping
  times $\mathcal{T}_{t_0}$.
- `Papers.«arxiv-2208.03701».integral_stoppedValue_eq_of_isRightContinuous_of_bdd`: the
  continuous-time bounded right-continuous Optional Sampling Theorem
  $\mathbb{E}[M_\tau] = \mathbb{E}[M_{t_0}]$ (cf. Kallenberg, Theorem 7.29).
- `Papers.«arxiv-2208.03701».IsFeedbackStrategy`, `IsMemoryStrategy`, `memoryOfFeedback`,
  `IsFeedbackStrategy.isMemoryStrategy_memoryOfFeedback`, `IsStoppingRule`, `ruleStoppingTime`,
  and `IsStoppingRule.isHorizonStoppingTime_ruleStoppingTime`: Definitions 2.1–2.4 and the
  progressive measurability of feedback strategies and stopping-rule hitting times.
-/

@[expose] public section

namespace Papers.arxiv_2208_03701

open Filter MeasureTheory Set TopologicalSpace WithTop
open scoped ENNReal NNReal Topology unitInterval

/-! ### Càdlàg helpers for monotone continuous time changes -/

section CadlagHelpers

/-- Pre-composition with a strictly increasing continuous map preserves the càdlàg property. -/
lemma isCadlag_comp_strictMono_continuous {X Y Z : Type*}
    [TopologicalSpace X] [LinearOrder X]
    [TopologicalSpace Y] [LinearOrder Y]
    {tZ : TopologicalSpace Z} {f : Y → Z} (hf : @IsCadlag Y Z inferInstance inferInstance tZ f)
    {φ : X → Y} (hφ_mono : StrictMono φ) (hφ_cont : Continuous φ) :
    @IsCadlag X Z inferInstance inferInstance tZ (f ∘ φ) := by
  obtain ⟨hf_rc, hf_lt⟩ := hf
  refine ⟨fun x ↦ Filter.Tendsto.comp (hf_rc (φ x))
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hφ_cont.continuousAt.continuousWithinAt
        (eventually_nhdsWithin_of_forall fun _ hy ↦ hφ_mono hy)), fun x ↦ ?_⟩
  obtain ⟨L, hL⟩ := hf_lt (φ x)
  exact ⟨L, Filter.Tendsto.comp hL (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hφ_cont.continuousAt.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun _ hy ↦ hφ_mono hy))⟩

/-- Post-composition of a càdlàg function into a discrete space `⊥` with any map is càdlàg. -/
lemma isCadlag_discrete_comp {X Z W : Type*}
    [TopologicalSpace X] [Preorder X] {tW : TopologicalSpace W}
    {f : X → Z} (hf : @IsCadlag X Z inferInstance inferInstance ⊥ f) (g : Z → W) :
    @IsCadlag X W inferInstance inferInstance tW (g ∘ f) := by
  obtain ⟨hf_rc, hf_lt⟩ := hf
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ∀ᶠ y in 𝓝[>] x, f y = f x := by
      change ({f x} : Set Z) ∈ Filter.map f (𝓝[>] x)
      exact hf_rc x (@IsOpen.mem_nhds Z ⊥ _ ({f x} : Set Z) trivial rfl)
    exact tendsto_const_nhds.congr' (h1.mono fun _ hy ↦ congrArg g hy.symm)
  · obtain ⟨L, hL⟩ := hf_lt x
    refine ⟨g L, ?_⟩
    have h1 : ∀ᶠ y in 𝓝[<] x, f y = L := by
      change ({L} : Set Z) ∈ Filter.map f (𝓝[<] x)
      exact hL (@IsOpen.mem_nhds Z ⊥ _ ({L} : Set Z) trivial rfl)
    exact tendsto_const_nhds.congr' (h1.mono fun _ hy ↦ congrArg g hy.symm)

end CadlagHelpers

/-! ### 1. Càdlàg Path Space $D([t_0, T], S)$ and Billingsley's $J_1$ Metric -/

section CadlagPathSpace

/-- The space $D([t_0, T], S)$ of càdlàg functions from $[t_0, T]$ to a discrete state space $S$
(Section 2, `th39_markov_stopping_e.tex`). -/
structure CadlagPath (S : Type*) (T t₀ : ℝ) where
  /-- The underlying path on $[t_0, T]$. -/
  toFun : Set.Icc t₀ T → S
  /-- Proof that `toFun` is càdlàg with respect to the discrete topology `⊥` on `S`. -/
  cadlag : @IsCadlag (Set.Icc t₀ T) S inferInstance inferInstance ⊥ toFun

namespace CadlagPath

variable {S : Type*} {T t₀ : ℝ}

/-- Coercion of a càdlàg path to a function `Set.Icc t₀ T → S`. -/
instance instFunLike : FunLike (CadlagPath S T t₀) (Set.Icc t₀ T) S where
  coe ω := ω.toFun
  coe_injective ω₁ ω₂ h := by cases ω₁; cases ω₂; congr

@[simp, grind =]
lemma mk_apply (f : Set.Icc t₀ T → S)
    (hf : @IsCadlag (Set.Icc t₀ T) S inferInstance inferInstance ⊥ f) (t : Set.Icc t₀ T) :
    (⟨f, hf⟩ : CadlagPath S T t₀) t = f t := rfl

/-- Two càdlàg paths on $[t_0, T]$ are equal if they agree pointwise. -/
@[ext]
lemma ext {ω₁ ω₂ : CadlagPath S T t₀} (h : ∀ t : Set.Icc t₀ T, ω₁ t = ω₂ t) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

/-- Every element of `CadlagPath S T t₀` is càdlàg with respect to the discrete topology on `S`. -/
lemma isCadlag (ω : CadlagPath S T t₀) :
    @IsCadlag (Set.Icc t₀ T) S inferInstance inferInstance ⊥ ω :=
  ω.cadlag

/-- Every element of `CadlagPath S T t₀` is càdlàg for any discrete topology on `S`. -/
lemma isCadlag_of_discrete [TopologicalSpace S] [DiscreteTopology S] (ω : CadlagPath S T t₀) :
    IsCadlag ω := by
  have hbot : (inferInstance : TopologicalSpace S) = ⊥ := DiscreteTopology.eq_bot
  convert ω.cadlag

/-- The constant path equal to `i` at every time in $[t_0, T]$. -/
def constPath (i : S) : CadlagPath S T t₀ where
  toFun _ := i
  cadlag := @IsCadlag.const (Set.Icc t₀ T) S inferInstance inferInstance ⊥ i

@[simp, grind =]
lemma constPath_apply (i : S) (t : Set.Icc t₀ T) :
    constPath (T := T) (t₀ := t₀) i t = i := rfl

instance [Inhabited S] : Inhabited (CadlagPath S T t₀) := ⟨constPath default⟩

end CadlagPath

section SkorokhodEmbedding

/-- Canonical real encoding of a finite state space `S`. -/
noncomputable def stateToReal {S : Type*} [Fintype S] (i : S) : ℝ :=
  (Fintype.equivFin S i : ℝ)

lemma stateToReal_injective {S : Type*} [Fintype S] :
    Function.Injective (stateToReal (S := S)) := fun _ _ h ↦
  (Fintype.equivFin S).injective (Fin.ext (Nat.cast_injective h))

/-- Affine rescaling $[0, 1] \to [t_0, T]$ for $t_0 < T$. -/
def rescaleUnitToIcc (t₀ T : ℝ) (h : t₀ < T) (u : I) : Set.Icc t₀ T :=
  ⟨t₀ + (T - t₀) * u.1,
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.le) u.2.1),
     by linarith [mul_le_of_le_one_right (sub_nonneg.mpr h.le) u.2.2]⟩⟩

/-- Inverse affine rescaling $[t_0, T] \to [0, 1]$ for $t_0 < T$. -/
noncomputable def rescaleIccToUnit (t₀ T : ℝ) (h : t₀ < T) (t : Set.Icc t₀ T) : I :=
  ⟨(t.1 - t₀) / (T - t₀),
    ⟨div_nonneg (sub_nonneg.mpr t.2.1) (sub_nonneg.mpr h.le),
     (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right t.2.2 t₀)⟩⟩

lemma rescaleUnitToIcc_symm (t₀ T : ℝ) (h : t₀ < T) (t : Set.Icc t₀ T) :
    rescaleUnitToIcc t₀ T h (rescaleIccToUnit t₀ T h t) = t := by
  ext
  simp only [rescaleUnitToIcc, rescaleIccToUnit]
  have hne : T - t₀ ≠ 0 := sub_ne_zero.mpr h.ne'
  field_simp
  ring

lemma rescaleIccToUnit_symm (t₀ T : ℝ) (h : t₀ < T) (u : I) :
    rescaleIccToUnit t₀ T h (rescaleUnitToIcc t₀ T h u) = u := by
  ext
  simp only [rescaleUnitToIcc, rescaleIccToUnit]
  have hne : T - t₀ ≠ 0 := sub_ne_zero.mpr h.ne'
  field_simp
  ring

lemma strictMono_rescaleUnitToIcc (t₀ T : ℝ) (h : t₀ < T) :
    StrictMono (rescaleUnitToIcc t₀ T h) := fun _ _ huv ↦
  Subtype.mk_lt_mk.mpr (by
    change t₀ + (T - t₀) * _ < t₀ + (T - t₀) * _
    nlinarith [Subtype.coe_lt_coe.mpr huv, sub_pos.mpr h])

lemma continuous_rescaleUnitToIcc (t₀ T : ℝ) (h : t₀ < T) :
    Continuous (rescaleUnitToIcc t₀ T h) := by
  unfold rescaleUnitToIcc
  fun_prop

/-- Canonical injective embedding of `CadlagPath S T t₀` into `ProbabilityTheory.SkorokhodD01`. -/
noncomputable def toSkorokhodD01 {S : Type*} [Fintype S] (T t₀ : ℝ)
    (ω : CadlagPath S T t₀) : ProbabilityTheory.SkorokhodD01 := by
  classical
  exact if h : t₀ < T then
    ⟨fun u : I ↦ stateToReal (ω (rescaleUnitToIcc t₀ T h u)), by
      rw [ProbabilityTheory.isCadlagOnIcc_iff_isCadlag]
      have hcomp := isCadlag_comp_strictMono_continuous (tZ := ⊥) (f := ω)
        ω.cadlag (strictMono_rescaleUnitToIcc t₀ T h) (continuous_rescaleUnitToIcc t₀ T h)
      exact isCadlag_discrete_comp hcomp stateToReal⟩
  else if h' : t₀ = T then
    ProbabilityTheory.SkorokhodD01.const (stateToReal (ω ⟨t₀, le_rfl, le_of_eq h'⟩))
  else
    ProbabilityTheory.SkorokhodD01.const 0

/-- Injectivity of `toSkorokhodD01`. -/
lemma toSkorokhodD01_injective {S : Type*} [Fintype S] (T t₀ : ℝ) :
    Function.Injective (toSkorokhodD01 (S := S) T t₀) := by
  intro ω₁ ω₂ heq
  unfold toSkorokhodD01 at heq
  split_ifs at heq with h h'
  · ext t
    have hu := DFunLike.congr_fun heq (rescaleIccToUnit t₀ T h t)
    simp only [ProbabilityTheory.SkorokhodD01.mk_apply, rescaleUnitToIcc_symm] at hu
    exact stateToReal_injective hu
  · ext t
    have h0 := DFunLike.congr_fun heq 0
    simp only [ProbabilityTheory.SkorokhodD01.const_apply] at h0
    have ht : t = ⟨t₀, le_rfl, le_of_eq h'⟩ := by
      ext
      exact le_antisymm (t.2.2.trans_eq h'.symm) t.2.1
    rw [ht]
    exact stateToReal_injective h0
  · ext t
    exfalso
    have hlt : T < t₀ := lt_of_le_of_ne (not_lt.mp h) (Ne.symm h')
    linarith [t.2.1, t.2.2]

/-- Billingsley's $J_1$ metric on `CadlagPath S T t₀` induced via embedding into
`ProbabilityTheory.SkorokhodD01`. -/
noncomputable instance CadlagPath.instMetricSpace {S : Type*} [Fintype S]
    {T t₀ : ℝ} : MetricSpace (CadlagPath S T t₀) :=
  MetricSpace.induced (toSkorokhodD01 T t₀) (toSkorokhodD01_injective T t₀) inferInstance

/-- The canonical Borel measurable space on `CadlagPath S T t₀`. -/
@[instance_reducible]
noncomputable instance CadlagPath.instMeasurableSpace {S : Type*} [Fintype S]
    {T t₀ : ℝ} : MeasurableSpace (CadlagPath S T t₀) :=
  borel (CadlagPath S T t₀)

instance CadlagPath.instBorelSpace {S : Type*} [Fintype S]
    {T t₀ : ℝ} : BorelSpace (CadlagPath S T t₀) :=
  ⟨rfl⟩

private lemma measurable_stateToReal_evalPath {S : Type*} [Fintype S]
    {T t₀ : ℝ} (t : Set.Icc t₀ T) :
    Measurable (fun ω : CadlagPath S T t₀ ↦ stateToReal (ω t)) := by
  have hcont : Continuous (toSkorokhodD01 (S := S) T t₀) :=
    continuous_iff_le_induced.mpr le_rfl
  by_cases h : t₀ < T
  · have heq : (fun ω : CadlagPath S T t₀ ↦ stateToReal (ω t)) =
        (fun f : ProbabilityTheory.SkorokhodD01 ↦ f (rescaleIccToUnit t₀ T h t)) ∘
          toSkorokhodD01 T t₀ := by
      ext ω
      simp [toSkorokhodD01, h, rescaleUnitToIcc_symm]
    rw [heq]
    exact (ProbabilityTheory.SkorokhodD01.measurable_eval _).comp hcont.measurable
  · by_cases h' : t₀ = T
    · have heq : (fun ω : CadlagPath S T t₀ ↦ stateToReal (ω t)) =
          (fun f : ProbabilityTheory.SkorokhodD01 ↦ f 0) ∘ toSkorokhodD01 T t₀ := by
        ext ω
        have ht : t = ⟨t₀, le_rfl, le_of_eq h'⟩ := by
          ext; exact le_antisymm (t.2.2.trans_eq h'.symm) t.2.1
        simp [toSkorokhodD01, h', ht]
      rw [heq]
      exact (ProbabilityTheory.SkorokhodD01.measurable_eval 0).comp hcont.measurable
    · exfalso
      have hlt : T < t₀ := lt_of_le_of_ne (not_lt.mp h) (Ne.symm h')
      linarith [t.2.1, t.2.2]

/-- Coordinate evaluation $\omega \mapsto \omega(t)$ is measurable into `(S, ⊤)`. -/
theorem measurable_evalPath_top {S : Type*} [Fintype S]
    {T t₀ : ℝ} (t : Set.Icc t₀ T) :
    @Measurable (CadlagPath S T t₀) S inferInstance ⊤ (fun ω : CadlagPath S T t₀ ↦ ω t) := by
  intro A _
  have hpre : (fun ω : CadlagPath S T t₀ ↦ ω t) ⁻¹' A =
      (fun ω : CadlagPath S T t₀ ↦ stateToReal (ω t)) ⁻¹' (stateToReal '' A) := by
    ext ω
    simp [stateToReal_injective.mem_set_image]
  rw [hpre]
  exact (measurable_stateToReal_evalPath t) (Set.toFinite _).isClosed.measurableSet

/-- Every coordinate evaluation $\omega \mapsto \omega(t)$ ($t \in [t_0, T]$) is Borel measurable
on `CadlagPath S T t₀`. -/
@[fun_prop]
theorem measurable_evalPath {S : Type*} [Fintype S]
    [MeasurableSpace S] {T t₀ : ℝ} (t : Set.Icc t₀ T) :
    Measurable (fun ω : CadlagPath S T t₀ ↦ ω t) :=
  (measurable_evalPath_top t).mono le_rfl le_top

/-- Coincidence of the Borel $\sigma$-algebra on `CadlagPath S T t₀` with the cylindrical
$\sigma$-algebra generated by all coordinate evaluations (into `(S, ⊤)`). -/
theorem borel_eq_cylindrical_top {S : Type*} [Fintype S]
    {T t₀ : ℝ} :
    (inferInstance : MeasurableSpace (CadlagPath S T t₀)) =
      ⨆ t : Set.Icc t₀ T, MeasurableSpace.comap (fun ω : CadlagPath S T t₀ ↦ ω t) ⊤ := by
  refine le_antisymm ?_ ?_
  · have hborel : borel (CadlagPath S T t₀) ≤
        MeasurableSpace.comap (toSkorokhodD01 T t₀) (borel ProbabilityTheory.SkorokhodD01) := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨V, (hV : IsOpen V), rfl⟩
      exact ⟨V, hV.measurableSet, rfl⟩
    change borel (CadlagPath S T t₀) ≤ _
    refine hborel.trans ?_
    rw [ProbabilityTheory.SkorokhodD01.borel_eq_cylindricalMeasurableSpace,
      ProbabilityTheory.SkorokhodD01.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
    refine iSup_le fun u ↦ ?_
    rw [MeasurableSpace.comap_comp]
    by_cases h : t₀ < T
    · have heq : ((fun f : ProbabilityTheory.SkorokhodD01 ↦ f u) ∘ toSkorokhodD01 T t₀) =
          stateToReal ∘ (fun ω : CadlagPath S T t₀ ↦ ω (rescaleUnitToIcc t₀ T h u)) := by
        ext ω; simp [toSkorokhodD01, h]
      rw [heq, ← MeasurableSpace.comap_comp]
      refine le_trans (MeasurableSpace.comap_mono le_top) ?_
      exact le_iSup (fun t : Set.Icc t₀ T ↦
        MeasurableSpace.comap (fun ω : CadlagPath S T t₀ ↦ ω t) ⊤) (rescaleUnitToIcc t₀ T h u)
    · by_cases h' : t₀ = T
      · let t0 : Set.Icc t₀ T := ⟨t₀, le_rfl, le_of_eq h'⟩
        have heq : ((fun f : ProbabilityTheory.SkorokhodD01 ↦ f u) ∘ toSkorokhodD01 T t₀) =
            stateToReal ∘ (fun ω : CadlagPath S T t₀ ↦ ω t0) := by
          ext ω; simp [toSkorokhodD01, h', t0]
        rw [heq, ← MeasurableSpace.comap_comp]
        refine le_trans (MeasurableSpace.comap_mono le_top) ?_
        exact le_iSup (fun t : Set.Icc t₀ T ↦
          MeasurableSpace.comap (fun ω : CadlagPath S T t₀ ↦ ω t) ⊤) t0
      · have heq : ((fun f : ProbabilityTheory.SkorokhodD01 ↦ f u) ∘ toSkorokhodD01 T t₀) =
            fun _ : CadlagPath S T t₀ ↦ (0 : ℝ) := by
          ext ω; simp [toSkorokhodD01, h, h']
        rw [heq, MeasurableSpace.comap_const]
        exact bot_le
  · exact iSup_le fun t ↦
      (@measurable_iff_comap_le (CadlagPath S T t₀) S
        (borel (CadlagPath S T t₀)) ⊤ _).mp (measurable_evalPath_top t)

/-- Coincidence of the Borel $\sigma$-algebra on `CadlagPath S T t₀` with the cylindrical
$\sigma$-algebra for any discrete measurable state space `S`. -/
theorem borel_eq_cylindrical {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {T t₀ : ℝ} :
    (inferInstance : MeasurableSpace (CadlagPath S T t₀)) =
      ⨆ t : Set.Icc t₀ T,
        MeasurableSpace.comap (fun ω : CadlagPath S T t₀ ↦ ω t) inferInstance := by
  have htop : (inferInstance : MeasurableSpace S) = ⊤ :=
    top_unique fun _ _ ↦ MeasurableSet.of_discrete
  rw [htop]
  exact borel_eq_cylindrical_top

end SkorokhodEmbedding

end CadlagPathSpace

/-! ### 2. Path Restriction Operator $\mathcal{R}^{s, r}$ -/

section Restriction

/-- Restriction operator $\mathcal{R}^{s, r} : D([t_0, T], S) \to D([s, r], S)$ for
$[s, r] \subseteq [t_0, T]$
(Section 2, `th39_markov_stopping_e.tex`). -/
def restrictPath {S : Type*} {T t₀ s r : ℝ} (hs : t₀ ≤ s) (hr : r ≤ T)
    (ω : CadlagPath S T t₀) : CadlagPath S r s where
  toFun t := ω ⟨t.1, le_trans hs t.2.1, le_trans t.2.2 hr⟩
  cadlag := isCadlag_comp_strictMono_continuous (tZ := ⊥) (f := ω) ω.cadlag
    (fun _ _ h ↦ h) (by fun_prop)

@[simp, grind =]
lemma restrictPath_apply {S : Type*} {T t₀ s r : ℝ} (hs : t₀ ≤ s) (hr : r ≤ T)
    (ω : CadlagPath S T t₀) (t : Set.Icc s r) :
    restrictPath hs hr ω t = ω ⟨t.1, le_trans hs t.2.1, le_trans t.2.2 hr⟩ := rfl

/-- The path restriction operator $\mathcal{R}^{s, r}$ is Borel measurable. -/
@[fun_prop]
theorem measurable_restrictPath {S : Type*} [Fintype S]
    {T t₀ s r : ℝ} (hs : t₀ ≤ s) (hr : r ≤ T) :
    Measurable
      (restrictPath (S := S) (T := T) (t₀ := t₀) (s := s) (r := r) hs hr) := by
  rw [show (CadlagPath.instMeasurableSpace : MeasurableSpace (CadlagPath S r s)) =
    ⨆ t : Set.Icc s r,
      MeasurableSpace.comap (fun ω : CadlagPath S r s ↦ ω t) ⊤ from
    borel_eq_cylindrical_top]
  refine measurable_iff_comap_le.mpr ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact (@measurable_iff_comap_le (CadlagPath S T t₀) S
    (@CadlagPath.instMeasurableSpace S _ T t₀) ⊤ _).mp
    (measurable_evalPath_top ⟨t.1, le_trans hs t.2.1, le_trans t.2.2 hr⟩)

end Restriction

/-! ### 3. Natural Filtration $\mathbb{F}_{t_0}$ and Horizon Stopping Times $\mathcal{T}_{t_0}$ -/

section FiltrationAndStopping

/-- The canonical filtration $\mathbb{F}_{t_0} = \{\mathcal{F}_{t_0, t}\}_{t \in [t_0, T]}$ on
$D([t_0, T], S)$ generated by coordinate evaluations up to time $t$
(Section 2, `th39_markov_stopping_e.tex`). -/
def pathFiltration (S : Type*) [Fintype S] (T t₀ : ℝ) :
    MeasureTheory.Filtration (Set.Icc t₀ T)
      (@CadlagPath.instMeasurableSpace S _ T t₀) where
  seq t := ⨆ (s : Set.Icc t₀ T) (_ : s ≤ t),
    MeasurableSpace.comap (fun ω : CadlagPath S T t₀ ↦ ω s) ⊤
  mono' _ _ htu := iSup₂_mono' fun s hst ↦ ⟨s, le_trans hst htu, le_rfl⟩
  le' _ := iSup₂_le fun s _ ↦
    (@measurable_iff_comap_le (CadlagPath S T t₀) S
      (@CadlagPath.instMeasurableSpace S _ T t₀) ⊤
      (fun ω : CadlagPath S T t₀ ↦ ω s)).mp
      (measurable_evalPath_top s)

lemma pathFiltration_apply (S : Type*) [Fintype S] (T t₀ : ℝ)
    (t : Set.Icc t₀ T) :
    pathFiltration S T t₀ t =
      ⨆ (s : Set.Icc t₀ T) (_ : s ≤ t),
        MeasurableSpace.comap (fun ω : CadlagPath S T t₀ ↦ ω s) ⊤ := rfl

lemma pathFiltration_eq_iSup_comap (S : Type*) [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] (T t₀ : ℝ) (t : Set.Icc t₀ T) :
    pathFiltration S T t₀ t =
      ⨆ (s : Set.Icc t₀ T) (_ : s ≤ t),
        MeasurableSpace.comap (fun ω : CadlagPath S T t₀ ↦ ω s) inferInstance := by
  have htop : (inferInstance : MeasurableSpace S) = ⊤ :=
    top_unique fun _ _ ↦ MeasurableSet.of_discrete
  rw [htop, pathFiltration_apply]

/-- Coordinate evaluation $\omega \mapsto \omega(s)$ is $\mathcal{F}_{t_0, t}$-measurable whenever
$s \le t$. -/
lemma measurable_evalPath_top_of_le {S : Type*} [Fintype S]
    {T t₀ : ℝ} {s t : Set.Icc t₀ T} (hst : s ≤ t) :
    @Measurable (CadlagPath S T t₀) S (pathFiltration S T t₀ t) ⊤
      (fun ω : CadlagPath S T t₀ ↦ ω s) := by
  refine (@measurable_iff_comap_le (CadlagPath S T t₀) S
    (pathFiltration S T t₀ t) ⊤ (fun ω : CadlagPath S T t₀ ↦ ω s)).mpr ?_
  exact le_iSup₂_of_le (f := fun (s : Set.Icc t₀ T) (_ : s ≤ t) ↦
    MeasurableSpace.comap (fun ω : CadlagPath S T t₀ ↦ ω s) ⊤) s hst le_rfl

/-- Coordinate evaluation $\omega \mapsto \omega(s)$ is $\mathcal{F}_{t_0, t}$-measurable into
any measurable space on $S$ whenever $s \le t$. -/
lemma measurable_evalPath_of_le {S : Type*} [Fintype S]
    [MeasurableSpace S] {T t₀ : ℝ} {s t : Set.Icc t₀ T} (hst : s ≤ t) :
    Measurable[pathFiltration S T t₀ t] (fun ω : CadlagPath S T t₀ ↦ ω s) :=
  (measurable_evalPath_top_of_le hst).mono le_rfl le_top

/-- The coordinate process $(\omega, t) \mapsto \omega(t)$ is adapted to `pathFiltration`. -/
theorem adapted_evalPath {S : Type*} [Fintype S]
    [MeasurableSpace S] {T t₀ : ℝ} :
    MeasureTheory.Adapted (pathFiltration S T t₀)
      (fun (t : Set.Icc t₀ T) (ω : CadlagPath S T t₀) ↦ ω t) :=
  fun _ ↦ measurable_evalPath_of_le le_rfl

/-- A stopping time $\tau \in \mathcal{T}_{t_0}$ taking values in $[t_0, T]$ with respect to
the canonical filtration $\mathbb{F}_{t_0}$ on $D([t_0, T], S)$
(Section 2, `th39_markov_stopping_e.tex`). -/
def IsHorizonStoppingTime (S : Type*) [Fintype S] (T t₀ : ℝ)
    (τ : CadlagPath S T t₀ → Set.Icc t₀ T) : Prop :=
  MeasureTheory.IsStoppingTime (pathFiltration S T t₀)
    (fun ω ↦ (τ ω : WithTop (Set.Icc t₀ T)))

lemma isHorizonStoppingTime_def {S : Type*} [Fintype S]
    {T t₀ : ℝ} {τ : CadlagPath S T t₀ → Set.Icc t₀ T} :
    IsHorizonStoppingTime S T t₀ τ ↔
      MeasureTheory.IsStoppingTime (pathFiltration S T t₀)
        (fun ω ↦ (τ ω : WithTop (Set.Icc t₀ T))) := Iff.rfl

@[simp]
lemma isHorizonStoppingTime_iff {S : Type*} [Fintype S]
    {T t₀ : ℝ} {τ : CadlagPath S T t₀ → Set.Icc t₀ T} :
    IsHorizonStoppingTime S T t₀ τ ↔
      ∀ t : Set.Icc t₀ T, MeasurableSet[pathFiltration S T t₀ t]
        {ω : CadlagPath S T t₀ | τ ω ≤ t} := by
  simp only [IsHorizonStoppingTime, MeasureTheory.IsStoppingTime, WithTop.coe_le_coe]

lemma isHorizonStoppingTime_const {S : Type*} [Fintype S]
    {T t₀ : ℝ} (c : Set.Icc t₀ T) :
    IsHorizonStoppingTime S T t₀ (fun _ ↦ c) :=
  MeasureTheory.isStoppingTime_const (pathFiltration S T t₀) c

end FiltrationAndStopping

/-! ### 4. Continuous-Time Bounded Right-Continuous Optional Sampling Theorem -/

section OptionalSampling

private noncomputable def dyadicGridPoint {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (n k : ℕ) : Set.Icc t₀ T :=
  ⟨min T (t₀ + (T - t₀) * (k : ℝ) / (2 ^ n : ℝ)),
    ⟨le_min ht₀ (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (sub_nonneg.mpr ht₀) (Nat.cast_nonneg k)) (by positivity))),
     min_le_left _ _⟩⟩

private lemma monotone_dyadicGridPoint {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (n : ℕ) :
    Monotone (dyadicGridPoint ht₀ n) := by
  intro k₁ k₂ hk
  change min T (t₀ + (T - t₀) * (k₁ : ℝ) / (2 ^ n : ℝ)) ≤
    min T (t₀ + (T - t₀) * (k₂ : ℝ) / (2 ^ n : ℝ))
  have hle : (T - t₀) * (k₁ : ℝ) / (2 ^ n : ℝ) ≤ (T - t₀) * (k₂ : ℝ) / (2 ^ n : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (sub_nonneg.mpr ht₀)) (by positivity)
  exact min_le_min le_rfl (by linarith)

private noncomputable def dyadicApproxTime {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (n : ℕ)
    (t : Set.Icc t₀ T) : Set.Icc t₀ T :=
  dyadicGridPoint ht₀ n ⌈((t.1 - t₀) / (T - t₀)) * (2 ^ n : ℝ)⌉₊

private lemma le_dyadicApproxTime {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (n : ℕ) (t : Set.Icc t₀ T) :
    t ≤ dyadicApproxTime ht₀ n t := by
  change t.1 ≤ min T _
  refine le_min t.2.2 ?_
  rcases eq_or_lt_of_le ht₀ with rfl | hlt
  · simp; linarith [t.2.1, t.2.2]
  · have hpos : 0 < T - t₀ := sub_pos.mpr hlt
    have hceil := Nat.le_ceil (((t.1 - t₀) / (T - t₀)) * (2 ^ n : ℝ))
    have hmul_raw := mul_le_mul_of_nonneg_right hceil hpos.le
    have hcancel : ((t.1 - t₀) / (T - t₀)) * (2 ^ n : ℝ) * (T - t₀) =
        (t.1 - t₀) * (2 ^ n : ℝ) := by
      have hne : T - t₀ ≠ 0 := hpos.ne'
      field_simp
    have hmul : (t.1 - t₀) * (2 ^ n : ℝ) ≤ (T - t₀) *
        (⌈((t.1 - t₀) / (T - t₀)) * (2 ^ n : ℝ)⌉₊ : ℝ) := by
      linarith [mul_comm (T - t₀) (⌈((t.1 - t₀) / (T - t₀)) * (2 ^ n : ℝ)⌉₊ : ℝ)]
    have hdiv : t.1 - t₀ ≤ (T - t₀) *
        (⌈((t.1 - t₀) / (T - t₀)) * (2 ^ n : ℝ)⌉₊ : ℝ) / (2 ^ n : ℝ) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr hmul
    linarith

private lemma dyadicApproxTime_le_add {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (n : ℕ) (t : Set.Icc t₀ T) :
    (dyadicApproxTime ht₀ n t : ℝ) ≤ t.1 + (T - t₀) / (2 ^ n : ℝ) := by
  refine le_trans (min_le_right _ _) ?_
  rcases eq_or_lt_of_le ht₀ with rfl | hlt
  · simp; linarith [t.2.1]
  · have hpos : 0 < T - t₀ := sub_pos.mpr hlt
    set x : ℝ := ((t.1 - t₀) / (T - t₀)) * (2 ^ n : ℝ)
    have hx_nonneg : 0 ≤ x := mul_nonneg (div_nonneg (sub_nonneg.mpr t.2.1) hpos.le) (by positivity)
    have hlt_ceil : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
    have hmul : (T - t₀) * (⌈x⌉₊ : ℝ) < (t.1 - t₀) * (2 ^ n : ℝ) + (T - t₀) := by
      calc (T - t₀) * (⌈x⌉₊ : ℝ) < (T - t₀) * (x + 1) := mul_lt_mul_of_pos_left hlt_ceil hpos
        _ = (t.1 - t₀) * (2 ^ n : ℝ) + (T - t₀) := by
            dsimp only [x]
            have hne : T - t₀ ≠ 0 := hpos.ne'
            field_simp
    have hdiv : (T - t₀) * (⌈x⌉₊ : ℝ) / (2 ^ n : ℝ) ≤ (t.1 - t₀) + (T - t₀) / (2 ^ n : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
      calc (T - t₀) * (⌈x⌉₊ : ℝ) ≤ (t.1 - t₀) * (2 ^ n : ℝ) + (T - t₀) := hmul.le
        _ = ((t.1 - t₀) + (T - t₀) / (2 ^ n : ℝ)) * (2 ^ n : ℝ) := by field_simp
    linarith

private lemma dyadicApproxTime_le_iff {t₀ T : ℝ} (ht₀ : t₀ ≤ T) (n : ℕ)
    (t s : Set.Icc t₀ T) :
    dyadicApproxTime ht₀ n t ≤ s ↔
      ∃ k < 2 ^ n + 1, dyadicGridPoint ht₀ n k ≤ s ∧ t ≤ dyadicGridPoint ht₀ n k := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · refine ⟨⌈((t.1 - t₀) / (T - t₀)) * (2 ^ n : ℝ)⌉₊, ?_, h, le_dyadicApproxTime ht₀ n t⟩
    rcases eq_or_lt_of_le ht₀ with rfl | hlt
    · simp
    · have hle : ((t.1 - t₀) / (T - t₀)) * (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) := by
        have hdiv : (t.1 - t₀) / (T - t₀) ≤ 1 :=
          (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right t.2.2 t₀)
        nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
      exact Nat.lt_succ_of_le (Nat.ceil_le.mpr (by exact_mod_cast hle))
  · rintro ⟨k, _, hks, _⟩
    rcases eq_or_lt_of_le ht₀ with rfl | hlt
    · change (dyadicApproxTime ht₀ n t).1 ≤ s.1
      linarith [(dyadicApproxTime ht₀ n t).2.2, s.2.1]
    · have hle_k : ⌈((t.1 - t₀) / (T - t₀)) * (2 ^ n : ℝ)⌉₊ ≤ k := by
        refine Nat.ceil_le.mpr ?_
        have h1 : t.1 ≤ t₀ + (T - t₀) * (k : ℝ) / (2 ^ n : ℝ) := by
          rcases le_total T (t₀ + (T - t₀) * (k : ℝ) / (2 ^ n : ℝ)) with hT | hT
          · exact t.2.2.trans hT
          · have hgp : (dyadicGridPoint ht₀ n k : ℝ) = t₀ + (T - t₀) * (k : ℝ) / (2 ^ n : ℝ) :=
              min_eq_right hT
            linarith [show t.1 ≤ (dyadicGridPoint ht₀ n k : ℝ) from ‹t ≤ dyadicGridPoint ht₀ n k›]
        have h2 : (t.1 - t₀) * (2 ^ n : ℝ) ≤ (T - t₀) * (k : ℝ) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp (by linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hlt)]
        linarith [mul_comm (T - t₀) (k : ℝ)]
      exact (monotone_dyadicGridPoint ht₀ n hle_k).trans hks

private lemma isStoppingTime_dyadicApproxTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {t₀ T : ℝ} (ht₀ : t₀ ≤ T) {ℱ : MeasureTheory.Filtration (Set.Icc t₀ T) mΩ}
    {τ : Ω → Set.Icc t₀ T}
    (hτ : MeasureTheory.IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc t₀ T)))) (n : ℕ) :
    MeasureTheory.IsStoppingTime ℱ
      (fun ω ↦ (dyadicApproxTime ht₀ n (τ ω) : WithTop (Set.Icc t₀ T))) := by
  intro s
  have heq : {ω : Ω | (dyadicApproxTime ht₀ n (τ ω) : WithTop (Set.Icc t₀ T)) ≤ s} =
      ⋃ k ∈ Finset.range (2 ^ n + 1),
        ⋃ (_ : dyadicGridPoint ht₀ n k ≤ s),
          {ω : Ω | (τ ω : WithTop (Set.Icc t₀ T)) ≤ dyadicGridPoint ht₀ n k} := by
    ext ω
    simp only [WithTop.coe_le_coe, mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
    exact dyadicApproxTime_le_iff ht₀ n (τ ω) s
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ MeasurableSet.iUnion fun hks ↦ ?_
  exact ℱ.mono hks _ (hτ (dyadicGridPoint ht₀ n k))

private lemma countable_range_dyadicApproxTime {Ω : Type*} {t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    (τ : Ω → Set.Icc t₀ T) (n : ℕ) :
    (Set.range
      (fun ω : Ω ↦ (dyadicApproxTime ht₀ n (τ ω) : WithTop (Set.Icc t₀ T)))).Countable := by
  refine (Set.Finite.image (fun k : ℕ ↦ (dyadicGridPoint ht₀ n k : WithTop (Set.Icc t₀ T)))
    (Finset.finite_toSet (Finset.range (2 ^ n + 1)))).countable.mono ?_
  rintro _ ⟨ω, rfl⟩
  refine ⟨⌈((τ ω).1 - t₀) / (T - t₀) * (2 ^ n : ℝ)⌉₊, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_),
    rfl⟩
  rcases eq_or_lt_of_le ht₀ with rfl | hlt
  · simp
  · have hle : ((τ ω).1 - t₀) / (T - t₀) * (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) := by
      have hdiv : ((τ ω).1 - t₀) / (T - t₀) ≤ 1 :=
        (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right (τ ω).2.2 t₀)
      nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
    exact Nat.lt_succ_of_le (Nat.ceil_le.mpr (by exact_mod_cast hle))

/-- **Continuous-time Bounded Right-Continuous Optional Sampling Theorem**: for any filtration
$\mathcal{F}$ on $[t_0, T]$, probability measure $P$, bounded right-continuous
$(\mathcal{F}, P)$-martingale $M$, and $[t_0, T]$-valued $\mathcal{F}$-stopping time $\tau$,
$\mathbb{E}[M_\tau] = \mathbb{E}[M_{t_0}]$ (cf. Kallenberg, *Foundations of Modern Probability*,
Theorem 7.29, cited in Section 4 of `th39_markov_stopping_e.tex`). -/
theorem integral_stoppedValue_eq_of_isRightContinuous_of_bdd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    {ℱ : MeasureTheory.Filtration (Set.Icc t₀ T) mΩ}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {M : Set.Icc t₀ T → Ω → ℝ}
    (hM_mart : MeasureTheory.Martingale M ℱ P)
    (hM_rc : ∀ ω : Ω, IsRightContinuous (fun t : Set.Icc t₀ T ↦ M t ω))
    {C : ℝ} (hM_bdd : ∀ (t : Set.Icc t₀ T) (ω : Ω), |M t ω| ≤ C)
    {τ : Ω → Set.Icc t₀ T}
    (hτ : MeasureTheory.IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop (Set.Icc t₀ T)))) :
    ∫ ω, M (τ ω) ω ∂P = ∫ ω, M ⟨t₀, Set.left_mem_Icc.mpr ht₀⟩ ω ∂P := by
  let tT : Set.Icc t₀ T := ⟨T, Set.right_mem_Icc.mpr ht₀⟩
  let tStart : Set.Icc t₀ T := ⟨t₀, Set.left_mem_Icc.mpr ht₀⟩
  have : Nonempty (Set.Icc t₀ T) := ⟨tStart⟩
  have hae (n : ℕ) : (fun ω : Ω ↦ M (dyadicApproxTime ht₀ n (τ ω)) ω) =ᵐ[P]
      P[M tT | (isStoppingTime_dyadicApproxTime ht₀ hτ n).measurableSpace] := by
    have hle_T : ∀ ω : Ω, (dyadicApproxTime ht₀ n (τ ω) : WithTop (Set.Icc t₀ T)) ≤ tT :=
      fun ω ↦ WithTop.coe_le_coe.mpr (dyadicApproxTime ht₀ n (τ ω)).2.2
    exact hM_mart.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (isStoppingTime_dyadicApproxTime ht₀ hτ n) hle_T (countable_range_dyadicApproxTime ht₀ τ n)
  have hint_const (n : ℕ) :
      ∫ ω, M (dyadicApproxTime ht₀ n (τ ω)) ω ∂P = ∫ ω, M tStart ω ∂P := by
    rw [integral_congr_ae (hae n),
      integral_condExp (isStoppingTime_dyadicApproxTime ht₀ hτ n).measurableSpace_le]
    simpa [setIntegral_univ] using
      (hM_mart.setIntegral_eq (show tStart ≤ tT from ht₀) MeasurableSet.univ).symm
  have htendsto : Tendsto (fun n : ℕ ↦ ∫ ω, M (dyadicApproxTime ht₀ n (τ ω)) ω ∂P) atTop
      (𝓝 (∫ ω, M (τ ω) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ ((stronglyMeasurable_condExp
        (m := (isStoppingTime_dyadicApproxTime ht₀ hτ n).measurableSpace)
        (μ := P) (f := M tT)).mono
        (isStoppingTime_dyadicApproxTime ht₀ hτ n).measurableSpace_le).aestronglyMeasurable.congr
        (hae n).symm)
      (integrable_const C)
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hM_bdd _ ω)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine (continuousWithinAt_Ioi_iff_Ici.mp (hM_rc ω (τ ω))).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr ?_,
      Filter.Eventually.of_forall fun n ↦ le_dyadicApproxTime ht₀ n (τ ω)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ Subtype.coe_le_coe.mpr (le_dyadicApproxTime ht₀ n (τ ω)))
      (fun n ↦ dyadicApproxTime_le_add ht₀ n (τ ω))
    simpa using (tendsto_const_nhds (x := (τ ω : ℝ))).add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  simp_rw [hint_const] at htendsto
  exact tendsto_nhds_unique htendsto tendsto_const_nhds

end OptionalSampling

/-! ### 5. Feedback Strategies, Strategies with Memory, and Stopping Rules -/

section StrategiesAndRules

/-- A feedback strategy $u : [0, T] \times S \to U$ is measurable in time for every state
$i \in S$ (Definitions 2.1 & 2.3, `th39_markov_stopping_e.tex`). -/
def IsFeedbackStrategy (S U : Type*) [MeasurableSpace U] (T : ℝ)
    (u : Set.Icc (0 : ℝ) T → S → U) : Prop :=
  ∀ i : S, Measurable (fun t : Set.Icc (0 : ℝ) T ↦ u t i)

lemma isFeedbackStrategy_def {S U : Type*} [MeasurableSpace U] {T : ℝ}
    {u : Set.Icc (0 : ℝ) T → S → U} :
    IsFeedbackStrategy S U T u ↔ ∀ i : S, Measurable (fun t : Set.Icc (0 : ℝ) T ↦ u t i) :=
  Iff.rfl

/-- A strategy with memory $\alpha : [t_0, T] \times D([t_0, T], S) \to U$ on $[t_0, T]$ is a
$\mathbb{F}_{t_0}$-progressively measurable process
(Definition 2.4, `th39_markov_stopping_e.tex`). -/
def IsMemoryStrategy (S U : Type*) [Fintype S]
    [MeasurableSpace U] (T t₀ : ℝ) (α : Set.Icc t₀ T → CadlagPath S T t₀ → U) : Prop :=
  MeasureTheory.IsProgressive (pathFiltration S T t₀) α

lemma isMemoryStrategy_def {S U : Type*} [Fintype S]
    [MeasurableSpace U] {T t₀ : ℝ} {α : Set.Icc t₀ T → CadlagPath S T t₀ → U} :
    IsMemoryStrategy S U T t₀ α ↔ MeasureTheory.IsProgressive (pathFiltration S T t₀) α :=
  Iff.rfl

/-- The strategy with memory $\alpha[u](t, \omega) = u(t, \omega(t))$ induced by a feedback
strategy $u$ on $[t_0, T]$
(Section 2, `th39_markov_stopping_e.tex`). -/
def memoryOfFeedback {S U : Type*} {T : ℝ} (u : Set.Icc (0 : ℝ) T → S → U)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (t : Set.Icc t₀ T) (ω : CadlagPath S T t₀) : U :=
  u ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩ (ω t)

@[simp, grind =]
lemma memoryOfFeedback_apply {S U : Type*} {T : ℝ} (u : Set.Icc (0 : ℝ) T → S → U)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (t : Set.Icc t₀ T) (ω : CadlagPath S T t₀) :
    memoryOfFeedback u ht₀ t ω = u ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩ (ω t) := rfl

private def clampToIic {t₀ T : ℝ} (t : Set.Icc t₀ T) (r : ℝ≥0) : Set.Icc t₀ T :=
  ⟨max t₀ (min t.1 (r : ℝ)),
    ⟨le_max_left _ _, max_le (t.2.1.trans t.2.2) ((min_le_left _ _).trans t.2.2)⟩⟩

private lemma clampToIic_le {t₀ T : ℝ} (t : Set.Icc t₀ T) (r : ℝ≥0) :
    clampToIic t r ≤ t :=
  max_le t.2.1 (min_le_left _ _)

private lemma monotone_clampToIic {t₀ T : ℝ} (t : Set.Icc t₀ T) :
    Monotone (clampToIic t) := fun _ _ h ↦
  max_le_max_left t₀ (min_le_min_left t.1 (NNReal.coe_le_coe.mpr h))

private lemma continuous_clampToIic {t₀ T : ℝ} (t : Set.Icc t₀ T) :
    Continuous (clampToIic t) := by
  unfold clampToIic
  fun_prop

private lemma measurable_jointEvalPath_top {S : Type*} [Fintype S]
    {T t₀ : ℝ} (ht₀ : 0 ≤ t₀) (t : Set.Icc t₀ T) :
    @Measurable (Set.Iic t × CadlagPath S T t₀) S
      (Subtype.instMeasurableSpace.prod (pathFiltration S T t₀ t)) ⊤
      (fun p ↦ p.2 p.1.1) := by
  let ℱc : MeasureTheory.Filtration ℝ≥0 (@CadlagPath.instMeasurableSpace S _ T t₀) :=
    MeasureTheory.Filtration.const ℝ≥0 (pathFiltration S T t₀ t) ((pathFiltration S T t₀).le t)
  let X : ℝ≥0 → CadlagPath S T t₀ → ℝ := fun r ω ↦ stateToReal (ω (clampToIic t r))
  have hX_adapt : MeasureTheory.Adapted ℱc X := by
    intro r
    have hmeas_r : Measurable[pathFiltration S T t₀ (clampToIic t r)]
        (fun ω : CadlagPath S T t₀ ↦ stateToReal (ω (clampToIic t r))) := by
      intro B _
      change MeasurableSet[pathFiltration S T t₀ (clampToIic t r)]
        ((fun ω : CadlagPath S T t₀ ↦ ω (clampToIic t r)) ⁻¹' (stateToReal ⁻¹' B))
      exact (measurable_evalPath_top_of_le (le_rfl : clampToIic t r ≤ clampToIic t r)) True.intro
    exact hmeas_r.mono ((pathFiltration S T t₀).mono (clampToIic_le t r)) le_rfl
  have hX_rc : ∀ ω : CadlagPath S T t₀, IsRightContinuous (fun r : ℝ≥0 ↦ X r ω) := by
    intro ω
    have hcomp := isCadlag_comp_strictMono_continuous (tZ := ⊥) (f := ω) ω.cadlag
      (fun _ _ h ↦ h) (by fun_prop)
    have hrc_path : IsRightContinuous (fun s : Set.Icc t₀ T ↦ stateToReal (ω s)) :=
      (isCadlag_discrete_comp hcomp stateToReal).1
    intro r
    have h1 : ContinuousWithinAt (fun s : Set.Icc t₀ T ↦ stateToReal (ω s))
        (Set.Ici (clampToIic t r)) (clampToIic t r) :=
      continuousWithinAt_Ioi_iff_Ici.mp (hrc_path (clampToIic t r))
    have h2 : Tendsto (clampToIic t) (𝓝[>] r) (𝓝[Set.Ici (clampToIic t r)] (clampToIic t r)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_clampToIic t).continuousAt.continuousWithinAt
        (eventually_nhdsWithin_of_forall fun _ h ↦ monotone_clampToIic t (le_of_lt h))
    exact Filter.Tendsto.comp (g := fun s : Set.Icc t₀ T ↦ stateToReal (ω s)) h1 h2
  have hX_prog := hX_adapt.isProgressive_of_isRightContinuous hX_rc
  let Tnn : ℝ≥0 := Real.toNNReal t.1
  have hprog_T := hX_prog Tnn
  let embed : Set.Iic t × CadlagPath S T t₀ → Set.Iic Tnn × CadlagPath S T t₀ := fun p ↦
    (⟨Real.toNNReal p.1.1.1, Real.toNNReal_le_toNNReal p.1.2⟩, p.2)
  have hcont_toNNReal : Continuous Real.toNNReal :=
    Continuous.subtype_mk (continuous_id.max continuous_const) _
  have hcont_nn_fst : Continuous (fun s : Set.Iic t ↦ Real.toNNReal s.1.1) :=
    Continuous.comp hcont_toNNReal (continuous_subtype_val.comp continuous_subtype_val)
  have hm_fst : @Measurable (Set.Iic t × CadlagPath S T t₀) (Set.Iic t)
      (Subtype.instMeasurableSpace.prod (pathFiltration S T t₀ t)) Subtype.instMeasurableSpace
      Prod.fst :=
    @measurable_fst (Set.Iic t) (CadlagPath S T t₀)
      Subtype.instMeasurableSpace (pathFiltration S T t₀ t)
  have hembed_fst : @Measurable (Set.Iic t × CadlagPath S T t₀) (Set.Iic Tnn)
      (Subtype.instMeasurableSpace.prod (pathFiltration S T t₀ t)) Subtype.instMeasurableSpace
      (fun p ↦ ⟨Real.toNNReal p.1.1.1, Real.toNNReal_le_toNNReal p.1.2⟩) :=
    Measurable.subtype_mk (Measurable.comp (Continuous.measurable hcont_nn_fst) hm_fst)
  have hembed : @Measurable (Set.Iic t × CadlagPath S T t₀)
      (Set.Iic Tnn × CadlagPath S T t₀)
      (Subtype.instMeasurableSpace.prod (pathFiltration S T t₀ t))
      (Subtype.instMeasurableSpace.prod (ℱc Tnn)) embed :=
    Measurable.prodMk hembed_fst measurable_snd
  have hcomp_raw := hprog_T.comp hembed
  have hfun_eq : (fun q : Set.Iic Tnn × CadlagPath S T t₀ ↦ X q.1.1 q.2) ∘ embed =
      (fun p : Set.Iic t × CadlagPath S T t₀ ↦ stateToReal (p.2 p.1.1)) := by
    ext ⟨s, ω⟩
    have hs_nonneg : 0 ≤ s.1.1 := le_trans ht₀ s.1.2.1
    have hclamp : clampToIic t (Real.toNNReal s.1.1) = s.1 := by
      ext
      simp only [clampToIic, Real.coe_toNNReal s.1.1 hs_nonneg, min_eq_right s.2,
        max_eq_right s.1.2.1]
    dsimp only [Function.comp_def, X, embed]
    rw [hclamp]
  have hcomp : @Measurable (Set.Iic t × CadlagPath S T t₀) ℝ
      (Subtype.instMeasurableSpace.prod (pathFiltration S T t₀ t)) inferInstance
      (fun p ↦ stateToReal (p.2 p.1.1)) := hfun_eq ▸ hcomp_raw
  intro A _
  have hpre : (fun p : Set.Iic t × CadlagPath S T t₀ ↦ p.2 p.1.1) ⁻¹' A =
      (fun p : Set.Iic t × CadlagPath S T t₀ ↦ stateToReal (p.2 p.1.1)) ⁻¹'
        (stateToReal '' A) := by
    ext p
    simp [stateToReal_injective.mem_set_image]
  rw [hpre]
  exact hcomp (Set.toFinite _).isClosed.measurableSet

/-- Every feedback strategy induces a progressively measurable strategy with memory
$\alpha[u](t, \omega) = u(t, \omega(t))$
(Section 2, `th39_markov_stopping_e.tex`). -/
theorem IsFeedbackStrategy.isMemoryStrategy_memoryOfFeedback
    {S U : Type*} [Fintype S]
    [MeasurableSpace U]
    {T t₀ : ℝ} (ht₀ : 0 ≤ t₀) {u : Set.Icc (0 : ℝ) T → S → U}
    (hu : IsFeedbackStrategy S U T u) :
    IsMemoryStrategy S U T t₀ (memoryOfFeedback u ht₀) := by
  unfold IsMemoryStrategy MeasureTheory.IsProgressive
  intro t B hB
  let evalJ : Set.Iic t × CadlagPath S T t₀ → S := fun p ↦ p.2 p.1.1
  have hevalJ : ∀ A : Set S,
      MeasurableSet[Subtype.instMeasurableSpace.prod (pathFiltration S T t₀ t)]
        (evalJ ⁻¹' A) := fun _ ↦ measurable_jointEvalPath_top ht₀ t True.intro
  have heq : (fun p : Set.Iic t × CadlagPath S T t₀ ↦ memoryOfFeedback u ht₀ p.1.1 p.2) ⁻¹' B =
      ⋃ i : S, ({p : Set.Iic t × CadlagPath S T t₀ | evalJ p = i} ∩
        {p : Set.Iic t × CadlagPath S T t₀ |
          u ⟨p.1.1.1, le_trans ht₀ p.1.1.2.1, p.1.1.2.2⟩ i ∈ B}) := by
    ext p
    simp only [mem_preimage, memoryOfFeedback_apply, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
      exists_eq_left', evalJ]
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.inter ?_ ?_
  · exact hevalJ {i}
  · have hm_fst : @Measurable (Set.Iic t × CadlagPath S T t₀) (Set.Iic t)
        (Subtype.instMeasurableSpace.prod (pathFiltration S T t₀ t)) Subtype.instMeasurableSpace
        Prod.fst :=
      @measurable_fst (Set.Iic t) (CadlagPath S T t₀)
        Subtype.instMeasurableSpace (pathFiltration S T t₀ t)
    have hproj : @Measurable (Set.Iic t × CadlagPath S T t₀) (Set.Icc (0 : ℝ) T)
        (Subtype.instMeasurableSpace.prod (pathFiltration S T t₀ t)) inferInstance
        (fun p ↦ ⟨p.1.1.1, le_trans ht₀ p.1.1.2.1, p.1.1.2.2⟩) :=
      Measurable.subtype_mk
        (Measurable.comp
          (Continuous.measurable (Continuous.comp continuous_subtype_val continuous_subtype_val))
          hm_fst)
    exact (hu i).comp hproj hB

/-- A stopping rule $\vartheta : [0, T] \times S \to \{0, 1\}$ is càdlàg in time for every state
$i \in S$ (Definition 2.2, `th39_markov_stopping_e.tex`). -/
def IsStoppingRule (S : Type*) (T : ℝ) (ϑ : Set.Icc (0 : ℝ) T → S → Bool) : Prop :=
  ∀ i : S, IsCadlag (fun t : Set.Icc (0 : ℝ) T ↦ ϑ t i)

lemma isStoppingRule_def {S : Type*} {T : ℝ} {ϑ : Set.Icc (0 : ℝ) T → S → Bool} :
    IsStoppingRule S T ϑ ↔ ∀ i : S, IsCadlag (fun t : Set.Icc (0 : ℝ) T ↦ ϑ t i) :=
  Iff.rfl

/-- Real-valued hitting-time set $\{r \in [t_0, T] : \vartheta(r, \omega(r)) = 1\} \cup \{T\}$. -/
def ruleHitRealSet {S : Type*} {T : ℝ} (ϑ : Set.Icc (0 : ℝ) T → S → Bool)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ω : CadlagPath S T t₀) : Set ℝ :=
  {r : ℝ | ∃ (h1 : t₀ ≤ r) (h2 : r ≤ T),
    ϑ ⟨r, le_trans ht₀ h1, h2⟩ (ω ⟨r, h1, h2⟩) = true} ∪ {T}

lemma bddBelow_ruleHitRealSet {S : Type*} {T : ℝ} (ϑ : Set.Icc (0 : ℝ) T → S → Bool)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (ω : CadlagPath S T t₀) :
    BddBelow (ruleHitRealSet ϑ ht₀ ω) := by
  refine ⟨t₀, ?_⟩
  rintro r (⟨h1, _, _⟩ | rfl)
  · exact h1
  · exact ht₀T

/-- The stopping time $\bar{\tau}_{t_0}[\vartheta](\omega) = \inf(\{t \in [t_0, T] :
\vartheta(t, \omega(t)) = 1\} \cup \{T\})$ associated with a stopping rule $\vartheta$
(Section 2, `th39_markov_stopping_e.tex`). -/
noncomputable def ruleStoppingTime {S : Type*} {T : ℝ}
    (ϑ : Set.Icc (0 : ℝ) T → S → Bool) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (ω : CadlagPath S T t₀) : Set.Icc t₀ T :=
  ⟨sInf (ruleHitRealSet ϑ ht₀ ω),
    ⟨le_csInf ⟨T, Or.inr rfl⟩ fun r hr ↦ by
      rcases hr with ⟨h1, _, _⟩ | rfl
      · exact h1
      · exact ht₀T,
     csInf_le (bddBelow_ruleHitRealSet ϑ ht₀ ht₀T ω) (Or.inr rfl)⟩⟩

lemma ruleStoppingTime_le_of_eq_true {S : Type*} {T : ℝ}
    (ϑ : Set.Icc (0 : ℝ) T → S → Bool) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (ω : CadlagPath S T t₀) {t : Set.Icc t₀ T}
    (ht : ϑ ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩ (ω t) = true) :
    ruleStoppingTime ϑ ht₀ ht₀T ω ≤ t :=
  csInf_le (bddBelow_ruleHitRealSet ϑ ht₀ ht₀T ω) (Or.inl ⟨t.2.1, t.2.2, ht⟩)

private lemma isRightContinuous_evalRule {S : Type*} {T : ℝ}
    {ϑ : Set.Icc (0 : ℝ) T → S → Bool} (hϑ : IsStoppingRule S T ϑ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ω : CadlagPath S T t₀) (t : Set.Icc t₀ T) :
    ∃ δ > 0, ∀ s : Set.Icc t₀ T, t ≤ s → s.1 < t.1 + δ →
      ϑ ⟨s.1, le_trans ht₀ s.2.1, s.2.2⟩ (ω s) =
        ϑ ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩ (ω t) := by
  obtain ⟨hrc1, _⟩ := ω.cadlag
  have h1 : ∀ᶠ s in 𝓝[>] t, ω s = ω t := by
    change ({ω t} : Set S) ∈ Filter.map (⇑ω) (𝓝[>] t)
    exact hrc1 t (@IsOpen.mem_nhds S ⊥ _ ({ω t} : Set S) trivial rfl)
  obtain ⟨hrc2, _⟩ := hϑ (ω t)
  have hinc : Tendsto (fun s : Set.Icc t₀ T ↦ (⟨s.1, le_trans ht₀ s.2.1, s.2.2⟩ : Set.Icc 0 T))
      (𝓝[>] t) (𝓝[>] ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by fun_prop : Continuous fun s : Set.Icc t₀ T ↦
        (⟨s.1, le_trans ht₀ s.2.1, s.2.2⟩ : Set.Icc 0 T)).continuousAt.continuousWithinAt
      (eventually_nhdsWithin_of_forall fun _ hs ↦ hs)
  have h2 : ∀ᶠ s in 𝓝[>] t,
      ϑ ⟨s.1, le_trans ht₀ s.2.1, s.2.2⟩ (ω t) = ϑ ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩ (ω t) :=
    (Filter.Tendsto.comp (hrc2 ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩) hinc)
      ((isOpen_discrete ({ϑ ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩ (ω t)} : Set Bool)).mem_nhds rfl)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1 h2
  rcases h1 with ⟨δ₁, hδ₁, h1_prop⟩
  rcases h2 with ⟨δ₂, hδ₂, h2_prop⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hts hs_lt ↦ ?_⟩
  rcases eq_or_lt_of_le hts with rfl | hlt
  · rfl
  · have hdist : dist s t < min δ₁ δ₂ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt))]
      linarith
    have hs1 : ω s = ω t := h1_prop (hdist.trans_le (min_le_left _ _)) hlt
    have hs2 : ϑ ⟨s.1, le_trans ht₀ s.2.1, s.2.2⟩ (ω t) =
        ϑ ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩ (ω t) :=
      h2_prop (hdist.trans_le (min_le_right _ _)) hlt
    rw [hs1, hs2]

/-- If $\vartheta$ is a càdlàg stopping rule and hits `true` at some time in $[t_0, T]$, then
$\vartheta(\bar{\tau}_{t_0}[\vartheta](\omega), \omega(\bar{\tau}_{t_0}[\vartheta](\omega))) =
\mathrm{true}$. -/
theorem IsStoppingRule.apply_ruleStoppingTime_eq_true {S : Type*} {T : ℝ}
    {ϑ : Set.Icc (0 : ℝ) T → S → Bool} (hϑ : IsStoppingRule S T ϑ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (ω : CadlagPath S T t₀)
    (hex : ∃ t : Set.Icc t₀ T, ϑ ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩ (ω t) = true) :
    let τ := ruleStoppingTime ϑ ht₀ ht₀T ω
    ϑ ⟨τ.1, le_trans ht₀ τ.2.1, τ.2.2⟩ (ω τ) = true := by
  intro τ
  let tT : Set.Icc t₀ T := ⟨T, Set.right_mem_Icc.mpr ht₀T⟩
  have hτ_le_T : τ ≤ tT := τ.2.2
  rcases eq_or_lt_of_le hτ_le_T with hτ_eq | hτ_lt
  · rcases hex with ⟨t, ht⟩
    have ht_eq : t = τ := le_antisymm (hτ_eq ▸ t.2.2)
      (ruleStoppingTime_le_of_eq_true ϑ ht₀ ht₀T ω ht)
    rwa [← ht_eq]
  · rcases isRightContinuous_evalRule hϑ ht₀ ω τ with ⟨δ, hδ, hδ_eq⟩
    let ε : ℝ := min δ (T - τ.1)
    have hε : 0 < ε := lt_min hδ (sub_pos.mpr hτ_lt)
    have hnot_lb : ¬ ∀ r ∈ ruleHitRealSet ϑ ht₀ ω, τ.1 + ε ≤ r := by
      intro hlb
      have hle : τ.1 + ε ≤ sInf (ruleHitRealSet ϑ ht₀ ω) := le_csInf ⟨T, Or.inr rfl⟩ hlb
      exact absurd hle (not_le_of_gt (lt_add_of_pos_right (sInf (ruleHitRealSet ϑ ht₀ ω)) hε))
    push Not at hnot_lb
    rcases hnot_lb with ⟨r, hr_mem, hr_lt⟩
    rcases hr_mem with ⟨h1, h2, hr_true⟩ | hr_eq
    · let s : Set.Icc t₀ T := ⟨r, h1, h2⟩
      have hs_ge : τ ≤ s := csInf_le (bddBelow_ruleHitRealSet ϑ ht₀ ht₀T ω)
        (Or.inl ⟨h1, h2, hr_true⟩)
      rw [← hδ_eq s hs_ge (hr_lt.trans_le (add_le_add_right (min_le_left _ _) τ.1))]
      exact hr_true
    · exfalso
      rw [hr_eq] at hr_lt
      have : T < τ.1 + (T - τ.1) := hr_lt.trans_le (add_le_add_right (min_le_right _ _) τ.1)
      linarith

/-- Every càdlàg stopping rule $\vartheta \in \mathcal{T}_{\mathrm{fb}}$ induces an
$\mathbb{F}_{t_0}$-stopping time $\bar{\tau}_{t_0}[\vartheta] \in \mathcal{T}_{t_0}$
(Section 2, `th39_markov_stopping_e.tex`). -/
theorem IsStoppingRule.isHorizonStoppingTime_ruleStoppingTime
    {S : Type*} [Fintype S] {T : ℝ}
    {ϑ : Set.Icc (0 : ℝ) T → S → Bool} (hϑ : IsStoppingRule S T ϑ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) :
    IsHorizonStoppingTime S T t₀ (ruleStoppingTime ϑ ht₀ ht₀T) := by
  rw [isHorizonStoppingTime_iff]
  intro t
  rcases eq_or_lt_of_le t.2.2 with ht_eq | ht_lt
  · have huniv : {ω : CadlagPath S T t₀ | ruleStoppingTime ϑ ht₀ ht₀T ω ≤ t} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      change (ruleStoppingTime ϑ ht₀ ht₀T ω).1 ≤ t.1
      rw [ht_eq]
      exact (ruleStoppingTime ϑ ht₀ ht₀T ω).2.2
    rw [huniv]
    exact MeasurableSet.univ
  · have heq : {ω : CadlagPath S T t₀ | ruleStoppingTime ϑ ht₀ ht₀T ω ≤ t} =
        {ω : CadlagPath S T t₀ | ϑ ⟨t.1, le_trans ht₀ t.2.1, t.2.2⟩ (ω t) = true} ∪
          ⋃ (q : ℚ) (hq1 : t₀ ≤ (q : ℝ)) (hq2 : (q : ℝ) < t.1),
            {ω : CadlagPath S T t₀ |
              ϑ ⟨(q : ℝ), le_trans ht₀ hq1, hq2.le.trans t.2.2⟩
                (ω ⟨(q : ℝ), hq1, hq2.le.trans t.2.2⟩) = true} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union, mem_iUnion]
      refine ⟨fun hτ_le ↦ ?_, ?_⟩
      · have hex : ∃ s : Set.Icc t₀ T,
            ϑ ⟨s.1, le_trans ht₀ s.2.1, s.2.2⟩ (ω s) = true := by
          by_contra! hnone
          have hsub : ruleHitRealSet ϑ ht₀ ω = {T} := by
            ext r
            simp only [ruleHitRealSet, mem_union, mem_ofPred_eq, mem_singleton_iff,
              or_iff_right_iff_imp]
            rintro ⟨h1, h2, hr⟩
            exact (hnone ⟨r, h1, h2⟩ hr).elim
          have hτ_val : (ruleStoppingTime ϑ ht₀ ht₀T ω).1 = T := by
            simp only [ruleStoppingTime, hsub, csInf_singleton]
          have hT_le : T ≤ t.1 := hτ_val.symm.trans_le (Subtype.coe_le_coe.mpr hτ_le)
          linarith
        have htrue := hϑ.apply_ruleStoppingTime_eq_true ht₀ ht₀T ω hex
        dsimp only at htrue
        rcases eq_or_lt_of_le hτ_le with h_eq | h_lt
        · left; rwa [← h_eq]
        · right
          rcases isRightContinuous_evalRule hϑ ht₀ ω (ruleStoppingTime ϑ ht₀ ht₀T ω) with
            ⟨δ, hδ, hδ_eq⟩
          rcases exists_rat_btwn (lt_min (show (ruleStoppingTime ϑ ht₀ ht₀T ω).1 < t.1 from h_lt)
            (lt_add_of_pos_right (ruleStoppingTime ϑ ht₀ ht₀T ω).1 hδ)) with ⟨q, hq_gt, hq_lt⟩
          have hq1 : t₀ ≤ (q : ℝ) := (ruleStoppingTime ϑ ht₀ ht₀T ω).2.1.trans hq_gt.le
          have hq2 : (q : ℝ) < t.1 := hq_lt.trans_le (min_le_left _ _)
          let qI : Set.Icc t₀ T := ⟨(q : ℝ), hq1, hq2.le.trans t.2.2⟩
          refine ⟨q, hq1, hq2, ?_⟩
          rw [hδ_eq qI hq_gt.le (hq_lt.trans_le (min_le_right _ _))]
          exact htrue
      · rintro (ht_true | ⟨q, hq1, hq2, hq_true⟩)
        · exact ruleStoppingTime_le_of_eq_true ϑ ht₀ ht₀T ω ht_true
        · exact (ruleStoppingTime_le_of_eq_true ϑ ht₀ ht₀T ω hq_true).trans
            (Subtype.coe_le_coe.mp
              (show (⟨(q : ℝ), hq1, hq2.le.trans t.2.2⟩ : Set.Icc t₀ T).1 ≤ t.1 from hq2.le))
    rw [heq]
    have hmeas_at : ∀ (s : Set.Icc t₀ T) (hst : s ≤ t),
        MeasurableSet[pathFiltration S T t₀ t]
          {ω : CadlagPath S T t₀ | ϑ ⟨s.1, le_trans ht₀ s.2.1, s.2.2⟩ (ω s) = true} := by
      intro s hst
      have hpre : {ω : CadlagPath S T t₀ | ϑ ⟨s.1, le_trans ht₀ s.2.1, s.2.2⟩ (ω s) = true} =
          (fun ω : CadlagPath S T t₀ ↦ ω s) ⁻¹'
            {i : S | ϑ ⟨s.1, le_trans ht₀ s.2.1, s.2.2⟩ i = true} := rfl
      rw [hpre]
      exact measurable_evalPath_top_of_le hst True.intro
    refine (hmeas_at t le_rfl).union (MeasurableSet.iUnion fun q ↦
      MeasurableSet.iUnion fun hq1 ↦ MeasurableSet.iUnion fun hq2 ↦ ?_)
    exact hmeas_at ⟨(q : ℝ), hq1, hq2.le.trans t.2.2⟩ hq2.le

end StrategiesAndRules

end Papers.arxiv_2208_03701
