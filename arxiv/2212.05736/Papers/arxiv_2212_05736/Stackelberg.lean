module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of mean
field type control system with major agent", arXiv:2212.05736 (v1),
https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import Papers.arxiv_2212_05736.Trajectories

/-!
# Stackelberg Game with Mean Field Type Dynamics and Major Agent

This module formalizes Section 7 of Yurii Averboukh,
*"Stability analysis of mean field type control system with major agent"* (`arXiv:2212.05736v1`),
establishing the existence of a Stackelberg equilibrium when the leader selects a relaxed control
$\zeta \in \mathcal{V}$ for the major agent and the follower selects a control distribution
$\alpha \in \mathcal{A}[m_0]$ for the minor agents:

1. **Terminal payoffs and follower best response**:
   `leaderPayoff` ($\Sigma_L(\alpha, \zeta) = \sigma_L(m(T), y(T))$),
   `followerPayoff` ($\Sigma_F(\alpha, \zeta) = \sigma_F(m(T), y(T))$), and
   `followerBestResponse` ($\mathscr{O}[\zeta] = \mathrm{Argmax}\{\Sigma_F(\alpha, \zeta) :
   \alpha \in \mathcal{A}[m_0]\}$).
2. **Stackelberg equilibrium (Definition 7.1)**:
   `IsStackelbergSolution` ($\alpha^* \in \mathscr{O}[\zeta^*]$ and
   $\Sigma_L(\alpha^*, \zeta^*) \ge \max_{\alpha \in \mathscr{O}[\zeta]} \Sigma_L(\alpha, \zeta)$
   for all $\zeta \in \mathcal{V}$, with the inner maximum attained).
3. **Existence theorem (Theorem 7.2)**:
   `exists_stackelbergSolution`, proved from compactness of $\mathcal{V}$ and $\mathcal{A}[m_0]$
   together with Berge's Maximum Theorem (`MeasureTheory.argmaxCorrespondence_nonempty`,
   `MeasureTheory.isCompact_argmaxCorrespondence`,
   `MeasureTheory.upperHemicontinuous_argmaxCorrespondence`) and upper semicontinuity of the
   induced leader value function on the compact nonempty space $\mathcal{V}$.

## Main declarations

* `leaderPayoff`, `followerPayoff`: terminal payoff functionals $\Sigma_L$ and $\Sigma_F$.
* `followerBestResponse`: argmax best-response correspondence $\mathscr{O}[\zeta]$.
* `IsStackelbergSolution`: Stackelberg equilibrium predicate (Definition 7.1).
* `leaderValue`, `upperSemicontinuous_leaderValue`: leader value function over follower
  best responses and its upper semicontinuity.
* `exists_stackelbergSolution`: existence of a Stackelberg equilibrium (Theorem 7.2).

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Section 7: `leaderPayoff`, `followerPayoff`,
  `followerBestResponse`.
* Definition 7.1: `IsStackelbergSolution`.
* Theorem 7.2: `exists_stackelbergSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section PayoffsAndBestResponse

variable {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ} {U V : Type*}
  [MeasurableSpace U] [MeasurableSpace V]
  {m₀ : WassSpace p d}

/-- Leader terminal payoff functional
$\Sigma_L(\alpha, \zeta) = \sigma_L(m(T), y(T))$ evaluated along the motion
$(m(\cdot), y(\cdot)) = X(\alpha, \zeta)$. -/
def leaderPayoff
    (σL : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) : ℝ :=
  σL ((X α ζ).1 ⟨T, ⟨hT.le, le_rfl⟩⟩) ((X α ζ).2 ⟨T, ⟨hT.le, le_rfl⟩⟩)

/-- Definitional formula for `leaderPayoff`. -/
theorem leaderPayoff_def
    (σL : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d') :
    leaderPayoff hT σL X = fun α ζ ↦
      σL ((X α ζ).1 ⟨T, ⟨hT.le, le_rfl⟩⟩) ((X α ζ).2 ⟨T, ⟨hT.le, le_rfl⟩⟩) := by
  unfold leaderPayoff; rfl

/-- Pointwise evaluation formula for `leaderPayoff`. -/
@[simp, grind =]
theorem leaderPayoff_apply
    (σL : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    leaderPayoff hT σL X α ζ =
      σL ((X α ζ).1 ⟨T, ⟨hT.le, le_rfl⟩⟩) ((X α ζ).2 ⟨T, ⟨hT.le, le_rfl⟩⟩) := by
  unfold leaderPayoff; rfl

/-- Follower terminal payoff functional
$\Sigma_F(\alpha, \zeta) = \sigma_F(m(T), y(T))$ evaluated along the motion
$(m(\cdot), y(\cdot)) = X(\alpha, \zeta)$. -/
def followerPayoff
    (σF : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) : ℝ :=
  σF ((X α ζ).1 ⟨T, ⟨hT.le, le_rfl⟩⟩) ((X α ζ).2 ⟨T, ⟨hT.le, le_rfl⟩⟩)

/-- Definitional formula for `followerPayoff`. -/
theorem followerPayoff_def
    (σF : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d') :
    followerPayoff hT σF X = fun α ζ ↦
      σF ((X α ζ).1 ⟨T, ⟨hT.le, le_rfl⟩⟩) ((X α ζ).2 ⟨T, ⟨hT.le, le_rfl⟩⟩) := by
  unfold followerPayoff; rfl

/-- Pointwise evaluation formula for `followerPayoff`. -/
@[simp, grind =]
theorem followerPayoff_apply
    (σF : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d')
    (α : MinorControlDist T p d U m₀) (ζ : RelaxedControl T V) :
    followerPayoff hT σF X α ζ =
      σF ((X α ζ).1 ⟨T, ⟨hT.le, le_rfl⟩⟩) ((X α ζ).2 ⟨T, ⟨hT.le, le_rfl⟩⟩) := by
  unfold followerPayoff; rfl

/-- Follower best-response correspondence
$\mathscr{O}[\zeta] = \mathrm{Argmax}\{\Sigma_F(\alpha, \zeta) : \alpha \in \mathcal{A}[m_0]\}$.
-/
def followerBestResponse
    (σF : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d')
    (ζ : RelaxedControl T V) : Set (MinorControlDist T p d U m₀) :=
  MeasureTheory.argmaxCorrespondence
    (fun _ : RelaxedControl T V ↦ (Set.univ : Set (MinorControlDist T p d U m₀)))
    (fun ζ' α ↦ followerPayoff hT σF X α ζ') ζ

/-- Definitional formula for `followerBestResponse`. -/
theorem followerBestResponse_def
    (σF : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d')
    (ζ : RelaxedControl T V) :
    followerBestResponse hT σF X ζ =
      MeasureTheory.argmaxCorrespondence
        (fun _ : RelaxedControl T V ↦ (Set.univ : Set (MinorControlDist T p d U m₀)))
        (fun ζ' α ↦ followerPayoff hT σF X α ζ') ζ := by
  unfold followerBestResponse; rfl

/-- Membership characterization for `followerBestResponse`:
$\alpha \in \mathscr{O}[\zeta]$ if and only if $\alpha$ maximizes $\Sigma_F(\cdot, \zeta)$ over
$\mathcal{A}[m_0]$. -/
@[simp, grind =]
theorem mem_followerBestResponse_iff
    {σF : WassSpace p d → StateSpace d' → ℝ}
    {X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d'}
    {ζ : RelaxedControl T V} {α : MinorControlDist T p d U m₀} :
    α ∈ followerBestResponse hT σF X ζ ↔
      ∀ β : MinorControlDist T p d U m₀,
        followerPayoff hT σF X β ζ ≤ followerPayoff hT σF X α ζ := by
  rw [followerBestResponse_def, MeasureTheory.mem_argmaxCorrespondence_iff]
  simp [isMaxOn_iff]

/-- Definition 7.1: a pair $(\zeta^*, \alpha^*)$ forms a Stackelberg
solution if $\alpha^* \in \mathscr{O}[\zeta^*]$ and
$\Sigma_L(\alpha^*, \zeta^*) \ge \max_{\alpha \in \mathscr{O}[\zeta]} \Sigma_L(\alpha, \zeta)$
for every $\zeta \in \mathcal{V}$ (with the inner maximum attained on $\mathscr{O}[\zeta]$). -/
def IsStackelbergSolution
    (σF σL : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d')
    (ζStar : RelaxedControl T V) (αStar : MinorControlDist T p d U m₀) : Prop :=
  αStar ∈ followerBestResponse hT σF X ζStar ∧
  (∀ ζ : RelaxedControl T V,
    ∃ α₀ ∈ followerBestResponse hT σF X ζ,
      IsMaxOn (fun α ↦ leaderPayoff hT σL X α ζ) (followerBestResponse hT σF X ζ) α₀) ∧
  (∀ ζ : RelaxedControl T V, ∀ α ∈ followerBestResponse hT σF X ζ,
    leaderPayoff hT σL X α ζ ≤ leaderPayoff hT σL X αStar ζStar)

/-- Definitional formula for `IsStackelbergSolution`. -/
theorem isStackelbergSolution_def
    (σF σL : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d')
    (ζStar : RelaxedControl T V) (αStar : MinorControlDist T p d U m₀) :
    IsStackelbergSolution hT σF σL X ζStar αStar =
      (αStar ∈ followerBestResponse hT σF X ζStar ∧
      (∀ ζ : RelaxedControl T V,
        ∃ α₀ ∈ followerBestResponse hT σF X ζ,
          IsMaxOn (fun α ↦ leaderPayoff hT σL X α ζ) (followerBestResponse hT σF X ζ) α₀) ∧
      (∀ ζ : RelaxedControl T V, ∀ α ∈ followerBestResponse hT σF X ζ,
        leaderPayoff hT σL X α ζ ≤ leaderPayoff hT σL X αStar ζStar)) := by
  unfold IsStackelbergSolution; rfl

/-- Leader's induced value function
$V_L(\zeta) = \sup_{\alpha \in \mathscr{O}[\zeta]} \Sigma_L(\alpha, \zeta)$ over follower best
responses. -/
def leaderValue
    (σF σL : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d')
    (ζ : RelaxedControl T V) : ℝ :=
  MeasureTheory.correspondenceSup
    (followerBestResponse hT σF X) (fun ζ' α ↦ leaderPayoff hT σL X α ζ') ζ

/-- Definitional formula for `leaderValue`. -/
theorem leaderValue_def
    (σF σL : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d') :
    leaderValue hT σF σL X = fun ζ ↦
      sSup ((fun α ↦ leaderPayoff hT σL X α ζ) '' followerBestResponse hT σF X ζ) := by
  unfold leaderValue; rfl

/-- Pointwise evaluation formula for `leaderValue`. -/
@[simp, grind =]
theorem leaderValue_apply
    (σF σL : WassSpace p d → StateSpace d' → ℝ)
    (X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d')
    (ζ : RelaxedControl T V) :
    leaderValue hT σF σL X ζ =
      sSup ((fun α ↦ leaderPayoff hT σL X α ζ) '' followerBestResponse hT σF X ζ) := by
  unfold leaderValue; rfl

end PayoffsAndBestResponse

section StackelbergExistence

/-- A constant nonempty compact correspondence `x ↦ Set.univ` is a continuous correspondence. -/
private theorem isContinuousCorrespondence_const_univ (X A : Type*)
    [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A] [Nonempty A] :
    MeasureTheory.IsContinuousCorrespondence (fun _ : X ↦ (Set.univ : Set A)) := by
  refine ⟨fun _ ↦ Set.univ_nonempty, fun _ ↦ isCompact_univ,
    fun _ _ hs ↦ Filter.Eventually.of_forall fun _ ↦ hs,
    lowerHemicontinuous_iff.mpr fun _ ↦ lowerHemicontinuousAt_iff.mpr fun _ _ ⟨a, _, haU⟩ ↦ ?_⟩
  exact Filter.Eventually.of_forall fun _ ↦ ⟨a, trivial, haU⟩

/-- If `O : X → Set A` is upper hemicontinuous with nonempty compact values and `F : X → A → ℝ` is
jointly continuous, then `x ↦ correspondenceSup O F x` is upper semicontinuous. -/
private theorem upperSemicontinuous_correspondenceSup_of_uhc {X A : Type*}
    [TopologicalSpace X] [TopologicalSpace A] {O : X → Set A} {F : X → A → ℝ}
    (hO_ne : ∀ x, (O x).Nonempty) (hO_comp : ∀ x, IsCompact (O x))
    (hO_uhc : UpperHemicontinuous O) (hF : Continuous (Function.uncurry F)) :
    UpperSemicontinuous (MeasureTheory.correspondenceSup O F) := by
  intro x y hy
  set ε := y - MeasureTheory.correspondenceSup O F x
  have hε : 0 < ε := sub_pos.mpr hy
  have h_local : ∀ a : A, ∃ (Vx : Set X) (Ua : Set A), IsOpen Vx ∧ x ∈ Vx ∧ IsOpen Ua ∧
      (a ∈ O x → a ∈ Ua ∧ ∀ x' ∈ Vx, ∀ a' ∈ Ua,
        F x' a' < MeasureTheory.correspondenceSup O F x + ε / 2) := by
    intro a
    by_cases ha : a ∈ O x
    · have hle := MeasureTheory.le_correspondenceSup_of_mem (hO_comp x)
        (hF.comp (continuous_const.prodMk continuous_id)).continuousOn ha
      have hlt : Function.uncurry F (x, a) < MeasureTheory.correspondenceSup O F x + ε / 2 := by
        simpa using lt_of_le_of_lt hle (lt_add_of_pos_right _ (half_pos hε))
      have hnhds : Function.uncurry F ⁻¹'
          Set.Iio (MeasureTheory.correspondenceSup O F x + ε / 2) ∈ 𝓝 (x, a) :=
        hF.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
      obtain ⟨Vx, Ua, hVx, hx, hUa, haUa, hprod⟩ := mem_nhds_prod_iff'.mp hnhds
      refine ⟨Vx, Ua, hVx, hx, hUa, fun _ ↦ ⟨haUa, fun x' hx' a' ha' ↦ ?_⟩⟩
      exact hprod (Set.mk_mem_prod hx' ha')
    · exact ⟨Set.univ, Set.univ, isOpen_univ, Set.mem_univ x, isOpen_univ, fun h ↦ (ha h).elim⟩
  choose Vx Ua hVx_open hxVx hUa_open h_bound using h_local
  obtain ⟨b, hb_sub, hb_fin, hb_cover⟩ := (hO_comp x).elim_finite_subcover_image
    (fun a _ ↦ hUa_open a) (fun a ha ↦ Set.mem_biUnion ha (h_bound a ha).1)
  have hU_open : IsOpen (⋃ a ∈ b, Ua a) := _root_.isOpen_biUnion fun a _ ↦ hUa_open a
  have hV₀ : {x' : X | O x' ⊆ ⋃ a ∈ b, Ua a} ∈ 𝓝 x :=
    (hO_uhc.isOpen_subset_of_isOpen hU_open).mem_nhds hb_cover
  have hV_inter : (⋂ a ∈ b, Vx a) ∈ 𝓝 x :=
    (biInter_mem hb_fin).mpr fun a _ ↦ (hVx_open a).mem_nhds (hxVx a)
  filter_upwards [hV₀, hV_inter] with x' hx'₀ hx'₁
  have hle_r : MeasureTheory.correspondenceSup O F x' ≤
      MeasureTheory.correspondenceSup O F x + ε / 2 := by
    refine MeasureTheory.correspondenceSup_le_of_forall_le (hO_ne x') fun a' ha' ↦ ?_
    obtain ⟨a, hab, ha'Ua⟩ := Set.mem_iUnion₂.mp (hx'₀ ha')
    exact ((h_bound a (hb_sub hab)).2 x' (Set.mem_iInter₂.mp hx'₁ a hab) a' ha'Ua).le
  linarith

/-- An upper semicontinuous real-valued function on a compact nonempty topological space attains
its global maximum. -/
private theorem exists_forall_ge_of_upperSemicontinuous {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] {f : X → ℝ}
    (hf : UpperSemicontinuous f) :
    ∃ xStar : X, ∀ x : X, f x ≤ f xStar := by
  obtain ⟨xStar, -, hxStar⟩ :=
    (hf.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
  exact ⟨xStar, fun x ↦ isMaxOn_iff.mp hxStar x (Set.mem_univ x)⟩

/-- Joint continuity of `(ζ, α) ↦ followerPayoff hT σF X α ζ` from continuity of `σF` and
terminal evaluation of `X`. -/
theorem continuous_followerPayoff {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ}
    {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {m₀ : WassSpace p d}
    {σF : WassSpace p d → StateSpace d' → ℝ}
    {X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d'}
    (hσF : Continuous (Function.uncurry σF))
    (hX : Continuous fun q : MinorControlDist T p d U m₀ × RelaxedControl T V ↦
      ((X q.1 q.2).1 ⟨T, ⟨hT.le, le_rfl⟩⟩, (X q.1 q.2).2 ⟨T, ⟨hT.le, le_rfl⟩⟩)) :
    Continuous (Function.uncurry fun ζ α ↦ followerPayoff hT σF X α ζ) :=
  hσF.comp (hX.comp (continuous_snd.prodMk continuous_fst))

/-- Joint continuity of `(ζ, α) ↦ leaderPayoff hT σL X α ζ` from continuity of `σL` and
terminal evaluation of `X`. -/
theorem continuous_leaderPayoff {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ}
    {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {m₀ : WassSpace p d}
    {σL : WassSpace p d → StateSpace d' → ℝ}
    {X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d'}
    (hσL : Continuous (Function.uncurry σL))
    (hX : Continuous fun q : MinorControlDist T p d U m₀ × RelaxedControl T V ↦
      ((X q.1 q.2).1 ⟨T, ⟨hT.le, le_rfl⟩⟩, (X q.1 q.2).2 ⟨T, ⟨hT.le, le_rfl⟩⟩)) :
    Continuous (Function.uncurry fun ζ α ↦ leaderPayoff hT σL X α ζ) :=
  hσL.comp (hX.comp (continuous_snd.prodMk continuous_fst))

/-- Nonemptiness, compactness, and upper hemicontinuity of the follower best-response
correspondence $\mathscr{O}[\zeta]$ via Berge's Maximum Theorem. -/
theorem followerBestResponse_properties {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ}
    {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
    [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {m₀ : WassSpace p d}
    {σF : WassSpace p d → StateSpace d' → ℝ}
    {X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d'}
    (hσF : Continuous (Function.uncurry σF))
    (hX : Continuous fun q : MinorControlDist T p d U m₀ × RelaxedControl T V ↦
      ((X q.1 q.2).1 ⟨T, ⟨hT.le, le_rfl⟩⟩, (X q.1 q.2).2 ⟨T, ⟨hT.le, le_rfl⟩⟩)) :
    (∀ ζ : RelaxedControl T V, (followerBestResponse hT σF X ζ).Nonempty) ∧
    (∀ ζ : RelaxedControl T V, IsCompact (followerBestResponse hT σF X ζ)) ∧
    UpperHemicontinuous (followerBestResponse hT σF X) := by
  have hΓ := isContinuousCorrespondence_const_univ
    (RelaxedControl T V) (MinorControlDist T p d U m₀)
  have hFF := continuous_followerPayoff hT hσF hX
  exact ⟨MeasureTheory.argmaxCorrespondence_nonempty hΓ hFF.continuousOn,
    MeasureTheory.isCompact_argmaxCorrespondence hΓ hFF.continuousOn,
    MeasureTheory.upperHemicontinuous_argmaxCorrespondence hΓ hFF⟩

/-- Upper semicontinuity of the leader's induced value function
$\zeta \mapsto \sup_{\alpha \in \mathscr{O}[\zeta]} \Sigma_L(\alpha, \zeta)$. -/
theorem upperSemicontinuous_leaderValue {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ}
    {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
    [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {m₀ : WassSpace p d}
    {σF σL : WassSpace p d → StateSpace d' → ℝ}
    {X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d'}
    (hσF : Continuous (Function.uncurry σF))
    (hσL : Continuous (Function.uncurry σL))
    (hX : Continuous fun q : MinorControlDist T p d U m₀ × RelaxedControl T V ↦
      ((X q.1 q.2).1 ⟨T, ⟨hT.le, le_rfl⟩⟩, (X q.1 q.2).2 ⟨T, ⟨hT.le, le_rfl⟩⟩)) :
    UpperSemicontinuous (leaderValue hT σF σL X) := by
  obtain ⟨hO_ne, hO_comp, hO_uhc⟩ := followerBestResponse_properties hT hσF hX
  exact upperSemicontinuous_correspondenceSup_of_uhc hO_ne hO_comp hO_uhc
    (continuous_leaderPayoff hT hσL hX)

/-- Theorem 7.2: when the terminal payoff functions $\sigma_F, \sigma_L$
and the terminal state-distribution map $(\alpha, \zeta) \mapsto (m(T), y(T))$ are continuous on
compact nonempty control spaces, there exists a Stackelberg solution $(\zeta^*, \alpha^*)$. -/
theorem exists_stackelbergSolution {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ}
    {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] [Nonempty U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V] [Nonempty V]
    {m₀ : WassSpace p d}
    {σF σL : WassSpace p d → StateSpace d' → ℝ}
    {X : MinorControlDist T p d U m₀ → RelaxedControl T V →
      C(TimeInterval T, WassSpace p d) × CurveSpace T d'}
    (hσF : Continuous (Function.uncurry σF))
    (hσL : Continuous (Function.uncurry σL))
    (hX : Continuous fun q : MinorControlDist T p d U m₀ × RelaxedControl T V ↦
      ((X q.1 q.2).1 ⟨T, ⟨hT.le, le_rfl⟩⟩, (X q.1 q.2).2 ⟨T, ⟨hT.le, le_rfl⟩⟩)) :
    ∃ (ζStar : RelaxedControl T V) (αStar : MinorControlDist T p d U m₀),
      IsStackelbergSolution hT σF σL X ζStar αStar := by
  obtain ⟨hO_ne, hO_comp, _⟩ := followerBestResponse_properties hT hσF hX
  have hFL := continuous_leaderPayoff hT hσL hX
  have hV_usc := upperSemicontinuous_leaderValue hT hσF hσL hX
  obtain ⟨ζStar, hζStar⟩ := exists_forall_ge_of_upperSemicontinuous hV_usc
  have hFL_slice : ∀ ζ : RelaxedControl T V,
      Continuous (fun α : MinorControlDist T p d U m₀ ↦ leaderPayoff hT σL X α ζ) := fun ζ ↦
    hFL.comp (continuous_const.prodMk continuous_id)
  obtain ⟨αStar, hαStar_mem, hαStar_max⟩ :=
    (hO_comp ζStar).exists_isMaxOn (hO_ne ζStar) (hFL_slice ζStar).continuousOn
  have hαStar_val : leaderPayoff hT σL X αStar ζStar = leaderValue hT σF σL X ζStar :=
    MeasureTheory.eq_correspondenceSup_of_mem_argmaxCorrespondence
      (F := fun ζ' α ↦ leaderPayoff hT σL X α ζ')
      (hO_comp ζStar) (hFL_slice ζStar).continuousOn ⟨hαStar_mem, hαStar_max⟩
  refine ⟨ζStar, αStar, hαStar_mem, fun ζ ↦ ?_, fun ζ α hα ↦ ?_⟩
  · obtain ⟨α₀, hα₀_mem, hα₀_max⟩ :=
      (hO_comp ζ).exists_isMaxOn (hO_ne ζ) (hFL_slice ζ).continuousOn
    exact ⟨α₀, hα₀_mem, hα₀_max⟩
  · calc leaderPayoff hT σL X α ζ
        ≤ leaderValue hT σF σL X ζ :=
          MeasureTheory.le_correspondenceSup_of_mem
            (F := fun ζ' α ↦ leaderPayoff hT σL X α ζ')
            (hO_comp ζ) (hFL_slice ζ).continuousOn hα
      _ ≤ leaderValue hT σF σL X ζStar := hζStar ζ
      _ = leaderPayoff hT σL X αStar ζStar := hαStar_val.symm

end StackelbergExistence

end Papers.arxiv_2212_05736
