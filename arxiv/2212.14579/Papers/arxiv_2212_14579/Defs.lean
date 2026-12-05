module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. V. Dovbush, "Schottky's theorem in
   $\mathbb{C}^n$", arXiv:2212.14579 (v1), https://arxiv.org/abs/2212.14579v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Complex.WeightedHardy.Composition
public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicMetric
public import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative
public import PaperLib.Analysis.SeveralComplexVariables.Zalcman
public import PaperLib.Analysis.Complex.SmirnovDomains.Class

/-!
# Shared Definitions for *Schottky's theorem in $\mathbb{C}^n$* (`arXiv:2212.14579v1`)

Shared paper-level definitions built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Complex.unitDisc`, `Complex.discAutMap`, `Metric.boundaryDist`, `Complex.sphericalDeriv`, and
`Complex.IsNormalFamilyOn`).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Complex
export PaperLib.SmirnovDomains
  (unitDisc mem_unitDisc_iff unitDisc_eq_ball isOpen_unitDisc zero_mem_unitDisc)
end Complex

namespace Papers.arxiv_2212_14579

section NormalFamilies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A family `ℱ` of scalar functions on `Ω ⊆ E` is **normal in `Ω`** (`arXiv:2212.14579v1`,
line 57) if every `f ∈ ℱ` is holomorphic on `Ω` and every sequence `u : ℕ → E → ℂ` in `ℱ`
contains a strictly monotone subsequence `u ∘ φ` that either converges uniformly on each compact
subset of `Ω` to a holomorphic limit function `g` on `Ω`, or diverges uniformly to `∞` on each
compact subset of `Ω`. -/
def IsNormalFamilyIn (ℱ : Set (E → ℂ)) (Ω : Set E) : Prop :=
  (∀ f ∈ ℱ, DifferentiableOn ℂ f Ω) ∧
    ∀ u : ℕ → E → ℂ, (∀ j, u j ∈ ℱ) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ((∃ g : E → ℂ, DifferentiableOn ℂ g Ω ∧
            ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k ↦ u (φ k)) g atTop K) ∨
          (∀ M : ℝ, ∀ K ⊆ Ω, IsCompact K →
            ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖u (φ k) z‖))

/-- Definitional unfolding of `IsNormalFamilyIn`. -/
theorem isNormalFamilyIn_def (ℱ : Set (E → ℂ)) (Ω : Set E) :
    IsNormalFamilyIn ℱ Ω =
      ((∀ f ∈ ℱ, DifferentiableOn ℂ f Ω) ∧
        ∀ u : ℕ → E → ℂ, (∀ j, u j ∈ ℱ) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ((∃ g : E → ℂ, DifferentiableOn ℂ g Ω ∧
                ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k ↦ u (φ k)) g atTop K) ∨
              (∀ M : ℝ, ∀ K ⊆ Ω, IsCompact K →
                ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖u (φ k) z‖))) := by
  unfold IsNormalFamilyIn
  rfl

/-- Characterization of `IsNormalFamilyIn`. -/
@[simp, grind =]
theorem isNormalFamilyIn_iff (ℱ : Set (E → ℂ)) (Ω : Set E) :
    IsNormalFamilyIn ℱ Ω ↔
      (∀ f ∈ ℱ, DifferentiableOn ℂ f Ω) ∧
        ∀ u : ℕ → E → ℂ, (∀ j, u j ∈ ℱ) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧
            ((∃ g : E → ℂ, DifferentiableOn ℂ g Ω ∧
                ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun k ↦ u (φ k)) g atTop K) ∨
              (∀ M : ℝ, ∀ K ⊆ Ω, IsCompact K →
                ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖u (φ k) z‖)) := by
  unfold IsNormalFamilyIn
  rfl

/-- Any subfamily of a normal family in `Ω` is itself normal in `Ω`. -/
theorem IsNormalFamilyIn.mono_family {ℱ 𝒢 : Set (E → ℂ)} {Ω : Set E}
    (h𝒢 : IsNormalFamilyIn 𝒢 Ω) (hsub : ℱ ⊆ 𝒢) :
    IsNormalFamilyIn ℱ Ω :=
  ⟨fun f hf ↦ h𝒢.1 f (hsub hf), fun u hu ↦ h𝒢.2 u fun j ↦ hsub (hu j)⟩

/-- Bridge between `IsNormalFamilyIn` and `Complex.IsNormalFamilyOn`. -/
theorem isNormalFamilyIn_of_forall_isNormalFamilyOn {ℱ : Set (E → ℂ)} {Ω : Set E}
    (hholo : ∀ f ∈ ℱ, DifferentiableOn ℂ f Ω)
    (hseq : ∀ u : ℕ → E → ℂ, (∀ j, u j ∈ ℱ) → Complex.IsNormalFamilyOn u Ω) :
    IsNormalFamilyIn ℱ Ω := by
  refine ⟨hholo, fun u hu ↦ ?_⟩
  obtain ⟨φ, hφ, ⟨g, hg, hconv⟩ | hdiv⟩ :=
    (Complex.isNormalFamilyOn_iff u Ω).mp (hseq u hu) id strictMono_id
  · exact ⟨φ, hφ, Or.inl ⟨g, hg, fun K hKΩ hK ↦
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hconv.mono hKΩ)⟩⟩
  · exact ⟨φ, hφ, Or.inr hdiv⟩

/-- The family $\mathbf{G}$ of scalar holomorphic functions on `Ω` omitting `0` and `1`
(`arXiv:2212.14579v1`, lines 102, 141). -/
def omittingTwoFamily (Ω : Set E) : Set (E → ℂ) :=
  {f | DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1}

/-- Definitional unfolding of `omittingTwoFamily`. -/
theorem omittingTwoFamily_def (Ω : Set E) :
    omittingTwoFamily Ω = {f | DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1} := by
  unfold omittingTwoFamily
  rfl

/-- Membership characterization for `omittingTwoFamily`. -/
@[simp, grind =]
theorem mem_omittingTwoFamily_iff {Ω : Set E} {f : E → ℂ} :
    f ∈ omittingTwoFamily Ω ↔
      DifferentiableOn ℂ f Ω ∧ ∀ z ∈ Ω, f z ≠ 0 ∧ f z ≠ 1 := by
  unfold omittingTwoFamily
  rfl

end NormalFamilies

section InnerThickening

variable {E : Type*} [PseudoMetricSpace E]

/-- The inner `ε`-thickening $\overline{\Omega}_\varepsilon = \{z \in \Omega \mid \delta(z) \ge
\varepsilon\}$ (`arXiv:2212.14579v1`, lines 73, 104), phrased on canonical
`Metric.boundaryDist`. -/
def innerThickening (Ω : Set E) (ε : ℝ) : Set E :=
  {z ∈ Ω | ε ≤ Metric.boundaryDist Ω z}

/-- Definitional unfolding of `innerThickening`. -/
theorem innerThickening_def (Ω : Set E) (ε : ℝ) :
    innerThickening Ω ε = {z ∈ Ω | ε ≤ Metric.boundaryDist Ω z} := by
  unfold innerThickening
  rfl

/-- Membership characterization for `innerThickening`. -/
@[simp, grind =]
theorem mem_innerThickening_iff {Ω : Set E} {ε : ℝ} {z : E} :
    z ∈ innerThickening Ω ε ↔ z ∈ Ω ∧ ε ≤ Metric.boundaryDist Ω z := by
  unfold innerThickening
  rfl

/-- Every inner thickening `innerThickening Ω ε` is contained in `Ω`. -/
theorem innerThickening_subset (Ω : Set E) (ε : ℝ) :
    innerThickening Ω ε ⊆ Ω :=
  fun _ hz ↦ hz.1

/-- For `0 < ε`, `innerThickening Ω ε` is closed in `E`. -/
theorem isClosed_innerThickening (Ω : Set E) {ε : ℝ} (hε : 0 < ε) :
    IsClosed (innerThickening Ω ε) := by
  have heq : innerThickening Ω ε = {z | ε ≤ Metric.boundaryDist Ω z} := by
    ext z
    simp only [mem_innerThickening_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hle
    by_contra hz
    have h0 : Metric.boundaryDist Ω z = 0 := Metric.boundaryDist_eq_zero_of_notMem hz
    linarith
  rw [heq]
  exact isClosed_le continuous_const (Metric.continuous_boundaryDist Ω)

/-- In a proper metric space `E`, if `Ω` is bounded and `0 < ε`, then `innerThickening Ω ε` is
compact. -/
theorem isCompact_innerThickening [ProperSpace E] {Ω : Set E}
    (hΩ_bdd : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε) :
    IsCompact (innerThickening Ω ε) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_innerThickening Ω hε)
    (hΩ_bdd.subset (innerThickening_subset Ω ε))

end InnerThickening

section DiscAutomorphismsAndSlices

/-- The family $\mathrm{Aut}(\Delta) = \{\varphi_a : a \in \Delta\}$ of involutive Möbius
automorphisms $\varphi_a(w) = \mathrm{discAutMap}(-a)(w) = (w - a) / (1 - \overline{a} w)$ on
canonical `Complex.unitDisc` (`arXiv:2212.14579v1`, lines 126–128). -/
def unitDiscAutSet : Set (ℂ → ℂ) :=
  {φ | ∃ a ∈ Complex.unitDisc, φ = Complex.discAutMap (-a)}

/-- Definitional unfolding of `unitDiscAutSet`. -/
theorem unitDiscAutSet_def :
    unitDiscAutSet = {φ | ∃ a ∈ Complex.unitDisc, φ = Complex.discAutMap (-a)} := by
  unfold unitDiscAutSet
  rfl

/-- Membership characterization for `unitDiscAutSet`. -/
@[simp, grind =]
theorem mem_unitDiscAutSet_iff {φ : ℂ → ℂ} :
    φ ∈ unitDiscAutSet ↔ ∃ a ∈ Complex.unitDisc, φ = Complex.discAutMap (-a) := by
  unfold unitDiscAutSet
  rfl

/-- The composed family $\mathbf{G} \circ \mathrm{Aut}(\Delta)$ on canonical `Complex.unitDisc`
(`arXiv:2212.14579v1`, lines 141–143). -/
def omittingTwoCompAutFamily : Set (ℂ → ℂ) :=
  {g | ∃ f ∈ omittingTwoFamily Complex.unitDisc, ∃ φ ∈ unitDiscAutSet, g = f ∘ φ}

/-- Definitional unfolding of `omittingTwoCompAutFamily`. -/
theorem omittingTwoCompAutFamily_def :
    omittingTwoCompAutFamily =
      {g | ∃ f ∈ omittingTwoFamily Complex.unitDisc, ∃ φ ∈ unitDiscAutSet, g = f ∘ φ} := by
  unfold omittingTwoCompAutFamily
  rfl

/-- Membership characterization for `omittingTwoCompAutFamily`. -/
@[simp, grind =]
theorem mem_omittingTwoCompAutFamily_iff {g : ℂ → ℂ} :
    g ∈ omittingTwoCompAutFamily ↔
      ∃ f ∈ omittingTwoFamily Complex.unitDisc, ∃ φ ∈ unitDiscAutSet, g = f ∘ φ := by
  unfold omittingTwoCompAutFamily
  rfl

/-- The set $\{g^\#(0) : g \in \mathbf{G} \circ \mathrm{Aut}(\Delta)\}$ of origin spherical
derivatives (`arXiv:2212.14579v1`, lines 143–146). -/
noncomputable def martySchottkySet : Set ℝ :=
  (fun g : ℂ → ℂ ↦ Complex.sphericalDeriv g 0) '' omittingTwoCompAutFamily

/-- Definitional unfolding of `martySchottkySet`. -/
theorem martySchottkySet_def :
    martySchottkySet =
      (fun g : ℂ → ℂ ↦ Complex.sphericalDeriv g 0) '' omittingTwoCompAutFamily := by
  unfold martySchottkySet
  rfl

/-- Membership characterization for `martySchottkySet`. -/
@[simp, grind =]
theorem mem_martySchottkySet_iff {x : ℝ} :
    x ∈ martySchottkySet ↔
      ∃ g ∈ omittingTwoCompAutFamily, Complex.sphericalDeriv g 0 = x := by
  unfold martySchottkySet
  rfl

/-- The canonical Marty–Schottky constant
$L = \sup \{g^\#(0) : g \in \mathbf{G} \circ \mathrm{Aut}(\Delta)\}$ on `Complex.unitDisc`
(`arXiv:2212.14579v1`, lines 143–148). -/
noncomputable def martySchottkyConst : ℝ :=
  sSup martySchottkySet

/-- Definitional unfolding of `martySchottkyConst`. -/
theorem martySchottkyConst_def : martySchottkyConst = sSup martySchottkySet := by
  unfold martySchottkyConst
  rfl

/-- The one-variable radial slice function $\lambda \mapsto f((\lambda / \|z\|) z)$
(`arXiv:2212.14579v1`, line 227) for `f : EuclideanSpace ℂ (Fin n) → ℂ`. -/
noncomputable def sliceDisc {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (w : ℂ) : ℂ :=
  f ((w / (‖z‖ : ℂ)) • z)

/-- Definitional unfolding of `sliceDisc`. -/
theorem sliceDisc_def {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (w : ℂ) :
    sliceDisc f z w = f ((w / (‖z‖ : ℂ)) • z) := by
  unfold sliceDisc
  rfl

/-- Applied unfolding of `sliceDisc`. -/
@[simp]
theorem sliceDisc_apply {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (w : ℂ) :
    sliceDisc f z w = f ((w / (‖z‖ : ℂ)) • z) := by
  unfold sliceDisc
  rfl

/-- At `w = 0`, `sliceDisc f z 0 = f 0`. -/
@[grind =]
theorem sliceDisc_zero {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    sliceDisc f z 0 = f 0 := by
  simp

end DiscAutomorphismsAndSlices

end Papers.arxiv_2212_14579
