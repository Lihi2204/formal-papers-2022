module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, Z. Naghdi,
   "Subspace-hypercyclic conditional type operators on $L^p$-spaces", arXiv:2211.07939,
   https://arxiv.org/abs/2211.07939. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07939.SubspaceDynamics
public import Papers.arxiv_2211_07939.SigmaCondExp
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Measurable Transformations, Radon-Nikodym Derivatives, and Conditional Type Operators

This module formalizes Section 1 (*Introduction and Preliminaries*) of M. R. Azimi and Z. Naghdi,
*Subspace-hypercyclic conditional type operators on $L^p$-spaces* (`arXiv:2211.07939`,
`main.tex:159-255`), building on `SubspaceDynamics` and `SigmaCondExp`. Change-of-variables
formulas, pushforward $\sigma$-finiteness, and operator iterate identities live in `OperatorApi`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_07939.IsPeriodicTransformation`,
  `Papers.arxiv_2211_07939.IsAperiodicTransformation`,
  `Papers.arxiv_2211_07939.IsFinitelyNonMixing`,
  `Papers.arxiv_2211_07939.IsNormalTransformation`,
  `Papers.arxiv_2211_07939.normalInverse`,
  `Papers.arxiv_2211_07939.IsSubalgebraAeSurjective`:
  Measurable transformation properties and subalgebra a.e.-surjectivity (`main.tex:159-212`).
- `Papers.arxiv_2211_07939.rnDerivIter`, `Papers.arxiv_2211_07939.rnDerivOne`,
  `Papers.arxiv_2211_07939.rnDerivIterSub`, `Papers.arxiv_2211_07939.rnDerivSharpIter`,
  `Papers.arxiv_2211_07939.rnDerivSharpIterSub`:
  Radon-Nikodym derivatives $h_n$, $h$, $h_n^{\mathcal{A}}$, $h_n^\sharp$, and
  $h_n^{\mathcal{A}\sharp}$ (`main.tex:162-212`).
- `Papers.arxiv_2211_07939.essSupRestrict`, `Papers.arxiv_2211_07939.essSupInvRestrict`,
  `Papers.arxiv_2211_07939.condExpPullback`, `Papers.arxiv_2211_07939.iterCondWeight`:
  Restricted $L^\infty$-seminorms, Doob-Dynkin pullback factorization, and iterated conditional
  weight products (`main.tex:236-246, 329-346, 420-426`).
- `Papers.arxiv_2211_07939.IsBoundedWeightedComp`,
  `Papers.arxiv_2211_07939.weightedCompCLM`,
  `Papers.arxiv_2211_07939.condWeightedCompCLM`:
  Bounded weighted composition operator $u C_\varphi$ and conditional weighted composition operator
  $T_u = E^{\mathcal{A}} \circ u C_\varphi$ on $L^p(\Sigma)$ (`main.tex:243-255`).
-/

public section

namespace Papers.arxiv_2211_07939

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

section MeasureTransformations

variable {X : Type*} {m m₀ : MeasurableSpace X}

/-! ## Measurable Transformations (`main.tex:159-212`) -/

/-- A measurable transformation $\varphi : X \to X$ is periodic (up to a $\mu$-null set) if
$\varphi^k = \mathrm{id}$ $\mu$-a.e. for some positive integer $k \in \mathbb{N}$.

Source correspondence: Section 1 (`main.tex:150-152, 166-167`). -/
def IsPeriodicTransformation (μ : @Measure X m₀) (φ : X → X) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (φ^[k] : X → X) =ᵐ[μ] id

lemma isPeriodicTransformation_def (μ : @Measure X m₀) (φ : X → X) :
    IsPeriodicTransformation μ φ = (∃ k : ℕ, 0 < k ∧ (φ^[k] : X → X) =ᵐ[μ] id) := by rfl

@[simp]
lemma isPeriodicTransformation_iff {μ : @Measure X m₀} {φ : X → X} :
    IsPeriodicTransformation μ φ ↔ ∃ k : ℕ, 0 < k ∧ (φ^[k] : X → X) =ᵐ[μ] id := by rfl

/-- A measurable transformation $\varphi : X \to X$ is aperiodic if it is not periodic.

Source correspondence: Section 1 (`main.tex:168-169`). -/
def IsAperiodicTransformation (μ : @Measure X m₀) (φ : X → X) : Prop :=
  ¬ IsPeriodicTransformation μ φ

lemma isAperiodicTransformation_def (μ : @Measure X m₀) (φ : X → X) :
    IsAperiodicTransformation μ φ = ¬ IsPeriodicTransformation μ φ := by rfl

@[simp]
lemma isAperiodicTransformation_iff {μ : @Measure X m₀} {φ : X → X} :
    IsAperiodicTransformation μ φ ↔ ¬ IsPeriodicTransformation μ φ := by rfl

/-- A measurable transformation $\varphi : X \to X$ is finitely non-mixing if for each measurable
subset $F \in \Sigma$ with $\mu(F) < \infty$, there exists $N \in \mathbb{N}$ such that
$\mu(F \cap \varphi^{-n}(F)) = 0$ and $\mu(F \cap \varphi^n(F)) = 0$ for every $n > N$.

Source correspondence: Section 1 (`main.tex:150-152, 169-172`). -/
def IsFinitelyNonMixing (μ : @Measure X m₀) (φ : X → X) : Prop :=
  ∀ F : Set X, MeasurableSet[m₀] F → μ F < ⊤ →
    ∃ N : ℕ, ∀ n > N, μ (F ∩ (φ^[n]) ⁻¹' F) = 0 ∧ μ (F ∩ (φ^[n]) '' F) = 0

lemma isFinitelyNonMixing_def (μ : @Measure X m₀) (φ : X → X) :
    IsFinitelyNonMixing μ φ =
      (∀ F : Set X, MeasurableSet[m₀] F → μ F < ⊤ →
        ∃ N : ℕ, ∀ n > N, μ (F ∩ (φ^[n]) ⁻¹' F) = 0 ∧ μ (F ∩ (φ^[n]) '' F) = 0) := by rfl

@[simp]
lemma isFinitelyNonMixing_iff {μ : @Measure X m₀} {φ : X → X} :
    IsFinitelyNonMixing μ φ ↔
      ∀ F : Set X, MeasurableSet[m₀] F → μ F < ⊤ →
        ∃ N : ℕ, ∀ n > N, μ (F ∩ (φ^[n]) ⁻¹' F) = 0 ∧ μ (F ∩ (φ^[n]) '' F) = 0 := by rfl

/-- Pointwise set-disjointness sufficient condition for `IsFinitelyNonMixing`. -/
lemma isFinitelyNonMixing_of_disjoint {μ : @Measure X m₀} {φ : X → X}
    (h : ∀ F : Set X, MeasurableSet[m₀] F → μ F < ⊤ →
      ∃ N : ℕ, ∀ n > N, Disjoint F ((φ^[n]) '' F)) :
    IsFinitelyNonMixing μ φ := by
  intro F hF hFfin
  rcases h F hF hFfin with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : F ∩ (φ^[n]) '' F = ∅ := (hN n hn).inter_eq
  have h2 : F ∩ (φ^[n]) ⁻¹' F = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    intro hxF hxFn
    have : (φ^[n]) x ∈ F ∩ (φ^[n]) '' F := ⟨hxFn, x, hxF, rfl⟩
    rw [h1] at this
    exact this
  simp [h1, h2]

/-- Uniform preimage measure control for finitely non-mixing transformations: given $F \in \Sigma$
with $\mu(F) < \infty$ and $\delta > 0$, there exist $\eta > 0$ and $N_0 \in \mathbb{N}$ such that
for all $n > N_0$ and all measurable $R \in \Sigma$ with $\mu(R) < \eta$, one has
$\mu(F \cap \varphi^{-n}(R)) < \delta$.

Source correspondence: Used in Section 2 (`main.tex:473-477, 511-515`). -/
theorem IsFinitelyNonMixing.exists_preimage_measure_lt
    {μ : @Measure X m₀} {φ : X → X}
    (hfnm : IsFinitelyNonMixing μ φ) {F : Set X} (hF : MeasurableSet[m₀] F) (hFfin : μ F < ⊤)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (η : ℝ≥0∞) (N₀ : ℕ), 0 < η ∧
      ∀ n > N₀, ∀ R : Set X, MeasurableSet[m₀] R → μ R < η → μ (F ∩ (φ^[n]) ⁻¹' R) < δ := by
  by_contra! h_contra
  have h_step : ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∃ R : Set X,
      MeasurableSet[m₀] R ∧ μ R < (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ∧ δ ≤ μ (F ∩ (φ^[n]) ⁻¹' R) := by
    intro k
    have hpow : 0 < (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := ENNReal.pow_pos (by simp) (k + 1)
    rcases h_contra ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) k hpow with ⟨n, hkn, R, hRm, hRμ, hRδ⟩
    exact ⟨n, hkn, R, hRm, hRμ, hRδ⟩
  choose n hn_gt R hR_meas hR_lt hR_ge using h_step
  let E : Set X := F ∪ ⋃ k : ℕ, R k
  have hE_meas : MeasurableSet[m₀] E := hF.union (MeasurableSet.iUnion hR_meas)
  have hE_fin : μ E < ⊤ := by
    have h_tsum_le : ∑' k : ℕ, μ (R k) ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
      tsum_le_tsum fun k ↦ (hR_lt k).le
    have h_geom_lt : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) < ⊤ := by
      rw [ENNReal.tsum_geometric_add_one]
      exact ENNReal.mul_lt_top (by simp) (by simp)
    calc μ E ≤ μ F + μ (⋃ k : ℕ, R k) := measure_union_le F _
      _ ≤ μ F + ∑' k : ℕ, μ (R k) := add_le_add_right (measure_iUnion_le R) (μ F)
      _ ≤ μ F + ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := add_le_add_right h_tsum_le (μ F)
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hFfin, h_geom_lt⟩
  rcases hfnm E hE_meas hE_fin with ⟨N, hN⟩
  have h_sub : F ∩ (φ^[n N]) ⁻¹' (R N) ⊆ E ∩ (φ^[n N]) ⁻¹' E := fun x ⟨hxF, hxR⟩ ↦
    ⟨Or.inl hxF, Or.inr (Set.mem_iUnion.mpr ⟨N, hxR⟩)⟩
  have h_le_zero : δ ≤ 0 :=
    (hR_ge N).trans ((measure_mono h_sub).trans (le_of_eq (hN (n N) (hn_gt N)).1))
  exact not_le_of_gt hδ h_le_zero

/-- A measurable transformation $\varphi : X \to X$ is normal on $(X, \Sigma, \mu)$ if $\varphi$ is
non-singular and admits a $\Sigma$-measurable two-sided inverse $\psi : X \to X$ that is also
non-singular ($\mu \circ \varphi = \mu \circ \psi^{-1} \ll \mu$).

Source correspondence: Section 1 (`main.tex:200-212`). -/
def IsNormalTransformation (μ : @Measure X m₀) (φ : X → X) : Prop :=
  QuasiMeasurePreserving φ μ μ ∧
    ∃ ψ : X → X, Measurable[m₀, m₀] ψ ∧
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧
      QuasiMeasurePreserving ψ μ μ

lemma isNormalTransformation_def (μ : @Measure X m₀) (φ : X → X) :
    IsNormalTransformation μ φ =
      (QuasiMeasurePreserving φ μ μ ∧
        ∃ ψ : X → X, Measurable[m₀, m₀] ψ ∧
          Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧
          QuasiMeasurePreserving ψ μ μ) := by rfl

@[simp]
lemma isNormalTransformation_iff {μ : @Measure X m₀} {φ : X → X} :
    IsNormalTransformation μ φ ↔
      QuasiMeasurePreserving φ μ μ ∧
        ∃ ψ : X → X, Measurable[m₀, m₀] ψ ∧
          Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧
          QuasiMeasurePreserving ψ μ μ := by rfl

/-- The measurable two-sided inverse $\varphi^{-1} : X \to X$ of a normal transformation $\varphi$
(defaulting to `id` if $\varphi$ is not normal).

Source correspondence: Section 1 (`main.tex:200-212`). -/
noncomputable def normalInverse (μ : @Measure X m₀) (φ : X → X) : X → X := by
  classical
  exact if h : IsNormalTransformation μ φ then h.2.choose else id

lemma normalInverse_spec {μ : @Measure X m₀} {φ : X → X} (h : IsNormalTransformation μ φ) :
    Measurable[m₀, m₀] (normalInverse μ φ) ∧
      Function.LeftInverse (normalInverse μ φ) φ ∧
      Function.RightInverse (normalInverse μ φ) φ ∧
      QuasiMeasurePreserving (normalInverse μ φ) μ μ := by
  rw [normalInverse]; split_ifs
  exact h.2.choose_spec

lemma normalInverse_measurable {μ : @Measure X m₀} {φ : X → X} (h : IsNormalTransformation μ φ) :
    Measurable[m₀, m₀] (normalInverse μ φ) :=
  (normalInverse_spec h).1

lemma normalInverse_leftInverse {μ : @Measure X m₀} {φ : X → X} (h : IsNormalTransformation μ φ) :
    Function.LeftInverse (normalInverse μ φ) φ :=
  (normalInverse_spec h).2.1

lemma normalInverse_rightInverse {μ : @Measure X m₀} {φ : X → X} (h : IsNormalTransformation μ φ) :
    Function.RightInverse (normalInverse μ φ) φ :=
  (normalInverse_spec h).2.2.1

lemma normalInverse_quasiMeasurePreserving {μ : @Measure X m₀} {φ : X → X}
    (h : IsNormalTransformation μ φ) : QuasiMeasurePreserving (normalInverse μ φ) μ μ :=
  (normalInverse_spec h).2.2.2

lemma normalInverse_iterate_leftInverse {μ : @Measure X m₀} {φ : X → X}
    (h : IsNormalTransformation μ φ) (n : ℕ) :
    Function.LeftInverse ((normalInverse μ φ)^[n]) (φ^[n]) :=
  (normalInverse_leftInverse h).iterate n

lemma normalInverse_iterate_rightInverse {μ : @Measure X m₀} {φ : X → X}
    (h : IsNormalTransformation μ φ) (n : ℕ) :
    Function.RightInverse ((normalInverse μ φ)^[n]) (φ^[n]) :=
  (normalInverse_rightInverse h).iterate n

/-- Subalgebra a.e.-surjectivity: every $m$-measurable set $s$ agrees $\mu$-a.e. with the
preimage $\varphi^{-1}(t)$ of some $m$-measurable set $t$. -/
def IsSubalgebraAeSurjective (m : MeasurableSpace X) (μ : @Measure X m₀) (φ : X → X) : Prop :=
  ∀ s : Set X, MeasurableSet[m] s → ∃ t : Set X, MeasurableSet[m] t ∧ (s : Set X) =ᵐ[μ] φ ⁻¹' t

lemma isSubalgebraAeSurjective_def (m : MeasurableSpace X) (μ : @Measure X m₀) (φ : X → X) :
    IsSubalgebraAeSurjective m μ φ =
      (∀ s : Set X, MeasurableSet[m] s →
        ∃ t : Set X, MeasurableSet[m] t ∧ (s : Set X) =ᵐ[μ] φ ⁻¹' t) := by rfl

@[simp]
lemma isSubalgebraAeSurjective_iff {m : MeasurableSpace X} {μ : @Measure X m₀} {φ : X → X} :
    IsSubalgebraAeSurjective m μ φ ↔
      ∀ s : Set X, MeasurableSet[m] s →
        ∃ t : Set X, MeasurableSet[m] t ∧ (s : Set X) =ᵐ[μ] φ ⁻¹' t := by rfl

lemma isSubalgebraAeSurjective_of_measurable_normalInverse {μ : @Measure X m₀} {φ : X → X}
    (hφ : IsNormalTransformation μ φ) (hψm : Measurable[m, m] (normalInverse μ φ)) :
    IsSubalgebraAeSurjective m μ φ := by
  intro s hs
  refine ⟨(normalInverse μ φ) ⁻¹' s, hψm hs, ?_⟩
  have heq : φ ⁻¹' ((normalInverse μ φ) ⁻¹' s) = s := by
    ext x; simp [normalInverse_leftInverse hφ x]
  rw [heq]

lemma IsSubalgebraAeSurjective.iterate {μ : @Measure X m₀} {φ : X → X}
    (hsub : IsSubalgebraAeSurjective m μ φ) (hφ_qmp : QuasiMeasurePreserving φ μ μ) (n : ℕ) :
    ∀ s : Set X, MeasurableSet[m] s →
      ∃ t : Set X, MeasurableSet[m] t ∧ (s : Set X) =ᵐ[μ] (φ^[n]) ⁻¹' t := by
  induction n with
  | zero => intro s hs; exact ⟨s, hs, by simp⟩
  | succ k ih =>
    intro s hs
    rcases ih s hs with ⟨t₁, ht₁, hst₁⟩
    rcases hsub t₁ ht₁ with ⟨t₂, ht₂, ht₁₂⟩
    refine ⟨t₂, ht₂, hst₁.trans ?_⟩
    have hcomp : (φ^[k]) ⁻¹' t₁ =ᵐ[μ] (φ^[k]) ⁻¹' (φ ⁻¹' t₂) :=
      (hφ_qmp.iterate k).preimage_ae_eq ht₁₂
    have heq : (φ^[k]) ⁻¹' (φ ⁻¹' t₂) = (φ^[k + 1]) ⁻¹' t₂ := by
      ext x; change φ ((φ^[k]) x) ∈ t₂ ↔ (φ^[k + 1]) x ∈ t₂; rw [Function.iterate_succ_apply']
    rwa [heq] at hcomp

/-- Pulling back a $\sigma$-subalgebra $m \le m_0$ along $\varphi^n$ stays below $m_0$ when
$\varphi$ is $m$-measurable. -/
lemma comap_iterate_le (hm : m ≤ m₀) {φ : X → X} (hφ : Measurable[m, m] φ) (n : ℕ) :
    m.comap (φ^[n]) ≤ m₀ :=
  ((hφ.iterate n).comap_le).trans hm

/-! ## Radon-Nikodym Derivatives (`main.tex:162-212`) -/

/-- The $n$-th Radon-Nikodym derivative $h_n := \frac{d(\mu \circ \varphi^{-n})}{d\mu}$.

Source correspondence: Section 1 (`main.tex:162-163, 180-185`). -/
noncomputable def rnDerivIter (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) : ℝ :=
  (((Measure.map (φ^[n]) μ).rnDeriv μ) x).toReal

lemma rnDerivIter_def (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) :
    rnDerivIter μ φ n x = (((Measure.map (φ^[n]) μ).rnDeriv μ) x).toReal := by rfl

@[simp]
lemma rnDerivIter_nonneg (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) :
    0 ≤ rnDerivIter μ φ n x := ENNReal.toReal_nonneg

/-- The single-step Radon-Nikodym derivative $h := \frac{d(\mu \circ \varphi^{-1})}{d\mu}$.

Source correspondence: Section 1 (`main.tex:162-163`). -/
noncomputable def rnDerivOne (μ : @Measure X m₀) (φ : X → X) (x : X) : ℝ :=
  rnDerivIter μ φ 1 x

lemma rnDerivOne_def (μ : @Measure X m₀) (φ : X → X) (x : X) :
    rnDerivOne μ φ x = rnDerivIter μ φ 1 x := by rfl

/-- The restricted $n$-th Radon-Nikodym derivative
$h_n^{\mathcal{A}} := \frac{d(\mu \circ \varphi^{-n}|_{\mathcal{A}})}{d(\mu|_{\mathcal{A}})}$ with
respect to a $\sigma$-subalgebra $\mathcal{A} = m \le m_0$.

Source correspondence: Section 1 (`main.tex:187-190`). -/
noncomputable def rnDerivIterSub (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) :
    ℝ :=
  ((@Measure.rnDeriv X m ((Measure.map (φ^[n]) μ).trim hm) (μ.trim hm)) x).toReal

lemma rnDerivIterSub_def (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) :
    rnDerivIterSub hm μ φ n x =
      ((@Measure.rnDeriv X m ((Measure.map (φ^[n]) μ).trim hm) (μ.trim hm)) x).toReal := by rfl

@[simp]
lemma rnDerivIterSub_nonneg (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) :
    0 ≤ rnDerivIterSub hm μ φ n x := ENNReal.toReal_nonneg

lemma stronglyMeasurable_rnDerivIterSub (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (n : ℕ) :
    StronglyMeasurable[m] (rnDerivIterSub hm μ φ n) :=
  (@Measure.measurable_rnDeriv X m ((Measure.map (φ^[n]) μ).trim hm)
    (μ.trim hm)).ennreal_toReal.stronglyMeasurable

/-- Absolute continuity of `(Measure.map (φ^[n]) μ).trim hm` with respect to `μ.trim hm` when
$\varphi$ is non-singular (`QuasiMeasurePreserving φ μ μ`) and $n \in \mathbb{N}$. -/
lemma trim_map_iterate_absolutelyContinuous (hm : m ≤ m₀)
    {μ : @Measure X m₀} {φ : X → X} (hφ : QuasiMeasurePreserving φ μ μ) (n : ℕ) :
    @Measure.AbsolutelyContinuous X m ((Measure.map (φ^[n]) μ).trim hm) (μ.trim hm) := by
  have h_iter : QuasiMeasurePreserving (φ^[n]) μ μ := hφ.iterate n
  refine @Measure.AbsolutelyContinuous.mk X m _ _ fun s hs hμs ↦ ?_
  rw [trim_measurableSet_eq hm hs] at hμs ⊢
  exact h_iter.absolutelyContinuous hμs

/-- The $n$-th forward Radon-Nikodym derivative $h_n^\sharp := \frac{d(\mu \circ \varphi^n)}{d\mu}$
of a normal transformation.

Source correspondence: Section 1 (`main.tex:202-212`). -/
noncomputable def rnDerivSharpIter (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) : ℝ :=
  (((Measure.map ((normalInverse μ φ)^[n]) μ).rnDeriv μ) x).toReal

lemma rnDerivSharpIter_def (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) :
    rnDerivSharpIter μ φ n x =
      (((Measure.map ((normalInverse μ φ)^[n]) μ).rnDeriv μ) x).toReal := by rfl

@[simp]
lemma rnDerivSharpIter_nonneg (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) :
    0 ≤ rnDerivSharpIter μ φ n x := ENNReal.toReal_nonneg

/-- The restricted $n$-th forward Radon-Nikodym derivative
$h_n^{\mathcal{A}\sharp} := \frac{d(\mu \circ \varphi^n|_{\mathcal{A}})}{d(\mu|_{\mathcal{A}})}$
of a normal transformation.

Source correspondence: Section 2 (`main.tex:536, 613, 680`). -/
noncomputable def rnDerivSharpIterSub (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (n : ℕ)
    (x : X) : ℝ :=
  ((@Measure.rnDeriv X m
    ((Measure.map ((normalInverse μ φ)^[n]) μ).trim hm) (μ.trim hm)) x).toReal

lemma rnDerivSharpIterSub_def (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) :
    rnDerivSharpIterSub hm μ φ n x =
      ((@Measure.rnDeriv X m
        ((Measure.map ((normalInverse μ φ)^[n]) μ).trim hm) (μ.trim hm)) x).toReal := by rfl

@[simp]
lemma rnDerivSharpIterSub_nonneg (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (n : ℕ) (x : X) :
    0 ≤ rnDerivSharpIterSub hm μ φ n x := ENNReal.toReal_nonneg

lemma stronglyMeasurable_rnDerivSharpIterSub (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X)
    (n : ℕ) : StronglyMeasurable[m] (rnDerivSharpIterSub hm μ φ n) :=
  (@Measure.measurable_rnDeriv X m ((Measure.map ((normalInverse μ φ)^[n]) μ).trim hm)
    (μ.trim hm)).ennreal_toReal.stronglyMeasurable

/-! ## Restricted $L^\infty$-Norms, Pullback Factorization, and Iterated Weight -/

/-- The restricted $L^\infty$-seminorm $\|g\|_{L^\infty(V)} = \mathrm{ess\,sup}_{V} |g|$
taking values in $[0, \infty]$. -/
noncomputable def essSupRestrict (μ : @Measure X m₀) (V : Set X) (g : X → ℝ) : ℝ≥0∞ :=
  essSup (fun x ↦ ENNReal.ofReal |g x|) (μ.restrict V)

lemma essSupRestrict_def (μ : @Measure X m₀) (V : Set X) (g : X → ℝ) :
    essSupRestrict μ V g = essSup (fun x ↦ ENNReal.ofReal |g x|) (μ.restrict V) := by rfl

/-- The totalization-safe restricted reciprocal $L^\infty$-seminorm
$\|1/g\|_{L^\infty(V)} = \mathrm{ess\,sup}_{V} |g|^{-1}$ in $[0, \infty]$ (where $0^{-1} = \infty$
in `ℝ≥0∞`, avoiding real division-by-zero totalization). -/
noncomputable def essSupInvRestrict (μ : @Measure X m₀) (V : Set X) (g : X → ℝ) : ℝ≥0∞ :=
  essSup (fun x ↦ (ENNReal.ofReal |g x|)⁻¹) (μ.restrict V)

lemma essSupInvRestrict_def (μ : @Measure X m₀) (V : Set X) (g : X → ℝ) :
    essSupInvRestrict μ V g = essSup (fun x ↦ (ENNReal.ofReal |g x|)⁻¹) (μ.restrict V) := by rfl

lemma essSupRestrict_le_iff {μ : @Measure X m₀} {V : Set X} {g : X → ℝ} {c : ℝ≥0∞} :
    essSupRestrict μ V g ≤ c ↔ ∀ᵐ x ∂(μ.restrict V), ENNReal.ofReal |g x| ≤ c :=
  ⟨fun h ↦ (ENNReal.ae_le_essSup (f := fun x ↦ ENNReal.ofReal |g x|) (μ := μ.restrict V)).mono
      fun _ hx ↦ hx.trans h,
    fun h ↦ essSup_le_of_ae_le c h⟩

lemma essSupInvRestrict_le_iff {μ : @Measure X m₀} {V : Set X} {g : X → ℝ} {c : ℝ≥0∞} :
    essSupInvRestrict μ V g ≤ c ↔ ∀ᵐ x ∂(μ.restrict V), (ENNReal.ofReal |g x|)⁻¹ ≤ c :=
  ⟨fun h ↦ (ENNReal.ae_le_essSup (f := fun x ↦ (ENNReal.ofReal |g x|)⁻¹)
      (μ := μ.restrict V)).mono fun _ hx ↦ hx.trans h,
    fun h ↦ essSup_le_of_ae_le c h⟩

lemma ae_abs_le_of_essSupRestrict_lt_top {μ : @Measure X m₀} {V : Set X} {g : X → ℝ}
    (h : essSupRestrict μ V g < ⊤) :
    ∀ᵐ x ∂(μ.restrict V), |g x| ≤ (essSupRestrict μ V g).toReal := by
  filter_upwards [essSupRestrict_le_iff (g := g).mp le_rfl] with x hx
  exact (ENNReal.ofReal_le_iff_le_toReal h.ne).mp hx

lemma ae_ne_zero_of_essSupInvRestrict_lt_top {μ : @Measure X m₀} {V : Set X} {g : X → ℝ}
    (h : essSupInvRestrict μ V g < ⊤) : ∀ᵐ x ∂(μ.restrict V), g x ≠ 0 := by
  filter_upwards [essSupInvRestrict_le_iff (g := g).mp le_rfl] with x hx h0
  rw [h0, abs_zero, ENNReal.ofReal_zero, ENNReal.inv_zero] at hx
  exact not_lt_of_ge hx h

lemma ae_abs_inv_le_of_essSupInvRestrict_lt_top {μ : @Measure X m₀} {V : Set X} {g : X → ℝ}
    (h : essSupInvRestrict μ V g < ⊤) :
    ∀ᵐ x ∂(μ.restrict V), |g x|⁻¹ ≤ (essSupInvRestrict μ V g).toReal := by
  filter_upwards [essSupInvRestrict_le_iff (g := g).mp le_rfl,
    ae_ne_zero_of_essSupInvRestrict_lt_top h] with x hx hne
  have hpos : 0 < |g x| := abs_pos.mpr hne
  rw [← ENNReal.ofReal_inv_of_pos hpos] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal h.ne).mp hx

lemma essSupRestrict_mono_set {μ : @Measure X m₀} {U V : Set X} (hUV : U ⊆ V) (g : X → ℝ) :
    essSupRestrict μ U g ≤ essSupRestrict μ V g :=
  essSup_mono_measure' (Measure.restrict_mono hUV le_rfl)

lemma essSupInvRestrict_mono_set {μ : @Measure X m₀} {U V : Set X} (hUV : U ⊆ V) (g : X → ℝ) :
    essSupInvRestrict μ U g ≤ essSupInvRestrict μ V g :=
  essSup_mono_measure' (Measure.restrict_mono hUV le_rfl)

private lemma exists_condExpPullback (hm : m ≤ m₀) (μ : @Measure X m₀)
    (φ : X → X) (hφ : Measurable[m, m] φ) (n : ℕ) (g : X → ℝ) :
    ∃ h : X → ℝ, StronglyMeasurable[m] h ∧
      sigmaCondExp (comap_iterate_le hm hφ n) μ g = h ∘ (φ^[n]) :=
  @StronglyMeasurable.exists_eq_measurable_comp X X ℝ m (φ^[n])
    (sigmaCondExp (comap_iterate_le hm hφ n) μ g) _ _ _
    (stronglyMeasurable_sigmaCondExp (comap_iterate_le hm hφ n) μ g)

/-- Doob-Dynkin factorization $[E^{\varphi^{-n}(\mathcal{A})}(g)] \circ \varphi^{-n}$ of the
$\sigma$-finite conditional expectation $E^{\varphi^{-n}(\mathcal{A})}(g)$ through $\varphi^n$:
an $\mathcal{A}$-measurable function $h : X \to \mathbb{R}$ satisfying
$h \circ \varphi^n = E^{\varphi^{-n}(\mathcal{A})}(g)$.

Source correspondence: Section 1 (`main.tex:236-237, 246`) and Section 2 (`main.tex:423-426`). -/
noncomputable def condExpPullback (hm : m ≤ m₀) (μ : @Measure X m₀)
    (φ : X → X) (hφ : Measurable[m, m] φ) (n : ℕ) (g : X → ℝ) : X → ℝ :=
  (exists_condExpPullback hm μ φ hφ n g).choose

lemma stronglyMeasurable_condExpPullback (hm : m ≤ m₀) (μ : @Measure X m₀)
    (φ : X → X) (hφ : Measurable[m, m] φ) (n : ℕ) (g : X → ℝ) :
    StronglyMeasurable[m] (condExpPullback hm μ φ hφ n g) :=
  (exists_condExpPullback hm μ φ hφ n g).choose_spec.1

@[simp]
lemma condExpPullback_comp_iterate (hm : m ≤ m₀) (μ : @Measure X m₀)
    (φ : X → X) (hφ : Measurable[m, m] φ) (n : ℕ) (g : X → ℝ) :
    (condExpPullback hm μ φ hφ n g) ∘ (φ^[n]) = sigmaCondExp (comap_iterate_le hm hφ n) μ g :=
  (exists_condExpPullback hm μ φ hφ n g).choose_spec.2.symm

@[simp]
lemma condExpPullback_apply_iterate (hm : m ≤ m₀) (μ : @Measure X m₀)
    (φ : X → X) (hφ : Measurable[m, m] φ) (n : ℕ) (g : X → ℝ) (x : X) :
    condExpPullback hm μ φ hφ n g ((φ^[n]) x) = sigmaCondExp (comap_iterate_le hm hφ n) μ g x :=
  congrFun (condExpPullback_comp_iterate hm μ φ hφ n g) x

/-- The iterated conditional weight product
$W_n(x) := \prod_{i=0}^{n-1} E^{\mathcal{A}}(u)(\varphi^i(x))$.

Source correspondence: Section 2 (`main.tex:329-346, 420-426, 541-546`). -/
noncomputable def iterCondWeight (hm : m ≤ m₀) (μ : @Measure X m₀)
    (φ : X → X) (u : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  ∏ i ∈ Finset.range n, sigmaCondExp hm μ u ((φ^[i]) x)

lemma iterCondWeight_def (hm : m ≤ m₀) (μ : @Measure X m₀)
    (φ : X → X) (u : X → ℝ) (n : ℕ) (x : X) :
    iterCondWeight hm μ φ u n x = ∏ i ∈ Finset.range n, sigmaCondExp hm μ u ((φ^[i]) x) := by rfl

@[simp]
lemma iterCondWeight_zero (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (u : X → ℝ) (x : X) :
    iterCondWeight hm μ φ u 0 x = 1 := by
  simp [iterCondWeight_def]

@[simp]
lemma iterCondWeight_one (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (u : X → ℝ) (x : X) :
    iterCondWeight hm μ φ u 1 x = sigmaCondExp hm μ u x := by
  simp [iterCondWeight_def]

lemma iterCondWeight_succ (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (u : X → ℝ)
    (n : ℕ) (x : X) :
    iterCondWeight hm μ φ u (n + 1) x =
      iterCondWeight hm μ φ u n x * sigmaCondExp hm μ u ((φ^[n]) x) := by
  simp [iterCondWeight_def, Finset.prod_range_succ]

lemma iterCondWeight_succ' (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (u : X → ℝ)
    (n : ℕ) (x : X) :
    iterCondWeight hm μ φ u (n + 1) x =
      sigmaCondExp hm μ u x * iterCondWeight hm μ φ u n (φ x) := by
  rw [iterCondWeight_def, Finset.prod_range_succ', Function.iterate_zero, id_eq, mul_comm]
  rfl

lemma iterCondWeight_add (hm : m ≤ m₀) (μ : @Measure X m₀) (φ : X → X) (u : X → ℝ)
    (n k : ℕ) (x : X) :
    iterCondWeight hm μ φ u (n + k) x =
      iterCondWeight hm μ φ u n x * iterCondWeight hm μ φ u k ((φ^[n]) x) := by
  rw [iterCondWeight_def, Finset.prod_range_add, iterCondWeight_def, iterCondWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [add_comm n i, Function.iterate_add_apply]

lemma stronglyMeasurable_iterCondWeight (hm : m ≤ m₀) (μ : @Measure X m₀)
    {φ : X → X} (hφ : Measurable[m, m] φ) (u : X → ℝ) (n : ℕ) :
    StronglyMeasurable[m] (iterCondWeight hm μ φ u n) := by
  induction n with
  | zero =>
    have h0 : iterCondWeight hm μ φ u 0 = fun _ ↦ (1 : ℝ) := funext (iterCondWeight_zero hm μ φ u)
    rw [h0]
    exact stronglyMeasurable_const
  | succ k ih =>
    have h_step : iterCondWeight hm μ φ u (k + 1) =
        fun x ↦ iterCondWeight hm μ φ u k x * sigmaCondExp hm μ u ((φ^[k]) x) :=
      funext (iterCondWeight_succ hm μ φ u k)
    rw [h_step]
    exact ih.mul ((stronglyMeasurable_sigmaCondExp hm μ u).comp_measurable (hφ.iterate k))

/-! ## Conditional Weighted Composition Operator $T_u$ (`main.tex:243-255`) -/

/-- Boundedness condition for a weighted composition operator
$u C_\varphi : f \mapsto u (f \circ \varphi)$ on $L^p(\Sigma)$: $\varphi$ is non-singular, $u$ is
$\Sigma$-measurable, and there exists $c \ge 0$ such that $\|u (f \circ \varphi)\|_p \le c \|f\|_p$
for all $f \in L^p(\Sigma)$.

Source correspondence: Section 1 (`main.tex:243-255`). -/
def IsBoundedWeightedComp (μ : @Measure X m₀) (p : ℝ≥0∞) (φ : X → X) (u : X → ℝ) : Prop :=
  QuasiMeasurePreserving φ μ μ ∧ AEStronglyMeasurable u μ ∧
    ∃ c : ℝ≥0, ∀ f : X → ℝ, MemLp f p μ →
      MemLp (fun x ↦ u x * f (φ x)) p μ ∧
        eLpNorm (fun x ↦ u x * f (φ x)) p μ ≤ (c : ℝ≥0∞) * eLpNorm f p μ

lemma isBoundedWeightedComp_def (μ : @Measure X m₀) (p : ℝ≥0∞) (φ : X → X) (u : X → ℝ) :
    IsBoundedWeightedComp μ p φ u =
      (QuasiMeasurePreserving φ μ μ ∧ AEStronglyMeasurable u μ ∧
        ∃ c : ℝ≥0, ∀ f : X → ℝ, MemLp f p μ →
          MemLp (fun x ↦ u x * f (φ x)) p μ ∧
            eLpNorm (fun x ↦ u x * f (φ x)) p μ ≤ (c : ℝ≥0∞) * eLpNorm f p μ) := by rfl

@[simp]
lemma isBoundedWeightedComp_iff {μ : @Measure X m₀} {p : ℝ≥0∞} {φ : X → X} {u : X → ℝ} :
    IsBoundedWeightedComp μ p φ u ↔
      QuasiMeasurePreserving φ μ μ ∧ AEStronglyMeasurable u μ ∧
        ∃ c : ℝ≥0, ∀ f : X → ℝ, MemLp f p μ →
          MemLp (fun x ↦ u x * f (φ x)) p μ ∧
            eLpNorm (fun x ↦ u x * f (φ x)) p μ ≤ (c : ℝ≥0∞) * eLpNorm f p μ := by rfl

/-- Essentially bounded weight $u \in L^\infty(\Sigma)$ over a measure-preserving transformation
$\varphi$ yields a bounded weighted composition operator on $L^p(\Sigma)$. -/
theorem isBoundedWeightedComp_of_measurePreserving_of_memLp_top
    {μ : @Measure X m₀} (p : ℝ≥0∞) {φ : X → X} (hφ : MeasurePreserving φ μ μ)
    {u : X → ℝ} (hu : MemLp u ⊤ μ) : IsBoundedWeightedComp μ p φ u := by
  refine ⟨hφ.quasiMeasurePreserving, hu.aestronglyMeasurable,
    ⟨(eLpNorm u ⊤ μ).toNNReal, fun f hf ↦ ?_⟩⟩
  have hf_comp : MemLp (f ∘ φ) p μ := hf.comp_measurePreserving hφ
  have h_mul : MemLp (fun x ↦ u x * f (φ x)) p μ :=
    (hf_comp.mul hu).ae_eq (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  refine ⟨h_mul, ?_⟩
  have h_smul : (fun x ↦ u x * f (φ x)) = u • (f ∘ φ) := rfl
  rw [h_smul]
  calc eLpNorm (u • (f ∘ φ)) p μ
      ≤ eLpNorm u ⊤ μ * eLpNorm (f ∘ φ) p μ :=
        eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hu.aestronglyMeasurable
    _ = ((eLpNorm u ⊤ μ).toNNReal : ℝ≥0∞) * eLpNorm f p μ := by
        rw [ENNReal.coe_toNNReal hu.eLpNorm_lt_top.ne,
          eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hφ]

/-- The bounded weighted composition operator $u C_\varphi : L^p(\Sigma) \to L^p(\Sigma)$
defined by $(u C_\varphi)(f) = u (f \circ \varphi)$.

Source correspondence: Section 1 (`main.tex:243-247`). -/
noncomputable def weightedCompCLM (μ : @Measure X m₀) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : X → X) (u : X → ℝ) (hu : IsBoundedWeightedComp μ p φ u) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hu.2.2.choose_spec f (Lp.memLp f)).1.toLp (fun x ↦ u x * f (φ x))
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr
          (hu.2.2.choose_spec (⇑(f + g)) (Lp.memLp (f + g))).1
          ((hu.2.2.choose_spec (⇑f) (Lp.memLp f)).1.add
            (hu.2.2.choose_spec (⇑g) (Lp.memLp g)).1) ?_
        filter_upwards [hu.1.ae_eq_comp (Lp.coeFn_add f g)] with x hx
        dsimp at hx ⊢
        rw [hx, mul_add]
      map_smul' := fun c f ↦ by
        dsimp
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr
          (hu.2.2.choose_spec (⇑(c • f)) (Lp.memLp (c • f))).1
          ((hu.2.2.choose_spec (⇑f) (Lp.memLp f)).1.const_smul c) ?_
        filter_upwards [hu.1.ae_eq_comp (Lp.coeFn_smul c f)] with x hx
        dsimp at hx ⊢
        rw [hx, mul_left_comm] }
    (hu.2.2.choose : ℝ)
    (fun f ↦ by
      dsimp
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]
      have h_le := (hu.2.2.choose_spec f (Lp.memLp f)).2
      have h_fin : (hu.2.2.choose : ℝ≥0∞) * eLpNorm f p μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp f).eLpNorm_lt_top.ne
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono h_fin h_le)

lemma coeFn_weightedCompCLM (μ : @Measure X m₀) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : X → X) (u : X → ℝ) (hu : IsBoundedWeightedComp μ p φ u) (f : Lp ℝ p μ) :
    weightedCompCLM μ p φ u hu f =ᵐ[μ] fun x ↦ u x * f (φ x) := by
  dsimp [weightedCompCLM]
  exact MemLp.coeFn_toLp _

/-- The conditional weighted composition operator
$T_u := E^{\mathcal{A}} \circ u C_\varphi : L^p(\Sigma) \to L^p(\Sigma)$.

Source correspondence: Section 1 (`main.tex:243-255`). -/
noncomputable def condWeightedCompCLM (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : X → X) (u : X → ℝ)
    (hu : IsBoundedWeightedComp μ p φ u) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  (sigmaCondExpCLM hm μ p).comp (weightedCompCLM μ p φ u hu)

theorem coeFn_condWeightedCompCLM (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : X → X) (u : X → ℝ)
    (hu : IsBoundedWeightedComp μ p φ u) (f : Lp ℝ p μ) :
    condWeightedCompCLM hm μ p φ u hu f =ᵐ[μ] sigmaCondExp hm μ (fun x ↦ u x * f (φ x)) :=
  (coeFn_sigmaCondExpCLM (weightedCompCLM μ p φ u hu f)).trans
    (sigmaCondExp_congr_ae (coeFn_weightedCompCLM μ p φ u hu f))

theorem condWeightedCompCLM_mem_lpMeas (hm : m ≤ m₀) (μ : @Measure X m₀)
    [SigmaFinite (μ.trim hm)] (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : X → X) (u : X → ℝ)
    (hu : IsBoundedWeightedComp μ p φ u) (f : Lp ℝ p μ) :
    condWeightedCompCLM hm μ p φ u hu f ∈ lpMeas ℝ ℝ m p μ :=
  sigmaCondExpCLM_mem_lpMeas _

end MeasureTransformations

end Papers.arxiv_2211_07939
