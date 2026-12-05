module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Papers.arxiv_2204_04632.CadlagPaths

/-!
# Normal Integrands, Extended-Real Integral Functionals, and Assumption 2

This module formalizes the foundational definitions and measurability properties of Section 7 of
Ari-Pekka Perkkiö and Erick Treviño-Aguilar, *Michael selections and Castaing representations
with càdlàg functions* (`arXiv:2204.04632v1`).

## Main declarations

- `epiMap`, `IsNormalIntegrand`, `IsConvexNormalIntegrand`: the epigraphical correspondence
  $\mathrm{epi} h(t) = \{(x, \alpha) \in \mathbb{R}^d \times \mathbb{R} \mid
  h(t, x) \le \alpha\}$ and (convex) normal integrands $h : [0, T] \times \mathbb{R}^d \to
  \overline{\mathbb{R}}$.
- `domAt`, `domainImageClosure`: the effective domain $\mathrm{dom} h_t = \{y \in
  \mathbb{R}^d \mid h(t, y) < \infty\}$ and its pointwise closure $S_t =
  \overline{\mathrm{dom} h_t}$.
- `erealPosPart`, `erealNegPart`, `extendedIntegral`, `functionalK`, `domFunctionalK`: the
  convex-analytic extended-real integral $K(y) = \int_{[0, T]} h(t, y(t)) \, \mu(dt)$ defined as
  $+\infty$ whenever the positive part fails to be $\mu$-integrable.
- `AssumptionTwo`: Assumption 2 (`\thlabel{ass:clS}`), requiring $h$ to be a convex normal
  integrand, $S$ to admit a càdlàg representation, and $\mathcal{D}(S) =
  \overline{\mathrm{dom} K \cap \mathcal{D}(S)}$ in the pointwise convergence topology.
- `IsNormalIntegrand.measurable_uncurry`, `IsNormalIntegrand.measurable_iInf`, and
  `iInf_extendedIntegral_le_sInf_functionalK`: joint Borel measurability of $h$, measurability of
  $t \mapsto \inf_{y \in \mathbb{R}^d} h(t, y)$, and the weak duality bound
  $\int_{[0, T]} \inf_{y \in \mathbb{R}^d} h(t, y) \, \mu(dt) \le \inf_{y \in \mathcal{D}(S)} K(y)$.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2204_04632

section NormalIntegrands

/-- Epigraphical set-valued map $\mathrm{epi} h : [0, T] \rightrightarrows \mathbb{R}^d
\times \mathbb{R}$ defined by $\mathrm{epi} h(t) = \{(x, \alpha) \in \mathbb{R}^d \times
\mathbb{R} \mid h(t, x) \le \alpha\}$. -/
def epiMap {d : ℕ} {T : ℝ} (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal)
    (t : Set.Icc (0 : ℝ) T) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | h t p.1 ≤ (p.2 : EReal)}

@[simp]
lemma mem_epiMap_iff {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    {t : Set.Icc (0 : ℝ) T} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ epiMap h t ↔ h t p.1 ≤ (p.2 : EReal) :=
  Iff.rfl

/-- A function $h : [0, T] \times \mathbb{R}^d \to \overline{\mathbb{R}}$ is a *normal integrand*
(Section 7, p. 11) if its epigraphical mapping $\mathrm{epi} h$ is closed-valued and
Effros-measurable with respect to the Borel $\sigma$-algebra on $[0, T]$. -/
def IsNormalIntegrand {d : ℕ} {T : ℝ}
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  (∀ t : Set.Icc (0 : ℝ) T, IsClosed (epiMap h t)) ∧
    MeasureTheory.IsEffrosMeasurable (epiMap h)

/-- A normal integrand $h : [0, T] \times \mathbb{R}^d \to \overline{\mathbb{R}}$ is a *convex
normal integrand* (Section 7, p. 11) if $\mathrm{epi} h(t)$ is convex for every
$t \in [0, T]$. -/
def IsConvexNormalIntegrand {d : ℕ} {T : ℝ}
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  IsNormalIntegrand h ∧ ∀ t : Set.Icc (0 : ℝ) T, Convex ℝ (epiMap h t)

/-- Effective domain $\mathrm{dom} h_t = \{y \in \mathbb{R}^d \mid h(t, y) < \infty\}$ at
time $t \in [0, T]$. -/
def domAt {d : ℕ} {T : ℝ} (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal)
    (t : Set.Icc (0 : ℝ) T) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | h t y < ⊤}

/-- Image closure $S_t = \overline{\mathrm{dom} h_t}$ of the effective domain mapping
(Section 7, p. 12). -/
def domainImageClosure {d : ℕ} {T : ℝ}
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal)
    (t : Set.Icc (0 : ℝ) T) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure (domAt h t)

lemma domAt_subset_domainImageClosure {d : ℕ} {T : ℝ}
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal)
    (t : Set.Icc (0 : ℝ) T) :
    domAt h t ⊆ domainImageClosure h t :=
  subset_closure

lemma nonempty_epiMap_iff_nonempty_domAt {d : ℕ} {T : ℝ}
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal)
    (t : Set.Icc (0 : ℝ) T) :
    (epiMap h t).Nonempty ↔ (domAt h t).Nonempty := by
  constructor
  · rintro ⟨⟨x, α⟩, hle⟩
    exact ⟨x, lt_of_le_of_lt hle (EReal.coe_lt_top α)⟩
  · rintro ⟨x, hlt⟩
    rcases eq_bot_or_bot_lt (h t x) with hbot | hgt
    · exact ⟨(x, 0), by simp [hbot]⟩
    · have hcoe : ((h t x).toReal : EReal) = h t x :=
        EReal.coe_toReal (ne_of_lt hlt) (ne_of_gt hgt)
      exact ⟨(x, (h t x).toReal), by simp [hcoe]⟩

lemma IsNormalIntegrand.lowerSemicontinuous {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h) (t : Set.Icc (0 : ℝ) T) :
    LowerSemicontinuous (h t) := by
  intro x a ha
  rcases EReal.exists_between_coe_real ha with ⟨r, har, hr_lt⟩
  have hnot : (x, r) ∉ epiMap h t := not_le_of_gt hr_lt
  rcases Metric.isOpen_iff.mp (hh.1 t).isOpen_compl (x, r) hnot with ⟨δ, hδ, hball⟩
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  refine lt_of_lt_of_le har ?_
  by_contra hle
  push Not at hle
  have hy_in : (y, r) ∈ Metric.ball (x, r) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hy (by simpa using hδ)
  exact hball hy_in (le_of_lt hle)

end NormalIntegrands

/-! ### Extended-real integral functional $K$ and Assumption 2 (`\thlabel{ass:clS}`) -/

section ExtendedIntegral

/-- Positive part $z^+ \in [0, \infty]$ of an extended real number $z \in \overline{\mathbb{R}}$. -/
noncomputable def erealPosPart (z : EReal) : ℝ≥0∞ :=
  if z = ⊤ then ⊤ else ENNReal.ofReal (max 0 z.toReal)

/-- Negative part $z^- \in [0, \infty]$ of an extended real number $z \in \overline{\mathbb{R}}$. -/
noncomputable def erealNegPart (z : EReal) : ℝ≥0∞ :=
  if z = ⊥ then ⊤ else ENNReal.ofReal (max 0 (-z.toReal))

@[simp]
lemma erealPosPart_top : erealPosPart ⊤ = ⊤ := rfl

@[simp]
lemma erealPosPart_bot : erealPosPart ⊥ = 0 := by
  simp [erealPosPart]

@[simp]
lemma erealPosPart_coe (r : ℝ) : erealPosPart (r : EReal) = ENNReal.ofReal (max 0 r) := by
  simp [erealPosPart]

@[simp]
lemma erealNegPart_top : erealNegPart ⊤ = 0 := by
  simp [erealNegPart]

@[simp]
lemma erealNegPart_bot : erealNegPart ⊥ = ⊤ := rfl

@[simp]
lemma erealNegPart_coe (r : ℝ) : erealNegPart (r : EReal) = ENNReal.ofReal (max 0 (-r)) := by
  simp [erealNegPart]

lemma erealPosPart_mono {z₁ z₂ : EReal} (hle : z₁ ≤ z₂) :
    erealPosPart z₁ ≤ erealPosPart z₂ := by
  by_cases h2 : z₂ = ⊤
  · simp [h2]
  · have h1 : z₁ ≠ ⊤ := fun h ↦ h2 (top_unique (h ▸ hle))
    simp only [erealPosPart, h1, h2, ↓reduceIte]
    rcases eq_bot_or_bot_lt z₁ with rfl | hbot
    · simp
    · apply ENNReal.ofReal_le_ofReal
      exact max_le_max_left 0 (EReal.toReal_le_toReal hle (ne_of_gt hbot) h2)

lemma erealNegPart_anti {z₁ z₂ : EReal} (hle : z₁ ≤ z₂) :
    erealNegPart z₂ ≤ erealNegPart z₁ := by
  by_cases h1 : z₁ = ⊥
  · simp [h1]
  · have h2 : z₂ ≠ ⊥ := fun h ↦ h1 (bot_unique (h ▸ hle))
    simp only [erealNegPart, h1, h2, ↓reduceIte]
    rcases eq_top_or_lt_top z₂ with rfl | htop
    · simp
    · apply ENNReal.ofReal_le_ofReal
      exact max_le_max_left 0
        (neg_le_neg (EReal.toReal_le_toReal hle h1 (ne_of_lt htop)))

private lemma measurable_erealToReal : Measurable EReal.toReal := by
  refine measurable_of_Ioi fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · have h_eq : EReal.toReal ⁻¹' Set.Ioi r = Set.Ioo (r : EReal) ⊤ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo]
      rcases eq_top_or_lt_top z with rfl | htop
      · simp [hr]
      · rcases eq_bot_or_bot_lt z with rfl | hbot
        · simp [hr]
        · have hcoe : ((z.toReal : ℝ) : EReal) = z :=
            EReal.coe_toReal (ne_of_lt htop) (ne_of_gt hbot)
          conv_rhs => rw [← hcoe]
          rw [EReal.coe_lt_coe_iff]
          exact ⟨fun h ↦ ⟨h, EReal.coe_lt_top _⟩, fun h ↦ h.1⟩
    rw [h_eq]
    exact measurableSet_Ioo
  · push Not at hr
    have h_eq : EReal.toReal ⁻¹' Set.Ioi r = Set.Ioi (r : EReal) ∪ {⊥} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_singleton_iff]
      rcases eq_top_or_lt_top z with rfl | htop
      · simp [hr, EReal.coe_lt_top]
      · rcases eq_bot_or_bot_lt z with rfl | hbot
        · simp [hr]
        · have hcoe : ((z.toReal : ℝ) : EReal) = z :=
            EReal.coe_toReal (ne_of_lt htop) (ne_of_gt hbot)
          conv_rhs => rw [← hcoe]
          rw [EReal.coe_lt_coe_iff]
          simp
    rw [h_eq]
    exact measurableSet_Ioi.union (measurableSet_singleton ⊥)

lemma measurable_erealPosPart : Measurable erealPosPart :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (ENNReal.measurable_ofReal.comp ((measurable_const.max measurable_id).comp
      measurable_erealToReal))

lemma measurable_erealNegPart : Measurable erealNegPart :=
  Measurable.ite (measurableSet_singleton ⊥) measurable_const
    (ENNReal.measurable_ofReal.comp ((measurable_const.max measurable_neg).comp
      measurable_erealToReal))

private lemma toEReal_mono {a b : ℝ≥0∞} (hab : a ≤ b) : a.toEReal ≤ b.toEReal := by
  by_cases hb : b = ⊤
  · subst hb
    exact le_top
  · have ha : a ≠ ⊤ := fun h ↦ hb (top_unique (h ▸ hab))
    rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, EReal.coe_le_coe_iff]
    exact ENNReal.toReal_mono hb hab

private lemma ereal_sub_le_sub {x y z t : EReal} (hxy : x ≤ y) (htz : t ≤ z) :
    x - z ≤ y - t :=
  EReal.sub_le_sub hxy htz

/-- Extended-real integral $\int_\Omega f \, d\mu \in \overline{\mathbb{R}}$ defined in convex
analysis as $+\infty$ unless the positive part $f^+$ is $\mu$-integrable, and otherwise as
$\int_\Omega f^+ \, d\mu - \int_\Omega f^- \, d\mu$ (Section 7, p. 12). -/
noncomputable def extendedIntegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → EReal) : EReal :=
  if ∫⁻ t, erealPosPart (f t) ∂μ = ⊤ then ⊤
  else (∫⁻ t, erealPosPart (f t) ∂μ).toEReal - (∫⁻ t, erealNegPart (f t) ∂μ).toEReal

lemma extendedIntegral_eq_top_of_lintegral_pos_eq_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → EReal} (hpos : ∫⁻ t, erealPosPart (f t) ∂μ = ⊤) :
    extendedIntegral μ f = ⊤ := by
  simp [extendedIntegral, hpos]

lemma extendedIntegral_of_lintegral_pos_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → EReal} (hpos : ∫⁻ t, erealPosPart (f t) ∂μ ≠ ⊤) :
    extendedIntegral μ f =
      (∫⁻ t, erealPosPart (f t) ∂μ).toEReal - (∫⁻ t, erealNegPart (f t) ∂μ).toEReal := by
  simp [extendedIntegral, hpos]

lemma extendedIntegral_mono {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → EReal} (hfg : ∀ t, f t ≤ g t) :
    extendedIntegral μ f ≤ extendedIntegral μ g := by
  dsimp only [extendedIntegral]
  have hpos : ∫⁻ t, erealPosPart (f t) ∂μ ≤ ∫⁻ t, erealPosPart (g t) ∂μ :=
    lintegral_mono fun t ↦ erealPosPart_mono (hfg t)
  have hneg : ∫⁻ t, erealNegPart (g t) ∂μ ≤ ∫⁻ t, erealNegPart (f t) ∂μ :=
    lintegral_mono fun t ↦ erealNegPart_anti (hfg t)
  by_cases hg : ∫⁻ t, erealPosPart (g t) ∂μ = ⊤
  · simp [hg]
  · have hf : ∫⁻ t, erealPosPart (f t) ∂μ ≠ ⊤ :=
      fun h ↦ hg (top_unique (h ▸ hpos))
    simp only [hf, hg, ↓reduceIte]
    exact ereal_sub_le_sub (toEReal_mono hpos) (toEReal_mono hneg)

lemma extendedIntegral_mono_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → EReal} (hfg : ∀ᵐ t ∂μ, f t ≤ g t) :
    extendedIntegral μ f ≤ extendedIntegral μ g := by
  dsimp only [extendedIntegral]
  have hpos : ∫⁻ t, erealPosPart (f t) ∂μ ≤ ∫⁻ t, erealPosPart (g t) ∂μ :=
    lintegral_mono_ae (hfg.mono fun _ h ↦ erealPosPart_mono h)
  have hneg : ∫⁻ t, erealNegPart (g t) ∂μ ≤ ∫⁻ t, erealNegPart (f t) ∂μ :=
    lintegral_mono_ae (hfg.mono fun _ h ↦ erealNegPart_anti h)
  by_cases hg : ∫⁻ t, erealPosPart (g t) ∂μ = ⊤
  · simp [hg]
  · have hf : ∫⁻ t, erealPosPart (f t) ∂μ ≠ ⊤ :=
      fun h ↦ hg (top_unique (h ▸ hpos))
    simp only [hf, hg, ↓reduceIte]
    exact ereal_sub_le_sub (toEReal_mono hpos) (toEReal_mono hneg)

lemma extendedIntegral_lt_top_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → EReal} :
    extendedIntegral μ f < ⊤ ↔ ∫⁻ t, erealPosPart (f t) ∂μ < ⊤ := by
  dsimp only [extendedIntegral]
  by_cases h : ∫⁻ t, erealPosPart (f t) ∂μ = ⊤
  · simp [h]
  · simp only [h, ↓reduceIte]
    refine ⟨fun _ ↦ lt_top_iff_ne_top.mpr h, fun _ ↦ ?_⟩
    set p : ℝ≥0∞ := ∫⁻ t, erealPosPart (f t) ∂μ
    set q : ℝ≥0∞ := ∫⁻ t, erealNegPart (f t) ∂μ
    have hp_coe : ((p.toReal : ℝ) : EReal) = p.toEReal :=
      EReal.coe_ennreal_toReal h
    by_cases hq : q = ⊤
    · simp [hq]
    · have hq_coe : ((q.toReal : ℝ) : EReal) = q.toEReal :=
        EReal.coe_ennreal_toReal hq
      rw [← hp_coe, ← hq_coe, ← EReal.coe_sub]
      exact EReal.coe_lt_top _

/-- Integral functional $K(y) = \int_{[0, T]} h(t, y(t)) \, \mu(dt)$ (Section 7, p. 12). -/
noncomputable def functionalK {d : ℕ} {T : ℝ}
    (μ : Measure (Set.Icc (0 : ℝ) T))
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal)
    (y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)) : EReal :=
  extendedIntegral μ (fun t ↦ h t (y t))

@[simp]
lemma functionalK_apply {d : ℕ} {T : ℝ}
    (μ : Measure (Set.Icc (0 : ℝ) T))
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal)
    (y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)) :
    functionalK μ h y = extendedIntegral μ (fun t ↦ h t (y t)) :=
  rfl

/-- Effective domain $\mathrm{dom}\, K = \{y : [0, T] \to \mathbb{R}^d \mid K(y) < \infty\}$
of the integral functional $K$. -/
def domFunctionalK {d : ℕ} {T : ℝ}
    (μ : Measure (Set.Icc (0 : ℝ) T))
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal) :
    Set (Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)) :=
  {y | functionalK μ h y < ⊤}

@[simp]
lemma mem_domFunctionalK_iff {d : ℕ} {T : ℝ}
    {μ : Measure (Set.Icc (0 : ℝ) T)}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    {y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)} :
    y ∈ domFunctionalK μ h ↔ functionalK μ h y < ⊤ :=
  Iff.rfl

/-- Convex-analytic integrand regularity and pointwise density condition: $\mu$ is a nonnegative
Borel measure on $[0, T]$, $h : [0, T] \times \mathbb{R}^d \to \overline{\mathbb{R}}$ is a
convex normal integrand, $S_t = \overline{\mathrm{dom}\, h_t}$ admits a càdlàg representation
$S_t = \overline{\{y(t) \mid y \in \mathcal{D}(S)\}}$ for all $t \in [0, T]$, and
$\mathcal{D}(S) = \overline{\mathrm{dom}\, K \cap \mathcal{D}(S)}$ with respect to pointwise
convergence. -/
structure AssumptionTwo {d : ℕ} {T : ℝ}
    (μ : Measure (Set.Icc (0 : ℝ) T))
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal) : Prop where
  isConvexNormal : IsConvexNormalIntegrand h
  rep_domainImageClosure : HasCadlagRepresentation (domainImageClosure h)
  pointwise_dense : ∀ y ∈ cadlagSelections (domainImageClosure h),
    ∀ (F : Finset (Set.Icc (0 : ℝ) T)) (ε : ℝ), 0 < ε →
      ∃ y' ∈ domFunctionalK μ h ∩ cadlagSelections (domainImageClosure h),
        ∀ t ∈ F, dist (y' t) (y t) < ε

end ExtendedIntegral

/-! ### Epigraphical Castaing sequence, joint measurability, and weak duality -/

section EpigraphCastaing

/-- Local Borel measurable space structure on $\mathbb{R}^d$. -/
local instance instMeasurableSpaceEuclideanSpace (d : ℕ) :
    MeasurableSpace (EuclideanSpace ℝ (Fin d)) :=
  borel (EuclideanSpace ℝ (Fin d))

local instance instBorelSpaceEuclideanSpace (d : ℕ) :
    BorelSpace (EuclideanSpace ℝ (Fin d)) :=
  ⟨rfl⟩

private noncomputable def epiOrZeroMap {d : ℕ} {T : ℝ}
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal)
    (t : Set.Icc (0 : ℝ) T) : Set (EuclideanSpace ℝ (Fin d) × ℝ) := by
  classical
  exact if (epiMap h t).Nonempty then epiMap h t else {(0, 0)}

private lemma nonempty_epiOrZeroMap {d : ℕ} {T : ℝ}
    (h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal)
    (t : Set.Icc (0 : ℝ) T) : (epiOrZeroMap h t).Nonempty := by
  dsimp only [epiOrZeroMap]
  split_ifs with hne
  · exact hne
  · exact ⟨(0, 0), Set.mem_singleton _⟩

private lemma isClosed_epiOrZeroMap {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h) (t : Set.Icc (0 : ℝ) T) :
    IsClosed (epiOrZeroMap h t) := by
  dsimp only [epiOrZeroMap]
  split_ifs
  · exact hh.1 t
  · exact isClosed_singleton

private lemma isEffrosMeasurable_epiOrZeroMap {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h) :
    MeasureTheory.IsEffrosMeasurable (epiOrZeroMap h) := by
  intro U hU
  by_cases h0 : ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ U
  · have h_eq : SetValuedMap.preimage (epiOrZeroMap h) U =
        SetValuedMap.preimage (epiMap h) U ∪
          (SetValuedMap.preimage (epiMap h) Set.univ)ᶜ := by
      ext t
      simp only [SetValuedMap.mem_preimage_iff, epiOrZeroMap, Set.mem_union, Set.mem_compl_iff,
        Set.inter_univ]
      split_ifs with hne
      · exact ⟨fun h1 ↦ Or.inl h1, fun h1 ↦ h1.elim id fun hn ↦ absurd hne hn⟩
      · exact ⟨fun _ ↦ Or.inr hne, fun _ ↦ ⟨(0, 0), Set.mem_singleton _, h0⟩⟩
    rw [h_eq]
    exact (hh.2 U hU).union (hh.2 Set.univ isOpen_univ).compl
  · have h_eq : SetValuedMap.preimage (epiOrZeroMap h) U =
        SetValuedMap.preimage (epiMap h) U := by
      ext t
      simp only [SetValuedMap.mem_preimage_iff, epiOrZeroMap]
      split_ifs with hne
      · rfl
      · simp only [Set.singleton_inter_of_notMem h0, Set.not_nonempty_empty, false_iff]
        exact fun ⟨p, hp, _⟩ ↦ hne ⟨p, hp⟩
    rw [h_eq]
    exact hh.2 U hU

/-- Castaing representation of $\mathrm{epi} h$ for a normal integrand $h$ (Section 7):
there exists a sequence of Borel-measurable selectors $\sigma_k : [0, T] \to \mathbb{R}^d \times
\mathbb{R}$ such that $\sigma_k(t) \in \mathrm{epi} h(t)$ and
$\mathrm{epi} h(t) = \overline{\{\sigma_k(t) \mid k \in \mathbb{N}\}}$ whenever
$\mathrm{epi} h(t) \neq \emptyset$. -/
theorem exists_castaing_epiMap {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h) :
    ∃ σ : ℕ → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) × ℝ,
      (∀ k, Measurable (σ k)) ∧
      (∀ k t, (epiMap h t).Nonempty → σ k t ∈ epiMap h t) ∧
      (∀ t, (epiMap h t).Nonempty → epiMap h t = closure (Set.range (fun k ↦ σ k t))) := by
  rcases MeasureTheory.exists_castaing_seq (nonempty_epiOrZeroMap h)
      (isClosed_epiOrZeroMap hh) (isEffrosMeasurable_epiOrZeroMap hh) with
    ⟨σ, hσ_meas, hσ_mem, hσ_dense⟩
  refine ⟨σ, hσ_meas, fun k t hne ↦ ?_, fun t hne ↦ ?_⟩
  · have hm := hσ_mem k t
    dsimp only [epiOrZeroMap] at hm
    split_ifs at hm
    exact hm
  · have hd := hσ_dense t
    dsimp only [epiOrZeroMap] at hd
    split_ifs at hd
    exact hd

/-- Every normal integrand $h : [0, T] \times \mathbb{R}^d \to \overline{\mathbb{R}}$ is jointly
Borel measurable. -/
theorem IsNormalIntegrand.measurable_uncurry {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h) :
    Measurable (Function.uncurry h) := by
  rcases exists_castaing_epiMap hh with ⟨σ, hσ_meas, hσ_mem, hσ_dense⟩
  refine measurable_of_Iic fun a ↦ ?_
  rcases eq_top_or_lt_top a with rfl | ha_top
  · simp
  · rcases eq_bot_or_bot_lt a with rfl | ha_bot
    · have h_eq : Function.uncurry h ⁻¹' Set.Iic (⊥ : EReal) =
          ⋂ m : ℕ, Function.uncurry h ⁻¹' Set.Iic (((-(m : ℝ)) : ℝ) : EReal) := by
        ext ⟨t, x⟩
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Function.uncurry_apply_pair,
          le_bot_iff]
        constructor
        · intro hbot m
          simp [hbot]
        · intro hall
          by_contra hne
          have hlt : h t x < ⊤ := lt_of_le_of_lt (hall 0) (by simp)
          have hcoe : ((h t x).toReal : EReal) = h t x :=
            EReal.coe_toReal (ne_of_lt hlt) hne
          rcases exists_nat_gt (-(h t x).toReal) with ⟨m, hm⟩
          have hm' := hall m
          rw [← hcoe, EReal.coe_le_coe_iff] at hm'
          linarith
      rw [h_eq]
      refine MeasurableSet.iInter fun m ↦ ?_
      have h_sub : Function.uncurry h ⁻¹' Set.Iic (((-(m : ℝ)) : ℝ) : EReal) =
          (SetValuedMap.preimage (epiMap h) Set.univ ×ˢ Set.univ) ∩
            ⋂ n : ℕ, ⋃ k : ℕ,
              {p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) |
                dist (p.2, (-(m : ℝ))) (σ k p.1) < 1 / ((n : ℝ) + 1)} := by
        ext ⟨t, x⟩
        simp only [Set.mem_preimage, Set.mem_Iic, Function.uncurry_apply_pair, Set.mem_inter_iff,
          Set.mem_prod, SetValuedMap.mem_preimage_iff, Set.inter_univ, Set.mem_univ, and_true,
          Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro hle
          have hne : (epiMap h t).Nonempty := ⟨(x, -(m : ℝ)), hle⟩
          refine ⟨hne, fun n ↦ ?_⟩
          have hm_cl : (x, (-(m : ℝ))) ∈ closure (Set.range (fun k ↦ σ k t)) := by
            rw [← hσ_dense t hne]
            exact hle
          rcases Metric.mem_closure_iff.mp hm_cl (1 / ((n : ℝ) + 1)) (by positivity) with
            ⟨_, ⟨k, rfl⟩, hk⟩
          exact ⟨k, hk⟩
        · rintro ⟨hne, hall⟩
          have hm_cl : (x, (-(m : ℝ))) ∈ closure (Set.range (fun k ↦ σ k t)) := by
            refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
            rcases exists_nat_gt (1 / ε) with ⟨n, hn⟩
            rcases hall n with ⟨k, hk⟩
            refine ⟨σ k t, ⟨k, rfl⟩, lt_trans hk ?_⟩
            rw [div_lt_iff₀ (by positivity)]
            have hn' : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
            linarith
          rw [← hσ_dense t hne] at hm_cl
          exact hm_cl
      rw [h_sub]
      refine ((hh.2 Set.univ isOpen_univ).prod MeasurableSet.univ).inter
        (MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_)
      have hcont : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦ dist q.1 q.2) :=
        continuous_fst.dist continuous_snd
      have hmeas_pair : Measurable (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
          ((p.2, (-(m : ℝ))), σ k p.1)) :=
        (measurable_snd.prodMk measurable_const).prodMk ((hσ_meas k).comp measurable_fst)
      exact (hcont.measurable.comp hmeas_pair) measurableSet_Iio
    · have hcoe : ((a.toReal : ℝ) : EReal) = a :=
        EReal.coe_toReal (ne_of_lt ha_top) (ne_of_gt ha_bot)
      rw [← hcoe]
      have h_sub : Function.uncurry h ⁻¹' Set.Iic ((a.toReal : ℝ) : EReal) =
          (SetValuedMap.preimage (epiMap h) Set.univ ×ˢ Set.univ) ∩
            ⋂ n : ℕ, ⋃ k : ℕ,
              {p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) |
                dist (p.2, a.toReal) (σ k p.1) < 1 / ((n : ℝ) + 1)} := by
        ext ⟨t, x⟩
        simp only [Set.mem_preimage, Set.mem_Iic, Function.uncurry_apply_pair, Set.mem_inter_iff,
          Set.mem_prod, SetValuedMap.mem_preimage_iff, Set.inter_univ, Set.mem_univ, and_true,
          Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro hle
          have hne : (epiMap h t).Nonempty := ⟨(x, a.toReal), hle⟩
          refine ⟨hne, fun n ↦ ?_⟩
          have hm_cl : (x, a.toReal) ∈ closure (Set.range (fun k ↦ σ k t)) := by
            rw [← hσ_dense t hne]
            exact hle
          rcases Metric.mem_closure_iff.mp hm_cl (1 / ((n : ℝ) + 1)) (by positivity) with
            ⟨_, ⟨k, rfl⟩, hk⟩
          exact ⟨k, hk⟩
        · rintro ⟨hne, hall⟩
          have hm_cl : (x, a.toReal) ∈ closure (Set.range (fun k ↦ σ k t)) := by
            refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
            rcases exists_nat_gt (1 / ε) with ⟨n, hn⟩
            rcases hall n with ⟨k, hk⟩
            refine ⟨σ k t, ⟨k, rfl⟩, lt_trans hk ?_⟩
            rw [div_lt_iff₀ (by positivity)]
            have hn' : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
            linarith
          rw [← hσ_dense t hne] at hm_cl
          exact hm_cl
      rw [h_sub]
      refine ((hh.2 Set.univ isOpen_univ).prod MeasurableSet.univ).inter
        (MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_)
      have hcont : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) ×
          (EuclideanSpace ℝ (Fin d) × ℝ) ↦ dist q.1 q.2) :=
        continuous_fst.dist continuous_snd
      have hmeas_pair : Measurable (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
          ((p.2, a.toReal), σ k p.1)) :=
        (measurable_snd.prodMk measurable_const).prodMk ((hσ_meas k).comp measurable_fst)
      exact (hcont.measurable.comp hmeas_pair) measurableSet_Iio

lemma IsNormalIntegrand.measurable_comp {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h) {y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)}
    (hy : Measurable y) :
    Measurable (fun t ↦ h t (y t)) :=
  hh.measurable_uncurry.comp (measurable_id.prodMk hy)

/-- Pointwise infimum representation $t \mapsto \inf_{y \in \mathbb{R}^d} h(t, y)$ via a Castaing
sequence of $\mathrm{epi}\, h$, establishing Borel measurability of the infimum integrand. -/
theorem IsNormalIntegrand.measurable_iInf {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsNormalIntegrand h) :
    Measurable (fun t : Set.Icc (0 : ℝ) T ↦ ⨅ y : EuclideanSpace ℝ (Fin d), h t y) := by
  rcases exists_castaing_epiMap hh with ⟨σ, hσ_meas, hσ_mem, hσ_dense⟩
  classical
  have h_eq : (fun t : Set.Icc (0 : ℝ) T ↦ ⨅ y : EuclideanSpace ℝ (Fin d), h t y) =
      fun t ↦ if t ∈ SetValuedMap.preimage (epiMap h) Set.univ then
        ⨅ k : ℕ, ((σ k t).2 : EReal) else ⊤ := by
    ext t
    simp only [SetValuedMap.mem_preimage_iff, Set.inter_univ]
    split_ifs with hne
    · refine le_antisymm ?_ ?_
      · refine le_iInf fun k ↦ ?_
        exact (iInf_le (fun y ↦ h t y) (σ k t).1).trans (hσ_mem k t hne)
      · refine le_iInf fun y ↦ ?_
        rcases eq_top_or_lt_top (h t y) with htop | hlt
        · simp [htop]
        · rcases eq_bot_or_bot_lt (h t y) with hbot | hgt
          · by_contra hnot
            push Not at hnot
            have hL_gt : (⊥ : EReal) < ⨅ k : ℕ, ((σ k t).2 : EReal) :=
              lt_of_le_of_lt bot_le hnot
            have hlt_top : (⨅ k : ℕ, ((σ k t).2 : EReal)) < ⊤ :=
              lt_of_le_of_lt (iInf_le (fun k ↦ ((σ k t).2 : EReal)) 0) (EReal.coe_lt_top _)
            have hcoe : (((⨅ k : ℕ, ((σ k t).2 : EReal)).toReal : ℝ) : EReal) =
                ⨅ k : ℕ, ((σ k t).2 : EReal) :=
              EReal.coe_toReal (ne_of_lt hlt_top) (ne_of_gt hL_gt)
            let r := (⨅ k : ℕ, ((σ k t).2 : EReal)).toReal - 1
            have hy_mem : (y, r) ∈ closure (Set.range (fun k ↦ σ k t)) := by
              rw [← hσ_dense t hne]
              simp [hbot]
            rcases Metric.mem_closure_iff.mp hy_mem (1 / 2) (by norm_num) with
              ⟨_, ⟨k, rfl⟩, hk⟩
            rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hk
            have hk_le : (⨅ j : ℕ, ((σ j t).2 : EReal)) ≤ ((σ k t).2 : EReal) :=
              iInf_le (fun j ↦ ((σ j t).2 : EReal)) k
            rw [← hcoe, EReal.coe_le_coe_iff] at hk_le
            dsimp only [r] at hk
            linarith
          · have hcoe : ((h t y).toReal : EReal) = h t y :=
              EReal.coe_toReal (ne_of_lt hlt) (ne_of_gt hgt)
            have hy_mem : (y, (h t y).toReal) ∈ closure (Set.range (fun k ↦ σ k t)) := by
              rw [← hσ_dense t hne]
              simp [hcoe]
            set L : EReal := ⨅ k : ℕ, ((σ k t).2 : EReal)
            rcases eq_bot_or_bot_lt L with hL_bot | hL_bot
            · rw [hL_bot]
              exact bot_le
            · have hL_top : L < ⊤ :=
                lt_of_le_of_lt (iInf_le (fun k ↦ ((σ k t).2 : EReal)) 0) (EReal.coe_lt_top _)
              have hL_coe : ((L.toReal : ℝ) : EReal) = L :=
                EReal.coe_toReal (ne_of_lt hL_top) (ne_of_gt hL_bot)
              rw [← hL_coe, ← hcoe, EReal.coe_le_coe_iff]
              refine le_of_forall_pos_le_add fun ε hε ↦ ?_
              rcases Metric.mem_closure_iff.mp hy_mem ε hε with ⟨_, ⟨k, rfl⟩, hk⟩
              rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hk
              have hk_le : L ≤ ((σ k t).2 : EReal) :=
                iInf_le (fun j ↦ ((σ j t).2 : EReal)) k
              rw [← hL_coe, EReal.coe_le_coe_iff] at hk_le
              linarith
    · have hall_top : ∀ y : EuclideanSpace ℝ (Fin d), h t y = ⊤ := by
        intro y
        by_contra hne_top
        exact hne ((nonempty_epiMap_iff_nonempty_domAt h t).mpr ⟨y, lt_top_iff_ne_top.mpr hne_top⟩)
      simp [hall_top]
  rw [h_eq]
  refine Measurable.ite (hh.2 Set.univ isOpen_univ) ?_ measurable_const
  refine measurable_of_Ici fun a ↦ ?_
  have h_pre : (fun t ↦ ⨅ k : ℕ, ((σ k t).2 : EReal)) ⁻¹' Set.Ici a =
      ⋂ k : ℕ, (fun t ↦ ((σ k t).2 : EReal)) ⁻¹' Set.Ici a := by
    ext t
    simp [le_iInf_iff]
  rw [h_pre]
  exact MeasurableSet.iInter fun k ↦
    (measurable_coe_real_ereal.comp (measurable_snd.comp (hσ_meas k))) measurableSet_Ici

/-- Weak duality bound for extended-real integral functionals: for every integrand $h$ and Borel
measure $\mu$,
$\int_{[0, T]} \inf_{y \in \mathbb{R}^d} h(t, y) \, \mu(dt) \le \inf_{y \in \mathcal{D}(S)}
K(y)$. -/
theorem iInf_extendedIntegral_le_sInf_functionalK {d : ℕ} {T : ℝ}
    {μ : Measure (Set.Icc (0 : ℝ) T)}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal} :
    extendedIntegral μ (fun t ↦ ⨅ y : EuclideanSpace ℝ (Fin d), h t y) ≤
      sInf {z : EReal | ∃ y ∈ cadlagSelections (domainImageClosure h), functionalK μ h y = z} := by
  refine le_sInf ?_
  rintro z ⟨y, _, rfl⟩
  exact extendedIntegral_mono fun t ↦ iInf_le (fun x ↦ h t x) (y t)

end EpigraphCastaing

end Papers.arxiv_2204_04632
