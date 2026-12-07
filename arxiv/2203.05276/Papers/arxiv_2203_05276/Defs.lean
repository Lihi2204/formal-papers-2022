module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, Xiaoxi Jia, Christian
   Kanzow, Patrick Mehlitz, "Constrained composite optimization and augmented Lagrangian
   methods", arXiv:2203.05276 (v4), https://arxiv.org/abs/2203.05276, DOI:
   https://doi.org/10.1007/s10107-022-01922-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Core Definitions and Variational Calculus Helpers for Constrained Composite Optimization

Shared definitions and fundamental first-order variational calculus lemmas for the constrained
composite optimization problem `(P)`, its slack reformulation `(P_S)`, the safeguarded augmented
Lagrangian method (Algorithm 1), and the associated feasibility/constraint-violation formulations
from De Marchi–Jia–Kanzow–Mehlitz (`arXiv:2203.05276v4`).

All definitions are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers over
real Hilbert spaces (`WithLp 2 (X × Y)` for product Hilbert spaces).

## Main declarations

- `compositeObj`, `effDomain`, `AttentiveTendsto`, `IsEpsStationary`, `IsStationary`.
- `IsFeasible`, `IsLocalMinimizer`, `IsMStationary`, `IsAMStationary`, `amRegularityMap`,
  `IsAMRegular`.
- `slackObjF`, `slackObjG`, `slackConstraint`, `slackConstraintSet`,
  `augLagSlackSmooth`, `augLagSlackNonsmooth`, `augLagSlack`, `augLag`.
- `IsALMIterateSeq`.
- Calculus bridges: `mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt`,
  `mem_innerFrechetSubdiff_add_coe_iff_of_hasGradientAt`,
  `mem_innerFrechetSubdiff_separable_charIndicator_iff`,
  `mem_innerLimitingSubdiff_separable_charIndicator_iff`, `innerLimitingNormalCone_robust`,
  `eq_zero_of_prodLp_zero_mem_innerLimitingNormalCone_epigraph`,
  `hasGradientAt_augLagSlackSmooth`.

## Source correspondence

Anchored to `arXiv:2203.05276v4`:

- `eq:P` (`TeX/Text/Introduction.tex:4-13`): `compositeObj`, `effDomain`.
- `eq:epsstationary` (`TeX/Text/Preliminaries.tex:15-37`): `AttentiveTendsto`, `IsStationary`,
  `IsEpsStationary`.
- `def:feasible` (`TeX/Text/StationarityConcepts.tex:5-8`): `IsFeasible`, `IsLocalMinimizer`.
- `def:Mstationary` (`TeX/Text/StationarityConcepts.tex:15-31`): `IsMStationary`.
- `def:AMstationary` (`TeX/Text/StationarityConcepts.tex:46-66`): `IsAMStationary`.
- `def:AMregularity` (`TeX/Text/StationarityConcepts.tex:225-236`): `amRegularityMap`,
  `IsAMRegular`.
- `eq:ALMz:P`, `eq:Lz`, `eq:L`, `eq:fz`, `eq:gz` (`TeX/Text/ALM/ALM.tex:4-14, 65-72, 108-115`,
  `TeX/Text/FB/ALMinner.tex:7-16`): `slackObjF`, `slackObjG`, `slackConstraint`,
  `slackConstraintSet`, `augLagSlackSmooth`, `augLagSlackNonsmooth`, `augLagSlack`, `augLag`.
- `alg:ALM` (`TeX/Alg/ALM.tex:1-25`): `IsALMIterateSeq`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2203_05276

section BasicDefinitions

variable {X Y : Type*}

/-- The composite objective function `q(x) = f(x) + g(x)` of problem `(P)`. -/
noncomputable def compositeObj (f : X → ℝ) (g : X → EReal) (x : X) : EReal :=
  (f x : EReal) + g x

/-- Definitional unfolding of `compositeObj`. -/
theorem compositeObj_def (f : X → ℝ) (g : X → EReal) :
    compositeObj f g = fun x ↦ (f x : EReal) + g x := by rfl

@[simp]
theorem compositeObj_apply (f : X → ℝ) (g : X → EReal) (x : X) :
    compositeObj f g x = (f x : EReal) + g x := by rfl

/-- The finite effective domain `{x | h x ≠ ⊥ ∧ h x ≠ ⊤}` of an extended real function `h`. -/
def effDomain (h : X → EReal) : Set X :=
  {x | h x ≠ ⊥ ∧ h x ≠ ⊤}

/-- Definitional unfolding of `effDomain`. -/
theorem effDomain_def (h : X → EReal) :
    effDomain h = {x | h x ≠ ⊥ ∧ h x ≠ ⊤} := by rfl

@[simp]
theorem mem_effDomain_iff {h : X → EReal} {x : X} :
    x ∈ effDomain h ↔ h x ≠ ⊥ ∧ h x ≠ ⊤ := by rfl

/-- For a composite objective `q = f + g`, `x ∈ effDomain (compositeObj f g)` iff
`x ∈ effDomain g`. -/
theorem mem_effDomain_compositeObj_iff {f : X → ℝ} {g : X → EReal} {x : X} :
    x ∈ effDomain (compositeObj f g) ↔ x ∈ effDomain g := by
  simp only [mem_effDomain_iff, compositeObj_apply]
  constructor
  · rintro ⟨hbot, htop⟩
    refine ⟨fun hb ↦ hbot ?_, fun ht ↦ htop ?_⟩
    · rw [hb, EReal.add_bot]
    · rw [ht, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · rintro ⟨hbot, htop⟩
    have hg : g x = ((g x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hg, ← EReal.coe_add]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- `h`-attentive convergence `u k →_h x`: `x ∈ effDomain h`, `u k → x`, and `h (u k) → h x`
in `EReal`. -/
def AttentiveTendsto [TopologicalSpace X] (h : X → EReal) (u : ℕ → X) (x : X) : Prop :=
  x ∈ effDomain h ∧ Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ h (u k)) atTop (𝓝 (h x))

/-- Definitional unfolding of `AttentiveTendsto`. -/
theorem attentiveTendsto_def [TopologicalSpace X] (h : X → EReal) (u : ℕ → X) (x : X) :
    AttentiveTendsto h u x =
      (x ∈ effDomain h ∧ Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ h (u k)) atTop (𝓝 (h x))) := by
  rfl

@[simp]
theorem attentiveTendsto_iff [TopologicalSpace X] {h : X → EReal} {u : ℕ → X} {x : X} :
    AttentiveTendsto h u x ↔
      x ∈ effDomain h ∧ Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ h (u k)) atTop (𝓝 (h x)) := by
  rfl

/-- Real-valued characterization of attentive convergence in `EReal`. -/
theorem attentiveTendsto_iff_toReal [TopologicalSpace X] {h : X → EReal} {u : ℕ → X} {x : X} :
    AttentiveTendsto h u x ↔
      x ∈ effDomain h ∧ Tendsto u atTop (𝓝 x) ∧
        (∀ᶠ k in atTop, u k ∈ effDomain h) ∧
        Tendsto (fun k ↦ (h (u k)).toReal) atTop (𝓝 (h x).toReal) := by
  rw [attentiveTendsto_iff]
  constructor
  · rintro ⟨hx, hu, hh⟩
    refine ⟨hx, hu, ?_, ?_⟩
    · have hne_bot : ∀ᶠ y : EReal in 𝓝 (h x), y ≠ ⊥ := isOpen_ne.mem_nhds hx.1
      have hne_top : ∀ᶠ y : EReal in 𝓝 (h x), y ≠ ⊤ := isOpen_ne.mem_nhds hx.2
      exact (hh.eventually (hne_bot.and hne_top)).mono fun k hk ↦ hk
    · rw [Metric.tendsto_nhds]
      intro ε hε
      set r : ℝ := (h x).toReal
      have hr : h x = (r : EReal) := (EReal.coe_toReal hx.2 hx.1).symm
      have hlt : ((r - ε : ℝ) : EReal) < h x := by
        rw [hr]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have hgt : h x < ((r + ε : ℝ) : EReal) := by
        rw [hr]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have hmem : Set.Ioo ((r - ε : ℝ) : EReal) ((r + ε : ℝ) : EReal) ∈
          𝓝 (h x) := Ioo_mem_nhds hlt hgt
      filter_upwards [hh.eventually hmem] with k hk
      have hk_bot : h (u k) ≠ ⊥ := fun hb ↦ by
        rw [hb] at hk; exact not_lt_bot hk.1
      have hk_top : h (u k) ≠ ⊤ := fun ht ↦ by
        rw [ht] at hk; exact not_top_lt hk.2
      rw [← EReal.coe_toReal hk_top hk_bot, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hk
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx, hu, hev, htr⟩
    refine ⟨hx, hu, ?_⟩
    have hcoe : Tendsto (fun k ↦ ((h (u k)).toReal : EReal)) atTop (𝓝 ((h x).toReal : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp htr
    rw [EReal.coe_toReal hx.2 hx.1] at hcoe
    exact hcoe.congr' (hev.mono fun k hk ↦ EReal.coe_toReal hk.2 hk.1)

/-- Attentive convergence for `compositeObj f g` is equivalent to attentive convergence for `g`
whenever `f` is continuous at the limit point. -/
theorem attentiveTendsto_compositeObj_iff [TopologicalSpace X] {f : X → ℝ} {g : X → EReal}
    {u : ℕ → X} {x : X} (hf : ContinuousAt f x) :
    AttentiveTendsto (compositeObj f g) u x ↔ AttentiveTendsto g u x := by
  rw [attentiveTendsto_iff_toReal, attentiveTendsto_iff_toReal]
  simp only [mem_effDomain_compositeObj_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun hu ↦ and_congr_right fun hev ↦ ?_
  have hf_lim : Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f x)) := hf.tendsto.comp hu
  have htr_eq : ∀ {z : X}, z ∈ effDomain g →
      (compositeObj f g z).toReal = f z + (g z).toReal := fun {z} hz ↦ by
    rw [compositeObj_apply, ← EReal.coe_toReal hz.2 hz.1, ← EReal.coe_add]
    simp only [EReal.toReal_coe]
  rw [htr_eq hx]
  constructor
  · intro hq
    have hsub := hq.sub hf_lim
    rw [add_sub_cancel_left] at hsub
    exact hsub.congr' (hev.mono fun k hk ↦ by rw [htr_eq hk, add_sub_cancel_left])
  · intro hg
    exact (hf_lim.add hg).congr' (hev.mono fun k hk ↦ (htr_eq hk).symm)

/-- Feasibility for problem `(P)` (`def:feasible`): `x ∈ dom q` and `c x ∈ D`. -/
def IsFeasible (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (x : X) : Prop :=
  x ∈ effDomain (compositeObj f g) ∧ c x ∈ D

/-- Definitional unfolding of `IsFeasible`. -/
theorem isFeasible_def (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (x : X) :
    IsFeasible f g c D x = (x ∈ effDomain (compositeObj f g) ∧ c x ∈ D) := by rfl

@[simp]
theorem isFeasible_iff {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {x : X} :
    IsFeasible f g c D x ↔ x ∈ effDomain g ∧ c x ∈ D := by
  rw [isFeasible_def, mem_effDomain_compositeObj_iff]

/-- Local minimizer for problem `(P)`: `x` is feasible and minimizes `q` locally over the
feasible set. -/
def IsLocalMinimizer [TopologicalSpace X] (f : X → ℝ) (g : X → EReal) (c : X → Y)
    (D : Set Y) (x : X) : Prop :=
  IsFeasible f g c D x ∧ IsLocalMinOn (compositeObj f g) {z | IsFeasible f g c D z} x

/-- Definitional unfolding of `IsLocalMinimizer`. -/
theorem isLocalMinimizer_def [TopologicalSpace X] (f : X → ℝ) (g : X → EReal) (c : X → Y)
    (D : Set Y) (x : X) :
    IsLocalMinimizer f g c D x =
      (IsFeasible f g c D x ∧ IsLocalMinOn (compositeObj f g) {z | IsFeasible f g c D z} x) := by
  rfl

@[simp]
theorem isLocalMinimizer_iff [TopologicalSpace X] {f : X → ℝ} {g : X → EReal} {c : X → Y}
    {D : Set Y} {x : X} :
    IsLocalMinimizer f g c D x ↔
      IsFeasible f g c D x ∧ IsLocalMinOn (compositeObj f g) {z | IsFeasible f g c D z} x := by
  rfl

/-- Smooth objective component of the slack reformulation `(P_S)` (`eq:ALMz:P`). -/
def slackObjF (f : X → ℝ) (p : WithLp 2 (X × Y)) : ℝ :=
  f p.fst

/-- Definitional unfolding of `slackObjF`. -/
theorem slackObjF_def (f : X → ℝ) : slackObjF f = fun p : WithLp 2 (X × Y) ↦ f p.fst := by rfl

@[simp]
theorem slackObjF_apply (f : X → ℝ) (p : WithLp 2 (X × Y)) : slackObjF f p = f p.fst := by rfl

/-- Nonsmooth objective component of the slack reformulation `(P_S)` (`eq:ALMz:P`). -/
def slackObjG (g : X → EReal) (p : WithLp 2 (X × Y)) : EReal :=
  g p.fst

/-- Definitional unfolding of `slackObjG`. -/
theorem slackObjG_def (g : X → EReal) : slackObjG g = fun p : WithLp 2 (X × Y) ↦ g p.fst := by rfl

@[simp]
theorem slackObjG_apply (g : X → EReal) (p : WithLp 2 (X × Y)) : slackObjG g p = g p.fst := by rfl

/-- Constraint mapping `(x, s) ↦ (c(x) - s, s)` of the slack reformulation `(P_S)` (`eq:ALMz:P`). -/
def slackConstraint [Sub Y] (c : X → Y) (p : WithLp 2 (X × Y)) : WithLp 2 (Y × Y) :=
  WithLp.toLp 2 (c p.fst - p.snd, p.snd)

/-- Definitional unfolding of `slackConstraint`. -/
theorem slackConstraint_def [Sub Y] (c : X → Y) :
    slackConstraint c = fun p : WithLp 2 (X × Y) ↦ WithLp.toLp 2 (c p.fst - p.snd, p.snd) := by
  rfl

@[simp]
theorem slackConstraint_apply [Sub Y] (c : X → Y) (p : WithLp 2 (X × Y)) :
    slackConstraint c p = WithLp.toLp 2 (c p.fst - p.snd, p.snd) := by rfl

/-- Constraint set `{0} × D` of the slack reformulation `(P_S)` (`eq:ALMz:P`) in
`WithLp 2 (Y × Y)`. -/
def slackConstraintSet [Zero Y] (D : Set Y) : Set (WithLp 2 (Y × Y)) :=
  WithLp.ofLp ⁻¹' ({(0 : Y)} ×ˢ D)

/-- Definitional unfolding of `slackConstraintSet`. -/
theorem slackConstraintSet_def [Zero Y] (D : Set Y) :
    slackConstraintSet D = WithLp.ofLp ⁻¹' ({(0 : Y)} ×ˢ D) := by rfl

@[simp]
theorem mem_slackConstraintSet_iff [Zero Y] {D : Set Y} {q : WithLp 2 (Y × Y)} :
    q ∈ slackConstraintSet D ↔ q.fst = 0 ∧ q.snd ∈ D := by rfl

/-- Nonsmooth part `g^S(x, s) = g(x) + δ_D(s)` of the augmented Lagrangian (`eq:gz`). -/
noncomputable def augLagSlackNonsmooth (g : X → EReal) (D : Set Y)
    (p : WithLp 2 (X × Y)) : EReal :=
  g p.fst + charIndicator D p.snd

/-- Definitional unfolding of `augLagSlackNonsmooth`. -/
theorem augLagSlackNonsmooth_def (g : X → EReal) (D : Set Y) :
    augLagSlackNonsmooth g D = fun p : WithLp 2 (X × Y) ↦ g p.fst + charIndicator D p.snd := by rfl

@[simp]
theorem augLagSlackNonsmooth_apply (g : X → EReal) (D : Set Y) (p : WithLp 2 (X × Y)) :
    augLagSlackNonsmooth g D p = g p.fst + charIndicator D p.snd := by rfl

end BasicDefinitions

section InnerProductDefinitions

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A point `x` is stationary for `h : X → EReal` if `0 ∈ ∂h(x)`. -/
def IsStationary (h : X → EReal) (x : X) : Prop :=
  (0 : X) ∈ innerLimitingSubdiff h x

/-- Definitional unfolding of `IsStationary`. -/
theorem isStationary_def (h : X → EReal) (x : X) :
    IsStationary h x = ((0 : X) ∈ innerLimitingSubdiff h x) := by rfl

@[simp]
theorem isStationary_iff {h : X → EReal} {x : X} :
    IsStationary h x ↔ (0 : X) ∈ innerLimitingSubdiff h x := by rfl

/-- A point `x` is `ε`-stationary for `h : X → EReal` (`eq:epsstationary`) if there exists
`η ∈ ∂h(x)` with `‖η‖ ≤ ε`. -/
def IsEpsStationary (h : X → EReal) (ε : ℝ) (x : X) : Prop :=
  ∃ η ∈ innerLimitingSubdiff h x, ‖η‖ ≤ ε

/-- Definitional unfolding of `IsEpsStationary`. -/
theorem isEpsStationary_def (h : X → EReal) (ε : ℝ) (x : X) :
    IsEpsStationary h ε x = (∃ η ∈ innerLimitingSubdiff h x, ‖η‖ ≤ ε) := by rfl

@[simp]
theorem isEpsStationary_iff {h : X → EReal} {ε : ℝ} {x : X} :
    IsEpsStationary h ε x ↔ ∃ η ∈ innerLimitingSubdiff h x, ‖η‖ ≤ ε := by rfl

/-- `0`-stationarity coincides with stationarity. -/
theorem isEpsStationary_zero_iff {h : X → EReal} {x : X} :
    IsEpsStationary h 0 x ↔ IsStationary h x := by
  simp only [isEpsStationary_iff, isStationary_iff, norm_le_zero_iff]
  exact ⟨fun ⟨_, hη, h0⟩ ↦ h0 ▸ hη, fun h0 ↦ ⟨0, h0, rfl⟩⟩

end InnerProductDefinitions

section AugmentedLagrangianDefs

variable {X Y : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Smooth part `f^S(x, s) = f(x) + 1/(2μ) ‖c(x) + μ y - s‖² - (μ/2) ‖y‖²` of the augmented
Lagrangian (`eq:fz`). -/
noncomputable def augLagSlackSmooth (f : X → ℝ) (c : X → Y) (μ : ℝ) (y : Y)
    (p : WithLp 2 (X × Y)) : ℝ :=
  f p.fst + (1 / (2 * μ)) * ‖c p.fst + μ • y - p.snd‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2

/-- Definitional unfolding of `augLagSlackSmooth`. -/
theorem augLagSlackSmooth_def (f : X → ℝ) (c : X → Y) (μ : ℝ) (y : Y) :
    augLagSlackSmooth f c μ y = fun p : WithLp 2 (X × Y) ↦
      f p.fst + (1 / (2 * μ)) * ‖c p.fst + μ • y - p.snd‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2 := by rfl

@[simp]
theorem augLagSlackSmooth_apply (f : X → ℝ) (c : X → Y) (μ : ℝ) (y : Y)
    (p : WithLp 2 (X × Y)) :
    augLagSlackSmooth f c μ y p =
      f p.fst + (1 / (2 * μ)) * ‖c p.fst + μ • y - p.snd‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2 := by rfl

/-- The `μ`-augmented Lagrangian `L^S_μ(x, s, y)` associated to `(P_S)` (`eq:Lz`). -/
noncomputable def augLagSlack (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (μ : ℝ) (y : Y)
    (p : WithLp 2 (X × Y)) : EReal :=
  compositeObj f g p.fst + charIndicator D p.snd +
    ((⟪y, c p.fst - p.snd⟫ + (1 / (2 * μ)) * ‖c p.fst - p.snd‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `augLagSlack`. -/
theorem augLagSlack_def (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (μ : ℝ) (y : Y) :
    augLagSlack f g c D μ y = fun p : WithLp 2 (X × Y) ↦
      compositeObj f g p.fst + charIndicator D p.snd +
        ((⟪y, c p.fst - p.snd⟫ + (1 / (2 * μ)) * ‖c p.fst - p.snd‖ ^ 2 : ℝ) : EReal) := by rfl

@[simp]
theorem augLagSlack_apply (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (μ : ℝ) (y : Y)
    (p : WithLp 2 (X × Y)) :
    augLagSlack f g c D μ y p =
      compositeObj f g p.fst + charIndicator D p.snd +
        ((⟪y, c p.fst - p.snd⟫ + (1 / (2 * μ)) * ‖c p.fst - p.snd‖ ^ 2 : ℝ) : EReal) := by rfl

/-- Completed-square decomposition `L^S_μ(x, s, y) = f^S(x, s) + g^S(x, s)` (`eq:Lz`). -/
theorem augLagSlack_eq_compositeObj (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y)
    {μ : ℝ} (hμ : μ ≠ 0) (y : Y) (p : WithLp 2 (X × Y)) :
    augLagSlack f g c D μ y p =
      (augLagSlackSmooth f c μ y p : EReal) + augLagSlackNonsmooth g D p := by
  have hsq :
      ⟪y, c p.fst - p.snd⟫ + (1 / (2 * μ)) * ‖c p.fst - p.snd‖ ^ 2 =
        (1 / (2 * μ)) * ‖c p.fst + μ • y - p.snd‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2 := by
    have hrearr : c p.fst + μ • y - p.snd = (c p.fst - p.snd) + μ • y := by abel
    rw [hrearr, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
      real_inner_comm (c p.fst - p.snd) y, mul_pow, sq_abs]
    field_simp [hμ]
    ring
  rw [augLagSlack_apply, compositeObj_apply, hsq, augLagSlackSmooth_apply,
    augLagSlackNonsmooth_apply]
  have hr :
      ((f p.fst + (1 / (2 * μ)) * ‖c p.fst + μ • y - p.snd‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) =
        (f p.fst : EReal) +
          (((1 / (2 * μ)) * ‖c p.fst + μ • y - p.snd‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
    rw [← EReal.coe_add]; congr 1; ring
  rw [hr]
  abel

/-- The marginalized (proximal) augmented Lagrangian `L_μ(x, y)` associated to `(P)` (`eq:L`). -/
noncomputable def augLag (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (μ : ℝ) (y : Y)
    (x : X) : EReal :=
  compositeObj f g x +
    (((1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `augLag`. -/
theorem augLag_def (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (μ : ℝ) (y : Y) :
    augLag f g c D μ y = fun x : X ↦
      compositeObj f g x +
        (((1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  rfl

@[simp]
theorem augLag_apply (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (μ : ℝ) (y : Y) (x : X) :
    augLag f g c D μ y x =
      compositeObj f g x +
        (((1 / (2 * μ)) * Metric.infDist (c x + μ • y) D ^ 2 - (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  rfl

end AugmentedLagrangianDefs

section ALMSequenceDefs

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Sequence predicate for Algorithm 1 (`alg:ALM`), encoding the initialization, safeguarded
multiplier selection, `ε_k`-stationary subproblem solve, first-order multiplier update, and
monotone penalty update. -/
def IsALMIterateSeq (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y)
    (μ₀ θ κ : ℝ) (Yset : Set Y)
    (x : ℕ → X) (s yHat y : ℕ → Y) (μ ε : ℕ → ℝ) : Prop :=
  0 < μ₀ ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
    Yset.Nonempty ∧ Bornology.IsBounded Yset ∧
    μ 0 = μ₀ ∧ (∀ k, 0 < μ k) ∧
    (∀ k, yHat k ∈ Yset) ∧ (∀ k, 0 ≤ ε k) ∧
    (∀ k, s k ∈ D) ∧
    (∀ k, IsEpsStationary (augLagSlack f g c D (μ k) (yHat k)) (ε k)
      (WithLp.toLp 2 (x k, s k))) ∧
    (∀ k, y k = yHat k + (μ k)⁻¹ • (c (x k) - s k)) ∧
    μ 1 = μ 0 ∧
    (∀ k, if ‖c (x (k + 1)) - s (k + 1)‖ ≤ θ * ‖c (x k) - s k‖
      then μ (k + 2) = μ (k + 1)
      else μ (k + 2) ≤ κ * μ (k + 1))

/-- Definitional unfolding of `IsALMIterateSeq`. -/
theorem isALMIterateSeq_def (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y)
    (μ₀ θ κ : ℝ) (Yset : Set Y)
    (x : ℕ → X) (s yHat y : ℕ → Y) (μ ε : ℕ → ℝ) :
    IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε =
      (0 < μ₀ ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
        Yset.Nonempty ∧ Bornology.IsBounded Yset ∧
        μ 0 = μ₀ ∧ (∀ k, 0 < μ k) ∧
        (∀ k, yHat k ∈ Yset) ∧ (∀ k, 0 ≤ ε k) ∧
        (∀ k, s k ∈ D) ∧
        (∀ k, IsEpsStationary (augLagSlack f g c D (μ k) (yHat k)) (ε k)
          (WithLp.toLp 2 (x k, s k))) ∧
        (∀ k, y k = yHat k + (μ k)⁻¹ • (c (x k) - s k)) ∧
        μ 1 = μ 0 ∧
        (∀ k, if ‖c (x (k + 1)) - s (k + 1)‖ ≤ θ * ‖c (x k) - s k‖
          then μ (k + 2) = μ (k + 1)
          else μ (k + 2) ≤ κ * μ (k + 1))) := by rfl

@[simp]
theorem isALMIterateSeq_iff {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ} :
    IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε ↔
      0 < μ₀ ∧ θ ∈ Set.Ioo (0 : ℝ) 1 ∧ κ ∈ Set.Ioo (0 : ℝ) 1 ∧
        Yset.Nonempty ∧ Bornology.IsBounded Yset ∧
        μ 0 = μ₀ ∧ (∀ k, 0 < μ k) ∧
        (∀ k, yHat k ∈ Yset) ∧ (∀ k, 0 ≤ ε k) ∧
        (∀ k, s k ∈ D) ∧
        (∀ k, IsEpsStationary (augLagSlack f g c D (μ k) (yHat k)) (ε k)
          (WithLp.toLp 2 (x k, s k))) ∧
        (∀ k, y k = yHat k + (μ k)⁻¹ • (c (x k) - s k)) ∧
        μ 1 = μ 0 ∧
        (∀ k, if ‖c (x (k + 1)) - s (k + 1)‖ ≤ θ * ‖c (x k) - s k‖
          then μ (k + 2) = μ (k + 1)
          else μ (k + 2) ≤ κ * μ (k + 1)) := by rfl

/-- The penalty parameter sequence `{μ_k}` of Algorithm 1 is antitone. -/
theorem IsALMIterateSeq.antitone_mu {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y}
    {μ₀ θ κ : ℝ} {Yset : Set Y}
    {x : ℕ → X} {s yHat y : ℕ → Y} {μ ε : ℕ → ℝ}
    (h : IsALMIterateSeq f g c D μ₀ θ κ Yset x s yHat y μ ε) :
    Antitone μ := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases h with ⟨_, _, hκ, _, _, _, hμpos, _, _, _, _, _, hμ1, hupd⟩
  cases k with
  | zero => exact hμ1.le
  | succ j =>
    have hj := hupd j
    split_ifs at hj
    · exact hj.le
    · exact hj.trans (mul_le_of_le_one_left (hμpos (j + 1)).le hκ.2.le)

end ALMSequenceDefs

section HilbertStationarityDefs

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Mordukhovich-stationarity (`def:Mstationary`) for `(P)` at `x`: `x` is feasible and there
exists a multiplier `y ∈ N_D^{lim}(c(x))` with `-∇c(x)ᵀ y ∈ ∂q(x)`. -/
def IsMStationary (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (x : X) : Prop :=
  IsFeasible f g c D x ∧
    ∃ y : Y,
      -((fderiv ℝ c x).adjoint y) ∈ innerLimitingSubdiff (compositeObj f g) x ∧
      y ∈ innerLimitingNormalCone D (c x)

/-- Definitional unfolding of `IsMStationary`. -/
theorem isMStationary_def (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (x : X) :
    IsMStationary f g c D x =
      (IsFeasible f g c D x ∧
        ∃ y : Y,
          -((fderiv ℝ c x).adjoint y) ∈ innerLimitingSubdiff (compositeObj f g) x ∧
          y ∈ innerLimitingNormalCone D (c x)) := by rfl

@[simp]
theorem isMStationary_iff {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {x : X} :
    IsMStationary f g c D x ↔
      IsFeasible f g c D x ∧
        ∃ y : Y,
          -((fderiv ℝ c x).adjoint y) ∈ innerLimitingSubdiff (compositeObj f g) x ∧
          y ∈ innerLimitingNormalCone D (c x) := by rfl

/-- Asymptotic M-stationarity (`def:AMstationary`) for `(P)` at `x`. -/
def IsAMStationary (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (x : X) : Prop :=
  IsFeasible f g c D x ∧
    ∃ (xk ηk : ℕ → X) (yk ζk : ℕ → Y),
      AttentiveTendsto (compositeObj f g) xk x ∧
      Tendsto ηk atTop (𝓝 0) ∧
      Tendsto ζk atTop (𝓝 0) ∧
      ∀ k, -((fderiv ℝ c (xk k)).adjoint (yk k)) + ηk k ∈
          innerLimitingSubdiff (compositeObj f g) (xk k) ∧
        yk k ∈ innerLimitingNormalCone D (c (xk k) + ζk k)

/-- Definitional unfolding of `IsAMStationary`. -/
theorem isAMStationary_def (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (x : X) :
    IsAMStationary f g c D x =
      (IsFeasible f g c D x ∧
        ∃ (xk ηk : ℕ → X) (yk ζk : ℕ → Y),
          AttentiveTendsto (compositeObj f g) xk x ∧
          Tendsto ηk atTop (𝓝 0) ∧
          Tendsto ζk atTop (𝓝 0) ∧
          ∀ k, -((fderiv ℝ c (xk k)).adjoint (yk k)) + ηk k ∈
              innerLimitingSubdiff (compositeObj f g) (xk k) ∧
            yk k ∈ innerLimitingNormalCone D (c (xk k) + ζk k)) := by rfl

@[simp]
theorem isAMStationary_iff {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {x : X} :
    IsAMStationary f g c D x ↔
      IsFeasible f g c D x ∧
        ∃ (xk ηk : ℕ → X) (yk ζk : ℕ → Y),
          AttentiveTendsto (compositeObj f g) xk x ∧
          Tendsto ηk atTop (𝓝 0) ∧
          Tendsto ζk atTop (𝓝 0) ∧
          ∀ k, -((fderiv ℝ c (xk k)).adjoint (yk k)) + ηk k ∈
              innerLimitingSubdiff (compositeObj f g) (xk k) ∧
            yk k ∈ innerLimitingNormalCone D (c (xk k) + ζk k) := by rfl

/-- Every M-stationary point is AM-stationary (using constant sequences). -/
theorem IsMStationary.isAMStationary {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {x : X}
    (h : IsMStationary f g c D x) : IsAMStationary f g c D x := by
  rcases h with ⟨hfeas, y, hsub, hnorm⟩
  refine ⟨hfeas, fun _ ↦ x, fun _ ↦ 0, fun _ ↦ y, fun _ ↦ 0, ?_,
    tendsto_const_nhds, tendsto_const_nhds, fun _ ↦ ?_⟩
  · exact ⟨hfeas.1, tendsto_const_nhds, tendsto_const_nhds⟩
  · simp only [add_zero]
    exact ⟨hsub, hnorm⟩

/-- The set-valued mapping `M(x, z) = ∂g(x) + ∇c(x)ᵀ N_D^{lim}(c(x) - z)` in `def:AMregularity`. -/
def amRegularityMap (g : X → EReal) (c : X → Y) (D : Set Y) (x : X) (z : Y) : Set X :=
  {v | ∃ w ∈ innerLimitingSubdiff g x, ∃ y ∈ innerLimitingNormalCone D (c x - z),
    v = w + (fderiv ℝ c x).adjoint y}

/-- Definitional unfolding of `amRegularityMap`. -/
theorem amRegularityMap_def (g : X → EReal) (c : X → Y) (D : Set Y) (x : X) (z : Y) :
    amRegularityMap g c D x z =
      {v | ∃ w ∈ innerLimitingSubdiff g x, ∃ y ∈ innerLimitingNormalCone D (c x - z),
        v = w + (fderiv ℝ c x).adjoint y} := by rfl

@[simp]
theorem mem_amRegularityMap_iff {g : X → EReal} {c : X → Y} {D : Set Y}
    {x : X} {z : Y} {v : X} :
    v ∈ amRegularityMap g c D x z ↔
      ∃ w ∈ innerLimitingSubdiff g x, ∃ y ∈ innerLimitingNormalCone D (c x - z),
        v = w + (fderiv ℝ c x).adjoint y := by rfl

/-- Asymptotic M-regularity (`def:AMregularity`): `x` is feasible for `(P)` and the outer limit
of `M(x', z)` as `x' →_g x` and `z → 0` is contained in `M(x, 0)`. -/
def IsAMRegular (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (x : X) : Prop :=
  IsFeasible f g c D x ∧
    ∀ (xk : ℕ → X) (zk : ℕ → Y) (vk : ℕ → X) (v : X),
      AttentiveTendsto g xk x →
      Tendsto zk atTop (𝓝 0) →
      (∀ k, vk k ∈ amRegularityMap g c D (xk k) (zk k)) →
      Tendsto vk atTop (𝓝 v) →
      v ∈ amRegularityMap g c D x 0

/-- Definitional unfolding of `IsAMRegular`. -/
theorem isAMRegular_def (f : X → ℝ) (g : X → EReal) (c : X → Y) (D : Set Y) (x : X) :
    IsAMRegular f g c D x =
      (IsFeasible f g c D x ∧
        ∀ (xk : ℕ → X) (zk : ℕ → Y) (vk : ℕ → X) (v : X),
          AttentiveTendsto g xk x →
          Tendsto zk atTop (𝓝 0) →
          (∀ k, vk k ∈ amRegularityMap g c D (xk k) (zk k)) →
          Tendsto vk atTop (𝓝 v) →
          v ∈ amRegularityMap g c D x 0) := by rfl

@[simp]
theorem isAMRegular_iff {f : X → ℝ} {g : X → EReal} {c : X → Y} {D : Set Y} {x : X} :
    IsAMRegular f g c D x ↔
      IsFeasible f g c D x ∧
        ∀ (xk : ℕ → X) (zk : ℕ → Y) (vk : ℕ → X) (v : X),
          AttentiveTendsto g xk x →
          Tendsto zk atTop (𝓝 0) →
          (∀ k, vk k ∈ amRegularityMap g c D (xk k) (zk k)) →
          Tendsto vk atTop (𝓝 v) →
          v ∈ amRegularityMap g c D x 0 := by rfl

end HilbertStationarityDefs

section CalculusBridges

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Smooth perturbation rule for `innerLimitingSubdiff`:
`v ∈ ∂(h₀ + h)(x)` iff `v - ∇h₀(x) ∈ ∂h(x)` whenever `h₀` is `C¹` at `x`. -/
theorem mem_innerLimitingSubdiff_add_coe_iff_of_contDiffAt
    {h₀ : X → ℝ} {h : X → EReal} {x v : X} (hh₀ : ContDiffAt ℝ 1 h₀ x) :
    v ∈ innerLimitingSubdiff (fun z ↦ (h₀ z : EReal) + h z) x ↔
      v - gradient h₀ x ∈ innerLimitingSubdiff h x := by
  have hcomm : (fun z ↦ (h₀ z : EReal) + h z) = (fun z ↦ h z + (h₀ z : EReal)) := by
    ext z; exact add_comm _ _
  rw [hcomm, mem_innerLimitingSubdiff_iff, mem_innerLimitingSubdiff_iff,
    mem_limitingSubdiff_add_coe_iff_of_contDiffAt hh₀]
  have hfderiv : fderiv ℝ h₀ x = innerSL ℝ (gradient h₀ x) := by
    have hdiff : DifferentiableAt ℝ h₀ x := hh₀.differentiableAt (by decide)
    have hdual : InnerProductSpace.toDual ℝ X (gradient h₀ x) = innerSL ℝ (gradient h₀ x) := by
      ext z; rfl
    rw [hdiff.hasGradientAt.hasFDerivAt.fderiv, hdual]
  rw [hfderiv, ← map_sub]

/-- Smooth perturbation rule for `innerFrechetSubdiff`:
`v ∈ ∂̂(h₀ + h)(x)` iff `v - g' ∈ ∂̂h(x)` whenever `h₀` has gradient `g'` at `x`. -/
theorem mem_innerFrechetSubdiff_add_coe_iff_of_hasGradientAt
    {h₀ : X → ℝ} {h : X → EReal} {x g' v : X} (hh₀ : HasGradientAt h₀ g' x) :
    v ∈ innerFrechetSubdiff (fun z ↦ (h₀ z : EReal) + h z) x ↔
      v - g' ∈ innerFrechetSubdiff h x := by
  have hcomm : (fun z ↦ (h₀ z : EReal) + h z) = (fun z ↦ h z + (h₀ z : EReal)) := by
    ext z; exact add_comm _ _
  have hdual : InnerProductSpace.toDual ℝ X g' = innerSL ℝ g' := by ext z; rfl
  rw [hcomm, mem_innerFrechetSubdiff_iff, mem_innerFrechetSubdiff_iff,
    mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hh₀.hasFDerivAt, hdual, ← map_sub]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Exact Fréchet subdifferential of a separable sum `g(x) + δ_D(s)` on `WithLp 2 (X × Y)`. -/
theorem mem_innerFrechetSubdiff_separable_charIndicator_iff
    {g : X → EReal} {D : Set Y} {p v : WithLp 2 (X × Y)} :
    v ∈ innerFrechetSubdiff (augLagSlackNonsmooth g D) p ↔
      v.fst ∈ innerFrechetSubdiff g p.fst ∧ v.snd ∈ innerFrechetNormalCone D p.snd := by
  constructor
  · intro hv
    rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff_exists_pos] at hv
    rcases hv with ⟨hbot, htop, hineq⟩
    have hsD : p.snd ∈ D := by
      by_contra hs
      have hchar : charIndicator D p.snd = ⊤ := by simp [hs]
      have hne_bot : g p.fst ≠ ⊥ := by
        intro hb; exact hbot (by simp [augLagSlackNonsmooth_apply, hb, hchar])
      exact htop (by simp [augLagSlackNonsmooth_apply, hchar, EReal.add_top_of_ne_bot hne_bot])
    have hg_bot : g p.fst ≠ ⊥ := by
      intro hb; exact hbot (by simp [augLagSlackNonsmooth_apply, hb, hsD])
    have hg_top : g p.fst ≠ ⊤ := by
      intro ht; exact htop (by simp [augLagSlackNonsmooth_apply, ht, hsD])
    have hp_val : (augLagSlackNonsmooth g D p).toReal = (g p.fst).toReal := by
      simp [augLagSlackNonsmooth_apply, hsD]
    constructor
    · rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff_exists_pos]
      refine ⟨hg_bot, hg_top, fun ε hε ↦ ?_⟩
      rcases hineq ε hε with ⟨δ, hδ, hle⟩
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      let q : WithLp 2 (X × Y) := WithLp.toLp 2 (x, p.snd)
      have hnorm : ‖q - p‖ = ‖x - p.fst‖ := by
        have h1 : (q - p).fst = x - p.fst := rfl
        have h2 : (q - p).snd = 0 := sub_self p.snd
        rw [WithLp.prod_norm_eq_of_L2, h1, h2, norm_zero, sq (0 : ℝ), mul_zero, add_zero,
          Real.sqrt_sq (norm_nonneg _)]
      have hinner : innerSL ℝ v (q - p) = innerSL ℝ v.fst (x - p.fst) := by
        simp only [innerSL_apply_apply, WithLp.prod_inner_apply]
        have h2 : (q - p).ofLp.2 = 0 := sub_self p.snd
        rw [h2, inner_zero_right, add_zero]; rfl
      have hq := hle q (hnorm ▸ hx)
      rw [hp_val, hinner, hnorm] at hq
      have hq_val : augLagSlackNonsmooth g D q = g x := by
        simp [augLagSlackNonsmooth_apply, q, hsD]
      rwa [hq_val] at hq
    · rw [mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨hsD, fun ε hε ↦ ?_⟩
      rcases hineq ε hε with ⟨δ, hδ, hle⟩
      refine ⟨δ, hδ, fun y hyD hy ↦ ?_⟩
      let q : WithLp 2 (X × Y) := WithLp.toLp 2 (p.fst, y)
      have hnorm : ‖q - p‖ = ‖y - p.snd‖ := by
        have h1 : (q - p).fst = 0 := sub_self p.fst
        have h2 : (q - p).snd = y - p.snd := rfl
        rw [WithLp.prod_norm_eq_of_L2, h1, h2, norm_zero, sq (0 : ℝ), mul_zero, zero_add,
          Real.sqrt_sq (norm_nonneg _)]
      have hinner : innerSL ℝ v (q - p) = ⟪v.snd, y - p.snd⟫ := by
        simp only [innerSL_apply_apply, WithLp.prod_inner_apply]
        have h1 : (q - p).ofLp.1 = 0 := sub_self p.fst
        rw [h1, inner_zero_right, zero_add]; rfl
      have hq := hle q (hnorm ▸ hy)
      rw [hp_val, hinner, hnorm] at hq
      have hq_rhs : augLagSlackNonsmooth g D q = ((g p.fst).toReal : EReal) := by
        have hq_eq : augLagSlackNonsmooth g D q = g p.fst := by
          simp [augLagSlackNonsmooth_apply, q, hyD]
        rw [hq_eq, EReal.coe_toReal hg_top hg_bot]
      rw [hq_rhs, EReal.coe_le_coe_iff] at hq
      linarith
  · rintro ⟨hv1, hv2⟩
    rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_iff_exists_pos] at hv1 ⊢
    rw [mem_innerFrechetNormalCone_iff_exists_pos] at hv2
    rcases hv1 with ⟨hg_bot, hg_top, h1⟩
    rcases hv2 with ⟨hsD, h2⟩
    have hp_eq : augLagSlackNonsmooth g D p = g p.fst := by
      simp [augLagSlackNonsmooth_apply, hsD]
    refine ⟨hp_eq.symm ▸ hg_bot, hp_eq.symm ▸ hg_top, fun ε hε ↦ ?_⟩
    rcases h1 (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hle₁⟩
    rcases h2 (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hle₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq ↦ ?_⟩
    have hn1 : ‖q.fst - p.fst‖ ≤ ‖q - p‖ := by
      rw [WithLp.prod_norm_eq_of_L2]
      calc ‖q.fst - p.fst‖ = Real.sqrt (‖(q - p).fst‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖(q - p).fst‖ ^ 2 + ‖(q - p).snd‖ ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hn2 : ‖q.snd - p.snd‖ ≤ ‖q - p‖ := by
      rw [WithLp.prod_norm_eq_of_L2]
      calc ‖q.snd - p.snd‖ = Real.sqrt (‖(q - p).snd‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖(q - p).fst‖ ^ 2 + ‖(q - p).snd‖ ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    by_cases hqD : q.snd ∈ D
    · have hq1 : ‖q.fst - p.fst‖ < δ₁ := hn1.trans_lt (hq.trans_le (min_le_left _ _))
      have hq2 : ‖q.snd - p.snd‖ < δ₂ := hn2.trans_lt (hq.trans_le (min_le_right _ _))
      have hg_le := hle₁ q.fst hq1
      have hD_le := hle₂ q.snd hqD hq2
      rw [hp_eq]
      simp only [augLagSlackNonsmooth_apply, charIndicator_def, hqD, ↓reduceIte, add_zero]
      have hinner : innerSL ℝ v (q - p) =
          innerSL ℝ v.fst (q.fst - p.fst) + ⟪v.snd, q.snd - p.snd⟫ := by
        simp only [innerSL_apply_apply, WithLp.prod_inner_apply]; rfl
      rw [hinner]
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hg_le
      nlinarith
    · simp only [augLagSlackNonsmooth_apply, charIndicator_def, hqD, ↓reduceIte]
      by_cases hb : g q.fst = ⊥
      · exfalso
        have hq1 : ‖q.fst - p.fst‖ < δ₁ := hn1.trans_lt (hq.trans_le (min_le_left _ _))
        have hg_le := hle₁ q.fst hq1
        rw [hb] at hg_le
        exact absurd (le_bot_iff.mp hg_le) (EReal.coe_ne_bot _)
      · rw [EReal.add_top_of_ne_bot hb]; exact le_top

/-- Exact limiting subdifferential of `g(x) + δ_D(s)` on `WithLp 2 (X × Y)` for closed `D`. -/
theorem mem_innerLimitingSubdiff_separable_charIndicator_iff
    {g : X → EReal} {D : Set Y} (hD : IsClosed D) {p v : WithLp 2 (X × Y)} :
    v ∈ innerLimitingSubdiff (augLagSlackNonsmooth g D) p ↔
      v.fst ∈ innerLimitingSubdiff g p.fst ∧ v.snd ∈ innerLimitingNormalCone D p.snd := by
  constructor
  · intro hv
    rw [mem_innerLimitingSubdiff_iff_exists_seq] at hv
    rcases hv with ⟨hbot, htop, u, d, hd, hu, hval, hdl⟩
    have hcont_fst : Continuous (@WithLp.fst 2 X Y) := WithLp.continuous_fst 2 X Y
    have hcont_snd : Continuous (@WithLp.snd 2 X Y) := WithLp.continuous_snd 2 X Y
    have hpD : p.snd ∈ D := by
      have huD : ∀ n, (u n).snd ∈ D := fun n ↦ by
        have h2 := (mem_innerFrechetSubdiff_separable_charIndicator_iff.mp (hd n)).2
        exact (mem_innerFrechetNormalCone_iff_exists_pos.mp h2).1
      exact hD.mem_of_tendsto ((hcont_snd.tendsto p).comp hu) (Eventually.of_forall huD)
    have hp_eq : augLagSlackNonsmooth g D p = g p.fst := by
      simp [augLagSlackNonsmooth_apply, hpD]
    have hu_eq : ∀ n, augLagSlackNonsmooth g D (u n) = g (u n).fst := fun n ↦ by
      have h2 := (mem_innerFrechetSubdiff_separable_charIndicator_iff.mp (hd n)).2
      have hmem := (mem_innerFrechetNormalCone_iff_exists_pos.mp h2).1
      simp [augLagSlackNonsmooth_apply, hmem]
    constructor
    · rw [mem_innerLimitingSubdiff_iff_exists_seq]
      refine ⟨hp_eq ▸ hbot, hp_eq ▸ htop, fun n ↦ (u n).fst, fun n ↦ (d n).fst,
        fun n ↦ (mem_innerFrechetSubdiff_separable_charIndicator_iff.mp (hd n)).1,
        (hcont_fst.tendsto p).comp hu, ?_, (hcont_fst.tendsto v).comp hdl⟩
      simpa only [hp_eq, hu_eq] using hval
    · rw [mem_innerLimitingNormalCone_iff_exists_seq]
      refine ⟨fun n ↦ (u n).snd, fun n ↦ (d n).snd,
        fun n ↦ (mem_innerFrechetNormalCone_iff_exists_pos.mp
          (mem_innerFrechetSubdiff_separable_charIndicator_iff.mp (hd n)).2).1,
        (hcont_snd.tendsto p).comp hu, (hcont_snd.tendsto v).comp hdl,
        fun n ↦ (mem_innerFrechetSubdiff_separable_charIndicator_iff.mp (hd n)).2⟩
  · rintro ⟨hv1, hv2⟩
    rw [mem_innerLimitingSubdiff_iff_exists_seq] at hv1 ⊢
    rw [mem_innerLimitingNormalCone_iff_exists_seq] at hv2
    rcases hv1 with ⟨hg_bot, hg_top, u₁, d₁, hd₁, hu₁, hval₁, hdl₁⟩
    rcases hv2 with ⟨u₂, d₂, hu₂D, hu₂, hdl₂, hd₂⟩
    have hpD : p.snd ∈ D := hD.mem_of_tendsto hu₂ (Eventually.of_forall hu₂D)
    have hp_eq : augLagSlackNonsmooth g D p = g p.fst := by
      simp [augLagSlackNonsmooth_apply, hpD]
    have hcont_toLp : Continuous (fun q : X × Y ↦ WithLp.toLp 2 q) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous
    refine ⟨hp_eq.symm ▸ hg_bot, hp_eq.symm ▸ hg_top,
      fun n ↦ WithLp.toLp 2 (u₁ n, u₂ n), fun n ↦ WithLp.toLp 2 (d₁ n, d₂ n), ?_, ?_, ?_, ?_⟩
    · intro n
      exact mem_innerFrechetSubdiff_separable_charIndicator_iff.mpr ⟨hd₁ n, hd₂ n⟩
    · have hpair : Tendsto (fun n ↦ (u₁ n, u₂ n)) atTop (𝓝 (p.fst, p.snd)) := hu₁.prodMk_nhds hu₂
      exact (hcont_toLp.tendsto _).comp hpair
    · have hval_eq : ∀ n, augLagSlackNonsmooth g D (WithLp.toLp 2 (u₁ n, u₂ n)) = g (u₁ n) :=
        fun n ↦ by simp [augLagSlackNonsmooth_apply, hu₂D n]
      simpa only [hp_eq, hval_eq] using hval₁
    · have hpair : Tendsto (fun n ↦ (d₁ n, d₂ n)) atTop (𝓝 (v.fst, v.snd)) := hdl₁.prodMk_nhds hdl₂
      exact (hcont_toLp.tendsto _).comp hpair

/-- Robustness (outer semicontinuity / graph-closedness) of `innerLimitingNormalCone`:
if `u k → x`, `w k → v`, and `w k ∈ N_S^{lim}(u k)` for all `k`, then `v ∈ N_S^{lim}(x)`. -/
theorem innerLimitingNormalCone_robust {S : Set X} {x v : X} {u w : ℕ → X}
    (hu : Tendsto u atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 v))
    (hmem : ∀ k, w k ∈ innerLimitingNormalCone S (u k)) :
    v ∈ innerLimitingNormalCone S x := by
  have hpick : ∀ k : ℕ, ∃ z η : X,
      z ∈ S ∧ ‖z - u k‖ < (1 : ℝ) / ((k : ℝ) + 1) ∧
      ‖η - w k‖ < (1 : ℝ) / ((k : ℝ) + 1) ∧ η ∈ innerFrechetNormalCone S z := fun k ↦ by
    have hk := mem_innerLimitingNormalCone_iff_exists_seq.mp (hmem k)
    rcases hk with ⟨uk, wk, hukS, huk, hwk, hfr⟩
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ n in atTop, ‖uk n - u k‖ < 1 / ((k : ℝ) + 1) := by
      simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp huk) _ hpos
    have h2 : ∀ᶠ n in atTop, ‖wk n - w k‖ < 1 / ((k : ℝ) + 1) := by
      simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp hwk) _ hpos
    rcases (h1.and h2).exists with ⟨n, hn1, hn2⟩
    exact ⟨uk n, wk n, hukS n, hn1, hn2, hfr n⟩
  choose z η hzS hz_dist hη_dist hη_fr using hpick
  rw [mem_innerLimitingNormalCone_iff_exists_seq]
  have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨z, η, hzS, ?_, ?_, hη_fr⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp hu) (ε / 2) (half_pos hε)
    have h2 := (Metric.tendsto_nhds.mp hinv) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with k hk1 hk2
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk2
    calc dist (z k) x ≤ dist (z k) (u k) + dist (u k) x := dist_triangle _ _ _
      _ = ‖z k - u k‖ + dist (u k) x := by rw [dist_eq_norm]
      _ < 1 / ((k : ℝ) + 1) + ε / 2 := add_lt_add (hz_dist k) hk1
      _ < ε / 2 + ε / 2 := add_lt_add_left hk2 _
      _ = ε := add_halves ε
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp hw) (ε / 2) (half_pos hε)
    have h2 := (Metric.tendsto_nhds.mp hinv) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with k hk1 hk2
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk2
    calc dist (η k) v ≤ dist (η k) (w k) + dist (w k) v := dist_triangle _ _ _
      _ = ‖η k - w k‖ + dist (w k) v := by rw [dist_eq_norm]
      _ < 1 / ((k : ℝ) + 1) + ε / 2 := add_lt_add (hη_dist k) hk1
      _ < ε / 2 + ε / 2 := add_lt_add_left hk2 _
      _ = ε := add_halves ε

/-- Horizon-normal vanishing for locally Lipschitz functions: if `q` agrees near `x` with a real
function `q₀` that is locally Lipschitz at `x`, then `(v, 0) ∈ N_{epi q}^{lim}(x, q₀(x))` implies
`v = 0` (Mordukhovich, Cor. 1.81). -/
theorem eq_zero_of_prodLp_zero_mem_innerLimitingNormalCone_epigraph
    {q : X → EReal} {q₀ : X → ℝ} {x v : X}
    (hlip : IsLocallyLipschitzAt q₀ x) (heq : ∀ᶠ z in 𝓝 x, q z = (q₀ z : EReal))
    (hmem : WithLp.toLp 2 (v, (0 : ℝ)) ∈
      innerLimitingNormalCone (WithLp.ofLp ⁻¹' epigraph q) (WithLp.toLp 2 (x, q₀ x))) :
    v = 0 := by
  rw [isLocallyLipschitzAt_iff] at hlip
  rcases hlip with ⟨K, hK⟩
  rw [isLocallyLipschitzWithAt_iff] at hK
  rcases hK with ⟨hK0, U, hU, hlipU⟩
  rcases Metric.nhds_basis_ball.mem_iff.mp hU with ⟨δ₁, hδ₁, hball₁⟩
  rcases Metric.nhds_basis_ball.eventually_iff.mp heq with ⟨δ₂, hδ₂, heq₂⟩
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  rw [mem_innerLimitingNormalCone_iff_exists_seq] at hmem
  rcases hmem with ⟨u, w, hu_epi, hu_lim, hw_lim, hfr⟩
  have hcont_fst : Continuous (@WithLp.fst 2 X ℝ) := WithLp.continuous_fst 2 X ℝ
  have hcont_snd : Continuous (@WithLp.snd 2 X ℝ) := WithLp.continuous_snd 2 X ℝ
  have hu1 : Tendsto (fun n ↦ (u n).fst) atTop (𝓝 x) := (hcont_fst.tendsto _).comp hu_lim
  have hw1 : Tendsto (fun n ↦ (w n).fst) atTop (𝓝 v) := (hcont_fst.tendsto _).comp hw_lim
  have hw2 : Tendsto (fun n ↦ (w n).snd) atTop (𝓝 (0 : ℝ)) := (hcont_snd.tendsto _).comp hw_lim
  have hbound : ∀ᶠ n in atTop, ‖(w n).fst‖ ≤ (-(w n).snd) * K := by
    filter_upwards [(Metric.tendsto_nhds.mp hu1) (δ / 2) (half_pos hδ)] with n hn
    have hfr_n := mem_innerFrechetNormalCone_iff_exists_pos.mp (hfr n)
    have hβ_nonpos : (w n).snd ≤ 0 := by
      by_contra hpos
      push Not at hpos
      rcases hfr_n.2 ((w n).snd / 2) (half_pos hpos) with ⟨r, hr, hle⟩
      let t := r / 2
      have ht : 0 < t := half_pos hr
      let y : WithLp 2 (X × ℝ) := WithLp.toLp 2 ((u n).fst, (u n).snd + t)
      have hy_epi : y ∈ WithLp.ofLp ⁻¹' epigraph q := by
        change q (u n).fst ≤ (((u n).snd + t : ℝ) : EReal)
        exact le_trans (hu_epi n) (by exact_mod_cast le_add_of_nonneg_right ht.le)
      have hynorm : ‖y - u n‖ = t := by
        have h1 : (y - u n).fst = 0 := sub_self _
        have h2 : (y - u n).snd = t := add_sub_cancel_left _ _
        rw [WithLp.prod_norm_eq_of_L2, h1, h2, norm_zero, sq (0 : ℝ), mul_zero, zero_add,
          Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs, abs_of_pos ht]
      have hyinner : ⟪w n, y - u n⟫ = (w n).snd * t := by
        rw [WithLp.prod_inner_apply]
        have h1 : (y - u n).ofLp.1 = 0 := sub_self _
        have h2 : (y - u n).ofLp.2 = t := add_sub_cancel_left _ _
        rw [h1, h2, inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
      have hineq := hle y hy_epi (hynorm.symm ▸ half_lt_self hr)
      rw [hyinner, hynorm] at hineq
      nlinarith
    by_cases hw0 : (w n).fst = 0
    · rw [hw0, norm_zero]; exact mul_nonneg (neg_nonneg.mpr hβ_nonpos) hK0
    · have hwn_pos : 0 < ‖(w n).fst‖ := norm_pos_iff.mpr hw0
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hC_pos : 0 < Real.sqrt (1 + K ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rcases hfr_n.2 (ε / Real.sqrt (1 + K ^ 2)) (div_pos hε hC_pos) with ⟨r, hr, hle⟩
      set s := min (δ / 4) (r / (2 * Real.sqrt (1 + K ^ 2)))
      have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
      let dir : X := (s / ‖(w n).fst‖) • (w n).fst
      have hdir_norm : ‖dir‖ = s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs_pos hwn_pos),
          div_mul_cancel₀ _ hwn_pos.ne']
      let y : WithLp 2 (X × ℝ) := WithLp.toLp 2 ((u n).fst + dir, (u n).snd + K * s)
      have hu_in_δ : (u n).fst ∈ Metric.ball x δ :=
        Metric.mem_ball.mpr (hn.trans (half_lt_self hδ))
      have hy_in_δ : (u n).fst + dir ∈ Metric.ball x δ := by
        rw [Metric.mem_ball]
        calc dist ((u n).fst + dir) x
            ≤ dist ((u n).fst + dir) (u n).fst + dist (u n).fst x := dist_triangle _ _ _
          _ = ‖dir‖ + dist (u n).fst x := by rw [dist_eq_norm, add_sub_cancel_left]
          _ < δ / 4 + δ / 2 := add_lt_add_of_le_of_lt (hdir_norm ▸ min_le_left _ _) hn
          _ < δ := by linarith
      have hy_epi : y ∈ WithLp.ofLp ⁻¹' epigraph q := by
        change q ((u n).fst + dir) ≤ (((u n).snd + K * s : ℝ) : EReal)
        have hq_u : q (u n).fst = (q₀ (u n).fst : EReal) :=
          heq₂ (Metric.ball_subset_ball (min_le_right _ _) hu_in_δ)
        have hq_y : q ((u n).fst + dir) = (q₀ ((u n).fst + dir) : EReal) :=
          heq₂ (Metric.ball_subset_ball (min_le_right _ _) hy_in_δ)
        have hu_le : q₀ (u n).fst ≤ (u n).snd := by
          have : (q₀ (u n).fst : EReal) ≤ ((u n).snd : EReal) := hq_u ▸ hu_epi n
          exact_mod_cast this
        have habs : |q₀ ((u n).fst + dir) - q₀ (u n).fst| ≤ K * s := by
          have := hlipU _ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hy_in_δ))
            _ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hu_in_δ))
          simpa [add_sub_cancel_left, hdir_norm] using this
        have hq0_le : q₀ ((u n).fst + dir) ≤ (u n).snd + K * s := by
          have := (abs_le.mp habs).2; linarith
        rw [hq_y]; exact_mod_cast hq0_le
      have hynorm : ‖y - u n‖ = s * Real.sqrt (1 + K ^ 2) := by
        have h1 : (y - u n).fst = dir := add_sub_cancel_left _ _
        have h2 : (y - u n).snd = K * s := add_sub_cancel_left _ _
        rw [WithLp.prod_norm_eq_of_L2, h1, h2, hdir_norm, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hK0 hs_pos.le)]
        have hfact : s ^ 2 + (K * s) ^ 2 = s ^ 2 * (1 + K ^ 2) := by ring
        rw [hfact, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
      have hy_lt : ‖y - u n‖ < r := by
        rw [hynorm]
        calc s * Real.sqrt (1 + K ^ 2)
            ≤ (r / (2 * Real.sqrt (1 + K ^ 2))) * Real.sqrt (1 + K ^ 2) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le
          _ = r / 2 := by field_simp [hC_pos.ne']
          _ < r := half_lt_self hr
      have hyinner : ⟪w n, y - u n⟫ = s * ‖(w n).fst‖ + (w n).snd * (K * s) := by
        rw [WithLp.prod_inner_apply]
        have h1 : (y - u n).ofLp.1 = dir := add_sub_cancel_left _ _
        have h2 : (y - u n).ofLp.2 = K * s := add_sub_cancel_left _ _
        rw [h1, h2]
        have hpart1 : ⟪(w n).ofLp.1, dir⟫ = s * ‖(w n).fst‖ := by
          change ⟪(w n).fst, (s / ‖(w n).fst‖) • (w n).fst⟫ = s * ‖(w n).fst‖
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hwn_pos.ne']
        rw [hpart1, RCLike.inner_apply, conj_trivial]
        have hpart2 : (w n).ofLp.2 = (w n).snd := rfl
        rw [hpart2]; ring
      have hineq := hle y hy_epi hy_lt
      rw [hyinner, hynorm] at hineq
      have hsimp : ε / Real.sqrt (1 + K ^ 2) * (s * Real.sqrt (1 + K ^ 2)) = s * ε := by
        field_simp [hC_pos.ne']
      rw [hsimp] at hineq
      have hmul : s * ‖(w n).fst‖ ≤ s * (-(w n).snd * K + ε) := by linarith
      exact le_of_mul_le_mul_left hmul hs_pos
  have hnorm_le : ‖v‖ ≤ 0 := by
    have hlim_l : Tendsto (fun n ↦ ‖(w n).fst‖) atTop (𝓝 ‖v‖) := hw1.norm
    have hlim_r : Tendsto (fun n ↦ (-(w n).snd) * K) atTop (𝓝 ((-0) * K)) :=
      (hw2.neg).mul_const K
    rw [neg_zero, zero_mul] at hlim_r
    exact le_of_tendsto_of_tendsto hlim_l hlim_r hbound
  exact norm_le_zero_iff.mp hnorm_le

/-- Explicit gradient of `augLagSlackSmooth f c μ y` on `WithLp 2 (X × Y)`. -/
theorem hasGradientAt_augLagSlackSmooth {f : X → ℝ} {c : X → Y} {μ : ℝ} (hμ : μ ≠ 0) (y : Y)
    {p : WithLp 2 (X × Y)} (hf : DifferentiableAt ℝ f p.fst) (hc : DifferentiableAt ℝ c p.fst) :
    HasGradientAt (augLagSlackSmooth f c μ y)
      (WithLp.toLp 2
        (gradient f p.fst + μ⁻¹ • (fderiv ℝ c p.fst).adjoint (c p.fst + μ • y - p.snd),
          -(μ⁻¹ • (c p.fst + μ • y - p.snd)))) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set r : Y := c p.fst + μ • y - p.snd
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap
  let pFst : WithLp 2 (X × Y) →L[ℝ] X := (ContinuousLinearMap.fst ℝ X Y).comp e
  let pSnd : WithLp 2 (X × Y) →L[ℝ] Y := (ContinuousLinearMap.snd ℝ X Y).comp e
  have hfst : HasFDerivAt (fun q : WithLp 2 (X × Y) ↦ q.fst) pFst p := pFst.hasFDerivAt
  have hsnd : HasFDerivAt (fun q : WithLp 2 (X × Y) ↦ q.snd) pSnd p := pSnd.hasFDerivAt
  have hfp : HasFDerivAt (fun q : WithLp 2 (X × Y) ↦ f q.fst) ((fderiv ℝ f p.fst).comp pFst) p :=
    hf.hasFDerivAt.comp p hfst
  have hcp : HasFDerivAt (fun q : WithLp 2 (X × Y) ↦ c q.fst) ((fderiv ℝ c p.fst).comp pFst) p :=
    hc.hasFDerivAt.comp p hfst
  have hr_deriv : HasFDerivAt (fun q : WithLp 2 (X × Y) ↦ c q.fst + μ • y - q.snd)
      ((fderiv ℝ c p.fst).comp pFst - pSnd) p :=
    (hcp.add_const (μ • y)).sub hsnd
  have hsq : HasFDerivAt (fun v : Y ↦ ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ r) r := by
    have h0 := TauCeti.hasFDerivAt_norm_sq_sub (0 : Y) r
    simp only [sub_zero] at h0
    exact h0.congr_fderiv (by ext v; simp [two_smul])
  have hpen : HasFDerivAt
      (fun q : WithLp 2 (X × Y) ↦ (1 / (2 * μ)) * ‖c q.fst + μ • y - q.snd‖ ^ 2)
      ((1 / (2 * μ)) • (((2 : ℝ) • innerSL ℝ r).comp ((fderiv ℝ c p.fst).comp pFst - pSnd))) p :=
    (hsq.comp p hr_deriv).const_mul (1 / (2 * μ))
  have htot := (hfp.add hpen).sub_const ((μ / 2) * ‖y‖ ^ 2)
  refine htot.congr_fderiv ?_
  ext q
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_comp, FunLike.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    Function.comp_apply, innerSL_apply_apply, WithLp.prod_inner_apply, smul_eq_mul, pFst, pSnd]
  have hp1 : ContinuousLinearMap.fst ℝ X Y (e q) = q.fst := rfl
  have hp2 : ContinuousLinearMap.snd ℝ X Y (e q) = q.snd := rfl
  rw [hp1, hp2]
  have hgradf : fderiv ℝ f p.fst q.fst = ⟪gradient f p.fst, q.fst⟫ := by
    rw [hf.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  have hadj : ⟪(fderiv ℝ c p.fst).adjoint r, q.fst⟫ = ⟪r, fderiv ℝ c p.fst q.fst⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  change fderiv ℝ f p.fst q.fst +
      (1 / (2 * μ)) * (2 * ⟪r, fderiv ℝ c p.fst q.fst - q.snd⟫) =
    ⟪gradient f p.fst + μ⁻¹ • (fderiv ℝ c p.fst).adjoint r, q.fst⟫ +
      ⟪-(μ⁻¹ • r), q.snd⟫
  rw [hgradf, inner_add_left, inner_smul_left, inner_neg_left, inner_smul_left, hadj,
    inner_sub_right]
  simp only [conj_trivial]
  field_simp [hμ]
  ring

end CalculusBridges

end Papers.arxiv_2203_05276
