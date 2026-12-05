module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Tsirivas, "Uniform convergence of
   translation operators", arXiv:2203.00005, https://arxiv.org/abs/2203.00005. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.EntireOperators.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Complex.IsolatedSingularity
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Definitions, Operators, Segment Integrals, and Preliminary Lemmas for `arXiv:2203.00005v1`

This module formalizes the foundational objects, operators, Fréchet metric, complex segment
integrals, origin primitives, and the first batch of preliminary lemmas for Nikolaos Tsirivas,
*Uniform convergence of translation operators*, `arXiv:2203.00005v1`, under standard Lean axioms:

1. **Constant entire functions and unit-circle arcs**: `IsConstantEntire` and `unitArc`.
2. **Uniform arc-translate convergence and target sets**: `HasArcUniformLimit` and
   `uniformTransSet`.
3. **Compact-open operators and Fréchet metric on $C([0,\theta] \times \mathbb{C}, \mathbb{C})$**:
   `constantEntireSet`, `entireUniformTransSet`, `arcShiftMap`, `arcTransOp`, `constTimeLift`,
   `compactOpenRho`, `arcOrbit`, `liftedEntireRange`, `liftedConstantSet`, and
   `costakisUniversalSet`.
4. **Complex segment integrals and parametric origin primitives**: `segmentIntegral`,
   `originPrimitive`, `paramOriginPrimitive`, `arcCoordShift`, `arcCompSeq`, and
   `arcPrimitiveSeq`.
5. **Infinite range and distinct-term subsequence extraction** for uniform arc-translate limits
   with non-constant entire limit.
6. **Continuity and holomorphy of parametric origin primitives** `paramOriginPrimitive`.

## Main declarations

* `Papers.arxiv_2203_00005.IsConstantEntire`, `Papers.arxiv_2203_00005.unitArc`
* `Papers.arxiv_2203_00005.HasArcUniformLimit`, `Papers.arxiv_2203_00005.uniformTransSet`
* `Papers.arxiv_2203_00005.constantEntireSet`,
  `Papers.arxiv_2203_00005.entireUniformTransSet`, `Papers.arxiv_2203_00005.arcShiftMap`,
  `Papers.arxiv_2203_00005.arcTransOp`, `Papers.arxiv_2203_00005.constTimeLift`,
  `Papers.arxiv_2203_00005.compactOpenRho`, `Papers.arxiv_2203_00005.arcOrbit`,
  `Papers.arxiv_2203_00005.liftedEntireRange`, `Papers.arxiv_2203_00005.liftedConstantSet`,
  `Papers.arxiv_2203_00005.costakisUniversalSet`
* `Papers.arxiv_2203_00005.segmentIntegral`, `Papers.arxiv_2203_00005.originPrimitive`,
  `Papers.arxiv_2203_00005.paramOriginPrimitive`, `Papers.arxiv_2203_00005.arcCoordShift`,
  `Papers.arxiv_2203_00005.arcCompSeq`, `Papers.arxiv_2203_00005.arcPrimitiveSeq`
* `Papers.arxiv_2203_00005.infinite_range_and_exists_strictMono_subseq_of_hasArcUniformLimit`,
  `Papers.arxiv_2203_00005.exists_strictMono_subseq_of_mem_uniformTransSet`
* `Papers.arxiv_2203_00005.continuous_paramOriginPrimitive`,
  `Papers.arxiv_2203_00005.differentiable_paramOriginPrimitive_snd`,
  `Papers.arxiv_2203_00005.deriv_paramOriginPrimitive_snd`

## Source correspondence

In `main.tex`:

* Abstract and : `constantEntireSet`, `arcShiftMap` ($g_n$, $h_n$), `arcTransOp`
  ($T_n$), `constTimeLift` ($\bar f$, $\tilde f$), `compactOpenRho` ($\rho$), `arcOrbit`
  ($\mathcal{O}(f, T_n)$), `liftedEntireRange` ($R$), `liftedConstantSet` ($\widetilde C$),
  `costakisUniversalSet` ($\mathcal{U}_{\mathbb{C}}(\lambda)$), `uniformTransSet`
  ($\mathcal{U}(\lambda, \theta, G)$).
* : `unitArc` ($K$), `arcCoordShift` ($\varphi_n$), `arcCompSeq` ($\Phi_n(f)$),
  `segmentIntegral` ($\int_{[a,b]} f(j)\,dj$), `originPrimitive` ($f_0$), `arcPrimitiveSeq`
  ($\Psi_n(f)$), `arcPrimitiveSeq_eq_sub` (equation (12)).
* : `infinite_range_and_exists_strictMono_subseq_of_hasArcUniformLimit`,
  `exists_strictMono_subseq_of_mem_uniformTransSet`.
* : `paramOriginPrimitive` ($\Psi$), `continuous_paramOriginPrimitive`,
  `differentiable_paramOriginPrimitive_snd`, `deriv_paramOriginPrimitive_snd`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Interval

namespace Papers.arxiv_2203_00005

/-! ### Section 1: Constant Entire Functions and Unit-Circle Arcs -/

section ConstantAndArc

/-- Predicate expressing that `G : ℂ → ℂ` is a constant function. -/
def IsConstantEntire (G : ℂ → ℂ) : Prop := ∃ c : ℂ, ∀ z : ℂ, G z = c

/-- Definitional characterization of `IsConstantEntire`. -/
theorem isConstantEntire_def (G : ℂ → ℂ) :
    IsConstantEntire G ↔ ∃ c : ℂ, ∀ z : ℂ, G z = c := Iff.rfl

/-- Simp characterization of `IsConstantEntire`. -/
@[simp, grind =]
theorem isConstantEntire_iff {G : ℂ → ℂ} :
    IsConstantEntire G ↔ ∃ c : ℂ, ∀ z : ℂ, G z = c := Iff.rfl

/-- Every constant function satisfies `IsConstantEntire`. -/
theorem isConstantEntire_const (c : ℂ) : IsConstantEntire (fun _ : ℂ ↦ c) := ⟨c, fun _ ↦ rfl⟩

/-- Every constant function has zero complex derivative everywhere. -/
theorem deriv_eq_zero_of_isConstantEntire {G : ℂ → ℂ} (hG : IsConstantEntire G) (z : ℂ) :
    deriv G z = 0 := by
  obtain ⟨c, hc⟩ := hG
  rw [show G = fun _ : ℂ ↦ c from funext hc, deriv_const]

/-- If `deriv G z₀ ≠ 0` at some point `z₀ : ℂ`, then `G` is not constant. -/
theorem not_isConstantEntire_of_deriv_ne_zero {G : ℂ → ℂ} {z₀ : ℂ} (hG : deriv G z₀ ≠ 0) :
    ¬ IsConstantEntire G := fun hconst ↦ hG (deriv_eq_zero_of_isConstantEntire hconst z₀)

/-- The compact unit-circle arc `K = {exp (2πi α) | α ∈ [0, θ]} ⊆ ℂ`. -/
noncomputable def unitArc (θ : ℝ) : Set ℂ :=
  (fun α : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))) '' Set.Icc 0 θ

/-- Definitional unfolding of `unitArc`. -/
theorem unitArc_def (θ : ℝ) :
    unitArc θ = (fun α : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))) '' Set.Icc 0 θ :=
  rfl

/-- Membership characterization for `unitArc`. -/
@[simp, grind =]
theorem mem_unitArc_iff {θ : ℝ} {t : ℂ} :
    t ∈ unitArc θ ↔
      ∃ α ∈ Set.Icc (0 : ℝ) θ, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) = t := Iff.rfl

/-- The unit-circle arc `unitArc θ` is compact for every `θ : ℝ`. -/
theorem isCompact_unitArc (θ : ℝ) : IsCompact (unitArc θ) := isCompact_Icc.image (by fun_prop)

/-- For `0 ≤ θ`, the point `1 : ℂ` belongs to `unitArc θ`. -/
theorem one_mem_unitArc {θ : ℝ} (hθ : 0 ≤ θ) : (1 : ℂ) ∈ unitArc θ := ⟨0, ⟨le_rfl, hθ⟩, by simp⟩

/-- For `0 ≤ θ`, `unitArc θ` is nonempty. -/
theorem unitArc_nonempty {θ : ℝ} (hθ : 0 ≤ θ) : (unitArc θ).Nonempty := ⟨1, one_mem_unitArc hθ⟩

/-- Any point `Complex.exp (2πi α)` with `α ∈ [0, θ]` lies in `unitArc θ`. -/
theorem exp_two_pi_I_mul_mem_unitArc {θ α : ℝ} (hα : α ∈ Set.Icc 0 θ) :
    Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) ∈ unitArc θ := ⟨α, hα, rfl⟩

/-- Every element of `unitArc θ` has norm `1`. -/
theorem norm_eq_one_of_mem_unitArc {θ : ℝ} {t : ℂ} (ht : t ∈ unitArc θ) : ‖t‖ = 1 := by
  obtain ⟨α, -, rfl⟩ := ht
  dsimp only
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

end ConstantAndArc

/-! ### Section 2: Uniform Arc-Translate Convergence and Target Sets -/

section UniformArcConvergence

/-- Uniform convergence of `f (z + m n * exp (2πi t))` to `G z` on `[0, θ] × L` for every
compact set `L ⊆ ℂ`. -/
def HasArcUniformLimit (m : ℕ → ℂ) (θ : ℝ) (f G : ℂ → ℂ) : Prop :=
  ∀ L : Set ℂ, IsCompact L →
    TendstoUniformlyOn
      (fun n (p : ℝ × ℂ) ↦ f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))))
      (fun p ↦ G p.2) Filter.atTop (Set.Icc 0 θ ×ˢ L)

/-- Definitional characterization of `HasArcUniformLimit`. -/
theorem hasArcUniformLimit_def (m : ℕ → ℂ) (θ : ℝ) (f G : ℂ → ℂ) :
    HasArcUniformLimit m θ f G ↔
      ∀ L : Set ℂ, IsCompact L →
        TendstoUniformlyOn
          (fun n (p : ℝ × ℂ) ↦ f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))))
          (fun p ↦ G p.2) Filter.atTop (Set.Icc 0 θ ×ˢ L) := Iff.rfl

/-- Simp characterization of `HasArcUniformLimit`. -/
@[simp, grind =]
theorem hasArcUniformLimit_iff {m : ℕ → ℂ} {θ : ℝ} {f G : ℂ → ℂ} :
    HasArcUniformLimit m θ f G ↔
      ∀ L : Set ℂ, IsCompact L →
        TendstoUniformlyOn
          (fun n (p : ℝ × ℂ) ↦ f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))))
          (fun p ↦ G p.2) Filter.atTop (Set.Icc 0 θ ×ˢ L) := Iff.rfl

/-- Uniform arc-translate convergence is preserved under composition with any sequence tending to
`atTop`. -/
theorem HasArcUniformLimit.comp_tendsto_atTop {m : ℕ → ℂ} {θ : ℝ} {f G : ℂ → ℂ}
    (h : HasArcUniformLimit m θ f G) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    HasArcUniformLimit (m ∘ φ) θ f G := fun L hL _ hu ↦
  hφ.eventually (h L hL _ hu)

/-- Uniform arc-translate convergence on all compact sets is equivalent to uniform arc-translate
convergence on all closed discs `Metric.closedBall (0 : ℂ) R` (`0 ≤ R`). -/
theorem hasArcUniformLimit_iff_forall_closedBall {m : ℕ → ℂ} {θ : ℝ} {f G : ℂ → ℂ} :
    HasArcUniformLimit m θ f G ↔
      ∀ R : ℝ, 0 ≤ R →
        TendstoUniformlyOn
          (fun n (p : ℝ × ℂ) ↦ f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))))
          (fun p ↦ G p.2) Filter.atTop (Set.Icc 0 θ ×ˢ Metric.closedBall (0 : ℂ) R) := by
  refine ⟨fun h R _ ↦ h _ (isCompact_closedBall (0 : ℂ) R), fun h L hL ↦ ?_⟩
  obtain ⟨R, hLR⟩ := hL.isBounded.subset_closedBall (0 : ℂ)
  exact (h (max R 0) (le_max_right R 0)).mono
    (Set.prod_mono_right (hLR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))))

/-- Uniform arc-translate convergence over `[0, θ] × L` is equivalent to uniform convergence of
`(t, z) ↦ f (z + m n * t)` over `unitArc θ × L` for all compact `L ⊆ ℂ`. -/
theorem hasArcUniformLimit_iff_unitArc {m : ℕ → ℂ} {θ : ℝ} {f G : ℂ → ℂ} :
    HasArcUniformLimit m θ f G ↔
      ∀ L : Set ℂ, IsCompact L →
        TendstoUniformlyOn (fun n (p : ℂ × ℂ) ↦ f (p.2 + m n * p.1))
          (fun p ↦ G p.2) Filter.atTop (unitArc θ ×ˢ L) := by
  constructor <;> intro h L hL <;> rw [Metric.tendstoUniformlyOn_iff] <;> intro ε hε
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h L hL) ε hε] with n hn p hp
    rcases hp with ⟨⟨α, hα, ht⟩, hz⟩
    dsimp only at ht
    rw [← ht]
    exact hn (α, p.2) ⟨hα, hz⟩
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h L hL) ε hε] with n hn p hp
    exact hn (Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ)), p.2)
      ⟨exp_two_pi_I_mul_mem_unitArc hp.1, hp.2⟩

/-- Forward supremum-norm convergence on `[0, θ] × L` deduced from `HasArcUniformLimit`. -/
theorem HasArcUniformLimit.tendsto_sSup {m : ℕ → ℂ} {θ : ℝ} (hθ : 0 ≤ θ) {f G : ℂ → ℂ}
    (h : HasArcUniformLimit m θ f G) {L : Set ℂ} (hL : IsCompact L) (hL_ne : L.Nonempty) :
    Tendsto (fun n ↦ sSup
      ((fun p : ℝ × ℂ ↦
        ‖f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) - G p.2‖) ''
        (Set.Icc 0 θ ×ˢ L))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (h L hL) (ε / 2)
    (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  set S : Set ℝ := (fun p : ℝ × ℂ ↦
    ‖f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) - G p.2‖) ''
    (Set.Icc 0 θ ×ˢ L)
  obtain ⟨z₀, hz₀⟩ := hL_ne
  have hS_ne : S.Nonempty := ⟨_, ⟨(0, z₀), ⟨⟨le_rfl, hθ⟩, hz₀⟩, rfl⟩⟩
  have hS_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _
  have hS_le : sSup S ≤ ε / 2 := csSup_le hS_ne fun _ ⟨p, hp, hx⟩ ↦ by
    rw [← hx]
    dsimp only
    rw [← dist_eq_norm, dist_comm]
    exact (hN n hn p hp).le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hS_nonneg), sub_zero]
  linarith

/-- For continuous `f, G : ℂ → ℂ` and `0 ≤ θ`, `HasArcUniformLimit m θ f G` is equivalent to
supremum-norm convergence to `0` on `[0, θ] × L` for every nonempty compact set `L ⊆ ℂ`. -/
theorem hasArcUniformLimit_iff_tendsto_sSup {m : ℕ → ℂ} {θ : ℝ} (hθ : 0 ≤ θ)
    {f G : ℂ → ℂ} (hf : Continuous f) (hG : Continuous G) :
    HasArcUniformLimit m θ f G ↔
      ∀ L : Set ℂ, IsCompact L → L.Nonempty →
        Tendsto (fun n ↦ sSup
          ((fun p : ℝ × ℂ ↦
            ‖f (p.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) - G p.2‖) ''
            (Set.Icc 0 θ ×ˢ L))) atTop (𝓝 0) := by
  refine ⟨fun h L hL hL_ne ↦ h.tendsto_sSup hθ hL hL_ne, fun h L hL ↦ ?_⟩
  by_cases hL_ne : L.Nonempty
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h L hL hL_ne) ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
    set S : Set ℝ := (fun q : ℝ × ℂ ↦
      ‖f (q.2 + m n * Complex.exp (2 * Real.pi * Complex.I * (q.1 : ℂ))) - G q.2‖) ''
      (Set.Icc 0 θ ×ˢ L)
    have hbdd : BddAbove S := ((isCompact_Icc.prod hL).image (by fun_prop)).bddAbove
    have hS_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _
    have hlt : sSup S < ε := by
      have hdist := hN n hn
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hS_nonneg), sub_zero] at hdist
    rw [dist_eq_norm, norm_sub_rev]
    exact (le_csSup hbdd ⟨p, hp, rfl⟩).trans_lt hlt
  · rw [Set.not_nonempty_iff_eq_empty] at hL_ne
    subst hL_ne
    simp [TendstoUniformlyOn]

/-- The set `U(lam, θ, G)` of entire functions admitting a sequence of `lam`-shifts whose
translates converge uniformly on `[0, θ] × L` to `G` for every compact `L ⊆ ℂ`. -/
def uniformTransSet (lam : ℕ → ℂ) (θ : ℝ) (G : ℂ → ℂ) : Set (ℂ → ℂ) :=
  {f | Differentiable ℂ f ∧ ∃ m : ℕ → ℂ, (∀ n, m n ∈ Set.range lam) ∧ HasArcUniformLimit m θ f G}

/-- Definitional characterization of `uniformTransSet`. -/
theorem uniformTransSet_def (lam : ℕ → ℂ) (θ : ℝ) (G : ℂ → ℂ) :
    uniformTransSet lam θ G = {f | Differentiable ℂ f ∧
      ∃ m : ℕ → ℂ, (∀ n, m n ∈ Set.range lam) ∧ HasArcUniformLimit m θ f G} := rfl

/-- Membership characterization for `uniformTransSet`. -/
@[simp, grind =]
theorem mem_uniformTransSet_iff {lam : ℕ → ℂ} {θ : ℝ} {G f : ℂ → ℂ} :
    f ∈ uniformTransSet lam θ G ↔ Differentiable ℂ f ∧
      ∃ m : ℕ → ℂ, (∀ n, m n ∈ Set.range lam) ∧ HasArcUniformLimit m θ f G := Iff.rfl

end UniformArcConvergence

/-! ### Section 3: Compact-Open Operators, Fréchet Metric, and Orbits -/

section OperatorsAndMetric

/-- The subset of constant entire functions in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
noncomputable def constantEntireSet : Set (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :=
  Set.range (algebraMap ℂ (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)))

/-- Definitional unfolding of `constantEntireSet`. -/
theorem constantEntireSet_def :
    constantEntireSet = Set.range (algebraMap ℂ (TauCeti.holomorphicFunctions (⊤ : Opens ℂ))) :=
  rfl

/-- Membership characterization for `constantEntireSet`. -/
@[simp, grind =]
theorem mem_constantEntireSet_iff {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    f ∈ constantEntireSet ↔
      ∃ c : ℂ, algebraMap ℂ (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) c = f := Iff.rfl

/-- Membership in `constantEntireSet` is equivalent to `IsConstantEntire` for `extend f`. -/
theorem mem_constantEntireSet_iff_isConstantEntire_extend
    {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    f ∈ constantEntireSet ↔ IsConstantEntire (TauCeti.HolomorphicFunctions.extend f) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun z ↦ TauCeti.HolomorphicFunctions.extend_algebraMap c z⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext z
    rw [TauCeti.HolomorphicFunctions.extend_algebraMap, hc z]

/-- The bundled `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` counterpart of `uniformTransSet`. -/
noncomputable def entireUniformTransSet (lam : ℕ → ℂ) (θ : ℝ)
    (G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :
    Set (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :=
  {f | TauCeti.HolomorphicFunctions.extend f ∈
    uniformTransSet lam θ (TauCeti.HolomorphicFunctions.extend G)}

/-- Definitional unfolding of `entireUniformTransSet`. -/
theorem entireUniformTransSet_def (lam : ℕ → ℂ) (θ : ℝ)
    (G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :
    entireUniformTransSet lam θ G = {f | TauCeti.HolomorphicFunctions.extend f ∈
      uniformTransSet lam θ (TauCeti.HolomorphicFunctions.extend G)} := rfl

/-- Membership characterization for `entireUniformTransSet`. -/
@[simp, grind =]
theorem mem_entireUniformTransSet_iff {lam : ℕ → ℂ} {θ : ℝ}
    {G f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    f ∈ entireUniformTransSet lam θ G ↔
      ∃ m : ℕ → ℂ, (∀ n, m n ∈ Set.range lam) ∧
        HasArcUniformLimit m θ (TauCeti.HolomorphicFunctions.extend f)
          (TauCeti.HolomorphicFunctions.extend G) := by
  change TauCeti.HolomorphicFunctions.extend f ∈
      uniformTransSet lam θ (TauCeti.HolomorphicFunctions.extend G) ↔ _
  simp only [mem_uniformTransSet_iff, TauCeti.HolomorphicFunctions.differentiable_extend,
    true_and]

/-- Membership of `ofEntire f hf` in `entireUniformTransSet lam θ (ofEntire G hG)` matches
membership of `f` in `uniformTransSet lam θ G`. -/
theorem ofEntire_mem_entireUniformTransSet_iff {lam : ℕ → ℂ} {θ : ℝ}
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    TauCeti.HolomorphicFunctions.ofEntire f hf ∈
        entireUniformTransSet lam θ (TauCeti.HolomorphicFunctions.ofEntire G hG) ↔
      f ∈ uniformTransSet lam θ G := by
  have hf_ext : TauCeti.HolomorphicFunctions.extend
      (TauCeti.HolomorphicFunctions.ofEntire f hf) = f :=
    funext (TauCeti.HolomorphicFunctions.extend_ofEntire f hf)
  have hG_ext : TauCeti.HolomorphicFunctions.extend
      (TauCeti.HolomorphicFunctions.ofEntire G hG) = G :=
    funext (TauCeti.HolomorphicFunctions.extend_ofEntire G hG)
  simp only [mem_entireUniformTransSet_iff, hf_ext, hG_ext, mem_uniformTransSet_iff, hf, true_and]

/-- Emptiness of `entireUniformTransSet lam θ G` is equivalent to emptiness of
`uniformTransSet lam θ (extend G)`. -/
theorem entireUniformTransSet_eq_empty_iff {lam : ℕ → ℂ} {θ : ℝ}
    {G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    entireUniformTransSet lam θ G = ∅ ↔
      uniformTransSet lam θ (TauCeti.HolomorphicFunctions.extend G) = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h f hf ↦ h (TauCeti.HolomorphicFunctions.ofEntire f hf.1) ?_,
    fun h f hf ↦ h (TauCeti.HolomorphicFunctions.extend f) ?_⟩
  · have hf_ext : TauCeti.HolomorphicFunctions.extend
        (TauCeti.HolomorphicFunctions.ofEntire f hf.1) = f :=
      funext (TauCeti.HolomorphicFunctions.extend_ofEntire f hf.1)
    rw [mem_entireUniformTransSet_iff, hf_ext]
    exact hf.2
  · rw [mem_entireUniformTransSet_iff] at hf
    exact ⟨TauCeti.HolomorphicFunctions.differentiable_extend f, hf⟩

/-- The continuous shift map `(t, z) ↦ z + lam n * exp (2πi t)` on `[0, θ] × ℂ`. -/
noncomputable def arcShiftMap (θ : ℝ) (lam : ℕ → ℂ) (n : ℕ) : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ) where
  toFun p := p.2 + lam n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ))
  continuous_toFun := by fun_prop

/-- Definitional unfolding of `arcShiftMap`. -/
theorem arcShiftMap_def (θ : ℝ) (lam : ℕ → ℂ) (n : ℕ) :
    (arcShiftMap θ lam n : Set.Icc (0 : ℝ) θ × ℂ → ℂ) =
      fun p ↦ p.2 + lam n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ)) := rfl

/-- Pointwise evaluation of `arcShiftMap`. -/
@[simp, grind =]
theorem arcShiftMap_apply (θ : ℝ) (lam : ℕ → ℂ) (n : ℕ) (p : Set.Icc (0 : ℝ) θ × ℂ) :
    arcShiftMap θ lam n p = p.2 + lam n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ)) := rfl

/-- The continuous linear arc-translation operator `T_n : H(ℂ) →L[ℂ] C([0, θ] × ℂ, ℂ)` sending
`f` to `(t, z) ↦ extend f (z + lam n * exp (2πi t))`. -/
noncomputable def arcTransOp (θ : ℝ) (lam : ℕ → ℂ) (n : ℕ) :
    TauCeti.holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) θ × ℂ, ℂ) :=
  let g : C(Set.Icc (0 : ℝ) θ × ℂ, (⊤ : Opens ℂ)) :=
    ⟨fun p ↦ ⟨arcShiftMap θ lam n p, Opens.mem_top _⟩,
      (arcShiftMap θ lam n).continuous.subtype_mk _⟩
  { toFun := fun f ↦ f.val.comp g
    map_add' := fun _ _ ↦ by ext p; rfl
    map_smul' := fun _ _ ↦ by ext p; rfl
    cont := (ContinuousMap.uniformContinuous_comp_left g).continuous.comp continuous_subtype_val }

/-- Definitional unfolding of `arcTransOp`. -/
theorem arcTransOp_def (θ : ℝ) (lam : ℕ → ℂ) (n : ℕ)
    (f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :
    arcTransOp θ lam n f =
      ⟨fun p ↦ TauCeti.HolomorphicFunctions.extend f
          (p.2 + lam n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ))),
        (TauCeti.HolomorphicFunctions.differentiable_extend f).continuous.comp
          (arcShiftMap θ lam n).continuous⟩ := by
  ext p
  exact (TauCeti.HolomorphicFunctions.extend_apply f
    ⟨arcShiftMap θ lam n p, Opens.mem_top _⟩).symm

/-- Pointwise evaluation of `arcTransOp`. -/
@[simp, grind =]
theorem arcTransOp_apply (θ : ℝ) (lam : ℕ → ℂ) (n : ℕ)
    (f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) (p : Set.Icc (0 : ℝ) θ × ℂ) :
    arcTransOp θ lam n f p =
      TauCeti.HolomorphicFunctions.extend f
        (p.2 + lam n * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℝ))) := by
  rw [arcTransOp_def]
  rfl

/-- The continuous linear lifting map `H(ℂ) →L[ℂ] C([0, θ] × ℂ, ℂ)` sending `f` to
`(t, z) ↦ extend f z`. -/
noncomputable def constTimeLift (θ : ℝ) :
    TauCeti.holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) θ × ℂ, ℂ) :=
  let g : C(Set.Icc (0 : ℝ) θ × ℂ, (⊤ : Opens ℂ)) :=
    ⟨fun p ↦ ⟨p.2, Opens.mem_top _⟩, continuous_snd.subtype_mk _⟩
  { toFun := fun f ↦ f.val.comp g
    map_add' := fun _ _ ↦ by ext p; rfl
    map_smul' := fun _ _ ↦ by ext p; rfl
    cont := (ContinuousMap.uniformContinuous_comp_left g).continuous.comp continuous_subtype_val }

/-- Definitional unfolding of `constTimeLift`. -/
theorem constTimeLift_def (θ : ℝ) (f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :
    constTimeLift θ f =
      ⟨fun p ↦ TauCeti.HolomorphicFunctions.extend f p.2,
        (TauCeti.HolomorphicFunctions.differentiable_extend f).continuous.comp continuous_snd⟩ := by
  ext p
  exact (TauCeti.HolomorphicFunctions.extend_apply f ⟨p.2, Opens.mem_top _⟩).symm

/-- Pointwise evaluation of `constTimeLift`. -/
@[simp, grind =]
theorem constTimeLift_apply (θ : ℝ) (f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ))
    (p : Set.Icc (0 : ℝ) θ × ℂ) :
    constTimeLift θ f p = TauCeti.HolomorphicFunctions.extend f p.2 := by
  rw [constTimeLift_def]
  rfl

/-- For `0 ≤ θ`, `constTimeLift θ` is injective. -/
theorem constTimeLift_injective {θ : ℝ} (hθ : 0 ≤ θ) : Function.Injective (constTimeLift θ) := by
  intro f g hfg
  ext z
  simpa only [constTimeLift_apply] using DFunLike.congr_fun hfg (⟨0, ⟨le_rfl, hθ⟩⟩, z)

/-- Convergence of `arcTransOp θ lam (y k) f` to `constTimeLift θ G` in the compact-open
topology on `C([0, θ] × ℂ, ℂ)` is equivalent to `HasArcUniformLimit (fun k ↦ lam (y k)) θ`. -/
theorem tendsto_arcTransOp_constTimeLift_iff_hasArcUniformLimit
    {θ : ℝ} {lam : ℕ → ℂ} {y : ℕ → ℕ}
    {f G : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    Tendsto (fun k ↦ arcTransOp θ lam (y k) f) atTop (𝓝 (constTimeLift θ G)) ↔
      HasArcUniformLimit (fun k ↦ lam (y k)) θ
        (TauCeti.HolomorphicFunctions.extend f) (TauCeti.HolomorphicFunctions.extend G) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  constructor
  · intro h L hL
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hK : IsCompact ((Set.univ : Set (Set.Icc (0 : ℝ) θ)) ×ˢ L) := isCompact_univ.prod hL
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h _ hK) ε hε] with k hk p hp
    simpa only [arcTransOp_apply, constTimeLift_apply] using
      hk (⟨p.1, hp.1⟩, p.2) ⟨Set.mem_univ _, hp.2⟩
  · intro h K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h _ (hK.image continuous_snd)) ε hε]
      with k hk p hp
    simpa only [arcTransOp_apply, constTimeLift_apply] using
      hk ((p.1 : ℝ), p.2) ⟨p.1.2, Set.mem_image_of_mem Prod.snd hp⟩

private noncomputable def rhoBallSup (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) (k : ℕ) : ℝ :=
  sSup ((fun p : Set.Icc (0 : ℝ) θ × ℂ ↦ ‖u p - v p‖) ''
    (Set.univ ×ˢ Metric.closedBall (0 : ℂ) (k : ℝ)))

/-- Standard Fréchet metric `ρ` on `C([0, θ] × ℂ, ℂ)` inducing the compact-open topology. -/
noncomputable def compactOpenRho (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) : ℝ :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) *
    min 1 (sSup ((fun p : Set.Icc (0 : ℝ) θ × ℂ ↦ ‖u p - v p‖) ''
      (Set.univ ×ˢ Metric.closedBall (0 : ℂ) (k : ℝ))))

/-- Definitional unfolding of `compactOpenRho`. -/
theorem compactOpenRho_def (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) :
    compactOpenRho θ u v =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) *
        min 1 (sSup ((fun p : Set.Icc (0 : ℝ) θ × ℂ ↦ ‖u p - v p‖) ''
          (Set.univ ×ˢ Metric.closedBall (0 : ℂ) (k : ℝ)))) := rfl

private lemma compactOpenRho_eq_rhoBallSup (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) :
    compactOpenRho θ u v = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (rhoBallSup θ u v k) := rfl

private lemma rhoBallSup_nonneg (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) (k : ℕ) :
    0 ≤ rhoBallSup θ u v k :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

private lemma rhoBallSup_bddAbove (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) (k : ℕ) :
    BddAbove ((fun p : Set.Icc (0 : ℝ) θ × ℂ ↦ ‖u p - v p‖) ''
      (Set.univ ×ˢ Metric.closedBall (0 : ℂ) (k : ℝ))) :=
  ((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (k : ℝ))).image
    (u.continuous.sub v.continuous).norm).bddAbove

private lemma rhoTerm_nonneg (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) (k : ℕ) :
    0 ≤ (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (rhoBallSup θ u v k) :=
  mul_nonneg (by positivity) (le_min zero_le_one (rhoBallSup_nonneg θ u v k))

private lemma tsum_inv_two_pow_succ : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).tsum_eq
  simp_rw [pow_succ', tsum_mul_left, h]
  norm_num

private lemma summable_inv_two_pow_succ : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) := by
  simpa only [pow_succ'] using
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left (2 : ℝ)⁻¹

private lemma summable_rhoTerm (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) :
    Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (rhoBallSup θ u v k)) :=
  Summable.of_nonneg_of_le (rhoTerm_nonneg θ u v)
    (fun k ↦ mul_le_of_le_one_right (by positivity) (min_le_left 1 _)) summable_inv_two_pow_succ

/-- Nonnegativity of `compactOpenRho`. -/
theorem compactOpenRho_nonneg (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) :
    0 ≤ compactOpenRho θ u v :=
  tsum_nonneg (rhoTerm_nonneg θ u v)

/-- Self-distance vanishes for `compactOpenRho`. -/
@[simp]
theorem compactOpenRho_self (θ : ℝ) (u : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) :
    compactOpenRho θ u u = 0 := by
  rw [compactOpenRho_eq_rhoBallSup]
  have hzero : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (rhoBallSup θ u u k) = 0 := fun k ↦ by
    have hsup : rhoBallSup θ u u k = 0 :=
      le_antisymm (Real.sSup_le (fun _ ⟨p, _, hx⟩ ↦ by rw [← hx]; simp) le_rfl)
        (rhoBallSup_nonneg θ u u k)
    simp [hsup]
  simp_rw [hzero, tsum_zero]

/-- Symmetry of `compactOpenRho`. -/
theorem compactOpenRho_comm (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) :
    compactOpenRho θ u v = compactOpenRho θ v u := by
  simp only [compactOpenRho_def, norm_sub_rev]

/-- Triangle inequality for `compactOpenRho`. -/
theorem compactOpenRho_triangle (θ : ℝ) (u v w : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)) :
    compactOpenRho θ u w ≤ compactOpenRho θ u v + compactOpenRho θ v w := by
  simp_rw [compactOpenRho_eq_rhoBallSup]
  rw [← (summable_rhoTerm θ u v).tsum_add (summable_rhoTerm θ v w)]
  refine (summable_rhoTerm θ u w).tsum_le_tsum (fun k ↦ ?_)
    ((summable_rhoTerm θ u v).add (summable_rhoTerm θ v w))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsu : rhoBallSup θ u w k ≤ rhoBallSup θ u v k + rhoBallSup θ v w k := by
    refine Real.sSup_le ?_ (add_nonneg (rhoBallSup_nonneg θ u v k) (rhoBallSup_nonneg θ v w k))
    rintro _ ⟨p, hp, rfl⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ (v p) _).trans <| add_le_add
      (le_csSup (rhoBallSup_bddAbove θ u v k) ⟨p, hp, rfl⟩)
      (le_csSup (rhoBallSup_bddAbove θ v w k) ⟨p, hp, rfl⟩)
  by_cases huv : 1 ≤ rhoBallSup θ u v k
  · calc min 1 (rhoBallSup θ u w k) ≤ 1 := min_le_left _ _
      _ = 1 + 0 := (add_zero 1).symm
      _ ≤ min 1 (rhoBallSup θ u v k) + min 1 (rhoBallSup θ v w k) :=
        add_le_add (le_min le_rfl huv) (le_min zero_le_one (rhoBallSup_nonneg θ v w k))
  · by_cases hvw : 1 ≤ rhoBallSup θ v w k
    · calc min 1 (rhoBallSup θ u w k) ≤ 1 := min_le_left _ _
        _ = 0 + 1 := (zero_add 1).symm
        _ ≤ min 1 (rhoBallSup θ u v k) + min 1 (rhoBallSup θ v w k) :=
          add_le_add (le_min zero_le_one (rhoBallSup_nonneg θ u v k)) (le_min le_rfl hvw)
    · calc min 1 (rhoBallSup θ u w k) ≤ rhoBallSup θ u w k := min_le_right _ _
        _ ≤ rhoBallSup θ u v k + rhoBallSup θ v w k := hsu
        _ = min 1 (rhoBallSup θ u v k) + min 1 (rhoBallSup θ v w k) := by
          rw [min_eq_right (not_le.mp huv).le, min_eq_right (not_le.mp hvw).le]

/-- Definiteness of `compactOpenRho`: `compactOpenRho θ u v = 0 ↔ u = v`. -/
theorem compactOpenRho_eq_zero_iff {θ : ℝ} {u v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)} :
    compactOpenRho θ u v = 0 ↔ u = v := by
  constructor
  · intro h
    ext p
    obtain ⟨k, hk⟩ := exists_nat_ge ‖p.2‖
    have hk_le : (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (rhoBallSup θ u v k) ≤ 0 := by
      have hts := (summable_rhoTerm θ u v).le_tsum k (fun j _ ↦ rhoTerm_nonneg θ u v j)
      simpa only [← compactOpenRho_eq_rhoBallSup, h] using hts
    have hmin : min 1 (rhoBallSup θ u v k) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hk_le (by positivity))
        (le_min zero_le_one (rhoBallSup_nonneg θ u v k))
    have hsup0 : rhoBallSup θ u v k = 0 := by
      rcases min_cases 1 (rhoBallSup θ u v k) with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd (h1.symm.trans hmin) one_ne_zero
      · exact h2.symm.trans hmin
    have hp_mem : p ∈ (Set.univ : Set (Set.Icc (0 : ℝ) θ)) ×ˢ Metric.closedBall (0 : ℂ) (k : ℝ) :=
      ⟨Set.mem_univ _, by simpa [Metric.mem_closedBall, dist_zero_right] using hk⟩
    have hnorm_le : ‖u p - v p‖ ≤ 0 := calc
      ‖u p - v p‖ ≤ rhoBallSup θ u v k := le_csSup (rhoBallSup_bddAbove θ u v k) ⟨p, hp_mem, rfl⟩
      _ = 0 := hsup0
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _)))
  · rintro rfl
    exact compactOpenRho_self θ u

/-- Convergence in `compactOpenRho θ` is equivalent to convergence in the compact-open topology on
`C([0, θ] × ℂ, ℂ)`. -/
theorem tendsto_compactOpenRho_zero_iff_tendsto {θ : ℝ}
    {u : ℕ → C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)} {v : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)} :
    Tendsto (fun n ↦ compactOpenRho θ (u n) v) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 v) := by
  constructor
  · intro hrho
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R, hKR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨k, hkR⟩ := exists_nat_ge R
    set δ : ℝ := min (1 / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrho ((2 : ℝ)⁻¹ ^ (k + 1) * δ) (by positivity)
    refine eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
    have hle_tsum : (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (rhoBallSup θ (u n) v k) ≤
        compactOpenRho θ (u n) v := by
      rw [compactOpenRho_eq_rhoBallSup]
      exact (summable_rhoTerm θ (u n) v).le_tsum k (fun j _ ↦ rhoTerm_nonneg θ (u n) v j)
    have hlt_tsum : compactOpenRho θ (u n) v < (2 : ℝ)⁻¹ ^ (k + 1) * δ := by
      have hdist := hN n hn
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (compactOpenRho_nonneg θ (u n) v)),
        sub_zero] at hdist
    have hmin_lt : min 1 (rhoBallSup θ (u n) v k) < δ :=
      lt_of_mul_lt_mul_left (hle_tsum.trans_lt hlt_tsum) (by positivity)
    have hsup_lt : rhoBallSup θ (u n) v k < δ := by
      have hlt_one : min 1 (rhoBallSup θ (u n) v k) < 1 :=
        hmin_lt.trans_le ((min_le_left _ _).trans (by norm_num))
      rcases min_cases 1 (rhoBallSup θ (u n) v k) with ⟨h1, _⟩ | ⟨h2, _⟩
      · rw [h1] at hlt_one; exact absurd hlt_one (lt_irrefl 1)
      · exact h2 ▸ hmin_lt
    have hp_mem : p ∈ (Set.univ : Set (Set.Icc (0 : ℝ) θ)) ×ˢ Metric.closedBall (0 : ℂ) (k : ℝ) :=
      ⟨Set.mem_univ _, (Metric.closedBall_subset_closedBall hkR)
        (hKR (Set.mem_image_of_mem Prod.snd hp))⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact (le_csSup (rhoBallSup_bddAbove θ (u n) v k) ⟨p, hp_mem, rfl⟩).trans_lt
      (hsup_lt.trans_le ((min_le_right _ _).trans (half_lt_self hε).le))
  · intro hu
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at hu
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN_pow⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 3)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hK_N : IsCompact ((Set.univ : Set (Set.Icc (0 : ℝ) θ)) ×ˢ
        Metric.closedBall (0 : ℂ) (N : ℝ)) :=
      isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (N : ℝ))
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hu _ hK_N) (ε / 3) (by positivity))
    refine ⟨M, fun n hn ↦ ?_⟩
    have hsum_split := (summable_rhoTerm θ (u n) v).sum_add_tsum_nat_add N
    have hfirst : ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (rhoBallSup θ (u n) v k) ≤
        (∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1)) * (ε / 3) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (min_le_right _ _).trans (Real.sSup_le ?_ (by positivity))
      rintro _ ⟨p, hp, rfl⟩
      have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
      have hdist := hM n hn p ⟨hp.1, Metric.closedBall_subset_closedBall hkN hp.2⟩
      rw [dist_eq_norm, norm_sub_rev] at hdist
      exact hdist.le
    have hgeom_sum_le : ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 :=
      (summable_inv_two_pow_succ.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)).trans_eq
        tsum_inv_two_pow_succ
    have htail_eq : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + N + 1) = (2 : ℝ)⁻¹ ^ N := by
      have hpow : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + N + 1)) =
          fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (k + 1) := by
        funext k; rw [← pow_add]; congr 1; ring
      rw [hpow, tsum_mul_left, tsum_inv_two_pow_succ, mul_one]
    have hsecond : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + N + 1) * min 1 (rhoBallSup θ (u n) v (k + N)) ≤
        (2 : ℝ)⁻¹ ^ N := by
      rw [← htail_eq]
      refine ((summable_rhoTerm θ (u n) v).comp_injective (add_left_injective N)).tsum_le_tsum
        (fun k ↦ mul_le_of_le_one_right (by positivity) (min_le_left 1 _))
        (summable_inv_two_pow_succ.comp_injective (add_left_injective N))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (compactOpenRho_nonneg θ (u n) v)), sub_zero,
      compactOpenRho_eq_rhoBallSup, ← hsum_split]
    have hfirst' : ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (rhoBallSup θ (u n) v k) ≤
        ε / 3 := hfirst.trans (mul_le_of_le_one_left (by positivity) hgeom_sum_le)
    simpa only [Nat.add_assoc, Nat.add_comm N 1] using
      (add_le_add hfirst' hsecond).trans_lt (by linarith)

/-- The orbit `O(f, T_n) = {T_n(f) | n ∈ ℕ}` in `C([0, θ] × ℂ, ℂ)`. -/
noncomputable def arcOrbit (θ : ℝ) (lam : ℕ → ℂ)
    (f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) : Set C(Set.Icc (0 : ℝ) θ × ℂ, ℂ) :=
  Set.range (fun n ↦ arcTransOp θ lam n f)

/-- Definitional unfolding of `arcOrbit`. -/
theorem arcOrbit_def (θ : ℝ) (lam : ℕ → ℂ) (f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :
    arcOrbit θ lam f = Set.range (fun n ↦ arcTransOp θ lam n f) := rfl

/-- Membership characterization for `arcOrbit`. -/
@[simp, grind =]
theorem mem_arcOrbit_iff {θ : ℝ} {lam : ℕ → ℂ}
    {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} {g : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)} :
    g ∈ arcOrbit θ lam f ↔ ∃ n : ℕ, arcTransOp θ lam n f = g := Iff.rfl

/-- The range `R = {constTimeLift θ f | f ∈ H(ℂ)}` in `C([0, θ] × ℂ, ℂ)`. -/
noncomputable def liftedEntireRange (θ : ℝ) : Set C(Set.Icc (0 : ℝ) θ × ℂ, ℂ) :=
  Set.range (constTimeLift θ)

/-- Definitional unfolding of `liftedEntireRange`. -/
theorem liftedEntireRange_def (θ : ℝ) :
    liftedEntireRange θ = Set.range (constTimeLift θ) := rfl

/-- Membership characterization for `liftedEntireRange`. -/
@[simp, grind =]
theorem mem_liftedEntireRange_iff {θ : ℝ} {g : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)} :
    g ∈ liftedEntireRange θ ↔
      ∃ f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ), constTimeLift θ f = g := Iff.rfl

/-- The lifted constant set `C̃ = {constTimeLift θ f | f ∈ C}` in `C([0, θ] × ℂ, ℂ)`. -/
noncomputable def liftedConstantSet (θ : ℝ) : Set C(Set.Icc (0 : ℝ) θ × ℂ, ℂ) :=
  constTimeLift θ '' constantEntireSet

/-- Definitional unfolding of `liftedConstantSet`. -/
theorem liftedConstantSet_def (θ : ℝ) :
    liftedConstantSet θ = constTimeLift θ '' constantEntireSet := rfl

/-- Membership characterization for `liftedConstantSet`. -/
@[simp, grind =]
theorem mem_liftedConstantSet_iff {θ : ℝ} {g : C(Set.Icc (0 : ℝ) θ × ℂ, ℂ)} :
    g ∈ liftedConstantSet θ ↔
      ∃ c : ℂ,
        constTimeLift θ (algebraMap ℂ (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) c) = g := by
  simp only [liftedConstantSet_def, Set.mem_image, mem_constantEntireSet_iff]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, rfl⟩

/-- Costakis's universal entire set `U_ℂ(lam)` approximating all constants uniformly on radial
annular arcs `[x, y] × [0, θ] × L`. -/
def costakisUniversalSet (lam : ℕ → ℂ) : Set (TauCeti.holomorphicFunctions (⊤ : Opens ℂ)) :=
  {f | ∀ x y : ℝ, 0 < x → x < y → ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ α : ℂ,
    ∃ m : ℕ → ℂ, (∀ n, m n ∈ Set.range lam) ∧
      ∀ L : Set ℂ, IsCompact L →
        TendstoUniformlyOn
          (fun n (p : ℝ × ℝ × ℂ) ↦
            TauCeti.HolomorphicFunctions.extend f
              (p.2.2 + m n * (p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2.1 : ℂ))))
          (fun _ ↦ α) Filter.atTop (Set.Icc x y ×ˢ (Set.Icc 0 θ ×ˢ L))}

/-- Definitional unfolding of `costakisUniversalSet`. -/
theorem costakisUniversalSet_def (lam : ℕ → ℂ) :
    costakisUniversalSet lam =
      {f | ∀ x y : ℝ, 0 < x → x < y → ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ α : ℂ,
        ∃ m : ℕ → ℂ, (∀ n, m n ∈ Set.range lam) ∧
          ∀ L : Set ℂ, IsCompact L →
            TendstoUniformlyOn
              (fun n (p : ℝ × ℝ × ℂ) ↦
                TauCeti.HolomorphicFunctions.extend f
                  (p.2.2 + m n * (p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2.1 : ℂ))))
              (fun _ ↦ α) Filter.atTop (Set.Icc x y ×ˢ (Set.Icc 0 θ ×ˢ L))} := rfl

/-- Membership characterization for `costakisUniversalSet`. -/
@[simp, grind =]
theorem mem_costakisUniversalSet_iff {lam : ℕ → ℂ}
    {f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)} :
    f ∈ costakisUniversalSet lam ↔
      ∀ x y : ℝ, 0 < x → x < y → ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ α : ℂ,
        ∃ m : ℕ → ℂ, (∀ n, m n ∈ Set.range lam) ∧
          ∀ L : Set ℂ, IsCompact L →
            TendstoUniformlyOn
              (fun n (p : ℝ × ℝ × ℂ) ↦
                TauCeti.HolomorphicFunctions.extend f
                  (p.2.2 + m n * (p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p.2.1 : ℂ))))
              (fun _ ↦ α) Filter.atTop (Set.Icc x y ×ˢ (Set.Icc 0 θ ×ˢ L)) := Iff.rfl

end OperatorsAndMetric

/-! ### Section 4: Complex Segment Integrals, Origin Primitives, and Parametric Maps -/

section SegmentIntegrals

/-- Complex line integral `∫_{[a, b]} f(j) dj` along the affine segment from `a` to `b`. -/
noncomputable def segmentIntegral (a b : ℂ) (f : ℂ → ℂ) : ℂ :=
  ∫ᶜ x in Path.segment a b, ContinuousLinearMap.toSpanSingleton ℂ (f x)

/-- Definitional unfolding of `segmentIntegral`. -/
theorem segmentIntegral_def (a b : ℂ) (f : ℂ → ℂ) :
    segmentIntegral a b f =
      ∫ᶜ x in Path.segment a b, ContinuousLinearMap.toSpanSingleton ℂ (f x) := rfl

/-- Parametric interval-integral representation of `segmentIntegral`. -/
theorem segmentIntegral_eq_intervalIntegral (a b : ℂ) (f : ℂ → ℂ) :
    segmentIntegral a b f = ∫ s in (0 : ℝ)..1, (b - a) * f (a + (s : ℂ) * (b - a)) := by
  rw [segmentIntegral_def, curveIntegral_segment]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, AffineMap.lineMap_apply_module',
    Complex.real_smul, add_comm]

/-- The segment integral over a degenerate segment `[a, a]` vanishes. -/
@[simp]
theorem segmentIntegral_self (a : ℂ) (f : ℂ → ℂ) : segmentIntegral a a f = 0 := by
  rw [segmentIntegral_eq_intervalIntegral]; simp

/-- The segment integral of a constant function `c` from `a` to `b` equals `(b - a) * c`. -/
@[simp]
theorem segmentIntegral_const (a b c : ℂ) : segmentIntegral a b (fun _ ↦ c) = (b - a) * c := by
  rw [segmentIntegral_def, curveIntegral_segment_const, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]

/-- Additivity of `segmentIntegral` for functions continuous on `segment ℝ a b`. -/
theorem segmentIntegral_add_of_continuousOn {a b : ℂ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f (segment ℝ a b)) (hg : ContinuousOn g (segment ℝ a b)) :
    segmentIntegral a b (fun z ↦ f z + g z) = segmentIntegral a b f + segmentIntegral a b g := by
  simp_rw [segmentIntegral_eq_intervalIntegral, mul_add]
  have hmaps : MapsTo (fun s : ℝ ↦ a + (s : ℂ) * (b - a)) (Set.uIcc 0 1) (segment ℝ a b) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [segment_eq_image_lineMap]
    exact ⟨s, hs, by rw [AffineMap.lineMap_apply_module', Complex.real_smul, add_comm]⟩
  have hline : Continuous (fun s : ℝ ↦ a + (s : ℂ) * (b - a)) := by fun_prop
  exact intervalIntegral.integral_add
    ((continuousOn_const.mul (hf.comp hline.continuousOn hmaps)).intervalIntegrable)
    ((continuousOn_const.mul (hg.comp hline.continuousOn hmaps)).intervalIntegrable)

/-- Additivity of `segmentIntegral` for continuous functions. -/
theorem segmentIntegral_add {a b : ℂ} {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    segmentIntegral a b (fun z ↦ f z + g z) = segmentIntegral a b f + segmentIntegral a b g :=
  segmentIntegral_add_of_continuousOn hf.continuousOn hg.continuousOn

/-- Linearity of `segmentIntegral` under scalar multiplication. -/
theorem segmentIntegral_smul (a b c : ℂ) (f : ℂ → ℂ) :
    segmentIntegral a b (fun z ↦ c * f z) = c * segmentIntegral a b f := by
  simp_rw [segmentIntegral_eq_intervalIntegral, mul_left_comm (b - a) c]
  exact intervalIntegral.integral_const_mul c _

/-- Negation pulls out of `segmentIntegral`. -/
theorem segmentIntegral_neg (a b : ℂ) (f : ℂ → ℂ) :
    segmentIntegral a b (fun z ↦ -f z) = -segmentIntegral a b f := by
  simpa only [neg_one_mul] using segmentIntegral_smul a b (-1) f

/-- Subtraction distributes over `segmentIntegral` for functions continuous on `segment ℝ a b`. -/
theorem segmentIntegral_sub_of_continuousOn {a b : ℂ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f (segment ℝ a b)) (hg : ContinuousOn g (segment ℝ a b)) :
    segmentIntegral a b (fun z ↦ f z - g z) = segmentIntegral a b f - segmentIntegral a b g := by
  simp_rw [sub_eq_add_neg]
  have hneg : ContinuousOn (fun z ↦ -g z) (segment ℝ a b) := hg.neg
  rw [segmentIntegral_add_of_continuousOn hf hneg, segmentIntegral_neg]

/-- Subtraction distributes over `segmentIntegral` for continuous functions. -/
theorem segmentIntegral_sub {a b : ℂ} {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    segmentIntegral a b (fun z ↦ f z - g z) = segmentIntegral a b f - segmentIntegral a b g :=
  segmentIntegral_sub_of_continuousOn hf.continuousOn hg.continuousOn

/-- Reversing the orientation of a segment negates `segmentIntegral`. -/
theorem segmentIntegral_symm (a b : ℂ) (f : ℂ → ℂ) :
    segmentIntegral b a f = -segmentIntegral a b f := by
  simp_rw [segmentIntegral_eq_intervalIntegral]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ ↦ (a - b) * f (b + (s : ℂ) * (a - b))) 1 (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have h1 : b + ((1 - s : ℝ) : ℂ) * (a - b) = a + (s : ℂ) * (b - a) := by push_cast; ring
  rw [h1]
  ring

/-- Uniform bound for `‖segmentIntegral a b f‖` in terms of `‖b - a‖` and a uniform bound on
`segment ℝ a b`. -/
theorem norm_segmentIntegral_le {a b : ℂ} {f : ℂ → ℂ} {M : ℝ}
    (hM : ∀ w ∈ segment ℝ a b, ‖f w‖ ≤ M) :
    ‖segmentIntegral a b f‖ ≤ ‖b - a‖ * M := by
  rw [segmentIntegral_def, mul_comm]
  refine norm_curveIntegral_segment_le fun w hw ↦ ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton]
  exact hM w hw

/-- **Complex Fundamental Theorem of Calculus along segments**: for entire `F : ℂ → ℂ`,
`segmentIntegral a b (deriv F) = F b - F a`. -/
theorem segmentIntegral_deriv_eq_sub {a b : ℂ} {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    segmentIntegral a b (deriv F) = F b - F a := by
  rw [segmentIntegral_eq_intervalIntegral]
  let g : ℝ → ℂ := fun s ↦ F (a + (s : ℂ) * (b - a))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g ((b - a) * deriv F (a + (s : ℂ) * (b - a))) s := fun s _ ↦ by
    have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℝ) s := (hasDerivAt_id s).ofReal_comp
    have hline : HasDerivAt (fun t : ℝ ↦ a + (t : ℂ) * (b - a)) (b - a) s := by
      simpa only [Complex.ofReal_one, one_mul] using (hof.mul_const (b - a)).const_add a
    have hcomp : HasDerivAt g ((b - a) • deriv F (a + (s : ℂ) * (b - a))) s :=
      ((hF _).hasDerivAt).scomp s hline
    simpa only [smul_eq_mul] using hcomp
  have hint : IntervalIntegrable (fun s : ℝ ↦ (b - a) * deriv F (a + (s : ℂ) * (b - a)))
      volume 0 1 :=
    (continuous_const.mul (hF.deriv.continuous.comp (by fun_prop))).intervalIntegrable 0 1
  simpa only [g, Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul,
    add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Origin primitive `f₀(z) = segmentIntegral 0 z f` of `f : ℂ → ℂ`. -/
noncomputable def originPrimitive (f : ℂ → ℂ) (z : ℂ) : ℂ := segmentIntegral 0 z f

/-- Definitional unfolding of `originPrimitive`. -/
theorem originPrimitive_def (f : ℂ → ℂ) (z : ℂ) :
    originPrimitive f z = segmentIntegral 0 z f := rfl

/-- The origin primitive vanishes at `0`. -/
@[simp, grind =]
theorem originPrimitive_zero (f : ℂ → ℂ) : originPrimitive f 0 = 0 := segmentIntegral_self 0 f

/-- If `f : ℂ → ℂ` is entire, then `originPrimitive f` has complex derivative `f z` at every
`z : ℂ`. -/
theorem hasDerivAt_originPrimitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (originPrimitive f) (f z) z := by
  obtain ⟨F, hF⟩ := hf.isExactOn_univ
  have hF_diff : Differentiable ℂ F := fun w ↦ (hF w (Set.mem_univ w)).differentiableAt
  have hderiv : deriv F = f := funext fun w ↦ (hF w (Set.mem_univ w)).deriv
  have h_eq : originPrimitive f = fun w ↦ F w - F 0 := by
    funext w; rw [originPrimitive_def, ← hderiv, segmentIntegral_deriv_eq_sub hF_diff]
  rw [h_eq]
  exact (hF z (Set.mem_univ z)).sub_const (F 0)

/-- The origin primitive of an entire function is entire. -/
theorem differentiable_originPrimitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (originPrimitive f) := fun z ↦
  (hasDerivAt_originPrimitive hf z).differentiableAt

/-- The complex derivative of `originPrimitive f` is `f` everywhere when `f` is entire. -/
@[simp]
theorem deriv_originPrimitive {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    deriv (originPrimitive f) z = f z := (hasDerivAt_originPrimitive hf z).deriv

/-- Recovery of an entire function `F` from `F 0` and `originPrimitive (deriv F)`. -/
theorem eq_add_originPrimitive_deriv {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    F z = F 0 + originPrimitive (deriv F) z := by
  rw [originPrimitive_def, segmentIntegral_deriv_eq_sub hF]; ring

/-- Uniqueness of the entire antiderivative of `f` vanishing at `0`. -/
theorem eq_originPrimitive_of_deriv_eq {f F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hF0 : F 0 = 0) (hderiv : ∀ z, deriv F z = f z) (z : ℂ) : F z = originPrimitive f z := by
  rw [eq_add_originPrimitive_deriv hF z, hF0, zero_add, show deriv F = f from funext hderiv]

/-- Path-additivity along segments for entire functions:
`segmentIntegral a b f + segmentIntegral b c f = segmentIntegral a c f`. -/
theorem segmentIntegral_add_adjacent_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a b c : ℂ) : segmentIntegral a b f + segmentIntegral b c f = segmentIntegral a c f := by
  have hderiv : deriv (originPrimitive f) = f := funext (deriv_originPrimitive hf)
  rw [← hderiv, segmentIntegral_deriv_eq_sub (differentiable_originPrimitive hf),
    segmentIntegral_deriv_eq_sub (differentiable_originPrimitive hf),
    segmentIntegral_deriv_eq_sub (differentiable_originPrimitive hf)]
  ring

/-- Parametric origin primitive `Ψ(t, z) = segmentIntegral 0 z (fun j ↦ f (t, j))`. -/
noncomputable def paramOriginPrimitive {K : Set ℂ} (f : K × ℂ → ℂ) (p : K × ℂ) : ℂ :=
  segmentIntegral 0 p.2 (fun j ↦ f (p.1, j))

/-- Definitional unfolding of `paramOriginPrimitive`. -/
theorem paramOriginPrimitive_def {K : Set ℂ} (f : K × ℂ → ℂ) (p : K × ℂ) :
    paramOriginPrimitive f p = segmentIntegral 0 p.2 (fun j ↦ f (p.1, j)) := rfl

/-- Pointwise evaluation of `paramOriginPrimitive`. -/
@[simp, grind =]
theorem paramOriginPrimitive_apply {K : Set ℂ} (f : K × ℂ → ℂ) (p : K × ℂ) :
    paramOriginPrimitive f p = segmentIntegral 0 p.2 (fun j ↦ f (p.1, j)) := rfl

/-- Parametric coordinate shift `φ_n(t, z) = z + m n * t` on `unitArc θ × ℂ`. -/
noncomputable def arcCoordShift (θ : ℝ) (m : ℕ → ℂ) (n : ℕ) (p : unitArc θ × ℂ) : ℂ :=
  p.2 + m n * (p.1 : ℂ)

/-- Definitional unfolding of `arcCoordShift`. -/
theorem arcCoordShift_def (θ : ℝ) (m : ℕ → ℂ) (n : ℕ) (p : unitArc θ × ℂ) :
    arcCoordShift θ m n p = p.2 + m n * (p.1 : ℂ) := rfl

/-- Pointwise evaluation of `arcCoordShift`. -/
@[simp, grind =]
theorem arcCoordShift_apply (θ : ℝ) (m : ℕ → ℂ) (n : ℕ) (p : unitArc θ × ℂ) :
    arcCoordShift θ m n p = p.2 + m n * (p.1 : ℂ) := rfl

/-- Continuity of `arcCoordShift θ m n`. -/
theorem continuous_arcCoordShift (θ : ℝ) (m : ℕ → ℂ) (n : ℕ) :
    Continuous (arcCoordShift θ m n) := by
  unfold arcCoordShift; fun_prop

/-- Complex differentiability of `arcCoordShift θ m n` in the second variable. -/
theorem differentiable_arcCoordShift_snd (θ : ℝ) (m : ℕ → ℂ) (n : ℕ) (t : unitArc θ) :
    Differentiable ℂ (fun z : ℂ ↦ arcCoordShift θ m n (t, z)) := by
  simp only [arcCoordShift_apply]; fun_prop

/-- Composition map `Φ_n(f)(t, z) = f (z + m n * t)` on `unitArc θ × ℂ`. -/
noncomputable def arcCompSeq (θ : ℝ) (m : ℕ → ℂ) (f : ℂ → ℂ) (n : ℕ) (p : unitArc θ × ℂ) : ℂ :=
  f (arcCoordShift θ m n p)

/-- Definitional unfolding of `arcCompSeq`. -/
theorem arcCompSeq_def (θ : ℝ) (m : ℕ → ℂ) (f : ℂ → ℂ) (n : ℕ) (p : unitArc θ × ℂ) :
    arcCompSeq θ m f n p = f (arcCoordShift θ m n p) := rfl

/-- Pointwise evaluation of `arcCompSeq`. -/
@[simp, grind =]
theorem arcCompSeq_apply (θ : ℝ) (m : ℕ → ℂ) (f : ℂ → ℂ) (n : ℕ) (p : unitArc θ × ℂ) :
    arcCompSeq θ m f n p = f (p.2 + m n * (p.1 : ℂ)) := rfl

/-- Continuity of `arcCompSeq θ m f n` when `f` is continuous. -/
theorem continuous_arcCompSeq (θ : ℝ) (m : ℕ → ℂ) {f : ℂ → ℂ} (hf : Continuous f) (n : ℕ) :
    Continuous (arcCompSeq θ m f n) := hf.comp (continuous_arcCoordShift θ m n)

/-- Complex differentiability of `arcCompSeq θ m f n` in the second variable when `f` is entire.
-/
theorem differentiable_arcCompSeq_snd (θ : ℝ) (m : ℕ → ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (n : ℕ) (t : unitArc θ) : Differentiable ℂ (fun z : ℂ ↦ arcCompSeq θ m f n (t, z)) :=
  hf.comp (differentiable_arcCoordShift_snd θ m n t)

/-- Parametric origin primitive sequence `Ψ_n(f)(t, z) = ∫_{[0, z]} Φ_n(f)(t, j) dj`. -/
noncomputable def arcPrimitiveSeq (θ : ℝ) (m : ℕ → ℂ) (f : ℂ → ℂ) (n : ℕ) :
    unitArc θ × ℂ → ℂ := paramOriginPrimitive (arcCompSeq θ m f n)

/-- Definitional unfolding of `arcPrimitiveSeq`. -/
theorem arcPrimitiveSeq_def (θ : ℝ) (m : ℕ → ℂ) (f : ℂ → ℂ) (n : ℕ) :
    arcPrimitiveSeq θ m f n = paramOriginPrimitive (arcCompSeq θ m f n) := rfl

/-- Pointwise evaluation of `arcPrimitiveSeq`. -/
@[simp, grind =]
theorem arcPrimitiveSeq_apply (θ : ℝ) (m : ℕ → ℂ) (f : ℂ → ℂ) (n : ℕ) (p : unitArc θ × ℂ) :
    arcPrimitiveSeq θ m f n p = segmentIntegral 0 p.2 (fun j ↦ f (j + m n * (p.1 : ℂ))) := rfl

/-- Explicit primitive formula for `arcPrimitiveSeq θ m (deriv F) n (t, z)` when `F` is entire. -/
theorem arcPrimitiveSeq_eq_sub {θ : ℝ} {m : ℕ → ℂ} {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (n : ℕ) (t : unitArc θ) (z : ℂ) :
    arcPrimitiveSeq θ m (deriv F) n (t, z) =
      F (z + m n * (t : ℂ)) - F 0 - segmentIntegral 0 (m n * (t : ℂ)) (deriv F) := by
  let G : ℂ → ℂ := fun j ↦ F (j + m n * (t : ℂ))
  have hG : Differentiable ℂ G := hF.comp (differentiable_id.add_const (m n * (t : ℂ)))
  have hG_deriv : deriv G = fun j ↦ deriv F (j + m n * (t : ℂ)) := by
    funext j
    have h1 : HasDerivAt (fun x : ℂ ↦ x + m n * (t : ℂ)) 1 j :=
      (hasDerivAt_id j).add_const (m n * (t : ℂ))
    have hd := ((hF (j + m n * (t : ℂ))).hasDerivAt).comp j h1
    simpa only [G, Function.comp_def, mul_one] using hd.deriv
  rw [arcPrimitiveSeq_apply, ← hG_deriv, segmentIntegral_deriv_eq_sub hG,
    segmentIntegral_deriv_eq_sub hF]
  simp only [G, zero_add]
  ring

end SegmentIntegrals

/-! ### Section 5: Infinite Range and Distinct-Term Subsequences -/

section SubsequenceExtraction

private lemma hasArcUniformLimit_const_implies_isConstantEntire
    {m : ℕ → ℂ} {θ : ℝ} (hθ : 0 < θ) {f G : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hG : Differentiable ℂ G)
    (hm_ne : ∀ n, m n ≠ 0)
    (hzero : ∃ n₀ : ℕ, sSup ((fun p : ℝ × ℂ ↦
      ‖f (p.2 + m n₀ * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) - G p.2‖) ''
      (Set.Icc 0 θ ×ˢ Metric.closedBall (0 : ℂ) 1)) = 0) :
    IsConstantEntire G := by
  obtain ⟨n₀, hn₀⟩ := hzero
  let L : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hf_cont := hf.continuous
  have hG_cont := hG.continuous
  have hbdd : BddAbove ((fun p : ℝ × ℂ ↦
      ‖f (p.2 + m n₀ * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) - G p.2‖) ''
      (Set.Icc 0 θ ×ˢ L)) :=
    ((isCompact_Icc.prod (isCompact_closedBall 0 1)).image (by fun_prop)).bddAbove
  have heq_on : ∀ t ∈ Set.Icc (0 : ℝ) θ, ∀ z ∈ L,
      f (z + m n₀ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) = G z := by
    intro t ht z hz
    have hle : ‖f (z + m n₀ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) - G z‖ ≤ 0 :=
      hn₀ ▸ le_csSup hbdd ⟨(t, z), ⟨ht, hz⟩, rfl⟩
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  let c : ℝ := min (1 / 2) θ
  have hc_pos : 0 < c := lt_min (by norm_num) hθ
  let t : ℕ → ℝ := fun k ↦ c / ((k : ℝ) + 1)
  have ht_mem : ∀ k : ℕ, t k ∈ Set.Icc (0 : ℝ) θ := fun k ↦
    ⟨div_nonneg hc_pos.le (by positivity),
      (div_le_self hc_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans (min_le_right _ _)⟩
  have ht_lt : ∀ k : ℕ, 0 < t k ∧ t k < 1 := fun k ↦
    ⟨div_pos hc_pos (by positivity),
      (div_le_self hc_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans_lt
        ((min_le_left _ _).trans_lt (by norm_num))⟩
  let u : ℕ → ℂ := fun k ↦ m n₀ * Complex.exp (2 * Real.pi * Complex.I * (t k : ℂ))
  have hu_ne : ∀ k : ℕ, u k ≠ m n₀ := fun k h_eq ↦ by
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (t k : ℂ)) = 1 :=
      mul_left_cancel₀ (hm_ne n₀) (by simpa [u] using h_eq)
    obtain ⟨z_int, hz_int⟩ := Complex.exp_eq_one_iff.mp hexp
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h_eq_c : (t k : ℂ) = (z_int : ℂ) := mul_right_cancel₀ h2piI (by linear_combination hz_int)
    have h_eq_r : t k = (z_int : ℝ) := Complex.ofReal_inj.mp h_eq_c
    rcases ht_lt k with ⟨hpos, hlt⟩
    rw [h_eq_r] at hpos hlt
    have hz0 : (0 : ℤ) < z_int := Int.cast_pos.mp hpos
    have hz1 : z_int < 1 := by exact_mod_cast hlt
    omega
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu_lim : Tendsto u atTop (𝓝 (m n₀)) := by
    have h_exp : Tendsto (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (t k : ℂ)))
        atTop (𝓝 1) := by
      have hc : Continuous (fun r : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) := by
        fun_prop
      simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
        (hc.tendsto 0).comp ht_lim
    simpa only [mul_one] using tendsto_const_nhds.mul h_exp
  have hf_const : EqOn f (fun _ ↦ G 0) Set.univ :=
    Complex.eqOn_of_tendsto_eq isOpen_univ isPreconnected_univ hf.differentiableOn
      (differentiable_const (G 0)).differentiableOn (Set.mem_univ (m n₀)) hu_ne hu_lim
      fun k ↦ by simpa only [u, zero_add] using heq_on (t k) (ht_mem k) 0 (by simp [L])
  have hG_ball : ∀ z ∈ L, G z = G 0 := fun z hz ↦
    (heq_on 0 ⟨le_rfl, hθ.le⟩ z hz).symm.trans (hf_const (Set.mem_univ _))
  let v : ℕ → ℂ := fun k ↦ ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hv_ne : ∀ k : ℕ, v k ≠ 0 := fun k hk ↦ by
    rw [Complex.ofReal_eq_zero] at hk
    exact absurd hk (by positivity)
  have hv_real : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    simpa only [v, Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hv_real
  have hG_const : EqOn G (fun _ ↦ G 0) Set.univ :=
    Complex.eqOn_of_tendsto_eq isOpen_univ isPreconnected_univ hG.differentiableOn
      (differentiable_const (G 0)).differentiableOn (Set.mem_univ (0 : ℂ)) hv_ne hv_lim fun k ↦ by
        apply hG_ball
        simp only [L, Metric.mem_closedBall, dist_zero_right, v, Complex.norm_real,
          Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  exact ⟨G 0, fun z ↦ hG_const (Set.mem_univ z)⟩

private lemma infinite_range_of_hasArcUniformLimit
    {lam : ℕ → ℂ} (hlam : ∀ n, lam n ≠ 0) {θ : ℝ} (hθ : 0 < θ) {f G : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hG : Differentiable ℂ G) (hG_nonconst : ¬ IsConstantEntire G)
    {m : ℕ → ℂ} (hm_range : ∀ n, m n ∈ Set.range lam) (hm_lim : HasArcUniformLimit m θ f G) :
    (Set.range m).Infinite := by
  have hm_ne : ∀ n, m n ≠ 0 := fun n ↦ by obtain ⟨j, hj⟩ := hm_range n; exact hj ▸ hlam j
  intro hfin
  let L : Set ℂ := Metric.closedBall (0 : ℂ) 1
  let val : ℂ → ℝ := fun w ↦ sSup ((fun p : ℝ × ℂ ↦
    ‖f (p.2 + w * Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ))) - G p.2‖) ''
    (Set.Icc 0 θ ×ˢ L))
  let a : ℕ → ℝ := fun n ↦ val (m n)
  have ha_fin : (Set.range a).Finite :=
    (hfin.image val).subset (by rintro _ ⟨n, rfl⟩; exact ⟨m n, ⟨n, rfl⟩, rfl⟩)
  have ha_tend : Tendsto a atTop (𝓝 0) :=
    hm_lim.tendsto_sSup hθ.le (isCompact_closedBall 0 1) ⟨0, by simp [L]⟩
  have hzero : ∃ n₀ : ℕ, a n₀ = 0 := by
    let S : Finset ℝ := ha_fin.toFinset.erase 0
    by_cases hS : S.Nonempty
    · have hS_pos : ∀ x ∈ S, 0 < x := fun x hx ↦ by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hx
        rcases hx with ⟨hx0, n, rfl⟩
        exact lt_of_le_of_ne (Real.sSup_nonneg fun _ ⟨_, _, hp⟩ ↦ hp ▸ norm_nonneg _) (Ne.symm hx0)
      let δ : ℝ := S.min' hS
      obtain ⟨N, hN⟩ := (ha_tend.eventually (Iio_mem_nhds (hS_pos δ (Finset.min'_mem S hS)))).exists
      refine ⟨N, ?_⟩
      by_contra haN
      have hmem : a N ∈ S := by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset]
        exact ⟨haN, N, rfl⟩
      have hle : δ ≤ a N := Finset.min'_le S (a N) hmem
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨0, ?_⟩
      by_contra ha0
      have hmem : a 0 ∈ S := by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset]
        exact ⟨ha0, 0, rfl⟩
      simp [hS] at hmem
  exact hG_nonconst (hasArcUniformLimit_const_implies_isConstantEntire hθ hf hG hm_ne hzero)

private lemma exists_next_distinct_pair
    {lam m : ℕ → ℂ} (hm_inf : (Set.range m).Infinite) (hm_range : ∀ n, m n ∈ Set.range lam)
    (k φ : ℕ) :
    ∃ q : ℕ × ℕ, k < q.1 ∧ m q.1 = lam q.2 ∧
      lam q.2 ∉ (Finset.range (φ + 1)).image lam := by
  have hIoi_inf : (m '' Set.Ioi k).Infinite := by
    intro hIoi_fin
    apply hm_inf
    refine (((Set.finite_Iic k).image m).union hIoi_fin).subset ?_
    rintro _ ⟨n, rfl⟩
    rcases le_or_gt n k with hnk | hkn
    · exact Or.inl ⟨n, hnk, rfl⟩
    · exact Or.inr ⟨n, hkn, rfl⟩
  have hex : ∃ x ∈ m '' Set.Ioi k, x ∉ ((Finset.range (φ + 1)).image lam : Set ℂ) :=
    (hIoi_inf.sdiff ((Finset.range (φ + 1)).image lam).finite_toSet).nonempty
  obtain ⟨x, ⟨k', hk', rfl⟩, hx_not⟩ := hex
  obtain ⟨φ', hφ'⟩ := hm_range k'
  refine ⟨(k', φ'), hk', hφ'.symm, ?_⟩
  rw [hφ']
  simpa using hx_not

/-- **Distinct-term subsequence extraction**: if `lam : ℕ → ℂ` is a sequence of nonzero complex
numbers, `0 < θ`, `f` and `G` are entire with `G` non-constant, and `m : ℕ → ℂ` takes values in
`Set.range lam` with `HasArcUniformLimit m θ f G`, then `Set.range m` is infinite and there is a
strictly increasing index map `φ : ℕ → ℕ` such that `lam ∘ φ` is injective, takes values in
`Set.range m`, and satisfies `HasArcUniformLimit (lam ∘ φ) θ f G`. -/
theorem infinite_range_and_exists_strictMono_subseq_of_hasArcUniformLimit
    {lam : ℕ → ℂ} (hlam : ∀ n, lam n ≠ 0) {θ : ℝ} (hθ : 0 < θ) {f G : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hG : Differentiable ℂ G) (hG_nonconst : ¬ IsConstantEntire G)
    {m : ℕ → ℂ} (hm_range : ∀ n, m n ∈ Set.range lam) (hm_lim : HasArcUniformLimit m θ f G) :
    (Set.range m).Infinite ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (lam ∘ φ) ∧
        Set.range (lam ∘ φ) ⊆ Set.range m ∧ HasArcUniformLimit (lam ∘ φ) θ f G := by
  classical
  have hm_inf : (Set.range m).Infinite :=
    infinite_range_of_hasArcUniformLimit hlam hθ hf hG hG_nonconst hm_range hm_lim
  refine ⟨hm_inf, ?_⟩
  let step : ℕ × ℕ → ℕ × ℕ := fun p ↦
    Classical.choose (exists_next_distinct_pair hm_inf hm_range p.1 p.2)
  let pair : ℕ → ℕ × ℕ := Nat.rec (0, Classical.choose (hm_range 0)) (fun _ p ↦ step p)
  let κ : ℕ → ℕ := fun r ↦ (pair r).1
  let φ : ℕ → ℕ := fun r ↦ (pair r).2
  have hstep : ∀ p : ℕ × ℕ,
      p.1 < (step p).1 ∧ m (step p).1 = lam (step p).2 ∧
        lam (step p).2 ∉ (Finset.range (p.2 + 1)).image lam :=
    fun p ↦ Classical.choose_spec (exists_next_distinct_pair hm_inf hm_range p.1 p.2)
  have hm_eq : ∀ r : ℕ, m (κ r) = lam (φ r) := fun r ↦ by
    cases r with
    | zero => exact (Classical.choose_spec (hm_range 0)).symm
    | succ r => exact (hstep (pair r)).2.1
  have hκ_mono : StrictMono κ := strictMono_nat_of_lt_succ fun r ↦ (hstep (pair r)).1
  have hφ_not_mem : ∀ r : ℕ, lam (φ (r + 1)) ∉ (Finset.range (φ r + 1)).image lam :=
    fun r ↦ (hstep (pair r)).2.2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun r ↦ by
    by_contra hle
    exact hφ_not_mem r (Finset.mem_image_of_mem lam
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))))
  have hlam_inj : Function.Injective (lam ∘ φ) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hmem : lam (φ i) ∈ (Finset.range (φ s + 1)).image lam := Finset.mem_image_of_mem lam
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hφ_mono.monotone (Nat.lt_succ_iff.mp hlt))))
      change lam (φ i) = lam (φ (s + 1)) at hij
      exact False.elim (hφ_not_mem s (hij ▸ hmem))
    · rfl
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hmem : lam (φ j) ∈ (Finset.range (φ s + 1)).image lam := Finset.mem_image_of_mem lam
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hφ_mono.monotone (Nat.lt_succ_iff.mp hgt))))
      change lam (φ (s + 1)) = lam (φ j) at hij
      exact False.elim (hφ_not_mem s (hij.symm ▸ hmem))
  have hsub : Set.range (lam ∘ φ) ⊆ Set.range m := fun _ ⟨r, hr⟩ ↦ ⟨κ r, hm_eq r ▸ hr⟩
  have hlim_sub : HasArcUniformLimit (lam ∘ φ) θ f G := by
    rw [show lam ∘ φ = m ∘ κ from funext fun r ↦ (hm_eq r).symm]
    exact hm_lim.comp_tendsto_atTop hκ_mono.tendsto_atTop
  exact ⟨φ, hφ_mono, hlam_inj, hsub, hlim_sub⟩

/-- Distinct-term subsequence extraction directly from membership `f ∈ uniformTransSet lam θ G`
when `G` is entire and non-constant. -/
theorem exists_strictMono_subseq_of_mem_uniformTransSet
    {lam : ℕ → ℂ} (hlam : ∀ n, lam n ≠ 0) {θ : ℝ} (hθ : 0 < θ) {f G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (hG_nonconst : ¬ IsConstantEntire G)
    (hf : f ∈ uniformTransSet lam θ G) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (lam ∘ φ) ∧
      HasArcUniformLimit (lam ∘ φ) θ f G := by
  obtain ⟨hf_diff, m, hm_range, hm_lim⟩ := hf
  obtain ⟨-, φ, hφ_mono, hlam_inj, -, hlim⟩ :=
    infinite_range_and_exists_strictMono_subseq_of_hasArcUniformLimit hlam hθ hf_diff hG
      hG_nonconst hm_range hm_lim
  exact ⟨φ, hφ_mono, hlam_inj, hlim⟩

/-- Distinct-term subsequence extraction directly from `f ∈ uniformTransSet lam θ G` under
`deriv G z₀ ≠ 0`. -/
theorem exists_strictMono_subseq_of_mem_uniformTransSet_of_deriv_ne_zero
    {lam : ℕ → ℂ} (hlam : ∀ n, lam n ≠ 0) {θ : ℝ} (hθ : 0 < θ) {f G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {z₀ : ℂ} (hG0 : deriv G z₀ ≠ 0)
    (hf : f ∈ uniformTransSet lam θ G) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (lam ∘ φ) ∧
      HasArcUniformLimit (lam ∘ φ) θ f G :=
  exists_strictMono_subseq_of_mem_uniformTransSet hlam hθ hG
    (not_isConstantEntire_of_deriv_ne_zero hG0) hf

end SubsequenceExtraction

/-! ### Section 6: Continuity and Differentiability of Parametric Origin Primitives -/

section ParametricContinuity

/-- Continuity of the parametric segment integral `(x, z) ↦ segmentIntegral 0 z (f (x, ·))`
for any continuous function `f : X × ℂ → ℂ` on a topological parameter space `X`. -/
theorem continuous_paramOriginPrimitive_of_continuous {X : Type*} [TopologicalSpace X]
    {f : X × ℂ → ℂ} (hf_cont : Continuous f) :
    Continuous (fun p : X × ℂ ↦ segmentIntegral 0 p.2 (fun j ↦ f (p.1, j))) := by
  have h_eq : (fun p : X × ℂ ↦ segmentIntegral 0 p.2 (fun j ↦ f (p.1, j))) =
      fun p : X × ℂ ↦ ∫ s in (0 : ℝ)..1, p.2 * f (p.1, (s : ℂ) * p.2) := by
    funext p; rw [segmentIntegral_eq_intervalIntegral]; simp_rw [sub_zero, zero_add]
  rw [h_eq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : X × ℂ) (s : ℝ) ↦ p.2 * f (p.1, (s : ℂ) * p.2)) ?_ 0 1
  change Continuous (fun q : (X × ℂ) × ℝ ↦ q.1.2 * f (q.1.1, (q.2 : ℂ) * q.1.2))
  fun_prop

/-- Continuity of `paramOriginPrimitive f` on `K × ℂ` when `K ⊆ ℂ` is compact, `f` is continuous,
and every slice `z ↦ f (t, z)` is entire. -/
theorem continuous_paramOriginPrimitive (K : Set ℂ) (hK : IsCompact K) (f : K × ℂ → ℂ)
    (hf_cont : Continuous f) (hf_ent : ∀ t : K, Differentiable ℂ (fun z ↦ f (t, z))) :
    Continuous (paramOriginPrimitive f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let R : ℝ := ‖z₀‖ + 1
  let S : Set (K × ℂ) := Set.univ ×ˢ Metric.closedBall (0 : ℂ) R
  have hS : IsCompact S := isCompact_univ.prod (isCompact_closedBall (0 : ℂ) R)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf_cont.continuousOn
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM' : ∀ p ∈ S, ‖f p‖ ≤ M' := fun p hp ↦ (hM p hp).trans (le_max_left M 1)
  let η : ℝ := ε / (2 * (‖z₀‖ + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have huc := (hS.uniformContinuousOn_of_continuous hf_cont.continuousOn)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, huc_spec⟩ := huc η hη
  refine ⟨min (min 1 (ε / (2 * M'))) δ₁, lt_min (lt_min one_pos (div_pos hε (by positivity))) hδ₁,
    fun {p} hp ↦ ?_⟩
  rcases p with ⟨t, z⟩
  have hdt : dist t t₀ < δ₁ := (le_max_left _ _ |>.trans_lt hp).trans_le (min_le_right _ _)
  have hdz1 : dist z z₀ < 1 :=
    (le_max_right _ _ |>.trans_lt hp).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdzM : dist z z₀ < ε / (2 * M') :=
    (le_max_right _ _ |>.trans_lt hp).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hz₀_mem : z₀ ∈ Metric.closedBall (0 : ℂ) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, R]; linarith
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, R]
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖z₀‖ := add_le_add (by simpa [dist_eq_norm] using hdz1.le) le_rfl
      _ = ‖z₀‖ + 1 := add_comm _ _
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    simp only [Metric.mem_closedBall, dist_self, R]; positivity
  have hseg1 : segment ℝ z₀ z ⊆ Metric.closedBall (0 : ℂ) R :=
    (convex_closedBall (0 : ℂ) R).segment_subset hz₀_mem hz_mem
  have hseg2 : segment ℝ 0 z₀ ⊆ Metric.closedBall (0 : ℂ) R :=
    (convex_closedBall (0 : ℂ) R).segment_subset h0_mem hz₀_mem
  have hdiff_z : paramOriginPrimitive f (t, z) - paramOriginPrimitive f (t, z₀) =
      segmentIntegral z₀ z (fun j ↦ f (t, j)) := by
    have hadj := segmentIntegral_add_adjacent_of_differentiable (hf_ent t) 0 z₀ z
    simp only [paramOriginPrimitive_apply]
    exact sub_eq_of_eq_add' hadj.symm
  have hnorm1 : ‖paramOriginPrimitive f (t, z) - paramOriginPrimitive f (t, z₀)‖ < ε / 2 := by
    rw [hdiff_z]
    have hle := norm_segmentIntegral_le (a := z₀) (b := z) (f := fun j ↦ f (t, j)) (M := M')
      fun w hw ↦ hM' (t, w) ⟨Set.mem_univ _, hseg1 hw⟩
    calc ‖segmentIntegral z₀ z (fun j ↦ f (t, j))‖ ≤ ‖z - z₀‖ * M' := hle
      _ < (ε / (2 * M')) * M' := mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hdzM)
          hM'_pos
      _ = ε / 2 := by field_simp
  have hdiff_t : paramOriginPrimitive f (t, z₀) - paramOriginPrimitive f (t₀, z₀) =
      segmentIntegral 0 z₀ (fun j ↦ f (t, j) - f (t₀, j)) := by
    simp only [paramOriginPrimitive_apply]
    exact (segmentIntegral_sub (hf_cont.comp (continuous_const.prodMk continuous_id))
      (hf_cont.comp (continuous_const.prodMk continuous_id))).symm
  have hnorm2 : ‖paramOriginPrimitive f (t, z₀) - paramOriginPrimitive f (t₀, z₀)‖ < ε / 2 := by
    rw [hdiff_t]
    have hle := norm_segmentIntegral_le (a := 0) (b := z₀)
        (f := fun j ↦ f (t, j) - f (t₀, j)) (M := η) fun w hw ↦ by
      have hpw : (t, w) ∈ S := ⟨Set.mem_univ _, hseg2 hw⟩
      have hpw₀ : (t₀, w) ∈ S := ⟨Set.mem_univ _, hseg2 hw⟩
      have hdist_pw : dist (t, w) (t₀, w) < δ₁ := by simpa [Prod.dist_eq] using hdt
      have huc_w := huc_spec (t, w) hpw (t₀, w) hpw₀ hdist_pw
      rw [dist_eq_norm] at huc_w
      exact huc_w.le
    calc ‖segmentIntegral 0 z₀ (fun j ↦ f (t, j) - f (t₀, j))‖
        ≤ ‖z₀ - 0‖ * η := hle
      _ = ‖z₀‖ * (ε / (2 * (‖z₀‖ + 1))) := by simp [η]
      _ < (‖z₀‖ + 1) * (ε / (2 * (‖z₀‖ + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one ‖z₀‖) hη
      _ = ε / 2 := by field_simp [show (‖z₀‖ + 1) ≠ 0 by positivity]
  calc dist (paramOriginPrimitive f (t, z)) (paramOriginPrimitive f (t₀, z₀))
      = ‖paramOriginPrimitive f (t, z) - paramOriginPrimitive f (t₀, z₀)‖ := dist_eq_norm _ _
    _ ≤ ‖paramOriginPrimitive f (t, z) - paramOriginPrimitive f (t, z₀)‖ +
          ‖paramOriginPrimitive f (t, z₀) - paramOriginPrimitive f (t₀, z₀)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hnorm1 hnorm2
    _ = ε := add_halves ε

/-- Complex differentiability of `paramOriginPrimitive f` in the second variable for each
`t : K`. -/
theorem differentiable_paramOriginPrimitive_snd {K : Set ℂ} {f : K × ℂ → ℂ}
    (hf_ent : ∀ t : K, Differentiable ℂ (fun z ↦ f (t, z))) (t : K) :
    Differentiable ℂ (fun z ↦ paramOriginPrimitive f (t, z)) :=
  differentiable_originPrimitive (hf_ent t)

/-- Derivative of `paramOriginPrimitive f` in the second variable for each `t : K`. -/
theorem deriv_paramOriginPrimitive_snd {K : Set ℂ} {f : K × ℂ → ℂ}
    (hf_ent : ∀ t : K, Differentiable ℂ (fun z ↦ f (t, z))) (t : K) (z : ℂ) :
    deriv (fun w ↦ paramOriginPrimitive f (t, w)) z = f (t, z) :=
  deriv_originPrimitive (hf_ent t) z

/-- Continuity of `arcPrimitiveSeq θ m f n` when `f : ℂ → ℂ` is continuous. -/
theorem continuous_arcPrimitiveSeq (θ : ℝ) (m : ℕ → ℂ) {f : ℂ → ℂ} (hf : Continuous f)
    (n : ℕ) : Continuous (arcPrimitiveSeq θ m f n) :=
  continuous_paramOriginPrimitive_of_continuous (continuous_arcCompSeq θ m hf n)

/-- Complex differentiability of `arcPrimitiveSeq θ m f n` in the second variable when `f` is
entire. -/
theorem differentiable_arcPrimitiveSeq_snd (θ : ℝ) (m : ℕ → ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (n : ℕ) (t : unitArc θ) :
    Differentiable ℂ (fun z ↦ arcPrimitiveSeq θ m f n (t, z)) :=
  differentiable_paramOriginPrimitive_snd (differentiable_arcCompSeq_snd θ m hf n) t

/-- Complex derivative of `arcPrimitiveSeq θ m f n` in the second variable when `f` is entire. -/
theorem deriv_arcPrimitiveSeq_snd (θ : ℝ) (m : ℕ → ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (n : ℕ) (t : unitArc θ) (z : ℂ) :
    deriv (fun w ↦ arcPrimitiveSeq θ m f n (t, w)) z = f (z + m n * (t : ℂ)) :=
  deriv_paramOriginPrimitive_snd (differentiable_arcCompSeq_snd θ m hf n) t z

end ParametricContinuity

end Papers.arxiv_2203_00005
